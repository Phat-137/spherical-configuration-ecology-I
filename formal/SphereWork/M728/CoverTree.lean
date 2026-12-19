import SphereWork.M728.Interval

namespace Sphere.Proofs.M728Work

abbrev AngularBox := Fin 4 → DInterval
abbrev AngularPoint := Fin 4 → ℝ

def inBox (B : AngularBox) (x : AngularPoint) : Prop := ∀ i, Contains (B i) (x i)

def lowerHalf (B : AngularBox) (i : Fin 4) (m : Int) : AngularBox :=
  Function.update B i ⟨(B i).lo,m⟩

def upperHalf (B : AngularBox) (i : Fin 4) (m : Int) : AngularBox :=
  Function.update B i ⟨m,(B i).hi⟩

/-- The two intervals include their common splitting face. -/
theorem split_cover {B : AngularBox} {x : AngularPoint} (hx : inBox B x) (i : Fin 4) (m : Int) :
    inBox (lowerHalf B i m) x ∨ inBox (upperHalf B i m) x := by
  by_cases h : (grid : ℝ)*x i ≤ (m : ℝ)
  · left
    intro j
    by_cases hj : j=i
    · subst j
      simpa [lowerHalf,Contains] using (And.intro (hx i).1 h)
    · simpa [lowerHalf,Function.update_of_ne hj] using hx j
  · right
    intro j
    by_cases hj : j=i
    · subst j
      simpa [upperHalf,Contains] using (And.intro (le_of_not_ge h) (hx i).2)
    · simpa [upperHalf,Function.update_of_ne hj] using hx j

/-- A leaf explicitly states which exact check justified its whole box. -/
inductive LeafRule where
  | violatesCap (edge : Fin 6)
  | direct (terms : Nat)
  | centered
  deriving DecidableEq

inductive CoverTree where
  | leaf (reason : LeafRule)
  | split (axis : Fin 4) (mid : Int) (left right : CoverTree)

/-- Every finite leaf is checked, and invalid external split coordinates are rejected. -/
def treeChecks (checkLeaf : AngularBox → LeafRule → Bool) : AngularBox → CoverTree → Bool
  | B,.leaf k => checkLeaf B k
  | B,.split i m l r =>
    decide ((B i).lo ≤ m ∧ m ≤ (B i).hi) &&
      (treeChecks checkLeaf (lowerHalf B i m) l && treeChecks checkLeaf (upperHalf B i m) r)

theorem treeChecks_sound (checkLeaf : AngularBox → LeafRule → Bool) (P : AngularPoint → Prop)
    (hs : ∀ B r, checkLeaf B r = true → ∀ x, inBox B x → P x)
    (T : CoverTree) (B : AngularBox) (h : treeChecks checkLeaf B T = true)
    (x : AngularPoint) (hx : inBox B x) : P x := by
  induction T generalizing B with
  | leaf reason => exact hs B reason h x hx
  | split i m l r hl hr =>
    simp only [treeChecks,Bool.and_eq_true] at h
    rcases split_cover hx i m with hL|hR
    · exact hl (lowerHalf B i m) h.2.1 hL
    · exact hr (upperHalf B i m) h.2.2 hR

/-- A strict integer endpoint comparison is a strict comparison of all members. -/
theorem lt_of_separated {A B : DInterval} {x y : ℝ}
    (hx : Contains A x) (hy : Contains B y) (h : A.hi < B.lo) : x < y := by
  apply (mul_lt_mul_iff_right₀ cast_grid_pos).mp
  have hc : (A.hi : ℝ) < (B.lo : ℝ) := by exact_mod_cast h
  exact (hx.2.trans_lt hc).trans_le hy.1

end Sphere.Proofs.M728Work
