import SphereWork.M728.RationalTables

namespace Sphere.Proofs.M728Work

open DInterval

def unitI : DInterval := ⟨-grid,grid⟩

theorem contains_unitI {t : ℝ} (h : -1 ≤ t ∧ t ≤ 1) : Contains unitI t := by
  change ((-grid : Int) : ℝ) ≤ (grid : ℝ)*t ∧ (grid : ℝ)*t ≤ (grid : ℝ)
  rw [Int.cast_neg]
  have hl := mul_le_mul_of_nonneg_left h.1 cast_grid_pos.le
  have hr := mul_le_mul_of_nonneg_left h.2 cast_grid_pos.le
  simpa only [mul_neg,mul_one] using (And.intro hl hr)

def nonnegI (A : DInterval) : DInterval := ⟨max A.lo 0,A.hi⟩

theorem contains_nonnegI {A : DInterval} {x : ℝ} (h : Contains A x) (h₀ : 0 ≤ x) :
    Contains (nonnegI A) x := by
  have ht : 0 ≤ (grid : ℝ)*x := mul_nonneg cast_grid_pos.le h₀
  constructor
  · change ((max A.lo 0 : Int) : ℝ) ≤ (grid : ℝ)*x
    rcases le_total A.lo 0 with ha|ha
    · rw [max_eq_right ha,Int.cast_zero]
      exact ht
    · rw [max_eq_left ha]
      exact h.1
  · exact h.2

def intervalZero : DInterval := singleton 0

def intervalOne : DInterval := singleton grid

theorem contains_zero : Contains intervalZero 0 := by
  simpa [intervalZero] using contains_singleton 0

theorem contains_one : Contains intervalOne 1 := by
  simpa [intervalOne,cast_grid_pos.ne'] using contains_singleton grid

def hornerQ40 : List IntRatio → DInterval → DInterval
  | [], _ => intervalZero
  | a::tail, U => add a.interval (mul U (hornerQ40 tail U))

theorem hornerQ40_sound {a : List IntRatio} {U : DInterval} {u : ℝ}
    (hu : Contains U u) (h : ∀ s ∈ a, 0 < s.2) :
    Contains (hornerQ40 a U) (horner (a.map IntRatio.value) u) := by
  induction a with
  | nil => exact contains_zero
  | cons p ps ih =>
    have hp := p.contains_interval (h p (by simp))
    have hps : ∀ s ∈ ps, 0 < s.2 := fun s hs => h s (by simp [hs])
    exact contains_add hp (contains_mul hu (ih hps))

def scaledQ40 (T : DInterval) : DInterval :=
  nonnegI (mul (ofRat 3 4) (add intervalOne (clip T unitI)))

theorem scaledQ40_sound {T : DInterval} {t : ℝ} (ht : Contains T t) (hu : -1 ≤ t ∧ t ≤ 1) :
    Contains (scaledQ40 T) (scaledDot t) := by
  apply contains_nonnegI
  · exact contains_mul (contains_ofRat 3 4 (by decide))
      (contains_add contains_one (contains_clip ht (contains_unitI hu)))
  · unfold scaledDot
    linarith [hu.1]

/-- Exact-rational coefficients are rounded only at an outward endpoint. -/
def remainderQ40 (sq : DInterval → DInterval) (j : LowRow) (T : DInterval) : DInterval :=
  let u := scaledQ40 T
  let a := sub u (ofRat 3 20)
  let b := sub u (ofRat 141 160)
  mul (mul (sq a) (sq b)) (hornerQ40 (quotientRat j) u)

theorem remainderQ40_sound (sq : DInterval → DInterval)
    (hsq : ∀ {A x}, Contains A x → Contains (sq A) (x^2))
    (j : LowRow) {T : DInterval} {t : ℝ} (ht : Contains T t)
    (hu : -1 ≤ t ∧ t ≤ 1) : Contains (remainderQ40 sq j T) (residue j t) := by
  have hx := scaledQ40_sound ht hu
  have ha := contains_sub hx (contains_ofRat 3 20 (by decide))
  have hb := contains_sub hx (contains_ofRat 141 160 (by decide))
  have hq := hornerQ40_sound hx (quotient_rat_den j)
  rw [quotient_rat_value j] at hq
  exact contains_mul (contains_mul (hsq ha) (hsq hb)) hq

end Sphere.Proofs.M728Work
