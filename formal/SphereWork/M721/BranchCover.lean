import SphereWork.M721.Dyadic
import Mathlib.Tactic.Linarith

/-! Genuine closed-cover semantics for the fixed-point subdivision tree.
Every split is checked independently of the heuristic that selected its
axis.  A threshold-equal point may follow either child. -/
namespace Sphere.Proofs.M721Work

abbrev CubeBox := Fin 4 → Dyadic
abbrev CubePoint := Fin 4 → ℝ

def CubeBox.Contains (B : CubeBox) (x : CubePoint) : Prop :=
  ∀ i, (B i).encloses (x i)

def leftChild (B : CubeBox) (i : Fin 4) (cut : ℤ) : CubeBox :=
  Function.update B i ((B i).bisect cut).1

def rightChild (B : CubeBox) (i : Fin 4) (cut : ℤ) : CubeBox :=
  Function.update B i ((B i).bisect cut).2

lemma split_cover {B : CubeBox} {x : CubePoint} (hx : B.Contains x)
    (i : Fin 4) (cut : ℤ) : (leftChild B i cut).Contains x ∨ (rightChild B i cut).Contains x := by
  rcases Dyadic.bisect_covers (hx i) cut with h | h
  · left
    intro j
    by_cases hj : j=i
    · subst j
      simpa [leftChild] using h
    · simpa [leftChild,Function.update_of_ne hj] using hx j
  · right
    intro j
    by_cases hj : j=i
    · subst j
      simpa [rightChild] using h
    · simpa [rightChild,Function.update_of_ne hj] using hx j

inductive CubeTree (α : Type)
  | leaf (cert : α)
  | split (axis : Fin 4) (cut : ℤ) (left right : CubeTree α)

def verifies {α : Type} (leafCheck : CubeBox → α → Prop) :
    CubeBox → CubeTree α → Prop
  | B,.leaf c => leafCheck B c
  | B,.split i cut L R =>
    verifies leafCheck (leftChild B i cut) L ∧ verifies leafCheck (rightChild B i cut) R

theorem tree_sound {α : Type} (leafCheck : CubeBox → α → Prop) (valid : CubePoint → Prop)
    (leafSound : ∀ B a x, leafCheck B a → B.Contains x → valid x)
    {tree : CubeTree α} {B : CubeBox} {x : CubePoint}
    (ht : verifies leafCheck B tree) (hx : B.Contains x) : valid x := by
  induction tree generalizing B with
  | leaf a => exact leafSound B a x ht hx
  | split i cut L R ihL ihR =>
    rcases split_cover hx i cut with h | h
    · exact ihL ht.1 h
    · exact ihR ht.2 h

/-- Uniform closed intervals, numbered 0 through n. The last interval can
be clipped at a specific endpoint by intersecting with the original domain. -/
theorem closed_roots_cover {l dx x : ℝ} (hL : l≤x) (n : ℕ)
    (hU : x ≤ l+((n:ℝ)+1)*dx) :
    ∃ j : ℕ, j ≤ n ∧ l+(j:ℝ)*dx ≤ x ∧ x ≤ l+((j:ℝ)+1)*dx := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simpa using hL,by simpa using hU⟩
  | succ n ih =>
    rcases le_total x (l+((n:ℝ)+1)*dx) with h | h
    · obtain ⟨j,hj,hl,hu⟩ := ih h
      exact ⟨j,hj.trans (Nat.le_succ n),hl,hu⟩
    · refine ⟨n+1,le_rfl,?_,hU⟩
      simpa only [Nat.cast_succ] using h

end Sphere.Proofs.M721Work
