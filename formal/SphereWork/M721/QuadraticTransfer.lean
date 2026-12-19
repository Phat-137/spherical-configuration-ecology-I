import SphereWork.M721.PrincipalAngles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact transfer of the few positive squares that would otherwise be
lost inside the finely subdivided instant-force interval matrices.
The perturbation estimate is valid for every coordinate, including zero
angles and repeated side endpoints. -/
noncomputable section
namespace Sphere.Proofs.M721Work

def lin3 (A B C X Y Z : ℝ) : ℝ := A*X+B*Y+C*Z

lemma three_square_bound (a b c : ℝ) :
    (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
  nlinarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]

lemma midpoint_square_bound {τ A E : ℝ} (hτ : 0<τ) :
    2*(1-τ)*A^2-(2*(1-τ)/τ)*E^2 ≤ 2*(A+E)^2 := by
  have hf :
      2*(A+E)^2 - (2*(1-τ)*A^2-(2*(1-τ)/τ)*E^2) =
        (2/τ)*(τ*A+E)^2 := by
    field_simp [hτ.ne'] <;> ring
  exact sub_nonneg.mp (by
    rw [hf]
    exact mul_nonneg (div_nonneg (by norm_num) hτ.le) (sq_nonneg _))

lemma midpoint_form_bound {τ : ℝ} (hτ : 0<τ) (hτ' : τ≤1)
    (A B C a b c X Y Z : ℝ) :
    2*(1-τ)*(lin3 a b c X Y Z)^2 -
      (6*(1-τ)/τ)*
        ((A-a)^2*X^2+(B-b)^2*Y^2+(C-c)^2*Z^2)
      ≤ 2*(lin3 A B C X Y Z)^2 := by
  let E := lin3 (A-a) (B-b) (C-c) X Y Z
  let Mid := lin3 a b c X Y Z
  have he : Mid+E=lin3 A B C X Y Z := by
    unfold Mid E lin3
    ring
  have hsq : E^2≤3*((A-a)^2*X^2+(B-b)^2*Y^2+(C-c)^2*Z^2) := by
    simpa only [E,lin3,mul_pow] using three_square_bound ((A-a)*X) ((B-b)*Y) ((C-c)*Z)
  have hs := midpoint_square_bound (A:=Mid) (E:=E) hτ
  rw [he] at hs
  have hp : 0 ≤ 2*(1-τ)/τ :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hτ')) hτ.le
  have hh := mul_le_mul_of_nonneg_left hsq hp
  have he6 (T : ℝ) : (2*(1-τ)/τ)*(3*T)=(6*(1-τ)/τ)*T := by ring
  rw [he6] at hh
  exact (sub_le_sub_left hh _).trans hs

lemma cross_term_to_squares (K J J' : ℝ) :
    2*K^2+2*J*J' = 2*K^2+2*((J+J')/2)^2-(J'-J)^2/2 := by ring

lemma principal_tangent_differences_nonzero {x y z : ℝ}
    (hx : |x| < Real.pi/2) (hy : |y| < Real.pi/2) (hz : |z| < Real.pi/2)
    (hnz : ¬(x=0 ∧ y=0 ∧ z=0)) :
    let X := Real.sin x/Real.cos x
    let Y := Real.sin y/Real.cos y
    let Z := Real.sin z/Real.cos z
    X≠0 ∨ Y-Z≠0 ∨ X-Y≠0 := by
  dsimp only
  by_contra! h
  have hy0 : Real.sin y/Real.cos y=0 := by linarith only [h.1,h.2.2]
  have hz0 : Real.sin z/Real.cos z=0 := by linarith only [hy0,h.2.1]
  exact hnz ⟨principal_tan_zero hx h.1,principal_tan_zero hy hy0,principal_tan_zero hz hz0⟩

end Sphere.Proofs.M721Work
