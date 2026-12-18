import SphereWork.M729.Angular

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-!
Control the first and second horizontal moments with the same single
and double angle estimates as the edges. Averaging the two double-angle
bounds keeps the mixed term in the quadratic remainder.
-/

open Real

def wave (b : Bool) (u : ℝ) := if b then sin u else cos u
def slopeWave (b : Bool) (u : ℝ) := if b then cos u else -sin u

private lemma product_step (hM432 : M432) (v u : ℝ)
    {x y R S : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ S) :
    |cos (v+x) * cos (u+y) -
      (cos v*cos u + -(sin v*cos u)*x + -(cos v*sin u)*y)| ≤ (R+S)^2/2 := by
  have h := edge_limits hM432 (s := 1) (v := v) (w := 0) (u := u) (.inl rfl)
    hx (show |(0:ℝ)| ≤ 0 by norm_num) hy
  have hl := (sub_le_sub_left (min_le_left _ _) _).trans h.1
  have hu := h.2
  simp only [dot0, dotV, dotW, dotU, cos_zero, sin_zero, mul_one, one_mul, mul_zero,
    zero_mul, add_zero, zero_add, neg_zero] at hl hu
  rw [abs_le]
  constructor <;> linarith only [hl,hu]

lemma wave_step (hM432 : M432) (b : Bool) (v u : ℝ)
    {x y R S : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ S) :
    |cos (v+x) * wave b (u+y) -
      (cos v*wave b u + -(sin v*wave b u)*x + (cos v*slopeWave b u)*y)| ≤ (R+S)^2/2 := by
  cases b
  · simpa only [wave, slopeWave, Bool.false_eq_true, ite_false, mul_neg] using
      product_step hM432 v u hx hy
  · have h := product_step hM432 v (u-π/2) hx hy
    rw [show u-π/2+y = (u+y)-π/2 by ring, cos_sub_pi_div_two, cos_sub_pi_div_two,
      sin_sub_pi_div_two, mul_neg, neg_neg] at h
    exact h

lemma cos_step (hM432 : M432) (v : ℝ) {x R : ℝ} (hx : |x| ≤ R) :
    |cos (v+x) - (cos v + -sin v*x)| ≤ R^2/2 := by
  simpa using product_step hM432 v 0 hx (show |(0:ℝ)| ≤ 0 by norm_num)

lemma double_abs {x R : ℝ} (hx : |x| ≤ R) : |2*x| ≤ 2*R := by
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left hx (by norm_num)

lemma cos_square_step (hM432 : M432) (v : ℝ) {x R : ℝ} (hx : |x| ≤ R) :
    |cos (v+x)^2 - (cos v^2 + -sin (2*v)*x)| ≤ R^2 := by
  have h := cos_step hM432 (2*v) (double_abs hx)
  rw [← mul_add, cos_two_mul, cos_two_mul, abs_le] at h
  rw [abs_le]
  constructor <;> linarith only [h]

lemma cos_double_step (hM432 : M432) (v : ℝ) {x R : ℝ} (hx : |x| ≤ R) :
    |cos (2*(v+x)) - (cos (2*v) + -sin (2*v)*(2*x))| ≤ 2*R^2 := by
  have h := cos_step hM432 (2*v) (double_abs hx)
  rw [← mul_add, show (2*R)^2/2 = 2*R^2 by ring] at h
  exact h

lemma square_wave_step (hM432 : M432) (b : Bool) (v u : ℝ)
    {x y R S : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ S) :
    |cos (v+x)^2 * wave b (2*(u+y)) -
      (cos v^2*wave b (2*u) + -(sin (2*v)*wave b (2*u))*x +
        (cos v^2*slopeWave b (2*u))*(2*y))| ≤ R^2 + 2*R*S + 2*S^2 := by
  have h₁ := wave_step hM432 b (2*v) (2*u) (double_abs hx) (double_abs hy)
  have h₂ := wave_step hM432 b 0 (2*u) (show |(0:ℝ)| ≤ 0 by norm_num) (double_abs hy)
  rw [← mul_add, ← mul_add, cos_two_mul, cos_two_mul, abs_le] at h₁
  rw [← mul_add, abs_le] at h₂
  simp only [add_zero, cos_zero, one_mul, mul_zero, zero_add] at h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

end
end Sphere.Proofs.M729Work
