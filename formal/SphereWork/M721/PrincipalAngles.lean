import SphereTasks.Part7
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The principal-angle hypotheses are essential: the small sine bounds
alone do not identify the signs of the cosines of angle differences. -/
noncomputable section
namespace Sphere.Proofs.M721Work

lemma principal_cos_pos {x : ℝ} (h : |x| < Real.pi/2) : 0 < Real.cos x :=
  Real.cos_pos_of_mem_Ioo (abs_lt.mp h)

lemma cosine_as_sqrt {x : ℝ} (h : 0 ≤ Real.cos x) :
    Real.cos x = Real.sqrt (1-Real.sin x^2) := by
  have hr : 1-Real.sin x^2=Real.cos x^2 := by
    nlinarith only [Real.sin_sq_add_cos_sq x]
  rw [hr, Real.sqrt_sq_eq_abs,abs_of_nonneg h]

lemma principal_cos_lower {x : ℝ} (hx : |x| < Real.pi/2)
    (hs : |Real.sin x| ≤ (13:ℝ)/100) : (9:ℝ)/10 ≤ Real.cos x := by
  have hc := principal_cos_pos hx
  have hsq : Real.sin x^2 ≤ ((13:ℝ)/100)^2 := by
    have h := (sq_le_sq₀ (abs_nonneg (Real.sin x)) (show (0:ℝ) ≤ 13/100 by norm_num)).mpr hs
    simpa only [sq_abs] using h
  by_contra! hsmall
  have hsq' := (sq_lt_sq₀ hc.le (show (0:ℝ)<9/10 by norm_num).le).mpr hsmall
  nlinarith only [Real.sin_sq_add_cos_sq x,hsq,hsq']

lemma cosine_difference_pos {x y : ℝ} (hx : |x| < Real.pi/2) (hy : |y| < Real.pi/2)
    (hsx : |Real.sin x| ≤ (13:ℝ)/100) (hsy : |Real.sin y| ≤ (13:ℝ)/100) :
    0 < Real.cos (x-y) := by
  have hr : (9:ℝ)/10*(9/10) ≤ Real.cos x*Real.cos y :=
    mul_le_mul (principal_cos_lower hx hsx) (principal_cos_lower hy hsy)
      (by norm_num) (principal_cos_pos hx).le
  have hs : |Real.sin x*Real.sin y| ≤ (13:ℝ)/100*(13/100) := by
    rw [abs_mul]
    exact mul_le_mul hsx hsy (abs_nonneg _) (by norm_num)
  have ht := neg_abs_le (Real.sin x*Real.sin y)
  rw [Real.cos_sub]
  linarith only [hr,hs,ht]

lemma principal_sine_zero {x : ℝ} (hx : |x| < Real.pi/2) (hs : Real.sin x = 0) :
    x = 0 := by
  refine Real.strictMonoOn_sin.injOn ⟨(abs_lt.mp hx).1.le,(abs_lt.mp hx).2.le⟩ ?_ ?_
  · constructor <;> linarith [Real.pi_pos]
  · simpa only [Real.sin_zero] using hs

lemma principal_tan_zero {x : ℝ} (hx : |x| < Real.pi/2)
    (hs : Real.sin x/Real.cos x = 0) : x=0 := by
  apply principal_sine_zero hx
  have h := congrArg (fun q : ℝ => q*Real.cos x) hs
  simpa only [div_mul_cancel₀ _ (principal_cos_pos hx).ne',zero_mul] using h

end Sphere.Proofs.M721Work
