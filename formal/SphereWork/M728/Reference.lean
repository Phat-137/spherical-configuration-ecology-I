import SphereTasks.Part4

/- Explicit antiprism coordinates and the four inner product classes are adapted
from rofmulc18k, M405 at 8feac8e53d137355a061fae98f366e25417c28cb (CC BY-NC 4.0). -/

namespace Sphere.Work.M728
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_xyz (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪xyz x₁ y₁ z₁, xyz x₂ y₂ z₂⟫ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [inner_eq_sum_fin3]
  simp [xyz]

/-- The four inner products in the order used by `squareEnergy`. -/
private noncomputable def c₁ (h : ℝ) : ℝ := h
private noncomputable def c₂ (h : ℝ) : ℝ := 2 * h - 1
private noncomputable def c₃ (h : ℝ) : ℝ := -h + (1 - h) * (Real.sqrt 2 / 2)
private noncomputable def c₄ (h : ℝ) : ℝ := -h - (1 - h) * (Real.sqrt 2 / 2)

private noncomputable def explicitAntiprism (h : ℝ) : Points 8 :=
  let r := Real.sqrt (1 - h)
  let d := r * (Real.sqrt 2 / 2)
  let z := Real.sqrt h
  ![xyz r 0 z, xyz 0 r z, xyz (-r) 0 z, xyz 0 (-r) z,
    xyz d d (-z), xyz (-d) d (-z), xyz (-d) (-d) (-z), xyz d (-d) (-z)]

private lemma antiprism_eq_explicit {h : ℝ} (hh0 : 0 ≤ h) :
    antiprism h = explicitAntiprism h := by
  have hs : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0
  have hns : (-Real.sqrt h) ^ 2 = h := by rw [neg_sq, hs]
  have hp2 : Real.pi * (2 : ℝ)⁻¹ = Real.pi / 2 := by ring
  have hp3 : (3 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
  have h14 : Real.pi / 2 + Real.pi / 4 = Real.pi / 4 + Real.pi / 2 := by ring
  have h24 : (2 : ℝ) * (Real.pi / 2) + Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
  have h34 : (3 : ℝ) * (Real.pi / 2) + Real.pi / 4 = (Real.pi / 4 + Real.pi / 2) + Real.pi := by ring
  funext i
  fin_cases i <;>
    simp only [antiprism, explicitAntiprism, polar]
  · norm_num [hs, hp2]
  · norm_num [hs, hp2, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · norm_num [hs]
    rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi]
    simp
  · norm_num [hs]
    rw [hp3, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  · norm_num [hns, Real.cos_pi_div_four, Real.sin_pi_div_four]
  · norm_num [hns]
    rw [h14, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp
  · norm_num [hns]
    rw [h24, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp
  · norm_num [hns]
    rw [h34, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp

private lemma antiprism_pairs {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (f : ℝ → ℝ) :
    Energy (dot f) (antiprism h) =
      8 * f (c₁ h) + 4 * f (c₂ h) + 8 * f (c₃ h) + 8 * f (c₄ h) := by
  rw [antiprism_eq_explicit hh0]
  have hh : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0
  have hr : Real.sqrt (1 - h) ^ 2 = 1 - h := Real.sq_sqrt (sub_nonneg.mpr hh1)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Energy, dot, Finset.sum_filter, Fin.sum_univ_eight, Fin.lt_def]
  norm_num
  simp only [explicitAntiprism, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, inner_xyz]
  ring_nf
  simp only [hh, hr, hs2]
  have e2a : -(1 - h) + h = c₂ h := by unfold c₂; ring
  have e2b : (1 - h) * 2 * (-1 / 2) + h = c₂ h := by unfold c₂; ring
  have e3 : (1 - h) * Real.sqrt 2 * (1 / 2) - h = c₃ h := by unfold c₃; ring
  have e4 : (1 - h) * Real.sqrt 2 * (-1 / 2) - h = c₄ h := by unfold c₄; ring
  rw [e2a, e2b, e3, e4]
  unfold c₁
  ring



/-- The reference power at height one third, divided by (4/3)^n. -/
theorem normalizedJ_formula (n : ℕ) :
    normalizedJ n = 8+4*(1/2:ℝ)^n+
      8*((1+Real.sqrt 2/2)/2)^n+8*((1-Real.sqrt 2/2)/2)^n := by
  unfold normalizedJ shiftSum qEight
  rw [antiprism_pairs (by norm_num) (by norm_num)]
  have h₁ : (3/4:ℝ)*(1+c₁ (1/3)) = 1 := by norm_num [c₁]
  have h₂ : (3/4:ℝ)*(1+c₂ (1/3)) = 1/2 := by norm_num [c₂]
  have h₃ : (3/4:ℝ)*(1+c₃ (1/3)) = (1+Real.sqrt 2/2)/2 := by unfold c₃; ring
  have h₄ : (3/4:ℝ)*(1+c₄ (1/3)) = (1-Real.sqrt 2/2)/2 := by unfold c₄; ring
  calc
    _ = 8*((3/4:ℝ)*(1+c₁ (1/3)))^n+4*((3/4:ℝ)*(1+c₂ (1/3)))^n+
        8*((3/4:ℝ)*(1+c₃ (1/3)))^n+8*((3/4:ℝ)*(1+c₄ (1/3)))^n := by
      simp only [mul_pow]
      ring
    _ = _ := by rw [h₁,h₂,h₃,h₄,one_pow,mul_one]

theorem normalizedJ24_lt : normalizedJ 24 < 41/5 := by
  have hs : (1.414:ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.415 := by
    constructor
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h₁ : ((1+Real.sqrt 2/2)/2)^24 ≤ (0.854:ℝ)^24 :=
    pow_le_pow_left₀ (by linarith [hs.1]) (by linarith [hs.2]) _
  have h₂ : ((1-Real.sqrt 2/2)/2)^24 ≤ (0.147:ℝ)^24 :=
    pow_le_pow_left₀ (by linarith [hs.2]) (by linarith [hs.1]) _
  have h₃ : 8+4*(1/2:ℝ)^24+8*(0.854:ℝ)^24+8*(0.147:ℝ)^24 < 41/5 := by norm_num
  rw [normalizedJ_formula]
  linarith

end Sphere.Work.M728
