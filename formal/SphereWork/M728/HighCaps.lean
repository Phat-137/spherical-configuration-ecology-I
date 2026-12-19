import SphereTasks.Part7
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Sphere.Work.M728
open Sphere.Tasks

private lemma cos_at_28 : (0.605:ℝ) < Real.cos (Real.pi*0.28) := by
  have h₀ : 0 ≤ Real.pi*0.28 := by positivity
  have h₁ : Real.pi*0.28 ≤ (0.88:ℝ) := by linarith [Real.pi_lt_d4]
  have hs := pow_le_pow_left₀ h₀ h₁ 2
  linarith [Real.one_sub_sq_div_two_le_cos (x := Real.pi*0.28)]

/-- The internal-pair cap enforces the lower inclination endpoint, including equality. -/
theorem inclination_for_side {a : ℝ} (ha : 0 ≤ a) (hA : a ≤ 1/2)
    (hcap : Real.cos (Real.pi*(2*a)) ≤ 121/200) : 0.14 ≤ a := by
  by_contra! hs
  have hJ : Real.pi*(2*a) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity,?_⟩
    have h := mul_le_mul_of_nonneg_left (show 2*a ≤ (1:ℝ) by linarith) Real.pi_pos.le
    simpa using h
  have hK : Real.pi*0.28 ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity,?_⟩
    simpa using mul_le_mul_of_nonneg_left (by norm_num : (0.28:ℝ) ≤ 1) Real.pi_pos.le
  have hlt := mul_lt_mul_of_pos_left (show 2*a < (0.28:ℝ) by linarith) Real.pi_pos
  have hn := Real.strictAntiOn_cos hJ hK hlt
  linarith [cos_at_28]

private lemma cos_at_30 : (0.57:ℝ) < Real.cos (Real.pi*0.30) := by
  let u := Real.pi*0.15
  have h₀ : 0 ≤ u := by unfold u; positivity
  have h₁ : u ≤ (0.472:ℝ) := by dsimp [u]; linarith [Real.pi_lt_d4]
  have hs := pow_le_pow_left₀ h₀ h₁ 2
  have hc : (0.8886:ℝ) ≤ Real.cos u := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := u)]
  have hcs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.8886) hc 2
  rw [show Real.pi*0.30 = 2*u by unfold u; ring, Real.cos_two_mul]
  linarith

/-- Two upper branches cannot both have inclination above .35 under the .46 edge cap. -/
theorem one_short_side {a b φ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ 1/2) (hB : b ≤ 1/2)
    (hcap : Real.cos (Real.pi*a)*Real.cos (Real.pi*b)*Real.cos φ+
        Real.sin (Real.pi*a)*Real.sin (Real.pi*b) ≤ 23/50) : a ≤ 0.35 ∨ b ≤ 0.35 := by
  by_contra! h
  have haπ : Real.pi*a ≤ Real.pi/2 := by
    have h₁ := mul_le_mul_of_nonneg_left hA Real.pi_pos.le
    linarith
  have hbπ : Real.pi*b ≤ Real.pi/2 := by
    have h₁ := mul_le_mul_of_nonneg_left hB Real.pi_pos.le
    linarith
  have ha₀ : 0 ≤ Real.pi*a := by positivity
  have hb₀ : 0 ≤ Real.pi*b := by positivity
  have hca := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],
    haπ⟩
  have hcb := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],
    hbπ⟩
  have hp := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos φ) (mul_nonneg hca hcb)
  have heq : -Real.cos (Real.pi*(a+b)) =
      -(Real.cos (Real.pi*a)*Real.cos (Real.pi*b))+
        Real.sin (Real.pi*a)*Real.sin (Real.pi*b) := by
    rw [mul_add, Real.cos_add]
    ring
  have hc₀ : -Real.cos (Real.pi*(a+b)) ≤ 23/50 := by rw [heq]; linarith
  have hM : Real.pi*(a+b) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity,?_⟩
    simpa using mul_le_mul_of_nonneg_left (show a+b ≤ 1 by linarith) Real.pi_pos.le
  have h70 : Real.pi*0.7 ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity,?_⟩
    simpa using mul_le_mul_of_nonneg_left (by norm_num : (0.7:ℝ) ≤ 1) Real.pi_pos.le
  have hlt := mul_lt_mul_of_pos_left (show (0.7:ℝ) < a+b by linarith [h.1,h.2]) Real.pi_pos
  have hcm := Real.strictAntiOn_cos h70 hM hlt
  have h70c : -Real.cos (Real.pi*0.7) = Real.cos (Real.pi*0.30) := by
    rw [show Real.pi*0.7 = Real.pi-Real.pi*0.30 by ring, Real.cos_pi_sub,neg_neg]
  linarith [cos_at_30]

end Sphere.Work.M728
