import SphereWork.M528.M2V.QuarticDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Linear growth of derivatives from a quartic bound

Combines `iteratedFDeriv_zero_of_quartic` with the mean value inequality on
iterated derivatives to obtain `‖fderiv f y‖ ≤ C ‖y‖³`.
-/

set_option maxHeartbeats 3000000

noncomputable section
open scoped Topology BigOperators Filter
open Filter Set

namespace Sphere.Proofs.M528Work.M2V

private abbrev V2 := ℝ × ℝ

/-- If an analytic function on a ball satisfies `|f x| ≤ C₀ ‖x‖⁴`, its
first derivative is bounded by `C ‖y‖³` with `C` the fourth-derivative bound. -/
theorem fderiv_bound_of_quartic
    {f : V2 → ℝ} {r R C4 C0 : ℝ}
    (hr : 0 < r) (hR : 0 ≤ R) (hRlt : 2 * R < r)
    (hC4 : 0 ≤ C4) (hC0 : 0 ≤ C0)
    (han : ∀ x ∈ Metric.ball (0 : V2) r, AnalyticAt ℝ f x)
    (h4 : ∀ x ∈ Metric.ball (0 : V2) r, ‖iteratedFDeriv ℝ 4 f x‖ ≤ C4)
    (hquartic : ∀ x ∈ Metric.ball (0 : V2) r, |f x| ≤ C0 * ‖x‖ ^ 4)
    (h0 : f 0 = 0) :
    ∀ y : V2, ‖y‖ ≤ R → ‖fderiv ℝ f y‖ ≤ C4 * ‖y‖ ^ 3 := by
  have h0mem : (0 : V2) ∈ Metric.ball (0 : V2) r := by
    simp [Metric.mem_ball, hr]
  obtain ⟨hL1, hL2, hL3⟩ :=
    iteratedFDeriv_zero_of_quartic (f := f) (r := r) (C0 := C0)
      hr hC0 (han 0 h0mem) hquartic h0
  have hdiff3 : ∀ x ∈ Metric.ball (0 : V2) r,
      DifferentiableAt ℝ (iteratedFDeriv ℝ 3 f) x := by
    intro x hx
    have hcd : ContDiffAt ℝ 4 f x := (han x hx).contDiffAt (n := 4)
    exact hcd.differentiableAt_iteratedFDeriv (by norm_num)
  have hdiff2 : ∀ x ∈ Metric.ball (0 : V2) r,
      DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) x := by
    intro x hx
    have hcd : ContDiffAt ℝ 4 f x := (han x hx).contDiffAt (n := 4)
    exact hcd.differentiableAt_iteratedFDeriv (by norm_num)
  have hdiff1 : ∀ x ∈ Metric.ball (0 : V2) r,
      DifferentiableAt ℝ (iteratedFDeriv ℝ 1 f) x := by
    intro x hx
    have hcd : ContDiffAt ℝ 4 f x := (han x hx).contDiffAt (n := 4)
    exact hcd.differentiableAt_iteratedFDeriv (by norm_num)
  -- local derivative bounds on balls centered at 0
  have hB3_ball : ∀ x : V2, ‖x‖ < r → ‖iteratedFDeriv ℝ 3 f x‖ ≤ C4 * ‖x‖ := by
    intro x hxr
    have hxball : x ∈ Metric.ball (0 : V2) r := by simpa [Metric.mem_ball] using hxr
    have hxcl : x ∈ Metric.closedBall (0 : V2) ‖x‖ := by
      simp [Metric.mem_closedBall, dist_zero_right]
    have hder : ∀ z ∈ Metric.closedBall (0 : V2) ‖x‖,
        ‖fderiv ℝ (iteratedFDeriv ℝ 3 f) z‖ ≤ C4 := by
      intro z hz
      rw [norm_fderiv_iteratedFDeriv]
      have hzle : ‖z‖ ≤ ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hzr : z ∈ Metric.ball (0 : V2) r := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith
      exact h4 z hzr
    have hd : ∀ z ∈ Metric.closedBall (0 : V2) ‖x‖,
        DifferentiableAt ℝ (iteratedFDeriv ℝ 3 f) z := by
      intro z hz
      apply hdiff3
      rw [Metric.mem_ball, dist_zero_right]
      have hzle : ‖z‖ ≤ ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      linarith
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := iteratedFDeriv ℝ 3 f)
      (s := Metric.closedBall (0 : V2) ‖x‖) (x := (0 : V2)) (y := x) (C := C4)
      hd hder (convex_closedBall (0 : V2) ‖x‖) (by simp) hxcl
    rw [hL3] at h
    simpa using h
  have hB2_ball : ∀ x : V2, ‖x‖ < r → ‖iteratedFDeriv ℝ 2 f x‖ ≤ C4 * ‖x‖ ^ 2 := by
    intro x hxr
    have hxcl : x ∈ Metric.closedBall (0 : V2) ‖x‖ := by
      simp [Metric.mem_closedBall, dist_zero_right]
    have hder : ∀ z ∈ Metric.closedBall (0 : V2) ‖x‖,
        ‖fderiv ℝ (iteratedFDeriv ℝ 2 f) z‖ ≤ C4 * ‖x‖ := by
      intro z hz
      rw [norm_fderiv_iteratedFDeriv]
      have hzle : ‖z‖ ≤ ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hzr : ‖z‖ < r := lt_of_le_of_lt hzle hxr
      calc ‖iteratedFDeriv ℝ 3 f z‖ ≤ C4 * ‖z‖ := hB3_ball z hzr
        _ ≤ C4 * ‖x‖ := mul_le_mul_of_nonneg_left hzle hC4
    have hd : ∀ z ∈ Metric.closedBall (0 : V2) ‖x‖,
        DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) z := by
      intro z hz
      apply hdiff2
      rw [Metric.mem_ball, dist_zero_right]
      have hzle : ‖z‖ ≤ ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      linarith
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := iteratedFDeriv ℝ 2 f)
      (s := Metric.closedBall (0 : V2) ‖x‖) (x := (0 : V2)) (y := x) (C := C4 * ‖x‖)
      hd hder (convex_closedBall (0 : V2) ‖x‖) (by simp) hxcl
    rw [hL2] at h
    simpa [sq, mul_assoc] using h
  have hB1_ball : ∀ x : V2, ‖x‖ < r → ‖iteratedFDeriv ℝ 1 f x‖ ≤ C4 * ‖x‖ ^ 3 := by
    intro x hxr
    have hxcl : x ∈ Metric.closedBall (0 : V2) ‖x‖ := by
      simp [Metric.mem_closedBall, dist_zero_right]
    have hder : ∀ z ∈ Metric.closedBall (0 : V2) ‖x‖,
        ‖fderiv ℝ (iteratedFDeriv ℝ 1 f) z‖ ≤ C4 * ‖x‖ ^ 2 := by
      intro z hz
      rw [norm_fderiv_iteratedFDeriv]
      have hzle : ‖z‖ ≤ ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hzr : ‖z‖ < r := lt_of_le_of_lt hzle hxr
      calc ‖iteratedFDeriv ℝ 2 f z‖ ≤ C4 * ‖z‖ ^ 2 := hB2_ball z hzr
        _ ≤ C4 * ‖x‖ ^ 2 := by
            have hsq : ‖z‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hzle 2
            exact mul_le_mul_of_nonneg_left hsq hC4
    have hd : ∀ z ∈ Metric.closedBall (0 : V2) ‖x‖,
        DifferentiableAt ℝ (iteratedFDeriv ℝ 1 f) z := by
      intro z hz
      apply hdiff1
      rw [Metric.mem_ball, dist_zero_right]
      have hzle : ‖z‖ ≤ ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      linarith
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := iteratedFDeriv ℝ 1 f)
      (s := Metric.closedBall (0 : V2) ‖x‖) (x := (0 : V2)) (y := x) (C := C4 * ‖x‖ ^ 2)
      hd hder (convex_closedBall (0 : V2) ‖x‖) (by simp) hxcl
    rw [hL1] at h
    simpa [pow_succ, mul_assoc] using h
  intro y hyR
  have hyr : ‖y‖ < r := by nlinarith
  have h := hB1_ball y hyr
  simpa [norm_iteratedFDeriv_one] using h

end Sphere.Proofs.M528Work.M2V
