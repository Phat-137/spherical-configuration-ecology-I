import SphereWork.M528.M527.PlaneJets
import SphereWork.M528.M1UniformTaylor

/-!
# Derivative bounds from a quartic pointwise bound

If a real-analytic function `f` on a ball satisfies `|f x| ≤ C₀ ‖x‖⁴` and
its fourth derivative is bounded there, then `‖fderiv f y‖ ≤ C ‖y‖³`.  This
gives a Lipschitz estimate for Taylor remainders that vanish to fourth order
at the origin.
-/

set_option maxHeartbeats 2000000

noncomputable section
open scoped Topology BigOperators Filter
open Filter Set

namespace Sphere.Proofs.M528Work.M2V

open Sphere.Proofs.M527Work

/-- Analyticity and a uniform bound for the fourth derivative on a ball. -/
lemma analytic_fourth_bound_ball {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} {a : V} (ha : AnalyticAt ℝ f a) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      (∀ q ∈ Metric.ball a r, AnalyticAt ℝ f q) ∧
      (∀ q ∈ Metric.ball a r, ‖iteratedFDeriv ℝ 4 f q‖ ≤ C) := by
  let C : ℝ := ‖iteratedFDeriv ℝ 4 f a‖ + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcont : ContinuousAt (iteratedFDeriv ℝ 4 f) a :=
    ((ha.contDiffAt (n := 5)).differentiableAt_iteratedFDeriv (by norm_num)).continuousAt
  have hNorm : ∀ᶠ q in 𝓝 a, ‖iteratedFDeriv ℝ 4 f q‖ < C :=
    hcont.norm.eventually_lt_const (by dsimp [C]; linarith)
  obtain ⟨R, hR, hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (ha.eventually_analyticAt.and hNorm)
  exact ⟨R, C, hR, hC, fun q hq => (hball q hq).1, fun q hq => (hball q hq).2.le⟩

/-- If `|A + B t + C t² + D t³| ≤ K t⁴` for all small positive `t`, then
all four coefficients vanish. -/
lemma poly3_coeff_zero {A B C D K : ℝ}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |A + B * t + C * t ^ 2 + D * t ^ 3| ≤ K * t ^ 4) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  have ht0 : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpow (n : ℕ) : Tendsto (fun t : ℝ => t ^ (n + 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ht0.pow (n + 1)
  have hlim0 : Tendsto (fun t : ℝ => A + B * t + C * t ^ 2 + D * t ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 A) := by
    have h := (((tendsto_const_nhds (x := A)).add
      ((tendsto_const_nhds (x := B)).mul ht0)).add
        ((tendsto_const_nhds (x := C)).mul (hpow 1))).add
          ((tendsto_const_nhds (x := D)).mul (hpow 2))
    simpa only [mul_zero, add_zero] using h
  have hnorm0 : Tendsto (fun t : ℝ => |A + B * t + C * t ^ 2 + D * t ^ 3|)
      (𝓝[>] (0 : ℝ)) (𝓝 |A|) :=
    (continuous_abs.tendsto A).comp hlim0
  have hK0 : Tendsto (fun t : ℝ => K * t ^ 4) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hpow 3).const_mul K
  have hA : A = 0 := by
    have hle : |A| ≤ 0 := le_of_tendsto_of_tendsto hnorm0 hK0 h
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg A))
  have hBbd : ∀ᶠ t in 𝓝[>] (0 : ℝ), |B + C * t + D * t ^ 2| ≤ K * t ^ 3 := by
    filter_upwards [h, self_mem_nhdsWithin] with t ht hpos
    rw [hA, zero_add] at ht
    have hfac : |B * t + C * t ^ 2 + D * t ^ 3| =
        t * |B + C * t + D * t ^ 2| := by
      rw [show B * t + C * t ^ 2 + D * t ^ 3 = t * (B + C * t + D * t ^ 2) by ring,
        abs_mul, abs_of_pos hpos]
    rw [hfac, show K * t ^ 4 = t * (K * t ^ 3) by ring] at ht
    exact (mul_le_mul_iff_right₀ hpos).mp ht
  have hlimB : Tendsto (fun t : ℝ => |B + C * t + D * t ^ 2|)
      (𝓝[>] (0 : ℝ)) (𝓝 |B|) := by
    have h := (((tendsto_const_nhds (x := B)).add
      ((tendsto_const_nhds (x := C)).mul ht0)).add
        ((tendsto_const_nhds (x := D)).mul (hpow 1))).abs
    simpa only [mul_zero, add_zero] using h
  have hK3 : Tendsto (fun t : ℝ => K * t ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hpow 2).const_mul K
  have hB : B = 0 := by
    have hle : |B| ≤ 0 := le_of_tendsto_of_tendsto hlimB hK3 hBbd
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg B))
  have hCbd : ∀ᶠ t in 𝓝[>] (0 : ℝ), |C + D * t| ≤ K * t ^ 2 := by
    filter_upwards [hBbd, self_mem_nhdsWithin] with t ht hpos
    rw [hB, zero_add] at ht
    have hfac : |C * t + D * t ^ 2| = t * |C + D * t| := by
      rw [show C * t + D * t ^ 2 = t * (C + D * t) by ring,
        abs_mul, abs_of_pos hpos]
    rw [hfac, show K * t ^ 3 = t * (K * t ^ 2) by ring] at ht
    exact (mul_le_mul_iff_right₀ hpos).mp ht
  have hlimC : Tendsto (fun t : ℝ => |C + D * t|) (𝓝[>] (0 : ℝ)) (𝓝 |C|) := by
    have h := ((tendsto_const_nhds (x := C)).add
      ((tendsto_const_nhds (x := D)).mul ht0)).abs
    simpa only [mul_zero, add_zero] using h
  have hK2 : Tendsto (fun t : ℝ => K * t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hpow 1).const_mul K
  have hC : C = 0 := by
    have hle : |C| ≤ 0 := le_of_tendsto_of_tendsto hlimC hK2 hCbd
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg C))
  have hDbd : ∀ᶠ t in 𝓝[>] (0 : ℝ), |D| ≤ K * t := by
    filter_upwards [hCbd, self_mem_nhdsWithin] with t ht hpos
    rw [hC, zero_add] at ht
    have htpos' : 0 < t := hpos
    have htabs : |t| = t := abs_of_pos htpos'
    have hfac : |D * t| = t * |D| := by
      rw [abs_mul, htabs, mul_comm]
    rw [hfac, show K * t ^ 2 = t * (K * t) by ring] at ht
    exact (mul_le_mul_iff_right₀ hpos).mp ht
  have hlimD : Tendsto (fun _ : ℝ => |D|) (𝓝[>] (0 : ℝ)) (𝓝 |D|) :=
    tendsto_const_nhds
  have hK1 : Tendsto (fun t : ℝ => K * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ht0.const_mul K
  have hD : D = 0 := by
    have hle : |D| ≤ 0 := le_of_tendsto_of_tendsto hlimD hK1 hDbd
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg D))
  exact ⟨hA, hB, hC, hD⟩

end Sphere.Proofs.M528Work.M2V
