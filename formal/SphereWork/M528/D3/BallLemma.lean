import SphereWork.M528.D3.Helpers
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Abstract ball-minimizer localization and uniqueness

If the energy identity and curvature estimates of Section 7.2 hold in a ball,
the ball minimizer is `O(h)`-close to the comparison point and is unique.
-/

noncomputable section
open scoped BigOperators Topology
open Filter Set

namespace Sphere.Proofs.M528Work.D3
open Sphere Sphere.Tasks

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Abstract uniqueness: if two ball minimizers are connected by a segment on
which the second directional derivative is strictly positive, they coincide. -/
lemma ball_unique_of_curv
    {F : V → ℝ} {r : ℝ} {x1 x2 : V} {dF : ℝ}
    (hFdiff : ∀ z ∈ Metric.closedBall 0 r, ContDiffAt ℝ 2 F z)
    (hx1 : minimizesBall F r x1) (hx2 : minimizesBall F r x2)
    (hint1 : ‖x1‖ < r)
    (hdF : 0 < dF)
    (hcurv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dF * ‖x2 - x1‖ ^ 2 ≤ hessAt F (x1 + t • (x2 - x1)) (x2 - x1)) :
    x1 = x2 := by
  have hC2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 F (x1 + t • (x2 - x1)) := by
    intro t ht
    have hmem : x1 + t • (x2 - x1) ∈ Metric.closedBall 0 r := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hconv : x1 + t • (x2 - x1) = (1 - t) • x1 + t • x2 := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [hconv]
      calc ‖(1 - t) • x1 + t • x2‖
          ≤ ‖(1 - t) • x1‖ + ‖t • x2‖ := norm_add_le _ _
        _ = |1 - t| * ‖x1‖ + |t| * ‖x2‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (1 - t) * r + t * r := by
            have ht0 : 0 ≤ t := ht.1
            have ht1 : t ≤ 1 := ht.2
            have h1t : 0 ≤ 1 - t := by linarith
            have hx1le : ‖x1‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx1.1
            have hx2le : ‖x2‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx2.1
            rw [abs_of_nonneg h1t, abs_of_nonneg ht0]
            gcongr
        _ = r := by ring
    exact (hFdiff _ hmem).mono (by simp)
  have hloc : IsLocalMin F x1 := by
    have hball : Metric.ball x1 (r - ‖x1‖) ∈ 𝓝 x1 :=
      Metric.ball_mem_nhds x1 (by linarith)
    filter_upwards [hball] with z hz
    apply hx1.2
    rw [Metric.mem_ball, dist_eq_norm] at hz
    calc ‖z‖ = ‖(z - x1) + x1‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - x1‖ + ‖x1‖ := norm_add_le _ _
      _ ≤ r := by linarith
  have hder0 : fderiv ℝ F x1 = 0 := hloc.fderiv_eq_zero
  have h := taylor2_ge_line (G := F) (x := x1) (v := x2 - x1) (m := dF * ‖x2 - x1‖ ^ 2) hC2 hcurv
  have hx1x2 : x1 + (x2 - x1) = x2 := by abel
  rw [hx1x2, hder0] at h
  simp only [zero_apply, zero_add] at h
  have heq : F x2 = F x1 := le_antisymm (hx2.2 x1 hx1.1) (hx1.2 x2 hx2.1)
  have h0 : dF * ‖x2 - x1‖ ^ 2 ≤ 0 := by linarith
  have hsq : ‖x2 - x1‖ ^ 2 ≤ 0 := by
    by_contra hpos
    push_neg at hpos
    nlinarith [sq_pos_of_pos hpos]
  have hnorm0 : ‖x2 - x1‖ = 0 := by
    have : ‖x2 - x1‖ ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm

end Sphere.Proofs.M528Work.D3
