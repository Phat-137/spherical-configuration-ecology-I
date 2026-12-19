import SphereWork.M528.M5.CoercivityAssembly
import SphereWork.M528.D3.Weights
import SphereWork.M528.M4.ChartAlgebra

/-!
# Operator norm bound for the chart Lagrangian Hessian
-/

set_option maxHeartbeats 2500000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M5

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P Sphere.Proofs.M528Work.M4
open Sphere.Proofs.M528Work.D3

/-- Bound the Hessian operator norm of the chart Lagrangian on the compact
window from uniform second-derivative bounds. -/
lemma chart_hessian_op_bound
    {Z : Points 7} {L : Vec 11 →ₗ[ℝ] Points 7} {M : ℝ} {K : Set ℝ}
    (wt : ℝ → IF Z M → ℝ)
    {r0 G2 A2 lmax : ℝ}
    (hr0 : 0 ≤ r0) (hrL : ‖L.toContinuousLinearMap‖ * r0 < 1)
    (hK0 : ∀ s ∈ K, s ≠ 0)
    (hG2 : ∀ s ∈ K, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ‖fderiv ℝ (fderiv ℝ (gFam Z L s)) x‖ ≤ G2)
    (hA2 : ∀ m : Fin 49, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ‖fderiv ℝ (fderiv ℝ (aFam Z L M m)) x‖ ≤ A2)
    (hG2nn : 0 ≤ G2) (hA2nn : 0 ≤ A2) (hlmaxnn : 0 ≤ lmax)
    (hwtnn : ∀ s ∈ K, ∀ i : IF Z M, 0 ≤ wt s i)
    (hwtle : ∀ s ∈ K, ∀ i : IF Z M, wt s i ≤ lmax) :
    ∀ s ∈ K, ∀ u w : Vec 11,
      |(fderiv ℝ (fderiv ℝ (fun x => gFam Z L s x +
        ∑ i : IF Z M, wt s i * aFam Z L M i.1 x)) 0) u w| ≤
        (G2 + (Fintype.card (IF Z M) : ℝ) * lmax * A2) * ‖u‖ * ‖w‖ := by
  intro s hs u w
  classical
  let e : IF Z M ≃ Fin (Fintype.card (IF Z M)) := Fintype.equivFin (IF Z M)
  let c : Fin (Fintype.card (IF Z M)) → ℝ := fun a => wt s (e.symm a)
  let b : Fin (Fintype.card (IF Z M)) → Vec 11 → ℝ := fun a => aFam Z L M (e.symm a).1
  have hfun : (fun x => gFam Z L s x + ∑ i : IF Z M, wt s i * aFam Z L M i.1 x) =
      fun x => gFam Z L s x + ∑ a : Fin (Fintype.card (IF Z M)), c a * b a x := by
    funext x
    congr 1
    exact (Equiv.sum_comp e.symm (fun i : IF Z M => wt s i * aFam Z L M i.1 x)).symm
  rw [hfun]
  have h0 : (0 : Vec 11) ∈ Metric.closedBall (0 : Vec 11) r0 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_zero]; exact hr0
  have hx0 : ∀ i : Fin 7, ‖L (0 : Vec 11) i‖ < 1 := by
    intro i; simp
  have hgC2 : ContDiffAt ℝ 2 (gFam Z L s) 0 := by
    have h := gFam_joint_contDiffAt (n := 2) Z L (s := s) (x := (0 : Vec 11))
      (hK0 s hs) hx0
    exact h.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  have hbC2 : ∀ a : Fin (Fintype.card (IF Z M)), ContDiffAt ℝ 2 (b a) 0 := by
    intro a
    have h := aFam_joint_contDiffAt (n := 2) Z L M (e.symm a).1 (s := 0) (x := (0 : Vec 11)) hx0
    exact h.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  have hform := fderiv_fderiv_add_sum_fin (gFam Z L s) c b 0 hgC2 hbC2
  rw [hform]
  have hsum_apply : ((fderiv ℝ (fderiv ℝ (gFam Z L s)) 0 +
      ∑ a : Fin (Fintype.card (IF Z M)), c a • fderiv ℝ (fderiv ℝ (b a)) 0) u) w =
      ((fderiv ℝ (fderiv ℝ (gFam Z L s)) 0) u) w +
        ∑ a : Fin (Fintype.card (IF Z M)),
          c a * ((fderiv ℝ (fderiv ℝ (b a)) 0) u) w := by
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply]
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply]
    congr 1
  rw [hsum_apply]
  have hg_bound : |((fderiv ℝ (fderiv ℝ (gFam Z L s)) 0) u) w| ≤ G2 * ‖u‖ * ‖w‖ := by
    have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ (gFam Z L s)) 0) u
    have h2 := ContinuousLinearMap.le_opNorm ((fderiv ℝ (fderiv ℝ (gFam Z L s)) 0) u) w
    have hnorm : ‖fderiv ℝ (fderiv ℝ (gFam Z L s)) 0‖ ≤ G2 := hG2 s hs 0 h0
    have h3 : ‖((fderiv ℝ (fderiv ℝ (gFam Z L s)) 0) u) w‖ ≤ G2 * ‖u‖ * ‖w‖ := by
      calc ‖((fderiv ℝ (fderiv ℝ (gFam Z L s)) 0) u) w‖ ≤ ‖(fderiv ℝ (fderiv ℝ (gFam Z L s)) 0) u‖ * ‖w‖ := h2
        _ ≤ (‖fderiv ℝ (fderiv ℝ (gFam Z L s)) 0‖ * ‖u‖) * ‖w‖ := by
            gcongr
        _ ≤ (G2 * ‖u‖) * ‖w‖ := by gcongr
        _ = G2 * ‖u‖ * ‖w‖ := by ring
    rw [← Real.norm_eq_abs]
    exact h3
  have hsum_bound : |∑ a : Fin (Fintype.card (IF Z M)),
        c a * ((fderiv ℝ (fderiv ℝ (b a)) 0) u) w| ≤
      ((Fintype.card (IF Z M) : ℝ) * lmax * A2) * ‖u‖ * ‖w‖ := by
    calc |∑ a, c a * ((fderiv ℝ (fderiv ℝ (b a)) 0) u) w|
        ≤ ∑ a, |c a * ((fderiv ℝ (fderiv ℝ (b a)) 0) u) w| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin (Fintype.card (IF Z M)), lmax * A2 * ‖u‖ * ‖w‖ := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hcnn : 0 ≤ c a := hwtnn s hs (e.symm a)
          have hcle : c a ≤ lmax := hwtle s hs (e.symm a)
          have hb2 : ‖fderiv ℝ (fderiv ℝ (b a)) 0‖ ≤ A2 := hA2 (e.symm a).1 0 h0
          have hop := ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ (b a)) 0) u
          have hop2 := ContinuousLinearMap.le_opNorm
            ((fderiv ℝ (fderiv ℝ (b a)) 0) u) w
          rw [abs_mul]
          have h1 : |c a| = c a := abs_of_nonneg hcnn
          rw [h1]
          have h2 : ‖((fderiv ℝ (fderiv ℝ (b a)) 0) u) w‖ ≤ A2 * ‖u‖ * ‖w‖ := by
            calc ‖((fderiv ℝ (fderiv ℝ (b a)) 0) u) w‖ ≤ ‖(fderiv ℝ (fderiv ℝ (b a)) 0) u‖ * ‖w‖ := hop2
              _ ≤ (‖fderiv ℝ (fderiv ℝ (b a)) 0‖ * ‖u‖) * ‖w‖ := by
                  gcongr
              _ ≤ (A2 * ‖u‖) * ‖w‖ := by gcongr
              _ = A2 * ‖u‖ * ‖w‖ := by ring
          calc c a * ‖((fderiv ℝ (fderiv ℝ (b a)) 0) u) w‖
              ≤ lmax * (A2 * ‖u‖ * ‖w‖) := by
                exact mul_le_mul hcle h2 (norm_nonneg _) hlmaxnn
            _ = lmax * A2 * ‖u‖ * ‖w‖ := by ring
      _ = ((Fintype.card (IF Z M) : ℝ) * lmax * A2) * ‖u‖ * ‖w‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  calc |((fderiv ℝ (fderiv ℝ (gFam Z L s)) 0) u) w +
          ∑ a : Fin (Fintype.card (IF Z M)), c a * ((fderiv ℝ (fderiv ℝ (b a)) 0) u) w|
      ≤ |((fderiv ℝ (fderiv ℝ (gFam Z L s)) 0) u) w| +
          |∑ a : Fin (Fintype.card (IF Z M)), c a * ((fderiv ℝ (fderiv ℝ (b a)) 0) u) w| :=
        abs_add_le _ _
    _ ≤ G2 * ‖u‖ * ‖w‖ + ((Fintype.card (IF Z M) : ℝ) * lmax * A2) * ‖u‖ * ‖w‖ :=
        add_le_add hg_bound hsum_bound
    _ = (G2 + (Fintype.card (IF Z M) : ℝ) * lmax * A2) * ‖u‖ * ‖w‖ := by ring

end Sphere.Proofs.M528Work.M5
