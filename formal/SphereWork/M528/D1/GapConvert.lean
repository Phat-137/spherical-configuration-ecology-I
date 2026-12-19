import SphereWork.M528.D1.GapLipschitz
import SphereWork.M528.Classification
import SphereWork.M528.M527.GapSymmetry
import SphereWork.M528.M526.Assembly

/-!
# Converting gap-coordinate proximity into shape-space proximity

Given a scaled gap vector `δ • x` close to `0` or to an ideal vertex, the
corresponding gap configuration has shape close to the center or vertex branch
configuration, with an explicit `O(ε δ)` bound.
-/

set_option maxHeartbeats 1600000

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Topology

namespace Sphere.Proofs.M528Work.D1

open Sphere Sphere.Tasks
open Sphere.Proofs.M526Work

lemma sum_smul_vec (a : ℝ) (x : Vec 3) : (∑ i, (a • x) i) = a * (∑ i, x i) := by
  simp [Pi.smul_apply, Finset.mul_sum, mul_comm]

lemma gap_center_dist_le {m : ℝ} (hm : codeM ≤ m) (hm' : m < 1 / 4) {z : Vec 3}
    (hz : ‖z‖ ≤ 1 / 1000) :
    dist (shape (gapPoints m z)) (shape (center m)) ≤ 400 * ‖z‖ := by
  have h := gapPoints_dist_le hm hm' (z := z) (z' := 0) hz (by simp)
  have hc : center m = gapPoints m 0 := center_eq_gap_zero m
  rw [hc]
  simpa using h

lemma gap_vertex_dist_le_i0 {m δ : ℝ} (hm : codeM ≤ m) (hm' : m < 1 / 4) (hδ : 0 < δ)
    {x : Vec 3} (hz : ‖δ • x‖ ≤ 1 / 1000) (hvg : ‖M527Work.vertexGaps δ‖ ≤ 1 / 1000)
    {ε : ℝ} (hx : ‖x - M527Work.idealVertex sevenL 0‖ ≤ ε)
    (hvgclose : ‖δ⁻¹ • M527Work.vertexGaps δ - M527Work.idealVertex sevenL 0‖ ≤ ε) :
    dist (shape (gapPoints m (δ • x))) (shape (gapPoints m (M527Work.vertexGaps δ))) ≤
      800 * ε * δ := by
  have h := gapPoints_dist_le hm hm' hz hvg
  have hsm : δ • x - M527Work.vertexGaps δ =
      δ • (x - δ⁻¹ • M527Work.vertexGaps δ) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  have hnorm : ‖δ • x - M527Work.vertexGaps δ‖ =
      δ * ‖x - δ⁻¹ • M527Work.vertexGaps δ‖ := by
    rw [hsm, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
  have hsub : ‖x - δ⁻¹ • M527Work.vertexGaps δ‖ ≤ 2 * ε := by
    calc ‖x - δ⁻¹ • M527Work.vertexGaps δ‖
        = ‖(x - M527Work.idealVertex sevenL 0) +
            (M527Work.idealVertex sevenL 0 - δ⁻¹ • M527Work.vertexGaps δ)‖ := by ring_nf
      _ ≤ ‖x - M527Work.idealVertex sevenL 0‖ +
            ‖M527Work.idealVertex sevenL 0 - δ⁻¹ • M527Work.vertexGaps δ‖ := norm_add_le _ _
      _ ≤ 2 * ε := by
          have h2 : ‖M527Work.idealVertex sevenL 0 - δ⁻¹ • M527Work.vertexGaps δ‖ =
              ‖δ⁻¹ • M527Work.vertexGaps δ - M527Work.idealVertex sevenL 0‖ := norm_sub_rev _ _
          rw [h2]
          linarith [hx, hvgclose]
  calc dist (shape (gapPoints m (δ • x))) (shape (gapPoints m (M527Work.vertexGaps δ)))
      ≤ 400 * ‖δ • x - M527Work.vertexGaps δ‖ := h
    _ = 400 * (δ * ‖x - δ⁻¹ • M527Work.vertexGaps δ‖) := by rw [hnorm]
    _ ≤ 400 * (δ * (2 * ε)) := by
        gcongr
    _ = 800 * ε * δ := by ring


lemma norm_cycleGap_le_i (z : Vec 3) (k : ℕ) : ‖M527Work.cycleGap^[k] z‖ ≤ ‖z‖ := by
  have hcyc : ∀ w : Vec 3, ‖M527Work.cycleGap w‖ ≤ ‖w‖ := fun w => by
    have h := M527Work.cycleGap_dist_le w 0
    have h0 : M527Work.cycleGap (0 : Vec 3) = 0 := rfl
    simpa [h0] using h
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact (ih (M527Work.cycleGap z)).trans (hcyc z)

lemma gap_vertex_dist_le {m δ Lx : ℝ} (hm : codeM ≤ m) (hm' : m < 1 / 4) (hδ : 0 < δ)
    {x : Vec 3} (hxsum : (∑ i, x i) = 0) (hLx : ‖x‖ ≤ Lx)
    (hsmallx : δ * Lx ≤ 1 / 1000)
    (hvg : ‖M527Work.vertexGaps δ‖ ≤ 1 / 1000)
    {i : Fin 3} {ε : ℝ} (hx : ‖x - M527Work.idealVertex sevenL i‖ ≤ ε)
    (hvgclose : ‖δ⁻¹ • M527Work.vertexGaps δ - M527Work.idealVertex sevenL 0‖ ≤ ε) :
    dist (shape (gapPoints m (δ • x))) (shape (gapPoints m (M527Work.vertexGaps δ))) ≤
      800 * ε * δ := by
  have hδx_norm : ‖δ • x‖ ≤ 1 / 1000 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    nlinarith [hLx, hsmallx]
  have hxsum' : (∑ j, (δ • x) j) = 0 := by rw [sum_smul_vec, hxsum, mul_zero]
  fin_cases i
  · exact gap_vertex_dist_le_i0 hm hm' hδ hδx_norm hvg hx hvgclose
  · -- i = 1: rotate x by cycleGap
    have hshape : shape (gapPoints m (δ • x)) =
        shape (gapPoints m (M527Work.cycleGap (δ • x))) :=
      (M527Work.shape_gap_cycle m (δ • x) hxsum').symm
    rw [hshape]
    have hscale : M527Work.cycleGap (δ • x) = δ • M527Work.cycleGap x :=
      M527Work.cycleGap_scale δ x
    rw [hscale]
    have hx1 : ‖x - M527Work.idealVertex sevenL 1‖ ≤ ε := by simpa using hx
    have h0 : ‖M527Work.cycleGap x - M527Work.idealVertex sevenL 0‖ ≤ ε := by
      have hdist := M527Work.cycleGap_dist_le x (M527Work.idealVertex sevenL 1)
      rw [M527Work.cycleGap_ideal_one] at hdist
      exact hdist.trans hx1
    have hδc : ‖δ • M527Work.cycleGap x‖ ≤ 1 / 1000 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      have hnormx : ‖M527Work.cycleGap x‖ ≤ Lx := (norm_cycleGap_le_i x 1).trans hLx
      nlinarith [hsmallx, hδ, hnormx]
    exact gap_vertex_dist_le_i0 hm hm' hδ hδc hvg h0 hvgclose
  · -- i = 2: rotate x by cycleGap twice
    have hshape : shape (gapPoints m (δ • x)) =
        shape (gapPoints m (M527Work.cycleGap (M527Work.cycleGap (δ • x)))) := by
      have h1 : shape (gapPoints m (M527Work.cycleGap (δ • x))) =
          shape (gapPoints m (δ • x)) := M527Work.shape_gap_cycle m (δ • x) hxsum'
      have hs1 : (∑ j, M527Work.cycleGap (δ • x) j) = 0 :=
        M527Work.cycleGap_sum (δ • x) hxsum'
      have h2 : shape (gapPoints m (M527Work.cycleGap (M527Work.cycleGap (δ • x)))) =
          shape (gapPoints m (M527Work.cycleGap (δ • x))) :=
        M527Work.shape_gap_cycle m (M527Work.cycleGap (δ • x)) hs1
      exact (h2.trans h1).symm
    rw [hshape]
    have hscale : M527Work.cycleGap (M527Work.cycleGap (δ • x)) =
        δ • M527Work.cycleGap (M527Work.cycleGap x) := by
      rw [M527Work.cycleGap_scale, M527Work.cycleGap_scale]
    rw [hscale]
    have hx2 : ‖x - M527Work.idealVertex sevenL 2‖ ≤ ε := by simpa using hx
    have h0 : ‖M527Work.cycleGap (M527Work.cycleGap x) -
        M527Work.idealVertex sevenL 0‖ ≤ ε := by
      have hstep1 : ‖M527Work.cycleGap x - M527Work.idealVertex sevenL 1‖ ≤ ε := by
        have hdist := M527Work.cycleGap_dist_le x (M527Work.idealVertex sevenL 2)
        have hc : M527Work.cycleGap (M527Work.idealVertex sevenL 2) =
            M527Work.idealVertex sevenL 1 := by
          funext j; fin_cases j <;> rfl
        rw [hc] at hdist
        exact hdist.trans hx2
      have hdist2 := M527Work.cycleGap_dist_le (M527Work.cycleGap x)
        (M527Work.idealVertex sevenL 1)
      rw [M527Work.cycleGap_ideal_one] at hdist2
      exact hdist2.trans hstep1
    have hδc : ‖δ • M527Work.cycleGap (M527Work.cycleGap x)‖ ≤ 1 / 1000 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      have hnorm2 : ‖M527Work.cycleGap (M527Work.cycleGap x)‖ ≤ Lx :=
        (norm_cycleGap_le_i x 2).trans hLx
      nlinarith [hsmallx, hδ, hnorm2]
    exact gap_vertex_dist_le_i0 hm hm' hδ hδc hvg h0 hvgclose

end Sphere.Proofs.M528Work.D1
