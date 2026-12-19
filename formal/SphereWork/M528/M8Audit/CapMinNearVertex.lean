import SphereWork.M528.M8Audit.SeparationFromGapC
import SphereWork.M528.D1.GapConvert

/-!
# Cap-minimizers in a small ball of the mirror vertex are the vertex

Assuming the vertex-regime rigidity `CapMinVertexRegimeRigid` (proved in the
d5 files) and the quantitative separation of the two branches
(`center_vertex_shape_sep_of_gapC`), any cap-minimizer within `κ δ` of the
mirror vertex has exactly the vertex shape.
-/

set_option maxHeartbeats 2000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M8Audit

open Sphere Sphere.Tasks
open Sphere.Proofs.M527Work
open Sphere.Proofs.M528Work

/-- Vertex-regime rigidity for cap-minimizers (input from `VertexRegime2`). -/
def CapMinVertexRegimeRigid (hM523 : M523) (hM524 : M524) : Prop :=
  ∃ ε0 > 0, ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 →
    ∀ s ∈ Set.Icc (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)
        (sevenThreshold + (sevenRho0 hM523 hM524 + 1) * δ),
    ∀ X : Points 7, capMin (softExp s) (codeM + δ) X →
      ∀ z : Vec 3, (∑ i, z i) = 0 →
        shape X = shape (gapPoints (codeM + δ) z) →
        (∃ i : Fin 3, ‖δ⁻¹ • z - idealVertex sevenL i‖ < ε0) →
        shape X = shape (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))

/-- Any cap-minimizer in a fixed linear shape ball of the mirror vertex is the
vertex, on the whole critical window. -/
theorem capMin_shape_eq_vertexZ_of_near
    (hM518 : M518) (hM520 : M520) (hM521 : M521)
    (hM523 : M523) (hM524 : M524) (hM525 : M525)
    (hvert : CapMinVertexRegimeRigid hM523 hM524) :
    ∃ κg > 0, ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 →
      ∀ s ∈ Set.Icc (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)
          (sevenThreshold + (sevenRho0 hM523 hM524 + 1) * δ),
      ∀ X : Points 7, capMin (softExp s) (codeM + δ) X →
        dist (shape X) (shape (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))) ≤ κg * δ →
        shape X = shape (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))) := by
  classical
  obtain ⟨cSep, hcSep, δsep, hδseppos, hsep⟩ :=
    center_vertex_shape_sep_of_gapC hM521 hM523 hM524
  obtain ⟨C0, hC0, hclass⟩ :=
    uniform_capMin_near hM518 hM520 hM521 hM523 hM524 hM525
      (rho1 := sevenRho0 hM523 hM524 - 1) (rho2 := sevenRho0 hM523 hM524 + 1)
      (by linarith)
  obtain ⟨ε0, hε0pos, δv, hδvpos, hvertall⟩ := hvert
  let ε : ℝ := min ε0 (cSep / (1600 * (C0 + 1)))
  have hεpos : 0 < ε := by
    dsimp [ε]
    exact lt_min hε0pos (div_pos hcSep (by positivity))
  have hε_le_ε0 : ε ≤ ε0 := min_le_left _ _
  have hε_le_sep : ε ≤ cSep / (1600 * (C0 + 1)) := min_le_right _ _
  obtain ⟨δ1, hδ1pos, hδ1⟩ :=
    Sphere.Proofs.M528Work.M3Win.eventually_nhdsGT_iff_exists.mp (hclass ε hεpos)
  let κg : ℝ := min (cSep / 2) 1
  have hκgpos : 0 < κg := lt_min (by positivity) one_pos
  have hκg_le_sep : κg ≤ cSep / 2 := min_le_left _ _
  have hκg_le_one : κg ≤ 1 := min_le_right _ _
  have hcodeq : 0 < 1 / 4 - codeM := by linarith [Sphere.Proofs.M526Work.codeM_quarter]
  let δ0 : ℝ := min (min δsep δv) (min δ1 (min (1 / (2000 * (C0 + 1))) (min (1 / 4 - codeM) (1 / 2))))
  have hδ0pos : 0 < δ0 := by
    dsimp [δ0]
    refine lt_min (lt_min hδseppos hδvpos) ?_
    refine lt_min hδ1pos ?_
    refine lt_min (div_pos one_pos (by positivity)) ?_
    exact lt_min hcodeq (by norm_num)
  refine ⟨κg, hκgpos, δ0, hδ0pos, fun δ hδpos hδlt s hs X hX hdist => ?_⟩
  have hA : δ < min δsep δv := lt_of_lt_of_le hδlt (min_le_left _ _)
  have hδsep' : δ < δsep := lt_of_lt_of_le hA (min_le_left _ _)
  have hδv' : δ < δv := lt_of_lt_of_le hA (min_le_right _ _)
  have hB : δ < min δ1 (min (1 / (2000 * (C0 + 1)))
      (min (1 / 4 - codeM) (1 / 2))) :=
    lt_of_lt_of_le hδlt (min_le_right _ _)
  have hδ1' : δ < δ1 := lt_of_lt_of_le hB (min_le_left _ _)
  have hC : δ < min (1 / (2000 * (C0 + 1))) (min (1 / 4 - codeM) (1 / 2)) :=
    lt_of_lt_of_le hB (min_le_right _ _)
  have hδsmallz : δ < 1 / (2000 * (C0 + 1)) := lt_of_lt_of_le hC (min_le_left _ _)
  have hD : δ < min (1 / 4 - codeM) (1 / 2) := lt_of_lt_of_le hC (min_le_right _ _)
  have hδcode : δ < 1 / 4 - codeM := lt_of_lt_of_le hD (min_le_left _ _)
  have hδhalf : δ < 1 / 2 := lt_of_lt_of_le hD (min_le_right _ _)
  have hMle : codeM ≤ codeM + δ := le_add_of_nonneg_right hδpos.le
  have hMq : codeM + δ < 1 / 4 := by linarith
  -- dichotomy for the cap-minimizer
  have hρmem : (s - sevenThreshold) / δ ∈ Set.Icc (sevenRho0 hM523 hM524 - 1)
      (sevenRho0 hM523 hM524 + 1) := by
    constructor
    · rw [le_div_iff₀ hδpos]; linarith [hs.1]
    · rw [div_le_iff₀ hδpos]; linarith [hs.2]
  have hs_eq : sevenThreshold + ((s - sevenThreshold) / δ) * δ = s := by
    field_simp [hδpos.ne']; ring
  obtain ⟨z, hzsum, hznorm, hshape, hreg⟩ :=
    hδ1 δ hδpos hδ1' ((s - sevenThreshold) / δ) hρmem X (by rw [hs_eq]; exact hX)
  have hznorm_le : ‖z‖ ≤ 1 / 1000 := by
    have h1 : C0 * δ ≤ C0 * (1 / (2000 * (C0 + 1))) :=
      mul_le_mul_of_nonneg_left (le_of_lt hδsmallz) hC0.le
    have h2 : C0 * (1 / (2000 * (C0 + 1))) ≤ 1 / 1000 := by
      rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2000 * (C0 + 1))]
      nlinarith [hC0]
    linarith [hznorm, h1, h2]
  -- vertex regime gives the conclusion
  by_cases hvertex : ∃ i : Fin 3, ‖δ⁻¹ • z - idealVertex sevenL i‖ < ε0
  · exact hvertall δ hδpos hδv' s hs X hX z hzsum hshape hvertex
  · -- centre regime contradicts separation
    push Not at hvertex
    have hcenter : ‖δ⁻¹ • z‖ < ε := by
      rcases hreg with hcen | ⟨i, hi⟩
      · exact hcen
      · exact absurd (lt_of_lt_of_le hi hε_le_ε0) (not_lt_of_ge (hvertex i))
    have hzdist : dist (shape X) (shape (Sphere.Proofs.M526Work.center (codeM + δ))) ≤
        400 * δ * ε := by
      have h1 := D1.gap_center_dist_le (m := codeM + δ) hMle hMq hznorm_le
      have hdist_eq : dist (shape X) (shape (Sphere.Proofs.M526Work.center (codeM + δ))) =
          dist (shape (gapPoints (codeM + δ) z))
            (shape (Sphere.Proofs.M526Work.center (codeM + δ))) := by rw [hshape]
      rw [hdist_eq]
      refine le_trans h1 ?_
      have hzle : ‖z‖ ≤ δ * ε := by
        have hnorm : δ * ‖δ⁻¹ • z‖ = ‖z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδpos)]
          field_simp [hδpos.ne']
        rw [← hnorm]
        exact mul_le_mul_of_nonneg_left hcenter.le hδpos.le
      calc 400 * ‖z‖ ≤ 400 * (δ * ε) := by
            exact mul_le_mul_of_nonneg_left hzle (by norm_num)
        _ = 400 * δ * ε := by ring
    have htri : dist (shape (Sphere.Proofs.M526Work.center (codeM + δ)))
        (shape (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))) ≤
        dist (shape (Sphere.Proofs.M526Work.center (codeM + δ))) (shape X) +
          dist (shape X)
            (shape (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))) :=
      dist_triangle _ _ _
    have hcenterX : dist (shape (Sphere.Proofs.M526Work.center (codeM + δ))) (shape X) ≤
        400 * δ * ε := by
      rw [dist_comm]; exact hzdist
    have hsepδ := hsep δ hδpos hδsep'
    have hκδ : κg * δ ≤ cSep / 2 * δ :=
      mul_le_mul_of_nonneg_right hκg_le_sep hδpos.le
    have hεbound : 400 * δ * ε ≤ cSep / 4 * δ := by
      have h400 : 400 * ε ≤ cSep / 4 := by
        have h1 : 400 * ε ≤ 400 * (cSep / (1600 * (C0 + 1))) :=
          mul_le_mul_of_nonneg_left hε_le_sep (by norm_num)
        have h2 : 400 * (cSep / (1600 * (C0 + 1))) ≤ cSep / 4 := by
          rw [mul_div_assoc']
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [hcSep, hC0]
        linarith
      nlinarith [h400, hδpos]
    nlinarith [hsepδ, htri, hcenterX, hdist, hκδ, hεbound]

end Sphere.Proofs.M528Work.M8Audit
