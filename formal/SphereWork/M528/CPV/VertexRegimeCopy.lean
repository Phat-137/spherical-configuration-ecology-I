import SphereWork.M528.M6V.FacetSlackGap
import SphereWork.M528.Cert.SlackContactCert
import SphereWork.M528.M527.SlackChart
import SphereWork.M528.M527.VertexCap
import SphereWork.M528.M527.SectorExact
import SphereWork.M528.M527.GapSymmetry
import SphereWork.M528.M3Inv.QuantInv
import SphereWork.M528.M3Inv.SlackCoordinates

/-!
# Rigidity of cap-minimizers in the vertex regime

If `z` is in the `O(δ)` neighbourhood of an ideal vertex and the configuration
`gapPoints (codeM+δ) z` is cap-feasible with energy at most that of the mirror
vertex `Zv = gapLine (codeM+δ) (-vertexWidth δ)`, then it has the shape of
`Zv`.  The proof identifies `z` with a point of the 2D facet and applies the
quantitative facet slack gap `M6V.facetE_slack_gap_window`.
-/

set_option maxHeartbeats 1600000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M5D5

open Sphere Sphere.Tasks
open Sphere.Proofs.M527Work
open Sphere.Proofs.M528Work.M3Inv
open Sphere.Proofs.M528Work.M3Win

lemma rootParam_slackMap_eq :
    ∀ᶠ δ in 𝓝 (0 : ℝ), slackMap (rootParam δ) = (δ, ((0 : ℝ), (0 : ℝ))) := by
  filter_upwards [rootParam_right] with δ hδ
  exact hδ

lemma facetEnergy_facetPoint_eq (s δ : ℝ) (z : Vec 3) (hz : (∑ i, z i) = 0) :
    facetEnergy s (δ, (z 1, z 2)) = Energy (dot (softExp s)) (gapPoints (codeM + δ) z) := by
  unfold facetEnergy
  rw [liftBase_apply, facetLift_apply]
  have hpt : facetPoint (z 1) (z 2) = z := facetPoint_of_sum z hz
  rw [hpt]
  unfold reducedEnergy
  rw [← gapEnergy_reduced (softExp s) (codeM + δ) z hz]

lemma facetEnergy_rootParam_eq (s δ : ℝ)
    (hsym : rootParam δ = (δ, (vertexWidth δ, vertexWidth δ))) :
    facetEnergy s (rootParam δ) =
      Energy (dot (softExp s)) (gapLine (codeM + δ) (-(vertexWidth δ))) := by
  rw [hsym]
  have hz : (∑ i, vertexGaps δ i) = 0 := facetPoint_sum (vertexWidth δ) (vertexWidth δ)
  have h1 := facetEnergy_facetPoint_eq s δ (vertexGaps δ) hz
  have h2 : vertexGaps δ 1 = vertexWidth δ := by rw [vertexGaps_coord]; simp
  have h3 : vertexGaps δ 2 = vertexWidth δ := by rw [vertexGaps_coord]; simp
  have hpair : ((vertexGaps δ) 1, (vertexGaps δ) 2) = (vertexWidth δ, vertexWidth δ) := by
    rw [h2, h3]
  rw [← hpair, h1, ← vertexGaps_line]

lemma norm_slackA_symm_pair (q : ℝ × ℝ) :
    ‖slackA.symm (0, q)‖ = ‖q‖ / lowerD codeM := by
  have hD : 0 < lowerD codeM := lowerD_pos codeM_pos codeM_quarter
  rw [slackA_symm_apply]
  have h1 : (sevenL * (0:ℝ) - q.1 / lowerD codeM) = -q.1 / lowerD codeM := by ring
  have h2 : (sevenL * (0:ℝ) - q.2 / lowerD codeM) = -q.2 / lowerD codeM := by ring
  rw [h1, h2]
  rw [Prod.norm_def, Prod.norm_def]
  simp only [norm_zero, Prod.norm_def, Real.norm_eq_abs]
  rw [abs_div, abs_div, abs_neg, abs_neg, abs_of_pos hD]
  rw [max_eq_right (by positivity : (0:ℝ) ≤ max (|q.1| / lowerD codeM) (|q.2| / lowerD codeM))]
  rw [← max_div_div_right hD.le]

-- core i = 0 case
lemma vertex_regime_i0
    (hM523 : M523) (hM524 : M524) :
    ∃ ε0 > 0, ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 →
      ∀ s ∈ Set.Icc (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)
          (sevenThreshold + (sevenRho0 hM523 hM524 + 1) * δ),
      ∀ z : Vec 3, (∑ i, z i) = 0 →
        ‖δ⁻¹ • z - idealVertex sevenL 0‖ < ε0 →
        MaxLe (gapPoints (codeM + δ) z) (codeM + δ) →
        Energy (dot (softExp s)) (gapPoints (codeM + δ) z) ≤
          Energy (dot (softExp s))
            (gapLine (codeM + δ) (-(vertexWidth δ))) →
        shape (gapPoints (codeM + δ) z) =
          shape (gapLine (codeM + δ) (-(vertexWidth δ))) := by
  classical
  obtain ⟨κ6, hκ6pos, δ6, hδ6pos, cg, hcgpos, hgap6⟩ :=
    Sphere.Proofs.M528Work.M6V.facetE_slack_gap_window hM523 hM524
  obtain ⟨rExp, hrExp, Mexp, hMExppos, hexp⟩ := slackMap_expansion
  obtain ⟨rInv, hrInv, hInvBall⟩ :=
    Metric.eventually_nhds_iff_ball.mp slack_inverse_left
  let D : ℝ := lowerD codeM
  have hDpos : 0 < D := lowerD_pos codeM_pos codeM_quarter
  have hLpos : 0 < sevenL := sevenL_pos
  let ε0 : ℝ := min (κ6 / (16 * D + 1)) (1 / 1000)
  have hε0pos : 0 < ε0 := by
    dsimp [ε0]
    exact lt_min (div_pos hκ6pos (by positivity)) (by norm_num)
  have hε0κ : ε0 ≤ κ6 / (16 * D + 1) := min_le_left _ _
  have hε0small : ε0 ≤ 1 / 1000 := min_le_right _ _
  have hε0one : ε0 ≤ 1 := by linarith
  -- ideal vertex norm bound
  have hivnorm : ‖idealVertex sevenL 0‖ ≤ 3 * sevenL := by
    rw [pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ 3 * sevenL)]
    intro i
    fin_cases i
    · change |(if (0 : Fin 3) = 0 then -2 * sevenL else sevenL)| ≤ 3 * sevenL
      rw [if_pos rfl, abs_of_nonpos (by linarith)]
      linarith
    · change |(if (1 : Fin 3) = 0 then -2 * sevenL else sevenL)| ≤ 3 * sevenL
      rw [if_neg (by decide), abs_of_pos hLpos]
      linarith
    · change |(if (2 : Fin 3) = 0 then -2 * sevenL else sevenL)| ≤ 3 * sevenL
      rw [if_neg (by decide), abs_of_pos hLpos]
      linarith
  -- eventual facts
  have hvgCloseEv : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖δ⁻¹ • vertexGaps δ - idealVertex sevenL 0‖ < ε0 := by
    have := Sphere.Proofs.M528Work.inv_vertexGaps_tendsto.eventually
      (Metric.ball_mem_nhds (idealVertex sevenL 0) hε0pos)
    filter_upwards [this] with δ hδ
    exact by simpa [Metric.mem_ball, dist_eq_norm] using hδ
  have hrootSymEv : ∀ᶠ δ in 𝓝 (0 : ℝ),
      rootParam δ = (δ, (vertexWidth δ, vertexWidth δ)) := rootParam_symmetric
  have hrootSmallExpEv : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖rootParam δ‖ < rExp := by
    have h1 : ∀ᶠ δ in 𝓝 (0:ℝ), rootParam δ ∈ Metric.ball (0 : Facet) rExp :=
      rootParam_lim.eventually (Metric.ball_mem_nhds 0 hrExp)
    filter_upwards [h1.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))] with δ hδ
    simpa [Metric.mem_ball, dist_eq_norm] using hδ
  have hrootSmallInvEv : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖rootParam δ‖ < rInv := by
    have h1 : ∀ᶠ δ in 𝓝 (0:ℝ), rootParam δ ∈ Metric.ball (0 : Facet) rInv :=
      rootParam_lim.eventually (Metric.ball_mem_nhds 0 hrInv)
    filter_upwards [h1.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))] with δ hδ
    simpa [Metric.mem_ball, dist_eq_norm] using hδ
  have hbudgetEv : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (2 * (Mexp + 1) * (3 * sevenL + 1)) * δ ≤ 1 / 2 ∧
        (2 * (3 * sevenL + 1)) * δ < min rExp rInv := by
    have hminpos : 0 < min rExp rInv := lt_min hrExp hrInv
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        δ < (1 / 2) / (2 * (Mexp + 1) * (3 * sevenL + 1) + 1) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
    have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        δ < min rExp rInv / (2 * (3 * sevenL + 1) + 1) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, h1, h2] with δ hδpos hδ1 hδ2
    constructor
    · have hden : 0 < 2 * (Mexp + 1) * (3 * sevenL + 1) + 1 := by positivity
      have hlt := (lt_div_iff₀ hden).mp hδ1
      have h1 : 2 * (Mexp + 1) * (3 * sevenL + 1) * δ ≤
          δ * (2 * (Mexp + 1) * (3 * sevenL + 1) + 1) := by
        have hnn : (0:ℝ) ≤ δ := le_of_lt (Set.mem_Ioi.mp hδpos)
        nlinarith only [hnn]
      linarith only [h1, hlt]
    · have hden : 0 < 2 * (3 * sevenL + 1) + 1 := by positivity
      have hlt := (lt_div_iff₀ hden).mp hδ2
      have h1 : 2 * (3 * sevenL + 1) * δ ≤
          δ * (2 * (3 * sevenL + 1) + 1) := by
        have hnn : (0:ℝ) ≤ δ := le_of_lt (Set.mem_Ioi.mp hδpos)
        nlinarith only [hnn]
      linarith only [h1, hlt]
  have hcodeEv : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 / 4 - codeM := by
    have hpos : 0 < 1 / 4 - codeM := sub_pos.mpr Sphere.Proofs.M526Work.codeM_quarter
    exact nhdsWithin_le_nhds (Iio_mem_nhds hpos)
  have hδ6Ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < δ6 := nhdsWithin_le_nhds (Iio_mem_nhds hδ6pos)
  have hrootRightEv : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      slackMap (rootParam δ) = (δ, ((0 : ℝ), (0 : ℝ))) :=
    rootParam_slackMap_eq.filter_mono nhdsWithin_le_nhds
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      δ < δ6 ∧ δ < 1 / 4 - codeM ∧
      (slackMap (rootParam δ) = (δ, ((0 : ℝ), (0 : ℝ)))) ∧
      (rootParam δ = (δ, (vertexWidth δ, vertexWidth δ))) ∧
      ‖rootParam δ‖ < rExp ∧ ‖rootParam δ‖ < rInv ∧
      ‖δ⁻¹ • vertexGaps δ - idealVertex sevenL 0‖ < ε0 ∧
      ((2 * (Mexp + 1) * (3 * sevenL + 1)) * δ ≤ 1 / 2 ∧
        (2 * (3 * sevenL + 1)) * δ < min rExp rInv) := by
    filter_upwards [hδ6Ev, hcodeEv, hrootRightEv,
      hrootSymEv.filter_mono nhdsWithin_le_nhds, hrootSmallExpEv, hrootSmallInvEv,
      hvgCloseEv, hbudgetEv] with δ a1 a2 a3 a4 a5 a6 a7 a8
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  obtain ⟨δ0, hδ0pos, hδ0⟩ := eventually_nhdsGT_iff_exists.mp hev
  refine ⟨ε0, hε0pos, δ0, hδ0pos, ?_⟩
  intro δ hδpos hδlt s hs z hzsum hzreg hmax henergy
  obtain ⟨hδ6, hδcode, hrootRight, hrootSym, hrootExp, hrootInv, hvgClose, hbudget1, hbudget2⟩ :=
    hδ0 δ hδpos hδlt
  -- coordinates of x := δ⁻¹ • z
  let x : Vec 3 := δ⁻¹ • z
  have hxsum : (∑ i, x i) = 0 := by
    dsimp [x]
    rw [← Finset.mul_sum, hzsum, mul_zero]
  have hxcoord0 : |x 0 - (-2 * sevenL)| < ε0 := by
    have := norm_le_pi_norm (x - idealVertex sevenL 0) 0
    rw [Real.norm_eq_abs] at this
    simpa [x, idealVertex, Pi.sub_apply] using lt_of_le_of_lt this hzreg
  have hxcoord1 : |x 1 - sevenL| < ε0 := by
    have := norm_le_pi_norm (x - idealVertex sevenL 0) 1
    rw [Real.norm_eq_abs] at this
    simpa [x, idealVertex, Pi.sub_apply] using lt_of_le_of_lt this hzreg
  have hxcoord2 : |x 2 - sevenL| < ε0 := by
    have := norm_le_pi_norm (x - idealVertex sevenL 0) 2
    rw [Real.norm_eq_abs] at this
    simpa [x, idealVertex, Pi.sub_apply] using lt_of_le_of_lt this hzreg
  -- vertexGaps coordinates
  have hvg1 : |δ⁻¹ * vertexWidth δ - sevenL| < ε0 := by
    have := norm_le_pi_norm (δ⁻¹ • vertexGaps δ - idealVertex sevenL 0) 1
    rw [Real.norm_eq_abs] at this
    have hg : vertexGaps δ 1 = vertexWidth δ := by rw [vertexGaps_coord]; simp
    simpa [idealVertex, Pi.sub_apply, Pi.smul_apply, hg] using lt_of_le_of_lt this hvgClose
  have hvg2 : |δ⁻¹ * vertexWidth δ - sevenL| < ε0 := hvg1
  -- x norm bound
  have hxnorm : ‖x‖ ≤ 3 * sevenL + 1 := by
    have hsplit : x = (x - idealVertex sevenL 0) + idealVertex sevenL 0 := by abel
    rw [hsplit]
    have h1 := norm_add_le (x - idealVertex sevenL 0) (idealVertex sevenL 0)
    linarith [le_of_lt hzreg, hivnorm]
  -- z norm and p norm
  let p : Facet := (δ, (z 1, z 2))
  have hznorm : ‖z‖ ≤ (3 * sevenL + 1) * δ := by
    have hz_eq : z = δ • x := by dsimp [x]; rw [smul_smul, mul_inv_cancel₀ hδpos.ne', one_smul]
    rw [hz_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hδpos]
    nlinarith [hxnorm, mul_le_mul_of_nonneg_left hxnorm hδpos.le]
  have hpnorm : ‖p‖ ≤ (3 * sevenL + 1) * δ := by
    dsimp [p]
    rw [abs_of_pos hδpos]
    have hz1 : |z 1| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z 1
    have hz2 : |z 2| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z 2
    have hm : max |z 1| |z 2| ≤ (3 * sevenL + 1) * δ := le_trans (max_le hz1 hz2) hznorm
    have h1 : δ ≤ (3 * sevenL + 1) * δ := by
      have hge : (1:ℝ) ≤ 3 * sevenL + 1 := by linarith
      nlinarith [hδpos]
    exact max_le h1 hm
  have hrootNormLe : ‖rootParam δ‖ ≤ (3 * sevenL + 1) * δ := by
    rw [hrootSym]
    rw [Prod.norm_def, Prod.norm_def]
    simp only [Real.norm_eq_abs, abs_of_pos hδpos]
    have hwabs : |vertexWidth δ| ≤ (3 * sevenL + 1) * δ := by
      have hw_eq : vertexWidth δ = δ * (δ⁻¹ * vertexWidth δ) := by
        field_simp [hδpos.ne']
      rw [hw_eq, abs_mul, abs_of_pos hδpos]
      have hb : |δ⁻¹ * vertexWidth δ| ≤ sevenL + ε0 := by
        have hlt := abs_lt.mp hvg1
        rw [abs_le]
        constructor <;> linarith [hlt.1, hlt.2, hLpos]
      nlinarith
    have h1 : δ ≤ (3 * sevenL + 1) * δ := by
      have hge : (1:ℝ) ≤ 3 * sevenL + 1 := by linarith
      nlinarith [hδpos]
    rw [max_self]
    exact max_le h1 hwabs
  have hpExp : ‖p‖ < rExp := lt_of_le_of_lt hpnorm (by linarith [min_le_left rExp rInv])
  have hpInv : ‖p‖ < rInv := lt_of_le_of_lt hpnorm (by linarith [min_le_right rExp rInv])
  -- slack point q and nonnegativity
  let q : ℝ × ℝ := (slackMap p).2
  have hslack_p : slackMap p = (δ, q) := by
    apply Prod.ext
    · rfl
    · rfl
  have hfacet_z : facetPoint p.2.1 p.2.2 = z := by
    dsimp [p]
    exact facetPoint_of_sum z hzsum
  have hq1 : 0 ≤ q.1 := by
    have h := Cert.slackMap_snd_fst_eq_inner26 p
    have hle := hmax 2 6 (by decide)
    rw [hfacet_z] at h
    have hp1 : codeM + p.1 = codeM + δ := by dsimp [p]
    rw [hp1] at h
    dsimp [q]
    linarith
  have hq2 : 0 ≤ q.2 := by
    have h := Cert.slackMap_snd_snd_eq_inner24 p
    have hle := hmax 2 4 (by decide)
    rw [hfacet_z] at h
    have hp1 : codeM + p.1 = codeM + δ := by dsimp [p]
    rw [hp1] at h
    dsimp [q]
    linarith
  -- distance between p and rootParam
  have hproot : ‖p - rootParam δ‖ ≤ 2 * ε0 * δ := by
    have hz1 : |z 1 - vertexWidth δ| ≤ 2 * ε0 * δ := by
      have heq : z 1 - vertexWidth δ = δ * (x 1 - δ⁻¹ * vertexWidth δ) := by
        dsimp [x]
        field_simp [hδpos.ne']
      have htri : |x 1 - δ⁻¹ * vertexWidth δ| ≤ |x 1 - sevenL| + |sevenL - δ⁻¹ * vertexWidth δ| := by
        have hrew : x 1 - δ⁻¹ * vertexWidth δ = (x 1 - sevenL) + (sevenL - δ⁻¹ * vertexWidth δ) := by ring
        rw [hrew]; exact abs_add_le _ _
      have h2 : |sevenL - δ⁻¹ * vertexWidth δ| < ε0 := by
        rw [abs_sub_comm]; exact hvg1
      rw [heq, abs_mul, abs_of_pos hδpos]
      have hsumlt : |x 1 - sevenL| + |sevenL - δ⁻¹ * vertexWidth δ| < 2 * ε0 := by linarith
      have htri' : |x 1 - δ⁻¹ * vertexWidth δ| < 2 * ε0 := lt_of_le_of_lt htri hsumlt
      have hmul := mul_lt_mul_of_pos_left htri' hδpos
      linarith [hmul]
    have hz2 : |z 2 - vertexWidth δ| ≤ 2 * ε0 * δ := by
      have heq : z 2 - vertexWidth δ = δ * (x 2 - δ⁻¹ * vertexWidth δ) := by
        dsimp [x]
        field_simp [hδpos.ne']
      have htri : |x 2 - δ⁻¹ * vertexWidth δ| ≤ |x 2 - sevenL| + |sevenL - δ⁻¹ * vertexWidth δ| := by
        have hrew : x 2 - δ⁻¹ * vertexWidth δ = (x 2 - sevenL) + (sevenL - δ⁻¹ * vertexWidth δ) := by ring
        rw [hrew]; exact abs_add_le _ _
      have h2 : |sevenL - δ⁻¹ * vertexWidth δ| < ε0 := by
        rw [abs_sub_comm]; exact hvg2
      rw [heq, abs_mul, abs_of_pos hδpos]
      have hsumlt : |x 2 - sevenL| + |sevenL - δ⁻¹ * vertexWidth δ| < 2 * ε0 := by linarith
      have htri' : |x 2 - δ⁻¹ * vertexWidth δ| < 2 * ε0 := lt_of_le_of_lt htri hsumlt
      have hmul := mul_lt_mul_of_pos_left htri' hδpos
      linarith [hmul]
    have hdiff : p - rootParam δ = (0, (z 1 - vertexWidth δ, z 2 - vertexWidth δ)) := by
      rw [hrootSym]
      apply Prod.ext
      · simp [p]
      · apply Prod.ext <;> simp [p]
    rw [hdiff, Prod.norm_def, Prod.norm_def]
    simp only [norm_zero, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (by positivity) (max_le hz1 hz2)
  -- Lipschitz bound on q
  have hqnorm : ‖q‖ ≤ κ6 * δ := by
    have hrootExpP : ‖rootParam δ‖ < rExp := hrootExp
    have hexp' := hexp p (rootParam δ) hpExp hrootExpP
    have hdiff : slackMap p - slackMap (rootParam δ) = (0, q) := by
      rw [hrootRight, hslack_p]
      apply Prod.ext <;> simp
    rw [hdiff] at hexp'
    have hsA : slackA.symm (0, q) = (0, (-q.1 / D, -q.2 / D)) := by
      rw [slackA_symm_apply]
      dsimp [D]
      apply Prod.ext
      · simp
      · apply Prod.ext <;> simp [neg_div]
    rw [hsA] at hexp'
    have hnormA : ‖((0 : ℝ), (-q.1 / D, -q.2 / D))‖ = ‖q‖ / D := by
      rw [Prod.norm_def, Prod.norm_def]
      simp only [norm_zero, Prod.norm_def, Real.norm_eq_abs]
      rw [abs_div, abs_div, abs_neg, abs_neg, abs_of_pos hDpos]
      rw [max_eq_right (by positivity : (0:ℝ) ≤ max (|q.1| / D) (|q.2| / D))]
      rw [← max_div_div_right hDpos.le]
    have hsum_norm : ‖p‖ + ‖rootParam δ‖ ≤ 2 * (3 * sevenL + 1) * δ := by
      linarith [hpnorm, hrootNormLe]
    have hfac : Mexp * (‖p‖ + ‖rootParam δ‖) ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hsum_norm hMExppos.le
      have hle : Mexp * (2 * (3 * sevenL + 1) * δ) ≤
          (2 * (Mexp + 1) * (3 * sevenL + 1)) * δ := by
        have hcoef : 2 * Mexp * (3 * sevenL + 1) ≤ 2 * (Mexp + 1) * (3 * sevenL + 1) := by
          nlinarith [hLpos]
        nlinarith [mul_le_mul_of_nonneg_right hcoef hδpos.le]
      linarith [hbudget1]
    have htri : ‖((0 : ℝ), (-q.1 / D, -q.2 / D))‖ ≤
        ‖p - rootParam δ‖ + Mexp * (‖p‖ + ‖rootParam δ‖) * ‖p - rootParam δ‖ := by
      have h1 : ‖((0 : ℝ), (-q.1 / D, -q.2 / D))‖ =
          ‖(p - rootParam δ) - ((p - rootParam δ) - ((0 : ℝ), (-q.1 / D, -q.2 / D)))‖ := by
        congr 1; abel
      rw [h1]
      exact le_trans (norm_sub_le _ _) (by linarith [hexp'])
    have hnormq : ‖q‖ / D ≤ (3 / 2) * ‖p - rootParam δ‖ := by
      have hle := htri
      have hfac1 : Mexp * (‖p‖ + ‖rootParam δ‖) * ‖p - rootParam δ‖ ≤
          (1 / 2) * ‖p - rootParam δ‖ := by
        have := mul_le_mul_of_nonneg_right hfac (norm_nonneg (p - rootParam δ))
        linarith
      have hle2 : ‖q‖ / D ≤ ‖p - rootParam δ‖ + Mexp * (‖p‖ + ‖rootParam δ‖) * ‖p - rootParam δ‖ := by
        rw [← hnormA]; exact hle
      linarith
    have hqle : ‖q‖ ≤ D * ((3 / 2) * ‖p - rootParam δ‖) := by
      have h := (div_le_iff₀ hDpos).mp hnormq
      linarith [h]
    have hbig : D * ((3 / 2) * ‖p - rootParam δ‖) ≤ κ6 * δ := by
      have hb := hproot
      have h4 : 3 * D * ε0 ≤ κ6 := by
        have hden : 0 < 16 * D + 1 := by positivity
        have := mul_le_mul_of_nonneg_left hε0κ (le_of_lt hden)
        rw [mul_div_cancel₀ _ hden.ne'] at this
        have hcoef : 3 * D ≤ 16 * D + 1 := by linarith
        nlinarith [this, hcoef, hκ6pos]
      calc D * ((3 / 2) * ‖p - rootParam δ‖)
          ≤ D * ((3 / 2) * (2 * ε0 * δ)) := by
            apply mul_le_mul_of_nonneg_left _ hDpos.le
            nlinarith [hb]
        _ = 3 * D * ε0 * δ := by ring
        _ ≤ κ6 * δ := by nlinarith [h4, hδpos]
    linarith
  -- apply the facet gap
  have hgap := hgap6 δ hδpos hδ6 s hs q hq1 hq2 hqnorm
  have hslackpt : slackPt δ q = p := by
    have h1 : slackInverse (slackMap p) = p := hInvBall p (by simpa [Metric.mem_ball, dist_eq_norm] using hpInv)
    rw [← h1, hslack_p]
    rfl
  have hgap' : facetEnergy s (rootParam δ) + cg * δ ^ 2 * ‖q‖ ≤ facetEnergy s p := by
    simpa [hslackpt] using hgap
  -- compute facet energy identities
  have hEfacet : facetEnergy s p = Energy (dot (softExp s)) (gapPoints (codeM + δ) z) := by
    dsimp [p]
    exact facetEnergy_facetPoint_eq s δ z hzsum
  have hEroot : facetEnergy s (rootParam δ) =
      Energy (dot (softExp s)) (gapLine (codeM + δ) (-(vertexWidth δ))) :=
    facetEnergy_rootParam_eq s δ hrootSym
  have hle : facetEnergy s p ≤ facetEnergy s (rootParam δ) := by
    rw [hEfacet, hEroot]; exact henergy
  have hqzero : ‖q‖ = 0 := by
    have hnn : 0 ≤ cg * δ ^ 2 * ‖q‖ := by positivity
    have : cg * δ ^ 2 * ‖q‖ ≤ 0 := by linarith [hgap', hle]
    have hcgδ : 0 < cg * δ ^ 2 := mul_pos hcgpos (sq_pos_of_ne_zero hδpos.ne')
    nlinarith
  have hq0 : q = 0 := norm_eq_zero.mp hqzero
  have hp_eq : p = rootParam δ := by
    have hmap : slackMap p = slackMap (rootParam δ) := by
      rw [hslack_p, hrootRight, hq0]
      rfl
    have h1 : slackInverse (slackMap p) = p := hInvBall p (by simpa [Metric.mem_ball, dist_eq_norm] using hpInv)
    have h2 : slackInverse (slackMap (rootParam δ)) = rootParam δ :=
      hInvBall (rootParam δ) (by simpa [Metric.mem_ball, dist_eq_norm] using hrootInv)
    rw [hmap] at h1
    exact h1.symm.trans h2
  -- conclude z = vertexGaps and shape equality
  have hpcoords : z 1 = vertexWidth δ ∧ z 2 = vertexWidth δ := by
    have h := congrArg Prod.snd hp_eq
    dsimp [p] at h
    rw [hrootSym] at h
    dsimp at h
    exact Prod.mk.inj h
  have hzeq : z = vertexGaps δ := by
    have := facetPoint_of_sum z hzsum
    rw [← this]
    dsimp [vertexGaps]
    rw [hpcoords.1, hpcoords.2]
  have hfinal := congrArg shape (vertexGaps_line (codeM + δ) δ)
  simpa [hzeq] using hfinal

end Sphere.Proofs.M528Work.M5D5
