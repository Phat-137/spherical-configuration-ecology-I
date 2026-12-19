import SphereWork.M528.M6V.FacetTaylor
set_option maxHeartbeats 4000000
noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set
namespace Sphere.Proofs.M528Work.M6V
open Sphere Sphere.Tasks
open Sphere.Proofs.M527Work
open Sphere.Proofs.M528Work.M2V
open Sphere.Proofs.M528Work.M8

abbrev V2 := ℝ × ℝ

private lemma norm_pair_self {w : ℝ} (hw : 0 ≤ w) : ‖((w, w) : V2)‖ = w := by
  have h : ‖((w, w) : V2)‖ = max |w| |w| := by
    simp [Prod.norm_def, Real.norm_eq_abs]
  rw [h, max_self, abs_of_nonneg hw]
/-- The mirror-vertex facet energy gap in slack coordinates, on a linear
`κ δ` ball of cap-feasible slacks. -/
theorem facetE_slack_gap_window (hM523 : M523) (hM524 : M524) :
    ∃ κ > 0, ∃ δ0 > 0, ∃ cg > 0, ∀ δ, 0 < δ → δ < δ0 →
      ∀ s ∈ Set.Icc (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)
          (sevenThreshold + (sevenRho0 hM523 hM524 + 1) * δ),
      ∀ q : V2, 0 ≤ q.1 → 0 ≤ q.2 → ‖q‖ ≤ κ * δ →
        facetEnergy s (rootParam δ) + cg * δ ^ 2 * ‖q‖ ≤
          facetEnergy s (Sphere.Proofs.M528Work.M3Inv.slackPt δ q) := by
  classical
  obtain ⟨c, hcpos, δg, hδgpos, hgap⟩ :=
    Sphere.Proofs.M528Work.Kernel.gapDX_gapDY_quant hM523 hM524
      (ρL := sevenRho0 hM523 hM524 - 1) (ρU := sevenRho0 hM523 hM524 + 1)
      (by linarith) (by linarith)
  obtain ⟨rT, hrT, CT, hCT, hT⟩ := facetE_taylor2_uniform hM523
  obtain ⟨rE, hrE, ME, hME, hExp⟩ :=
    Sphere.Proofs.M528Work.M3Inv.slackPt_expansion
  obtain ⟨rD, hrD, hdecomp⟩ := facetE_fderiv_decomp hM523
  obtain ⟨rA, hrA, hAnA⟩ :=
    Sphere.Proofs.M528Work.Kernel.facetEnergy_joint_analytic_uniform hM523
  obtain ⟨r2, hr2, C2, hC2, hA2⟩ := sevenCoef2_linear_bound hM523
  obtain ⟨r3, hr3, C3, hC3, hB3⟩ := sevenCoef3_bound hM523
  obtain ⟨rF, R0, CF, hrF, hR0, hCF, hFderiv⟩ := planeR_fderiv_bound_uniform hM523
  obtain ⟨δsym, hδsympos, hsymAll⟩ :=
    Sphere.Proofs.M528Work.M3Win.eventually_nhdsGT_iff_exists.mp
      (rootParam_symmetric.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
  obtain ⟨δwpos, hδwpos, hwposAll⟩ :=
    Sphere.Proofs.M528Work.M3Win.eventually_nhdsGT_iff_exists.mp vertexWidth_positive
  obtain ⟨δwlim, hδwlim, hwlimAll⟩ :=
    Sphere.Proofs.M528Work.M3Win.eventually_nhdsGT_iff_exists.mp
      (vertexWidth_lim.eventually (Iio_mem_nhds (show sevenL < sevenL + 1 by
        linarith [sevenL_pos])))
  obtain ⟨δleft, hδleft, hleftAll⟩ := window_left_pos hM523 hM524
  obtain ⟨rright, hrright, hrightSmall⟩ :=
    Sphere.Proofs.M528Work.M3Inv.slackMap_slackInverse_of_small
  let D : ℝ := lowerD codeM
  have hDpos : 0 < D := lowerD_pos codeM_pos codeM_quarter
  let Cw : ℝ := sevenL + 1
  have hCwpos : 0 < Cw := by dsimp [Cw]; linarith [sevenL_pos]
  have hCw1 : 1 ≤ Cw := by dsimp [Cw]; linarith [sevenL_pos]
  let Rρ : ℝ := |sevenRho0 hM523 hM524| + 1
  have hRρpos : 0 < Rρ := by dsimp [Rρ]; positivity
  let CΔ : ℝ := 1 / D + ME * 2 + 1
  have hCΔpos : 0 < CΔ := by dsimp [CΔ]; positivity
  let KQ : ℝ := 2 * C2 * (Rρ + 1) * Cw + 3 * C3 * Cw ^ 2
  have hKQnn : 0 ≤ KQ := by dsimp [KQ]; positivity
  let Cg : ℝ := KQ + CF * Cw ^ 3 + 1
  have hCgpos : 0 < Cg := by dsimp [Cg]; positivity
  let Cerr : ℝ := CT * ((Rρ + 1 + Cw + CΔ) * CΔ ^ 2 + (Cw + CΔ) ^ 3 * CΔ) + 2 * Cg * ME + 1
  have hCerrpos : 0 < Cerr := by dsimp [Cerr]; positivity
  let κ : ℝ := min 1 (c / (8 * D * Cerr))
  have hκpos : 0 < κ := by
    dsimp [κ]
    exact lt_min one_pos (div_pos hcpos (by positivity))
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκle : κ ≤ c / (8 * D * Cerr) := min_le_right _ _
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      δ < rT / (Rρ + 1) ∧ δ < rT ∧ δ < rT / (Cw + 1) ∧ δ < rT / (CΔ + 1) ∧
      δ < rE ∧ δ < rE / (κ + 1) ∧
      δ < rD / (Rρ + 1) ∧ δ < rD ∧ δ < rD / (Cw + 1) ∧
      δ < rA / (Rρ + 1) ∧ δ < rA / (Cw + 1) ∧
      δ < r2 / (Rρ + 1) ∧ δ < r2 ∧ δ < r3 / (Rρ + 1) ∧ δ < r3 ∧
      δ < rF / (Rρ + 1) ∧ δ < rF ∧ δ < R0 / (Cw + 1) ∧
      δ < δsym ∧ δ < δwpos ∧ δ < δwlim ∧ δ < δleft ∧ δ < rright ∧
      δ < rright / (κ + 1) ∧ δ < δg ∧
      δ < c / (8 * D * Cerr) ∧ δ < 1 / 4 - codeM ∧ δ < 1 := by
    have hcodeq : 0 < 1 / 4 - codeM := by
      linarith [Sphere.Proofs.M526Work.codeM_quarter]
    repeat' apply Filter.Eventually.and
    all_goals
      first
      | exact nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
      | exact nhdsWithin_le_nhds (Iio_mem_nhds hcodeq)
      | exact nhdsWithin_le_nhds (Iio_mem_nhds hδsympos)
      | exact nhdsWithin_le_nhds (Iio_mem_nhds hδwpos)
      | exact nhdsWithin_le_nhds (Iio_mem_nhds hδwlim)
      | exact nhdsWithin_le_nhds (Iio_mem_nhds hδleft)
      | exact nhdsWithin_le_nhds (Iio_mem_nhds hrright)
      | exact nhdsWithin_le_nhds (Iio_mem_nhds hδgpos)
      | exact nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  obtain ⟨δ0, hδ0pos, hδ0⟩ :=
    Sphere.Proofs.M528Work.M3Win.eventually_nhdsGT_iff_exists.mp hev
  refine ⟨κ, hκpos, δ0, hδ0pos, c / (2 * D), by positivity,
    fun δ hδ hδlt s hs q hq1 hq2 hqnorm => ?_⟩
  obtain ⟨hδTR, hδT, hδTw, hδTΔ, hδE, hδEq, hδDR, hδD, hδDw, hδAR, hδAw,
    hδ2R, hδ2, hδ3R, hδ3, hδFR, hδF, hδR0, hδsym, hδwpos', hδwlim', hδleft',
    hδrright, hδrrightκ, hδg, hδCerrSmall, hδcode, hδ1⟩ := hδ0 δ hδ hδlt
  have hsym : rootParam δ = (δ, (vertexWidth δ, vertexWidth δ)) :=
    hsymAll δ hδ hδsym
  have hwpos : 0 < vertexWidth δ := hwposAll δ hδ hδwpos'
  have hwle : vertexWidth δ ≤ Cw * δ := by
    have h := hwlimAll δ hδ hδwlim'
    have hdiv : vertexWidth δ / δ < Cw := by simpa [Cw] using h
    rw [div_lt_iff₀ hδ] at hdiv
    linarith
  have hrootnorm : ‖rootParam δ‖ ≤ Cw * δ := by
    rw [hsym, Prod.norm_def, Real.norm_eq_abs, abs_of_pos hδ, norm_pair_self hwpos.le]
    exact max_le (by have := mul_le_mul_of_nonneg_right hCw1 hδ.le; linarith) hwle
  have hs_abs : |s - sevenThreshold| ≤ Rρ * δ := by
    have hρ1 : sevenRho0 hM523 hM524 - 1 ≤ Rρ := by
      dsimp [Rρ]; have := le_abs_self (sevenRho0 hM523 hM524); linarith
    have hρ2 : sevenRho0 hM523 hM524 + 1 ≤ Rρ := by
      dsimp [Rρ]; have := le_abs_self (sevenRho0 hM523 hM524); linarith
    have hρ1low : -Rρ ≤ sevenRho0 hM523 hM524 - 1 := by
      have habs : |sevenRho0 hM523 hM524 - 1| ≤ Rρ := by
        have := abs_add_le (sevenRho0 hM523 hM524) (-1)
        simpa [Rρ, sub_eq_add_neg, abs_neg] using this
      linarith [neg_abs_le (sevenRho0 hM523 hM524 - 1)]
    have hprod1 := mul_le_mul_of_nonneg_right hρ1 hδ.le
    have hprod2 := mul_le_mul_of_nonneg_right hρ2 hδ.le
    have hprod1low := mul_le_mul_of_nonneg_right hρ1low hδ.le
    have hleft' : sevenThreshold - Rρ * δ ≤ s := by
      have := hs.1; linarith
    have hright' : s ≤ sevenThreshold + Rρ * δ := by
      have := hs.2; linarith
    rw [abs_le]; constructor <;> linarith
  have hsT : |s - sevenThreshold| < rT := by
    have h1 := mul_lt_of_lt_div hRρpos.le hrT hδTR
    linarith [hs_abs]
  have hsA : |s - sevenThreshold| < rA := by
    have h1 := mul_lt_of_lt_div hRρpos.le hrA hδAR
    linarith [hs_abs]
  have hsD : |s - sevenThreshold| < rD := by
    have h1 := mul_lt_of_lt_div hRρpos.le hrD hδDR
    linarith [hs_abs]
  have hs2 : |s - sevenThreshold| < r2 := by
    have h1 := mul_lt_of_lt_div hRρpos.le hr2 hδ2R
    linarith [hs_abs]
  have hs3 : |s - sevenThreshold| < r3 := by
    have h1 := mul_lt_of_lt_div hRρpos.le hr3 hδ3R
    linarith [hs_abs]
  have hsF : |s - sevenThreshold| < rF := by
    have h1 := mul_lt_of_lt_div hRρpos.le hrF hδFR
    linarith [hs_abs]
  have hδabsE : |δ| < rE := by simpa [abs_of_pos hδ] using hδE
  have hδabsD : |δ| < rD := by simpa [abs_of_pos hδ] using hδD
  have hδabsT : |δ| < rT := by simpa [abs_of_pos hδ] using hδT
  have hδabs2 : |δ| < r2 := by simpa [abs_of_pos hδ] using hδ2
  have hδabs3 : |δ| < r3 := by simpa [abs_of_pos hδ] using hδ3
  have hδabsF : |δ| < rF := by simpa [abs_of_pos hδ] using hδF
  have hΔm2 : |(codeM + δ) - codeM| < r2 := by ring_nf; simpa [abs_of_pos hδ] using hδ2
  have hΔm3 : |(codeM + δ) - codeM| < r3 := by ring_nf; simpa [abs_of_pos hδ] using hδ3
  have hΔmF : |(codeM + δ) - codeM| < rF := by ring_nf; simpa [abs_of_pos hδ] using hδF
  have hq_le_δ : ‖q‖ ≤ δ := by
    have h := mul_le_mul_of_nonneg_right hκ1 hδ.le
    linarith [hqnorm, h]
  let y : Facet := rootParam δ
  let u0 : V2 := y.2
  let p : Facet := Sphere.Proofs.M528Work.M3Inv.slackPt δ q
  let u : V2 := p.2
  let Δu : V2 := u - u0
  let Δu0 : V2 := (-(q.1 / D), -(q.2 / D))
  have hy_pair : y = (δ, u0) := by
    dsimp [y, u0]; rw [hsym]
  have hu0_pair : u0 = (vertexWidth δ, vertexWidth δ) := by
    dsimp [u0, y]; rw [hsym]
  have hp1 : p.1 = δ := by
    have hδqnorm : ‖((δ, q) : Facet)‖ < rright := by
      rw [Prod.norm_def]
      simp only [Real.norm_eq_abs, abs_of_pos hδ]
      exact max_lt hδrright (lt_of_le_of_lt hq_le_δ hδrright)
    have hmap : slackMap p = (δ, q) := by
      simpa [p, Sphere.Proofs.M528Work.M3Inv.slackPt] using hrightSmall (δ, q) hδqnorm
    have := congrArg Prod.fst hmap
    simpa [p, slackMap] using this
  have hp_pair : p = (δ, u) := by
    apply Prod.ext
    · exact hp1
    · rfl
  have hΔu_eq : p - y = ((0 : ℝ), Δu) := by
    rw [hp_pair, hy_pair]
    apply Prod.ext <;> simp [Δu, u, u0]
  have hsymmA : Sphere.Proofs.M528Work.M3Inv.slackA.symm (0, q) =
      ((0 : ℝ), Δu0) := by
    rw [Sphere.Proofs.M528Work.M3Inv.slackA_symm_apply]
    apply Prod.ext
    · simp
    · apply Prod.ext <;> simp [Δu0, D]
  have hqE : ‖q‖ < rE := by linarith [hδE, hq_le_δ]
  have hexp := hExp δ q hδabsE hqE
  have hzero : Sphere.Proofs.M528Work.M3Inv.slackPt δ (0, 0) = y :=
    Sphere.Proofs.M528Work.M3Inv.slackPt_zero δ
  have he_norm : ‖Δu - Δu0‖ ≤ ME * (|δ| + ‖q‖) * ‖q‖ := by
    have h := hexp
    rw [hzero, hsymmA] at h
    have h' : p - y - ((0 : ℝ), Δu0) = ((0 : ℝ), Δu - Δu0) := by
      rw [hΔu_eq]
      apply Prod.ext <;> simp
    rw [h'] at h
    rwa [norm_facet_snd] at h
  have hΔu0norm : ‖Δu0‖ = ‖q‖ / D := by
    simpa [Δu0] using norm_slackA_snd q D hDpos
  have hΔu_bound : ‖Δu‖ ≤ CΔ * ‖q‖ := by
    have hsum : ‖Δu‖ ≤ ‖Δu0‖ + ‖Δu - Δu0‖ := by
      have := norm_add_le Δu0 (Δu - Δu0)
      have heq : Δu0 + (Δu - Δu0) = Δu := by abel
      rwa [heq] at this
    have hδq : |δ| + ‖q‖ ≤ 2 * δ := by
      rw [abs_of_pos hδ]; linarith [hq_le_δ]
    have herr : ME * (|δ| + ‖q‖) * ‖q‖ ≤ ME * (2 * δ) * ‖q‖ := by
      have hnn : 0 ≤ ‖q‖ := norm_nonneg q
      have h1 : ME * (|δ| + ‖q‖) ≤ ME * (2 * δ) :=
        mul_le_mul_of_nonneg_left hδq hME.le
      exact mul_le_mul_of_nonneg_right h1 hnn
    have hcoef : 1 / D + ME * (2 * δ) ≤ CΔ := by
      have h2δ : ME * (2 * δ) ≤ ME * 2 := by
        apply mul_le_mul_of_nonneg_left _ hME.le
        linarith [hδ1]
      dsimp [CΔ]; linarith
    have hnn : 0 ≤ ‖q‖ := norm_nonneg q
    calc ‖Δu‖ ≤ ‖q‖ / D + ME * (2 * δ) * ‖q‖ := by
          rw [hΔu0norm] at hsum; linarith
      _ = (1 / D + ME * (2 * δ)) * ‖q‖ := by ring
      _ ≤ CΔ * ‖q‖ := mul_le_mul_of_nonneg_right hcoef hnn
  have hu0norm : ‖u0‖ ≤ Cw * δ := by
    rw [hu0_pair, norm_pair_self hwpos.le]
    exact hwle
  have hyA : ‖y‖ < rA := by
    have h1 := mul_lt_of_lt_div hCwpos.le hrA hδAw
    have : ‖y‖ = ‖rootParam δ‖ := rfl
    linarith [hrootnorm]
  have hy_an : AnalyticAt ℝ (fun p : Facet => facetEnergy s p) y := by
    have hA0 := hAnA s y hsA hyA
    have hfun : (fun q : ℝ × Facet => Sphere.Proofs.M529Work.Geo.facetEnergy q.1 q.2) =
        fun q : ℝ × Facet => facetEnergy q.1 q.2 := by
      funext q; rfl
    have hA : AnalyticAt ℝ (fun q : ℝ × Facet => facetEnergy q.1 q.2) (s, y) := by
      rwa [hfun] at hA0
    have hlin : AnalyticAt ℝ (fun p : Facet => (s, p)) y :=
      analyticAt_const.prod ((ContinuousLinearMap.id ℝ Facet).analyticAt y)
    have hcomp := hA.comp hlin
    simpa [Function.comp_def] using hcomp
  have hFdiff_y : DifferentiableAt ℝ (facetEnergy s) y := hy_an.differentiableAt
  have hFdiff : DifferentiableAt ℝ (facetEnergy s) (δ, u0) := by
    simpa [hy_pair] using hFdiff_y
  have hu0D : ‖u0‖ < rD := by
    have h1 := mul_lt_of_lt_div hCwpos.le hrD hδDw
    linarith [hu0norm]
  have hu0R0 : ‖u0‖ ≤ R0 := by
    have h1 := mul_lt_of_lt_div hCwpos.le hR0 hδR0
    linarith [hu0norm]
  have hfdnorm : ∀ w : V2,
      |fderiv ℝ (fun x : V2 => facetE s (δ, x)) u0 w| ≤ Cg * δ ^ 2 * ‖w‖ := by
    intro w
    have hde := hdecomp s δ u0 w hsD hδabsD hu0D
    rw [hde]
    have hA_bound : |sevenCoef 2 s (codeM + δ)| ≤ C2 * (Rρ + 1) * δ := by
      have hraw := hA2 s (codeM + δ) hs2 hΔm2
      have h : |sevenCoef 2 s (codeM + δ)| ≤ C2 * (|s - sevenThreshold| + |δ|) := by
        have hm : |(codeM + δ) - codeM| = |δ| := by ring_nf
        simpa [hm] using hraw
      have h1 : |s - sevenThreshold| + |δ| ≤ (Rρ + 1) * δ := by
        rw [abs_of_pos hδ]; linarith [hs_abs]
      have h2 : C2 * (|s - sevenThreshold| + |δ|) ≤ C2 * ((Rρ + 1) * δ) :=
        mul_le_mul_of_nonneg_left h1 hC2.le
      have h3 : C2 * ((Rρ + 1) * δ) = C2 * (Rρ + 1) * δ := by ring
      calc |sevenCoef 2 s (codeM + δ)| ≤ C2 * (|s - sevenThreshold| + |δ|) := h
        _ ≤ C2 * ((Rρ + 1) * δ) := h2
        _ = C2 * (Rρ + 1) * δ := h3
    have hB_bound : |sevenCoef 3 s (codeM + δ)| ≤ C3 := hB3 s (codeM + δ) hs3 hΔm3
    have hDQ : |fderiv ℝ (planeQ s (codeM + δ)) u0 w| ≤ KQ * δ ^ 2 * ‖w‖ := by
      have h := planeQ_fderiv_bound_window (s := s) (m := codeM + δ)
        (A := C2 * (Rρ + 1) * δ) (B := C3) (Cw := Cw) (δ := δ)
        hA_bound hB_bound (by positivity) hC3.le hδ hCwpos u0 w (by linarith [hu0norm])
      have hAeq : 2 * (C2 * (Rρ + 1) * δ) * Cw * δ + 3 * C3 * Cw ^ 2 * δ ^ 2 =
          KQ * δ ^ 2 := by dsimp [KQ]; ring
      rwa [hAeq] at h
    have hDR : |fderiv ℝ (planeR s (codeM + δ)) u0 w| ≤ CF * Cw ^ 3 * δ ^ 2 * ‖w‖ := by
      have hop := (fderiv ℝ (planeR s (codeM + δ)) u0).le_opNorm w
      have h := hFderiv s (codeM + δ) u0 hsF hΔmF hu0R0
      have hu0cube : ‖u0‖ ^ 3 ≤ Cw ^ 3 * δ ^ 2 := by
        have hu3 : ‖u0‖ ^ 3 ≤ Cw ^ 3 * δ ^ 3 := by
          calc ‖u0‖ ^ 3 ≤ (Cw * δ) ^ 3 := pow_le_pow_left₀ (norm_nonneg u0) hu0norm 3
            _ = Cw ^ 3 * δ ^ 3 := by ring
        have hδ3 : δ ^ 3 ≤ δ ^ 2 := by
          calc δ ^ 3 = δ ^ 2 * δ := by ring
            _ ≤ δ ^ 2 * 1 := mul_le_mul_of_nonneg_left hδ1.le (sq_nonneg δ)
            _ = δ ^ 2 := by ring
        calc ‖u0‖ ^ 3 ≤ Cw ^ 3 * δ ^ 3 := hu3
          _ ≤ Cw ^ 3 * δ ^ 2 := by gcongr
      calc |fderiv ℝ (planeR s (codeM + δ)) u0 w|
          = ‖fderiv ℝ (planeR s (codeM + δ)) u0 w‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (planeR s (codeM + δ)) u0‖ * ‖w‖ := hop
        _ ≤ (CF * ‖u0‖ ^ 3) * ‖w‖ := by gcongr
        _ ≤ (CF * (Cw ^ 3 * δ ^ 2)) * ‖w‖ := by gcongr
        _ = CF * Cw ^ 3 * δ ^ 2 * ‖w‖ := by ring
    have htri := abs_add_le (fderiv ℝ (planeQ s (codeM + δ)) u0 w)
      (fderiv ℝ (planeR s (codeM + δ)) u0 w)
    have hsum : KQ * δ ^ 2 * ‖w‖ + CF * Cw ^ 3 * δ ^ 2 * ‖w‖ ≤ Cg * δ ^ 2 * ‖w‖ := by
      have hCg_eq : Cg = KQ + CF * Cw ^ 3 + 1 := rfl
      rw [hCg_eq]
      calc KQ * δ ^ 2 * ‖w‖ + CF * Cw ^ 3 * δ ^ 2 * ‖w‖
          = (KQ + CF * Cw ^ 3) * (δ ^ 2 * ‖w‖) := by ring
        _ ≤ (KQ + CF * Cw ^ 3 + 1) * (δ ^ 2 * ‖w‖) := by
            exact mul_le_mul_of_nonneg_right (by linarith)
              (by positivity : 0 ≤ δ ^ 2 * ‖w‖)
        _ = (KQ + CF * Cw ^ 3 + 1) * δ ^ 2 * ‖w‖ := by ring
    linarith [htri, hDQ, hDR, hsum]
  have hslice_gen : ∀ v : V2, fderiv ℝ (fun w : V2 => facetE s (δ, w)) u0 v =
      fderiv ℝ (facetEnergy s) y (0, v) := by
    intro v
    have heq : (fun w : V2 => facetE s (δ, w)) = fun w : V2 => facetEnergy s (δ, w) := by
      funext w; exact facetE_eq_facetEnergy s (δ, w)
    rw [heq]
    have h := fderiv_slice_eq (facetEnergy s) δ u0 hFdiff v
    simpa [hy_pair] using h
  have hsplit_fd : fderiv ℝ (facetEnergy s) y (0, Δu) =
      fderiv ℝ (facetEnergy s) y (0, Δu0) + fderiv ℝ (facetEnergy s) y (0, Δu - Δu0) := by
    have hv : ((0 : ℝ), Δu) = (0, Δu0) + (0, Δu - Δu0) := by
      apply Prod.ext
      · simp
      · apply Prod.ext <;> simp
    rw [hv, map_add]
  have hlin : (c / D) * δ ^ 2 * ‖q‖ ≤ fderiv ℝ (facetEnergy s) y (0, Δu0) := by
    have hlin_eq : fderiv ℝ (facetEnergy s) y (0, Δu0) =
        (-(q.1 / D)) * gapDX s y + (-(q.2 / D)) * gapDY s y := by
      simpa [Δu0] using fderiv_facetEnergy_slack_eq s y (-(q.1 / D)) (-(q.2 / D))
    rw [hlin_eq]
    let ρ : ℝ := (s - sevenThreshold) / δ
    have hs_eq : s = sevenThreshold + ρ * δ := by dsimp [ρ]; field_simp [hδ.ne']; ring
    have hρmem : ρ ∈ Set.Icc (sevenRho0 hM523 hM524 - 1) (sevenRho0 hM523 hM524 + 1) := by
      dsimp [ρ]
      constructor
      · rw [le_div_iff₀ hδ]; linarith [hs.1]
      · rw [div_le_iff₀ hδ]; linarith [hs.2]
    have hs0 : 0 < sevenThreshold + ρ * δ := by
      rw [← hs_eq]
      exact lt_of_lt_of_le (hleftAll δ hδ hδleft') hs.1
    have hg := hgap δ hδ hδg ρ hρmem hs0
    have hgX : gapDX s y ≤ -c * δ ^ 2 := by
      have h := hg.1
      rw [← hs_eq] at h
      exact h
    have hgY : gapDY s y ≤ -c * δ ^ 2 := by
      have h := hg.2
      rw [← hs_eq] at h
      exact h
    have hnum : q.1 * gapDX s y + q.2 * gapDY s y ≤ -(c * δ ^ 2) * (q.1 + q.2) := by
      have h1 := mul_le_mul_of_nonneg_left hgX hq1
      have h2 := mul_le_mul_of_nonneg_left hgY hq2
      have hs := add_le_add h1 h2
      have hr : -(c * δ ^ 2) * q.1 + -(c * δ ^ 2) * q.2 = -(c * δ ^ 2) * (q.1 + q.2) := by ring
      linarith [hs, hr]
    have hqsum_ge : ‖q‖ ≤ q.1 + q.2 := by
      have hn : ‖q‖ = max |q.1| |q.2| := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      rw [hn, abs_of_nonneg hq1, abs_of_nonneg hq2]
      exact max_le (by linarith) (by linarith)
    have hstep : (-(q.1 / D)) * gapDX s y + (-(q.2 / D)) * gapDY s y
        = -(q.1 * gapDX s y + q.2 * gapDY s y) / D := by ring
    rw [hstep]
    have hmulD : c * δ ^ 2 * ‖q‖ ≤ -(q.1 * gapDX s y + q.2 * gapDY s y) := by
      have h := mul_le_mul_of_nonneg_left hqsum_ge (by positivity : 0 ≤ c * δ ^ 2)
      have hr : -(c * δ ^ 2) * (q.1 + q.2) = -(c * δ ^ 2 * (q.1 + q.2)) := by ring
      linarith [h, hnum, hr]
    have hleft : (c / D) * δ ^ 2 * ‖q‖ = (c * δ ^ 2 * ‖q‖) / D := by
      field_simp [hDpos.ne']
    rw [hleft]
    exact div_le_div_of_nonneg_right hmulD hDpos.le
  have hG_lower : (c / D) * δ ^ 2 * ‖q‖ - 2 * Cg * ME * δ ^ 3 * ‖q‖ ≤
      fderiv ℝ (fun w : V2 => facetE s (δ, w)) u0 Δu := by
    have h2 := hsplit_fd
    have h3 := hslice_gen Δu
    have h4 := hslice_gen (Δu - Δu0)
    have hderr : |fderiv ℝ (facetEnergy s) y (0, Δu - Δu0)| ≤
        2 * Cg * ME * δ ^ 3 * ‖q‖ := by
      rw [← h4]
      have hb := hfdnorm (Δu - Δu0)
      have he := he_norm
      have hΔe : ‖Δu - Δu0‖ ≤ ME * (2 * δ) * ‖q‖ := by
        have hδq : |δ| + ‖q‖ ≤ 2 * δ := by rw [abs_of_pos hδ]; linarith [hq_le_δ]
        have hstep := mul_le_mul_of_nonneg_left hδq hME.le
        exact le_trans he (mul_le_mul_of_nonneg_right hstep (norm_nonneg q))
      calc |fderiv ℝ (fun w : V2 => facetE s (δ, w)) u0 (Δu - Δu0)|
          ≤ Cg * δ ^ 2 * ‖Δu - Δu0‖ := hb
        _ ≤ Cg * δ ^ 2 * (ME * (2 * δ) * ‖q‖) := by gcongr
        _ = 2 * Cg * ME * δ ^ 3 * ‖q‖ := by ring
    have hneg := neg_abs_le (fderiv ℝ (facetEnergy s) y (0, Δu - Δu0))
    have hsum : (c / D) * δ ^ 2 * ‖q‖ - |fderiv ℝ (facetEnergy s) y (0, Δu - Δu0)| ≤
        fderiv ℝ (fun w : V2 => facetE s (δ, w)) u0 Δu := by
      rw [h3, h2]
      linarith [hlin, hneg]
    linarith [hsum, hderr]
  have hu0T : ‖u0‖ < rT := by
    have hlt := mul_lt_of_lt_div hCwpos.le hrT hδTw
    exact lt_of_le_of_lt hu0norm hlt
  have hΔuT : ‖Δu‖ < rT := by
    have h1 : CΔ * ‖q‖ ≤ CΔ * (κ * δ) := mul_le_mul_of_nonneg_left hqnorm hCΔpos.le
    have h2 : CΔ * (κ * δ) ≤ CΔ * δ := by
      have hκδ : κ * δ ≤ δ := by
        have := mul_le_mul_of_nonneg_right hκ1 hδ.le
        linarith
      exact mul_le_mul_of_nonneg_left hκδ hCΔpos.le
    have h3 : CΔ * δ < rT := mul_lt_of_lt_div hCΔpos.le hrT hδTΔ
    exact lt_of_le_of_lt hΔu_bound (by linarith [h1, h2, h3])
  have hm0 : 0 < codeM + δ := by linarith [Sphere.Proofs.M526Work.codeM_pos]
  have hmq : codeM + δ < 1 / 4 := by linarith [hδcode]
  have hTapp := hT s δ u0 Δu hsT hδabsT hu0T hΔuT hm0 hmq
  have hp_arg : p = (δ, u0 + Δu) := by
    rw [hp_pair]
    apply Prod.ext
    · rfl
    · simp [Δu, u, u0]
  have hy_arg : y = (δ, u0) := hy_pair
  have hTapp' : |facetE s p - facetE s y -
      fderiv ℝ (fun w : V2 => facetE s (δ, w)) u0 Δu| ≤
      CT * ((|s - sevenThreshold| + |δ| + ‖u0‖ + ‖Δu‖) * ‖Δu‖ ^ 2
        + (‖u0‖ + ‖Δu‖) ^ 3 * ‖Δu‖) := by
    simpa [hp_arg, hy_arg] using hTapp
  have hTerr : |facetE s p - facetE s y -
      fderiv ℝ (fun w : V2 => facetE s (δ, w)) u0 Δu|
      ≤ CT * ((Rρ + 1 + Cw + CΔ) * CΔ ^ 2) * κ * δ ^ 2 * ‖q‖
        + CT * ((Cw + CΔ) ^ 3 * CΔ) * δ ^ 3 * ‖q‖ := by
    refine le_trans hTapp' ?_
    have hS1 : |s - sevenThreshold| + |δ| + ‖u0‖ + ‖Δu‖ ≤ (Rρ + 1 + Cw + CΔ) * δ := by
      have h1 : |δ| = δ := abs_of_pos hδ
      have h2 : |s - sevenThreshold| ≤ Rρ * δ := hs_abs
      have h3 : ‖Δu‖ ≤ CΔ * ‖q‖ := hΔu_bound
      have h4 : ‖q‖ ≤ δ := hq_le_δ
      have h3' : CΔ * ‖q‖ ≤ CΔ * δ := mul_le_mul_of_nonneg_left h4 hCΔpos.le
      have h5 : ‖u0‖ ≤ Cw * δ := hu0norm
      linarith [h1, h2, h3, h3', h5]
    have hΔu2 : ‖Δu‖ ^ 2 ≤ CΔ ^ 2 * ‖q‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg Δu) hΔu_bound 2
      calc ‖Δu‖ ^ 2 ≤ (CΔ * ‖q‖) ^ 2 := hsq
        _ = CΔ ^ 2 * ‖q‖ ^ 2 := by ring
    have hq2' : ‖q‖ ^ 2 ≤ κ * δ * ‖q‖ := by
      have h := mul_le_mul_of_nonneg_right hqnorm (norm_nonneg q)
      calc ‖q‖ ^ 2 = ‖q‖ * ‖q‖ := sq ‖q‖
        _ ≤ (κ * δ) * ‖q‖ := h
    have hterm1 : (|s - sevenThreshold| + |δ| + ‖u0‖ + ‖Δu‖) * ‖Δu‖ ^ 2
        ≤ (Rρ + 1 + Cw + CΔ) * CΔ ^ 2 * κ * δ ^ 2 * ‖q‖ := by
      have ha : (|s - sevenThreshold| + |δ| + ‖u0‖ + ‖Δu‖) * ‖Δu‖ ^ 2
          ≤ ((Rρ + 1 + Cw + CΔ) * δ) * (CΔ ^ 2 * ‖q‖ ^ 2) :=
        mul_le_mul hS1 hΔu2 (sq_nonneg ‖Δu‖) (by positivity)
      have hb : ((Rρ + 1 + Cw + CΔ) * δ) * (CΔ ^ 2 * ‖q‖ ^ 2)
          = ((Rρ + 1 + Cw + CΔ) * CΔ ^ 2) * (δ * ‖q‖ ^ 2) := by ring
      have hc : δ * ‖q‖ ^ 2 ≤ δ * (κ * δ * ‖q‖) :=
        mul_le_mul_of_nonneg_left hq2' hδ.le
      have hd : ((Rρ + 1 + Cw + CΔ) * CΔ ^ 2) * (δ * (κ * δ * ‖q‖))
          = (Rρ + 1 + Cw + CΔ) * CΔ ^ 2 * κ * δ ^ 2 * ‖q‖ := by ring
      calc (|s - sevenThreshold| + |δ| + ‖u0‖ + ‖Δu‖) * ‖Δu‖ ^ 2
          ≤ ((Rρ + 1 + Cw + CΔ) * CΔ ^ 2) * (δ * ‖q‖ ^ 2) := by linarith [ha, hb]
        _ ≤ ((Rρ + 1 + Cw + CΔ) * CΔ ^ 2) * (δ * (κ * δ * ‖q‖)) :=
            mul_le_mul_of_nonneg_left hc (by positivity)
        _ = (Rρ + 1 + Cw + CΔ) * CΔ ^ 2 * κ * δ ^ 2 * ‖q‖ := hd
    have hterm2 : (‖u0‖ + ‖Δu‖) ^ 3 * ‖Δu‖
        ≤ (Cw + CΔ) ^ 3 * CΔ * δ ^ 3 * ‖q‖ := by
      have hS2 : ‖u0‖ + ‖Δu‖ ≤ (Cw + CΔ) * δ := by
        have h3 := hΔu_bound; have h4 := hq_le_δ; have h5 := hu0norm
        have h3' : CΔ * ‖q‖ ≤ CΔ * δ := mul_le_mul_of_nonneg_left h4 hCΔpos.le
        linarith [h3, h3', h5]
      have hcube : (‖u0‖ + ‖Δu‖) ^ 3 ≤ ((Cw + CΔ) * δ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hS2 3
      have h1 := mul_le_mul hcube hΔu_bound (norm_nonneg Δu) (by positivity)
      have h2 : ((Cw + CΔ) * δ) ^ 3 * (CΔ * ‖q‖) =
          (Cw + CΔ) ^ 3 * CΔ * δ ^ 3 * ‖q‖ := by ring
      linarith [h1, h2]
    have hsum := add_le_add (mul_le_mul_of_nonneg_left hterm1 hCT.le)
      (mul_le_mul_of_nonneg_left hterm2 hCT.le)
    have hrhs : CT * ((Rρ + 1 + Cw + CΔ) * CΔ ^ 2 * κ * δ ^ 2 * ‖q‖)
        + CT * ((Cw + CΔ) ^ 3 * CΔ * δ ^ 3 * ‖q‖)
        = CT * ((Rρ + 1 + Cw + CΔ) * CΔ ^ 2) * κ * δ ^ 2 * ‖q‖
          + CT * ((Cw + CΔ) ^ 3 * CΔ) * δ ^ 3 * ‖q‖ := by ring
    linarith [hsum, hrhs]
  have hE1_le : CT * ((Rρ + 1 + Cw + CΔ) * CΔ ^ 2) ≤ Cerr := by
    dsimp [Cerr]
    have h2 : 0 ≤ CT * ((Cw + CΔ) ^ 3 * CΔ) := by positivity
    have h3 : 0 ≤ 2 * Cg * ME := by positivity
    linarith
  have hE2_le : CT * ((Cw + CΔ) ^ 3 * CΔ) + 2 * Cg * ME ≤ Cerr := by
    dsimp [Cerr]
    have h1 : 0 ≤ CT * ((Rρ + 1 + Cw + CΔ) * CΔ ^ 2) := by positivity
    linarith
  have hCerrκ : Cerr * κ ≤ c / (8 * D) := by
    have := mul_le_mul_of_nonneg_left hκle hCerrpos.le
    have heq : Cerr * (c / (8 * D * Cerr)) = c / (8 * D) := by
      field_simp [hCerrpos.ne', hDpos.ne']
    linarith [this]
  have hCerrδ : Cerr * δ ≤ c / (8 * D) := by
    have := mul_lt_mul_of_pos_left hδCerrSmall hCerrpos
    have heq : Cerr * (c / (8 * D * Cerr)) = c / (8 * D) := by
      field_simp [hCerrpos.ne', hDpos.ne']
    linarith [this]
  have hTotalErr : CT * ((Rρ + 1 + Cw + CΔ) * CΔ ^ 2) * κ * δ ^ 2 * ‖q‖
      + CT * ((Cw + CΔ) ^ 3 * CΔ) * δ ^ 3 * ‖q‖
      + 2 * Cg * ME * δ ^ 3 * ‖q‖ ≤ c / (4 * D) * δ ^ 2 * ‖q‖ := by
    have hqnn := norm_nonneg q
    have h1 : CT * ((Rρ + 1 + Cw + CΔ) * CΔ ^ 2) * κ * δ ^ 2 * ‖q‖
        ≤ (Cerr * κ) * (δ ^ 2 * ‖q‖) := by
      have hnn : 0 ≤ κ * (δ ^ 2 * ‖q‖) := by positivity
      have h := mul_le_mul_of_nonneg_right hE1_le hnn
      calc CT * ((Rρ + 1 + Cw + CΔ) * CΔ ^ 2) * κ * δ ^ 2 * ‖q‖
          = (CT * ((Rρ + 1 + Cw + CΔ) * CΔ ^ 2)) * (κ * (δ ^ 2 * ‖q‖)) := by ring
        _ ≤ Cerr * (κ * (δ ^ 2 * ‖q‖)) := h
        _ = (Cerr * κ) * (δ ^ 2 * ‖q‖) := by ring
    have h23 : CT * ((Cw + CΔ) ^ 3 * CΔ) * δ ^ 3 * ‖q‖
        + 2 * Cg * ME * δ ^ 3 * ‖q‖ ≤ (Cerr * δ) * (δ ^ 2 * ‖q‖) := by
      have hrew : CT * ((Cw + CΔ) ^ 3 * CΔ) * δ ^ 3 * ‖q‖
          + 2 * Cg * ME * δ ^ 3 * ‖q‖
          = (CT * ((Cw + CΔ) ^ 3 * CΔ) + 2 * Cg * ME) * (δ * (δ ^ 2 * ‖q‖)) := by ring
      rw [hrew]
      have hnn : 0 ≤ δ * (δ ^ 2 * ‖q‖) := by positivity
      calc (CT * ((Cw + CΔ) ^ 3 * CΔ) + 2 * Cg * ME) * (δ * (δ ^ 2 * ‖q‖))
          ≤ Cerr * (δ * (δ ^ 2 * ‖q‖)) := mul_le_mul_of_nonneg_right hE2_le hnn
        _ = (Cerr * δ) * (δ ^ 2 * ‖q‖) := by ring
    have hsum := add_le_add h1 h23
    have hcoef : Cerr * κ + Cerr * δ ≤ c / (4 * D) := by
      have h := hCerrκ; have h' := hCerrδ
      have heq : c / (8 * D) + c / (8 * D) = c / (4 * D) := by field_simp; ring
      linarith [h, h', heq]
    have hmul := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ δ ^ 2 * ‖q‖)
    have hrhs : (Cerr * κ) * (δ ^ 2 * ‖q‖) + (Cerr * δ) * (δ ^ 2 * ‖q‖)
        = (Cerr * κ + Cerr * δ) * (δ ^ 2 * ‖q‖) := by ring
    have hrew2 : c / (4 * D) * (δ ^ 2 * ‖q‖) = c / (4 * D) * δ ^ 2 * ‖q‖ := by ring
    linarith [hsum, hmul, hrhs, hrew2]
  have hdiff_lower : (c / (2 * D)) * δ ^ 2 * ‖q‖ ≤ facetE s p - facetE s y := by
    have hTneg := neg_abs_le (facetE s p - facetE s y -
      fderiv ℝ (fun w : V2 => facetE s (δ, w)) u0 Δu)
    have h1 : -(CT * ((Rρ + 1 + Cw + CΔ) * CΔ ^ 2) * κ * δ ^ 2 * ‖q‖
        + CT * ((Cw + CΔ) ^ 3 * CΔ) * δ ^ 3 * ‖q‖) ≤
        facetE s p - facetE s y - fderiv ℝ (fun w : V2 => facetE s (δ, w)) u0 Δu := by
      linarith [hTerr, hTneg]
    have h2 := add_le_add h1 hG_lower
    have hEq : (facetE s p - facetE s y - fderiv ℝ (fun w : V2 => facetE s (δ, w)) u0 Δu)
        + fderiv ℝ (fun w : V2 => facetE s (δ, w)) u0 Δu = facetE s p - facetE s y := by ring
    rw [hEq] at h2
    have h3 : -(CT * ((Rρ + 1 + Cw + CΔ) * CΔ ^ 2) * κ * δ ^ 2 * ‖q‖
        + CT * ((Cw + CΔ) ^ 3 * CΔ) * δ ^ 3 * ‖q‖)
        + ((c / D) * δ ^ 2 * ‖q‖ - 2 * Cg * ME * δ ^ 3 * ‖q‖)
        = (c / D) * δ ^ 2 * ‖q‖ -
          (CT * ((Rρ + 1 + Cw + CΔ) * CΔ ^ 2) * κ * δ ^ 2 * ‖q‖
            + CT * ((Cw + CΔ) ^ 3 * CΔ) * δ ^ 3 * ‖q‖
            + 2 * Cg * ME * δ ^ 3 * ‖q‖) := by ring
    have h2' : (c / D) * δ ^ 2 * ‖q‖ -
          (CT * ((Rρ + 1 + Cw + CΔ) * CΔ ^ 2) * κ * δ ^ 2 * ‖q‖
            + CT * ((Cw + CΔ) ^ 3 * CΔ) * δ ^ 3 * ‖q‖
            + 2 * Cg * ME * δ ^ 3 * ‖q‖) ≤ facetE s p - facetE s y := by
      linarith [h2, h3]
    have hstep : c / (2 * D) * δ ^ 2 * ‖q‖ + c / (4 * D) * δ ^ 2 * ‖q‖ ≤
        c / D * δ ^ 2 * ‖q‖ := by
      have hcoef : c / (2 * D) + c / (4 * D) ≤ c / D := by
        have hrew : c / (2 * D) + c / (4 * D) = 3 * c / (4 * D) := by field_simp; ring
        rw [hrew]
        have hpos : 0 ≤ c / (4 * D) := by positivity
        have h2 : 3 * c / (4 * D) = c / D - c / (4 * D) := by field_simp; ring
        rw [h2]
        linarith
      have hX := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ δ ^ 2 * ‖q‖)
      have e : (c / (2 * D) + c / (4 * D)) * (δ ^ 2 * ‖q‖) =
          c / (2 * D) * δ ^ 2 * ‖q‖ + c / (4 * D) * δ ^ 2 * ‖q‖ := by ring
      have e2 : c / D * (δ ^ 2 * ‖q‖) = c / D * δ ^ 2 * ‖q‖ := by ring
      linarith [hX, e, e2]
    linarith [h2', hstep, hTotalErr]
  change facetEnergy s (rootParam δ) + (c / (2 * D)) * δ ^ 2 * ‖q‖ ≤
    facetEnergy s (Sphere.Proofs.M528Work.M3Inv.slackPt δ q)
  calc facetEnergy s (rootParam δ) + (c / (2 * D)) * δ ^ 2 * ‖q‖
      = facetE s y + (c / (2 * D)) * δ ^ 2 * ‖q‖ := by
        rw [facetE_eq_facetEnergy]
    _ ≤ facetE s p := by linarith
    _ = facetEnergy s (Sphere.Proofs.M528Work.M3Inv.slackPt δ q) := by
        rw [facetE_eq_facetEnergy]

end Sphere.Proofs.M528Work.M6V
