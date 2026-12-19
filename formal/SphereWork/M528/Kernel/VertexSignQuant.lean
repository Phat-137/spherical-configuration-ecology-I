import SphereWork.M528.M3Win.VertexPlusSign
import SphereWork.M528.M3Win.VertexSigns
import SphereWork.M528.M529reuse.ContactV.Final
import SphereWork.M528.M2Analytic
import SphereWork.M528.M2V.ComposeBound
import SphereWork.M528.M2V.PlaneRemainder

/-!
# Quantitative uniform first-variation signs at the mirror vertex

The uniform negativity of `firstVar (softExp s) (vertexZ δ) (cvel (vCurvePlus δ))`
on the critical window is upgraded from a strict sign to an explicit quadratic
rate `≤ -c δ²`, using the scaled sequence limit from `M3Win.VertexPlusSign`.
-/

set_option maxHeartbeats 1600000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set Finset

namespace Sphere.Proofs.M528Work.Kernel

open Sphere Sphere.Tasks
open Sphere.Work.M529
open Sphere.Proofs.M529Work.Geo Sphere.Proofs.M529Work.M3
open Sphere.Proofs.M528Work.M3Win

/-- Quantitative plus-curve first-variation negativity on the critical window. -/
theorem firstVar_vertex_plus_window_quant
    (hM523 : M523) (hM524 : M524) {ρL ρU : ℝ} (hρle : ρL ≤ ρU)
    (hρU : ρU ≤ Sphere.Proofs.M528Work.sevenRho0 hM523 hM524 + 1) :
    ∃ c > 0, ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 → ∀ ρ ∈ Set.Icc ρL ρU,
      firstVar (softExp (sevenThreshold + ρ * δ)) (vertexZ δ)
        (cvel (vCurvePlus δ)) ≤ -c * δ ^ 2 := by
  let L : ℝ := sevenL
  let As : ℝ := Sphere.Proofs.M528Work.sevenAs
  let B0 : ℝ := sevenCoef 3 sevenThreshold codeM
  let K0 : ℝ := Sphere.Proofs.M528Work.sevenK
  have hLpos : 0 < L := by
    dsimp [L]
    have := Sphere.Proofs.M528Work.M3.sevenL_ge_one
    linarith
  have hAspos : 0 < As := by
    dsimp [As]
    exact Sphere.Proofs.M528Work.sevenAs_pos hM523
  have hBpos : 0 < B0 := by
    dsimp [B0]
    have := Sphere.Proofs.M528Work.M3.sevenCoef3_ge_nine hM523
    linarith
  have hkey : 2 * As < L * B0 := by
    dsimp [As, L, B0]
    exact Sphere.Proofs.M528Work.M3.two_sevenAs_lt_sevenL_B0 hM523
  have hspec := Sphere.Proofs.M528Work.sevenRho0_spec hM523 hM524
  have hrho0 : Sphere.Proofs.M528Work.sevenRho0 hM523 hM524 =
      -(sevenXi sevenThreshold) / As := by
    dsimp [As]; rfl
  have hrho0' : K0 + Sphere.Proofs.M528Work.sevenRho0 hM523 hM524 * As = L * B0 := by
    have hdef : sevenXi sevenThreshold = K0 - L * B0 := rfl
    have h := hspec
    rw [hdef] at h
    dsimp [K0, L, B0, As] at h ⊢
    have hAsne : Sphere.Proofs.M528Work.sevenAs ≠ 0 := hAspos.ne'
    field_simp [hAsne] at h ⊢
    linarith
  let c0 : ℝ := L * (L * B0 - 2 * As)
  have hc0pos : 0 < c0 := by
    dsimp [c0]
    exact mul_pos hLpos (by linarith)
  refine ⟨c0 / 2, half_pos hc0pos, ?_⟩
  by_contra hcon
  push_neg at hcon
  -- extract a counterexample sequence
  have hfreq : ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 / ((n : ℝ) + 1) ∧
      ∃ ρ ∈ Set.Icc ρL ρU,
        -(c0 / 2) * δ ^ 2 <
          firstVar (softExp (sevenThreshold + ρ * δ)) (vertexZ δ)
            (cvel (vCurvePlus δ)) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨δ, hδpos, hδlt, hρ⟩ := hcon (1 / ((n : ℝ) + 1)) hpos
    exact ⟨δ, hδpos, hδlt, hρ⟩
  choose δs hδpos hδlt hρex using hfreq
  choose ρs hρmem hgt using hρex
  have hδlim : Tendsto δs atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => hδpos n⟩
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact squeeze_zero (fun n => (hδpos n).le) (fun n => (hδlt n).le) h0
  obtain ⟨ρ, hρI, φ, hφ, hρlim⟩ := isCompact_Icc.tendsto_subseq hρmem
  have hδlim' : Tendsto (fun n => δs (φ n)) atTop (𝓝[>] (0 : ℝ)) :=
    hδlim.comp hφ.tendsto_atTop
  have hseq := firstVar_plus_scaled_seq hM523 (ρ := ρ) (rs := fun n => ρs (φ n))
    (δs := fun n => δs (φ n)) hρlim hδlim'
  -- evaluate the limit
  have hlim_neg : L * (2 * (K0 + ρ * As) - 3 * L * B0) ≤ -c0 := by
    have hρle0 : ρ ≤ Sphere.Proofs.M528Work.sevenRho0 hM523 hM524 + 1 :=
      le_trans hρI.2 hρU
    have hlin : 2 * (K0 + ρ * As) - 3 * L * B0 =
        2 * (ρ - Sphere.Proofs.M528Work.sevenRho0 hM523 hM524) * As - L * B0 := by
      have := hrho0'
      dsimp [K0, L, B0, As] at this ⊢
      nlinarith [this]
    rw [hlin]
    have h1 : (ρ - Sphere.Proofs.M528Work.sevenRho0 hM523 hM524) ≤ 1 := by linarith
    have h2 : 2 * (ρ - Sphere.Proofs.M528Work.sevenRho0 hM523 hM524) * As ≤ 2 * As := by
      nlinarith [hAspos, h1]
    have h3 : 2 * (ρ - Sphere.Proofs.M528Work.sevenRho0 hM523 hM524) * As - L * B0 ≤
        2 * As - L * B0 := by linarith
    have h4 : L * (2 * (ρ - Sphere.Proofs.M528Work.sevenRho0 hM523 hM524) * As - L * B0) ≤
        L * (2 * As - L * B0) := mul_le_mul_of_nonneg_left h3 hLpos.le
    have h5 : L * (2 * As - L * B0) = -c0 := by dsimp [c0]; ring
    rw [h5] at h4
    exact h4
  have hgt_all : ∀ n : ℕ,
      -(c0 / 2) <
        firstVar (softExp (sevenThreshold + ρs (φ n) * δs (φ n))) (vertexZ (δs (φ n)))
          (cvel (vCurvePlus (δs (φ n)))) / (δs (φ n)) ^ 2 := by
    intro n
    have hn := hgt (φ n)
    have hδp : 0 < δs (φ n) := hδpos (φ n)
    rw [lt_div_iff₀ (pow_pos hδp 2)]
    nlinarith [hn]
  have hlimge : -(c0 / 2) ≤ L * (2 * (K0 + ρ * As) - 3 * L * B0) :=
    ge_of_tendsto hseq (Eventually.of_forall fun n => le_of_lt (hgt_all n))
  linarith

end Sphere.Proofs.M528Work.Kernel

/-! ### Uniform analyticity of the facet energy -/

namespace Sphere.Proofs.M528Work.Kernel

open Sphere Sphere.Tasks
open Sphere.Work.M529
open Sphere.Proofs.M529Work.Geo Sphere.Proofs.M529Work.M3
open Sphere.Proofs.M528Work.M3Win
open Sphere.Proofs.M528Work.M2V

/-- Joint analyticity of `facetEnergy` on a uniform ball around `(s7, 0)`. -/
lemma facetEnergy_joint_analytic_uniform (hM523 : M523) :
    ∃ r > 0, ∀ s : ℝ, ∀ p : Facet, |s - sevenThreshold| < r → ‖p‖ < r →
      AnalyticAt ℝ (fun q : ℝ × Facet => facetEnergy q.1 q.2) (s, p) := by
  have hs7 : sevenThreshold ≠ 0 := (sevenThreshold_pos hM523).ne'
  obtain ⟨rQ, hrQ, hQ⟩ := Metric.eventually_nhds_iff_ball.mp
    (Sphere.Proofs.M528Work.reducedEnergy_analytic_joint
      (s0 := sevenThreshold) (m := codeM) hs7 codeM_pos codeM_quarter).eventually_analyticAt
  let M : (ℝ × Facet) →L[ℝ] Q3 :=
    { toFun := fun q => (q.1, (q.2.1, planeCoordCLM q.2.2))
      map_add' := by
        intro a b
        apply Prod.ext
        · simp
        · apply Prod.ext
          · simp
          · simp [map_add]
      map_smul' := by
        intro c a
        apply Prod.ext
        · simp
        · apply Prod.ext
          · simp
          · simp [map_smul] }
  let p0 : Q3 := (0, (codeM, (0 : Vec 3)))
  let r : ℝ := rQ / 8
  have hrpos : 0 < r := by dsimp [r]; positivity
  refine ⟨r, hrpos, fun s p hs hp => ?_⟩
  have hdist : ‖p0 + M (s, p) - (sevenThreshold, (codeM, (0 : Vec 3)))‖ < rQ := by
    have hp0M : p0 + M (s, p) =
        (s, (codeM + p.1, planeCoordCLM p.2)) := by
      apply Prod.ext
      · simp [p0, M]
      · apply Prod.ext <;> simp [p0, M]
    have hdiff : p0 + M (s, p) - (sevenThreshold, (codeM, (0 : Vec 3))) =
        (s - sevenThreshold, (p.1, planeCoordCLM p.2)) := by
      rw [hp0M]
      apply Prod.ext
      · simp
      · apply Prod.ext <;> simp
    rw [hdiff, Prod.norm_def, Prod.norm_def]
    have h1 : |s - sevenThreshold| < rQ := by
      have : r < rQ := by dsimp [r]; linarith [hrQ]
      linarith
    have h2 : |p.1| < rQ := by
      have hp1 : |p.1| ≤ ‖p‖ := by
        have h1 : ‖p.1‖ ≤ ‖p‖ := by
          rw [Prod.norm_def]
          exact le_max_left _ _
        simpa [Real.norm_eq_abs] using h1
      have : r < rQ := by dsimp [r]; linarith [hrQ]
      linarith
    have h3 : ‖planeCoordCLM p.2‖ < rQ := by
      have hcle := norm_planeCoordCLM_apply p.2
      have hp2 : ‖p.2‖ ≤ ‖p‖ := by
        rw [Prod.norm_def]
        exact le_max_right _ _
      have hr2 : 2 * r < rQ := by dsimp [r]; linarith
      nlinarith [hcle, hp2, hp, hr2]
    exact max_lt h1 (max_lt h2 h3)
  have hqmem : p0 + M (s, p) ∈ Metric.ball (sevenThreshold, (codeM, (0 : Vec 3))) rQ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hdist
  have hAn := analyticAt_comp_affine (x := (s, p)) (p0 := p0) (L := M)
    (hQ (p0 + M (s, p)) hqmem)
  have hfun : (fun q : ℝ × Facet => facetEnergy q.1 q.2) =
      (fun q : Q3 => Sphere.Proofs.M526Work.reducedEnergy q.1 (q.2.1, q.2.2)) ∘
        (fun u : ℝ × Facet => p0 + M u) := by
    funext q
    rcases q with ⟨s', ⟨δ, x, y⟩⟩
    rw [Function.comp_apply]
    have hpt : Sphere.Proofs.M529Work.Geo.facetPoint x y =
        Sphere.Proofs.M527Work.facetPoint x y := by
      funext i; fin_cases i <;> rfl
    have h1 : facetEnergy s' (δ, (x, y)) =
        Sphere.Proofs.M526Work.reducedEnergy s' (codeM + δ,
          Sphere.Proofs.M527Work.facetPoint x y) := by
      change Sphere.Proofs.M529Work.Geo.reducedEnergy s'
        (Sphere.Proofs.M529Work.Geo.liftBase (δ, (x, y))) = _
      rw [Sphere.Proofs.M529Work.Geo.liftBase_apply,
        Sphere.Proofs.M529Work.Geo.facetLift_apply, hpt]
      rfl
    have h2 : p0 + M (s', (δ, (x, y))) =
        (s', (codeM + δ, Sphere.Proofs.M527Work.facetPoint x y)) := by
      have hpt' : planeCoordCLM (x, y) = Sphere.Proofs.M527Work.facetPoint x y := by
        rw [planeCoordCLM_apply]
      simp [p0, M, hpt']
    rw [h2, h1]
  rw [hfun]
  exact hAn

/-- Quantitative gradient signs at the true vertex `rootParam δ` on the window. -/
theorem gapDX_gapDY_quant (hM523 : M523) (hM524 : M524) {ρL ρU : ℝ}
    (hρle : ρL ≤ ρU) (hρU : ρU ≤ Sphere.Proofs.M528Work.sevenRho0 hM523 hM524 + 1) :
    ∃ c > 0, ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 → ∀ ρ ∈ Set.Icc ρL ρU,
      0 < sevenThreshold + ρ * δ →
      gapDX (sevenThreshold + ρ * δ) (rootParam δ) ≤ -c * δ ^ 2 ∧
      gapDY (sevenThreshold + ρ * δ) (rootParam δ) ≤ -c * δ ^ 2 := by
  obtain ⟨c, hcpos, δp, hδp0, hp⟩ := firstVar_vertex_plus_window_quant hM523 hM524 hρle hρU
  obtain ⟨δm, hδm0, hm⟩ := firstVar_vertex_minus_window (hM523 := hM523) (ρL := ρL) (ρU := ρU)
  obtain ⟨rA, hrA, hA⟩ := facetEnergy_joint_analytic_uniform hM523
  obtain ⟨rj, hrj, hsym_all⟩ := Sphere.Proofs.M528Work.M3Win.eventually_nhdsGT_iff_exists.mp
    (rootParam_symmetric.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
  obtain ⟨rdep, hrdep, hdep_all⟩ := Sphere.Proofs.M528Work.M3Win.eventually_nhdsGT_iff_exists.mp
    (Filter.eventually_all.mpr (fun i : Fin 3 =>
      Sphere.Proofs.M529Work.M2Types.eventually_vertex_depth_bounds i
        (w := vertexWidth) vertexWidth_lim))
  have hroot_ball : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖rootParam δ‖ < rA := by
    have h : ∀ᶠ δ in 𝓝 (0 : ℝ), rootParam δ ∈ Metric.ball (0 : Facet) rA :=
      rootParam_lim.eventually (Metric.ball_mem_nhds (0 : Facet) hrA)
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with δ hδ
    simpa [Metric.mem_ball, dist_eq_norm] using hδ
  obtain ⟨rball, hrball, hball_all⟩ := Sphere.Proofs.M528Work.M3Win.eventually_nhdsGT_iff_exists.mp hroot_ball
  have hq : 0 < 1 / 4 - codeM := by linarith [Sphere.Proofs.M526Work.codeM_quarter]
  obtain ⟨rq, hrq, hq_all⟩ := Sphere.Proofs.M528Work.M3Win.eventually_nhdsGT_iff_exists.mp
    (nhdsWithin_le_nhds (Iio_mem_nhds hq))
  have hs7pos : 0 < sevenThreshold := sevenThreshold_pos hM523
  let Mρ : ℝ := max |ρL| |ρU| + 1
  have hMρpos : 0 < Mρ := by dsimp [Mρ]; positivity
  let δA1 : ℝ := rA / (Mρ + 1)
  have hδA1pos : 0 < δA1 := div_pos hrA (by linarith [hMρpos])
  let δ0 : ℝ := min (min (min (min δp δm) (min (min rA δA1) (min rball (min rj rdep)))) rq)
    (min (sevenThreshold / (2 * Mρ)) 1)
  have hδ0pos : 0 < δ0 := by
    refine lt_min (lt_min (lt_min (lt_min hδp0 hδm0)
      (lt_min (lt_min hrA hδA1pos) (lt_min hrball (lt_min hrj hrdep)))) hrq)
      (lt_min (div_pos hs7pos (by positivity)) zero_lt_one)
  refine ⟨c / 2, half_pos hcpos, δ0, hδ0pos, fun δ hδ hδlt ρ hρ hsρ => ?_⟩
  simp only [δ0, lt_min_iff] at hδlt
  rcases hδlt with ⟨⟨⟨⟨hδp, hδm⟩, ⟨⟨hδA, hδA1⟩, ⟨hδball, ⟨hδj, hδdep⟩⟩⟩⟩, hδq⟩, ⟨hδth, hδ1⟩⟩
  have hρabs : |ρ| ≤ Mρ := by
    have h1 : |ρ| ≤ max |ρL| |ρU| := by
      rw [abs_le]; constructor
      · have := neg_abs_le ρL; have hle := le_max_left |ρL| |ρU|; have := hρ.1; linarith
      · have := le_abs_self ρU; have hle := le_max_right |ρL| |ρU|; have := hρ.2; linarith
    dsimp [Mρ]; linarith
  have hsdiff : |ρ * δ| < rA := by
    rw [abs_mul, abs_of_pos hδ]
    have h1 : |ρ| * δ ≤ Mρ * δ := mul_le_mul_of_nonneg_right hρabs hδ.le
    have h2 : Mρ * δ < rA := by
      have hlt : δ < rA / (Mρ + 1) := hδA1
      rw [lt_div_iff₀ (by positivity : 0 < Mρ + 1)] at hlt
      have hM1 : 0 < Mρ + 1 := by linarith [hMρpos]
      nlinarith [hMρpos, hδ, hlt]
    nlinarith
  have hsd : |(sevenThreshold + ρ * δ) - sevenThreshold| < rA := by
    have : (sevenThreshold + ρ * δ) - sevenThreshold = ρ * δ := by ring
    rw [this]; exact hsdiff
  have hMlt : codeM + δ < 1 / 4 := by
    have := hq_all δ hδ hδq
    linarith
  have hsymδ := hsym_all δ hδ hδj
  have hdepδ := hdep_all δ hδ hδdep
  have hrootnorm : ‖rootParam δ‖ < rA := hball_all δ hδ hδball
  set s : ℝ := sevenThreshold + ρ * δ
  have hs0 : 0 < s := hsρ
  -- differentiability of facetEnergy s at rootParam δ
  have hAn := hA s (rootParam δ) hsd hrootnorm
  have hfd : DifferentiableAt ℝ (facetEnergy s) (rootParam δ) := by
    have hj := hAn.differentiableAt
    exact hj.comp (rootParam δ) ((differentiableAt_const s).prodMk differentiableAt_id)
  -- equality of the plus-curve derivative with gapDX + gapDY
  have hplus_eq : firstVar (softExp s) (vertexZ δ) (cvel (vCurvePlus δ)) =
      gapDX s (rootParam δ) + gapDY s (rootParam δ) := by
    have hE : ∀ t : ℝ, Energy (dot (softExp s)) (vCurvePlus δ t) =
        facetEnergy s (rootParam δ + t • plusDir) := by
      intro t
      have hroot : rootParam δ = (δ, (vertexWidth δ, vertexWidth δ)) := hsymδ
      let w := vertexWidth δ
      have hpt : rootParam δ + t • plusDir = (δ, (w + t, w + t)) := by
        rw [hroot]
        apply Prod.ext
        · simp [plusDir]
        · apply Prod.ext <;> simp [plusDir, w] <;> ring
      rw [hpt, facetEnergy_eq_gap_local]
      have harg : vCurvePlus δ t = gapPoints (codeM + δ) (facetPoint (w + t) (w + t)) := by
        unfold vCurvePlus
        congr 1
        rw [show vertexGaps δ = facetPoint w w from rfl, facetPoint_plus_line]
      rw [harg]
    have hcomp : ∀ i : Fin 7,
        HasDerivAt (fun t : ℝ => vCurvePlus δ t i) (cvel (vCurvePlus δ) i) 0 := by
      intro i
      change HasDerivAt
        (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • gapDirPlus) i)
        (cvel (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • gapDirPlus)) i) 0
      exact vCurve_component_hasDerivAt δ hδ hMlt hdepδ gapDirPlus i
    have hderE := hasDerivAt_energy_curve_of_hasDerivAt hs0 hcomp
    have hXeq : vCurvePlus δ 0 = vertexZ δ := by
      unfold vCurvePlus
      rw [zero_smul, add_zero]
      exact (vertexZ_eq_gapPoints δ).symm
    have hderE' : HasDerivAt (fun t : ℝ => Energy (dot (softExp s)) (vCurvePlus δ t))
        (firstVar (softExp s) (vertexZ δ) (cvel (vCurvePlus δ))) 0 := by
      simpa [hXeq] using hderE
    have hderF : HasDerivAt (fun t : ℝ => facetEnergy s (rootParam δ + t • plusDir))
        (fderiv ℝ (facetEnergy s) (rootParam δ) plusDir) 0 :=
      facet_affine_line_deriv hfd plusDir
    have hderF' : HasDerivAt (fun t : ℝ => Energy (dot (softExp s)) (vCurvePlus δ t))
        (fderiv ℝ (facetEnergy s) (rootParam δ) plusDir) 0 :=
      hderF.congr_of_eventuallyEq (Eventually.of_forall fun t => hE t)
    have huniq := hderE'.unique hderF'
    rw [fderiv_facet_plus] at huniq
    exact huniq
  -- equality of the minus-curve derivative with gapDX - gapDY
  have hminus_eq : firstVar (softExp s) (vertexZ δ) (cvel (vCurveMinus δ)) =
      gapDX s (rootParam δ) - gapDY s (rootParam δ) := by
    have hE : ∀ t : ℝ, Energy (dot (softExp s)) (vCurveMinus δ t) =
        facetEnergy s (rootParam δ + t • minusDir) := by
      intro t
      have hroot : rootParam δ = (δ, (vertexWidth δ, vertexWidth δ)) := hsymδ
      let w := vertexWidth δ
      have hpt : rootParam δ + t • minusDir = (δ, (w + t, w - t)) := by
        rw [hroot]
        apply Prod.ext
        · simp [minusDir]
        · apply Prod.ext <;> simp [minusDir, w] <;> ring
      rw [hpt, facetEnergy_eq_gap_local]
      have harg : vCurveMinus δ t = gapPoints (codeM + δ) (facetPoint (w + t) (w - t)) := by
        unfold vCurveMinus
        congr 1
        rw [show vertexGaps δ = facetPoint w w from rfl, facetPoint_minus_line]
      rw [harg]
    have hcomp : ∀ i : Fin 7,
        HasDerivAt (fun t : ℝ => vCurveMinus δ t i) (cvel (vCurveMinus δ) i) 0 := by
      intro i
      change HasDerivAt
        (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • gapDirMinus) i)
        (cvel (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • gapDirMinus)) i) 0
      exact vCurve_component_hasDerivAt δ hδ hMlt hdepδ gapDirMinus i
    have hderE := hasDerivAt_energy_curve_of_hasDerivAt hs0 hcomp
    have hXeq : vCurveMinus δ 0 = vertexZ δ := by
      unfold vCurveMinus
      rw [zero_smul, add_zero]
      exact (vertexZ_eq_gapPoints δ).symm
    have hderE' : HasDerivAt (fun t : ℝ => Energy (dot (softExp s)) (vCurveMinus δ t))
        (firstVar (softExp s) (vertexZ δ) (cvel (vCurveMinus δ))) 0 := by
      simpa [hXeq] using hderE
    have hderF : HasDerivAt (fun t : ℝ => facetEnergy s (rootParam δ + t • minusDir))
        (fderiv ℝ (facetEnergy s) (rootParam δ) minusDir) 0 :=
      facet_affine_line_deriv hfd minusDir
    have hderF' : HasDerivAt (fun t : ℝ => Energy (dot (softExp s)) (vCurveMinus δ t))
        (fderiv ℝ (facetEnergy s) (rootParam δ) minusDir) 0 :=
      hderF.congr_of_eventuallyEq (Eventually.of_forall fun t => hE t)
    have huniq := hderE'.unique hderF'
    rw [fderiv_facet_minus] at huniq
    exact huniq
  have hplus := hp δ hδ hδp ρ hρ
  have hminus := hm δ hδ hδm ρ hρ
  have hsum : gapDX s (rootParam δ) + gapDY s (rootParam δ) ≤ -c * δ ^ 2 := by
    rw [← hplus_eq]; exact hplus
  have hdif : gapDX s (rootParam δ) - gapDY s (rootParam δ) = 0 := by
    rw [← hminus_eq]; exact hminus
  have hDX_eq : gapDX s (rootParam δ) = gapDY s (rootParam δ) := by linarith
  have hbound : 2 * gapDX s (rootParam δ) ≤ -c * δ ^ 2 := by linarith
  refine ⟨?_, ?_⟩
  · nlinarith
  · rw [← hDX_eq]; nlinarith

end Sphere.Proofs.M528Work.Kernel
