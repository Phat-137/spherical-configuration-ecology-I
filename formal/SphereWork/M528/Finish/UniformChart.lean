import SphereWork.M528.Finish.ChartDerivBound
import SphereWork.M528.KKT.Abstract
import SphereWork.M528.KKT.ChartRep
import SphereWork.M528.M3P.Slice
import SphereWork.M528.M3P.Multiplier
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Quantitative local slice chart with uniform constants

For any unit configuration `X` and controlled linear parametrization `L` of
its normal slice, with uniform metric bounds and a uniform rotational lower
bound, every configuration whose shape is within a uniform radius `ρ` of
`shape X` is, up to congruence, `chartMap X L z` with `‖z‖ ≤ C * dist`.
The constants `ρ, C` depend only on the metric bounds, not on `X, L`.
-/

set_option maxHeartbeats 4000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.Finish

open Sphere Sphere.Tasks
open Module
open Sphere.Proofs.M528Work.M3P
open Sphere.Proofs.M528Work.KKT

/-- Quantitative local chart representation with constants uniform in `X, L`
satisfying fixed metric bounds. -/
theorem uniform_chart_quant_all
    (cL CL cR : ℝ) (hcL : 0 < cL) (hCL : 0 < CL) (hcR : 0 < cR)
    (hCL10 : CL ≤ 10) :
    ∃ ρ > 0, ∃ C > 0, ∀ (X : Points 7) (L : Vec 11 →ₗ[ℝ] Points 7),
      Configuration X → FullRank X → Function.Injective L →
      Set.range L = {v | normalSlice X v} →
      (∀ x : Vec 11, cL * ‖x‖ ≤ ‖L x‖) →
      (∀ x : Vec 11, ‖L x‖ ≤ CL * ‖x‖) →
      (∀ a : E, cR * ‖a‖ ≤ ‖rotC X a‖) →
      ∀ Y : Points 7, Configuration Y →
      dist (shape Y) (shape X) < ρ →
      ∃ z : Vec 11, ‖z‖ ≤ C * dist (shape Y) (shape X) ∧
        shape Y = shape (chartMap X L z) := by
  classical
  -- uniform derivative lower bound at 0
  obtain ⟨cH, hcHpos, hlowH⟩ := KKT.chart_deriv_lower_uniform hcL hcR
  -- uniform derivative and second derivative bounds on the small ball
  obtain ⟨C1, C2, hC1nn, hC2nn, hbounds⟩ := chart_deriv_bounds_uniform
  -- choose a uniform radius
  let R0 : ℝ := min (1 / 20) (cH / (4 * (C2 + 1)))
  have hR0pos : 0 < R0 := by
    dsimp [R0]
    refine lt_min (by norm_num) ?_
    have hC2p : 0 < C2 + 1 := by linarith
    positivity
  have hR0le : R0 ≤ 1 / 20 := min_le_left _ _
  have hR0small : (1 / cH) * C2 * R0 ≤ 1 / 2 := by
    have hle : R0 ≤ cH / (4 * (C2 + 1)) := min_le_right _ _
    have hC2p : 0 < C2 + 1 := by linarith
    have h1 : (1 / cH) * C2 * R0 ≤ (1 / cH) * C2 * (cH / (4 * (C2 + 1))) := by
      gcongr
    have h2 : (1 / cH) * C2 * (cH / (4 * (C2 + 1))) = C2 / (4 * (C2 + 1)) := by
      field_simp [hcHpos.ne', hC2p.ne']
    have h3 : C2 / (4 * (C2 + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  let ρ : ℝ := cH * R0 / 2
  have hρpos : 0 < ρ := by dsimp [ρ]; positivity
  refine ⟨ρ, hρpos, 2 / cH, by positivity, ?_⟩
  intro X L hcfg hfull hLinj hLrange hLlow hLup hRlow
  have hlowH' : ∀ u : M3P.Dom 7,
      cH * ‖u‖ ≤ ‖fderiv ℝ (M3P.chart X L) 0 u‖ :=
    hlowH X L hcfg hfull hLinj hLrange hLlow hRlow
  -- finite rank equality
  have hfin : Module.finrank ℝ (M3P.Dom 7) = Module.finrank ℝ (M3P.Cod 7) := by
    have h := M3P.normal_dim (n := 7) hcfg hfull
    simp only [M3P.Dom, M3P.Cod, finrank_prod, Vec, finrank_pi, Points,
      finrank_pi_fintype, Fintype.card_fin]
    have hE : Module.finrank ℝ E = 3 := by simp [E]
    simp [hE]
    omega
  obtain ⟨e, he, hsymm_norm⟩ :=
    KKT.equiv_of_lower_bound (T := fderiv ℝ (M3P.chart X L) 0) hfin hcHpos hlowH'
  -- chart derivative bounds
  have hXle : ‖X‖ ≤ 1 := by
    refine pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun i => ?_
    rw [hcfg.2 i]
  have hLle : ‖L.toContinuousLinearMap‖ ≤ 10 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
    have h := hLup x
    calc ‖L.toContinuousLinearMap x‖ = ‖L x‖ := rfl
      _ ≤ CL * ‖x‖ := h
      _ ≤ 10 * ‖x‖ := by gcongr
  have hder1 : ∀ u ∈ Metric.closedBall (0 : M3P.Dom 7) (1 / 20),
      ‖fderiv ℝ (M3P.chart X L) u‖ ≤ C1 := by
    intro u hu
    have hu' : ‖u‖ ≤ 1 / 20 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hu
    exact (hbounds X L.toContinuousLinearMap u hXle hLle hu').1
  have hder2 : ∀ u ∈ Metric.closedBall (0 : M3P.Dom 7) (1 / 20),
      ‖fderiv ℝ (fderiv ℝ (M3P.chart X L)) u‖ ≤ C2 := by
    intro u hu
    have hu' : ‖u‖ ≤ 1 / 20 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hu
    exact (hbounds X L.toContinuousLinearMap u hXle hLle hu').2
  have hchart_cd2 : ∀ u ∈ Metric.closedBall (0 : M3P.Dom 7) (1 / 20),
      ContDiffAt ℝ 2 (M3P.chart X L) u := by
    intro u hu
    have hu' : ‖u‖ ≤ 1 / 20 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hq : ‖L.toContinuousLinearMap‖ ≤ 10 := hLle
    have h := chartJoint_contDiffAt
      (((X, L.toContinuousLinearMap), u) : P7) hq hu'
    have hcomp := h.comp u (contDiffAt_const.prodMk contDiffAt_id)
    simpa [chartJoint, Function.comp_def] using hcomp
  -- Lipschitz bound for the derivative map on the ball
  let F : M3P.Dom 7 → (M3P.Dom 7 →L[ℝ] M3P.Cod 7) :=
    fun u => fderiv ℝ (M3P.chart X L) u
  have hFdiff : ∀ u ∈ Metric.closedBall (0 : M3P.Dom 7) (1 / 20),
      DifferentiableAt ℝ F u := by
    intro u hu
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ (M3P.chart X L)) u :=
      (hchart_cd2 u hu).fderiv_right (m := 1) (by norm_num)
    exact h1.differentiableAt (by norm_num)
  have hFderiv : ∀ u ∈ Metric.closedBall (0 : M3P.Dom 7) (1 / 20),
      ‖fderiv ℝ F u‖ ≤ C2 := by
    intro u hu
    simpa [F] using hder2 u hu
  have hFlip : ∀ z ∈ Metric.closedBall (0 : M3P.Dom 7) (1 / 20),
      ∀ z' ∈ Metric.closedBall (0 : M3P.Dom 7) (1 / 20),
      ‖F z - F z'‖ ≤ C2 * ‖z - z'‖ := by
    intro z hz z' hz'
    exact Convex.norm_image_sub_le_of_norm_fderiv_le hFdiff hFderiv
      (convex_closedBall _ _) hz' hz
  intro Y hYc hdist
  -- rotate/permute Y to be close to X
  obtain ⟨Q, σ, hQ⟩ := (shape_dist_le_iff X Y (r := dist (shape Y) (shape X))
    dist_nonneg).mp (le_of_eq (dist_comm (shape X) (shape Y)))
  let Y' : Points 7 := fun i => Q (Y (σ i))
  have hY'c : Configuration Y' := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · exact σ.injective (hYc.1 (Q.injective hij))
    · simp only [Y', LinearIsometryEquiv.norm_map]
      exact hYc.2 _
  have hY'close : ‖X - Y'‖ ≤ dist (shape Y) (shape X) := by
    refine (pi_norm_le_iff_of_nonneg dist_nonneg).mpr fun i => ?_
    rw [Pi.sub_apply]
    exact hQ i
  have hY'lt : ‖X - Y'‖ < ρ := lt_of_le_of_lt hY'close hdist
  -- target point in Cod
  let y : M3P.Cod 7 := (Y', 0)
  let Φ : M3P.Dom 7 → M3P.Cod 7 := fun u => M3P.chart X L u - y
  have hΦ0 : Φ 0 = ((X - Y'), 0) := by
    dsimp [Φ, y]
    rw [M3P.chart_zero]
    ext <;> simp
  have hres : ‖Φ 0‖ ≤ ρ := by
    rw [hΦ0, Prod.norm_def]
    simp only [norm_zero, max_eq_left (norm_nonneg _)]
    exact le_of_lt hY'lt
  -- derivative facts
  have hdiffΦ : ∀ u ∈ Metric.closedBall (0 : M3P.Dom 7) R0,
      DifferentiableAt ℝ Φ u := by
    intro u hu
    have hu20 : u ∈ Metric.closedBall (0 : M3P.Dom 7) (1 / 20) :=
      Metric.closedBall_subset_closedBall hR0le hu
    have hd := (hchart_cd2 u hu20).differentiableAt (by norm_num)
    exact hd.sub (differentiableAt_const y)
  have hΦderiv : ∀ u ∈ Metric.closedBall (0 : M3P.Dom 7) R0,
      fderiv ℝ Φ u = fderiv ℝ (M3P.chart X L) u := by
    intro u hu
    have hu20 : u ∈ Metric.closedBall (0 : M3P.Dom 7) (1 / 20) :=
      Metric.closedBall_subset_closedBall hR0le hu
    have hd := (hchart_cd2 u hu20).differentiableAt (by norm_num)
    have h := fderiv_sub (f := M3P.chart X L) (g := fun _ : M3P.Dom 7 => y) hd
      (differentiableAt_const y)
    have h0 : fderiv ℝ (fun _ : M3P.Dom 7 => y) u = 0 := by simp
    rw [show Φ = M3P.chart X L - fun _ : M3P.Dom 7 => y from rfl, h, h0, sub_zero]
  have hlipΦ : ∀ z ∈ Metric.closedBall (0 : M3P.Dom 7) R0,
      ∀ z' ∈ Metric.closedBall (0 : M3P.Dom 7) R0,
      ‖fderiv ℝ Φ z - fderiv ℝ Φ z'‖ ≤ C2 * ‖z - z'‖ := by
    intro z hz z' hz'
    rw [hΦderiv z hz, hΦderiv z' hz']
    exact hFlip z (Metric.closedBall_subset_closedBall hR0le hz)
      z' (Metric.closedBall_subset_closedBall hR0le hz')
  -- Newton–Kantorovich gives a solution
  have hT : ∃ T : M3P.Cod 7 →L[ℝ] M3P.Dom 7,
      (∀ v, T (fderiv ℝ Φ 0 v) = v) ∧
      (∀ w, fderiv ℝ Φ 0 (T w) = w) ∧ ‖T‖ ≤ 1 / cH := by
    refine ⟨(e.symm : M3P.Cod 7 →L[ℝ] M3P.Dom 7), ?_, ?_, ?_⟩
    · intro v
      have hfd0 : fderiv ℝ Φ 0 = fderiv ℝ (M3P.chart X L) 0 :=
        hΦderiv 0 (Metric.mem_closedBall_self hR0pos.le)
      rw [hfd0, ← he]
      simp
    · intro w
      have hfd0 : fderiv ℝ Φ 0 = fderiv ℝ (M3P.chart X L) 0 :=
        hΦderiv 0 (Metric.mem_closedBall_self hR0pos.le)
      rw [hfd0, ← he]
      simp
    · convert hsymm_norm using 2
  obtain ⟨T, hTleft, hTright, hTnorm⟩ := hT
  have hsmall1 : (1 / cH) * C2 * R0 ≤ 1 / 2 := hR0small
  have hsmall2 : (1 / cH) * ‖Φ 0‖ ≤ R0 / 2 := by
    have h1 : (1 / cH) * ‖Φ 0‖ ≤ (1 / cH) * ρ := by
      gcongr
    have h2 : (1 / cH) * ρ = R0 / 2 := by
      dsimp [ρ]; field_simp [hcHpos.ne']
    linarith
  have hn := KKT.nk_zero (Φ := Φ) (z0 := 0) (R := R0) (a := 1 / cH) (M := C2)
    hR0pos (by positivity) hC2nn ⟨T, hTleft, hTright, hTnorm⟩ hdiffΦ hlipΦ
    (by simpa [mul_assoc] using hsmall1) hsmall2
  obtain ⟨u, hu_bound, hu_zero, _⟩ := hn
  have hu_bound' : ‖u‖ ≤ 2 * (1 / cH) * ‖Φ 0‖ := by simpa [sub_zero] using hu_bound
  have hu20 : ‖u‖ < 1 := by
    have hle : ‖u‖ ≤ R0 := by
      have h2 : 2 * (1 / cH) * ‖Φ 0‖ ≤ R0 := by
        have := hsmall2
        nlinarith
      exact le_trans hu_bound' h2
    have : ‖u‖ ≤ 1 / 20 := le_trans hle hR0le
    linarith
  -- extract the slice coordinate
  have hu_eq : M3P.chart X L u = (Y', 0) := by
    have h := hu_zero
    dsimp [Φ] at h
    exact sub_eq_zero.mp h
  obtain ⟨z, hz_norm, hshape⟩ := KKT.decode_quant hcfg (normal_of_range hLrange) hY'c hu20 hu_eq
  refine ⟨z, ?_, ?_⟩
  · -- norm bound
    have hzu : ‖z‖ ≤ ‖u‖ := hz_norm
    have hu_le : ‖u‖ ≤ 2 * (1 / cH) * ‖Φ 0‖ := hu_bound'
    have hres_eq : ‖Φ 0‖ = ‖X - Y'‖ := by
      rw [hΦ0, Prod.norm_def]
      simp only [norm_zero, max_eq_left (norm_nonneg _)]
    have hle1 : ‖u‖ ≤ (2 / cH) * dist (shape Y) (shape X) := by
      rw [hres_eq] at hu_le
      calc ‖u‖ ≤ 2 * (1 / cH) * ‖X - Y'‖ := hu_le
        _ = (2 / cH) * ‖X - Y'‖ := by ring
        _ ≤ (2 / cH) * dist (shape Y) (shape X) := by gcongr
    exact le_trans hzu hle1
  · have hY'Y : shape Y' = shape Y := (shape_eq_iff Y' Y).mpr ⟨Q, σ, fun i => rfl⟩
    have hshape' : shape Y' = shape (chartMap X L z) := hshape
    rw [← hY'Y, hshape']

/-- Pointwise form of `uniform_chart_quant_all`. -/
theorem uniform_chart_quant
    (X : Points 7) (L : Vec 11 →ₗ[ℝ] Points 7)
    (cL CL cR : ℝ) (hcL : 0 < cL) (hCL : 0 < CL) (hcR : 0 < cR)
    (hCL10 : CL ≤ 10)
    (hcfg : Configuration X) (hfull : FullRank X)
    (hLinj : Function.Injective L)
    (hLrange : Set.range L = {v | normalSlice X v})
    (hLlow : ∀ x : Vec 11, cL * ‖x‖ ≤ ‖L x‖)
    (hLup : ∀ x : Vec 11, ‖L x‖ ≤ CL * ‖x‖)
    (hRlow : ∀ a : E, cR * ‖a‖ ≤ ‖rotC X a‖) :
    ∃ ρ > 0, ∃ C > 0, ∀ Y : Points 7, Configuration Y →
      dist (shape Y) (shape X) < ρ →
      ∃ z : Vec 11, ‖z‖ ≤ C * dist (shape Y) (shape X) ∧
        shape Y = shape (chartMap X L z) := by
  obtain ⟨ρ, hρ, C, hC, h⟩ :=
    uniform_chart_quant_all cL CL cR hcL hCL hcR hCL10
  exact ⟨ρ, hρ, C, hC, h X L hcfg hfull hLinj hLrange hLlow hLup hRlow⟩

end Sphere.Proofs.M528Work.Finish
