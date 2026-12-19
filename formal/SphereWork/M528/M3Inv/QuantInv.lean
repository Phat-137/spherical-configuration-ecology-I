import SphereWork.M528.M527.SlackChart
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Quantitative first-order inverse estimates

Abstract lemmas bounding the error of the linear approximation to a local
inverse of a `C^2` map, plus their instantiation to the `slackMap` /
`slackInverse` coordinate change of the seven-point facet.
-/

set_option maxHeartbeats 2000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M3Inv

open Sphere Sphere.Tasks Sphere.Proofs.M527Work

/-- Quantitative Lipschitz bound for the derivative of a `C^2` map at a point,
with the `C^2` property propagated on the same ball. -/
lemma fderiv_sub_const_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {a : E} (hf : ContDiffAt ℝ 2 f a) :
    ∃ r > 0, ∃ M > 0, ∀ x, ‖x - a‖ < r →
      ContDiffAt ℝ 2 f x ∧
        ‖fderiv ℝ f x - fderiv ℝ f a‖ ≤ M * ‖x - a‖ := by
  let B : E →L[ℝ] (E →L[ℝ] F) := fderiv ℝ (fderiv ℝ f) a
  have hfd : HasFDerivAt (fderiv ℝ f) B a := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) a := hf.fderiv_right (by norm_num)
    exact h1.differentiableAt (by norm_num) |>.hasFDerivAt
  have hlit : (fun x => fderiv ℝ f x - fderiv ℝ f a - B (x - a))
      =o[𝓝 a] (fun x => x - a) := hfd.isLittleO
  obtain ⟨r1, hr1, hbound⟩ := Metric.eventually_nhds_iff_ball.mp (hlit.bound (by norm_num : (0:ℝ) < 1))
  obtain ⟨r2, hr2, hr2c⟩ := Metric.eventually_nhds_iff_ball.mp (hf.eventually (by simp))
  refine ⟨min r1 r2, lt_min hr1 hr2, ‖B‖ + 1, by positivity, fun x hx => ?_⟩
  have hx1 : ‖x - a‖ < r1 := lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 : ‖x - a‖ < r2 := lt_of_lt_of_le hx (min_le_right _ _)
  refine ⟨hr2c x (by simpa [Metric.mem_ball, dist_eq_norm] using hx2), ?_⟩
  have hb := hbound x (by simpa [Metric.mem_ball, dist_eq_norm] using hx1)
  have hrest : ‖fderiv ℝ f x - fderiv ℝ f a - B (x - a)‖ ≤ ‖x - a‖ := by
    have hb' : ‖fderiv ℝ f x - fderiv ℝ f a - B (x - a)‖ ≤ 1 * ‖x - a‖ := by
      simpa [Real.norm_eq_abs] using hb
    simpa using hb'
  have hsplit : fderiv ℝ f x - fderiv ℝ f a =
      B (x - a) + (fderiv ℝ f x - fderiv ℝ f a - B (x - a)) := by abel
  rw [hsplit]
  calc ‖B (x - a) + (fderiv ℝ f x - fderiv ℝ f a - B (x - a))‖
      ≤ ‖B (x - a)‖ + ‖fderiv ℝ f x - fderiv ℝ f a - B (x - a)‖ := norm_add_le _ _
    _ ≤ ‖B‖ * ‖x - a‖ + ‖x - a‖ := by
        gcongr
        exact B.le_opNorm (x - a)
    _ = (‖B‖ + 1) * ‖x - a‖ := by ring

/-- Second-order Taylor bound for a `C^2` map on a ball. -/
lemma norm_sub_sub_fderiv_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {a : E} (hf : ContDiffAt ℝ 2 f a) :
    ∃ r > 0, ∃ M > 0, ∀ x z, ‖x - a‖ < r → ‖z - a‖ < r →
      ‖f x - f z - fderiv ℝ f a (x - z)‖ ≤
        M * (‖x - a‖ + ‖z - a‖) * ‖x - z‖ := by
  obtain ⟨r1, hr1, M1, hM1pos, hM1⟩ := fderiv_sub_const_le hf
  refine ⟨r1 / 2, half_pos hr1, M1, hM1pos, fun x z hx hz => ?_⟩
  let A : E →L[ℝ] F := fderiv ℝ f a
  let g : E → F := fun u => f u - A u
  let R : ℝ := max ‖x - a‖ ‖z - a‖
  have hxball : x ∈ Metric.closedBall a R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_max_left _ _
  have hzball : z ∈ Metric.closedBall a R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_max_right _ _
  have hRlt : R < r1 := by
    have h1 : R < r1 / 2 := max_lt hx hz
    linarith
  have hdiff : ∀ u ∈ segment ℝ x z, DifferentiableAt ℝ g u := by
    intro u hu
    have huR : u ∈ Metric.closedBall a R :=
      (convex_closedBall a R).segment_subset hxball hzball hu
    have hu' : ‖u - a‖ < r1 := by
      have := Metric.mem_closedBall.mp huR
      rw [dist_eq_norm] at this
      linarith
    have huC := (hM1 u hu').1
    exact (huC.differentiableAt (by norm_num)).sub A.differentiableAt
  have hbound : ∀ u ∈ segment ℝ x z, ‖fderiv ℝ g u‖ ≤ M1 * (‖x - a‖ + ‖z - a‖) := by
    intro u hu
    have huR : u ∈ Metric.closedBall a R :=
      (convex_closedBall a R).segment_subset hxball hzball hu
    have hu' : ‖u - a‖ < r1 := by
      have := Metric.mem_closedBall.mp huR
      rw [dist_eq_norm] at this
      linarith
    have huC := (hM1 u hu').1
    have huLip := (hM1 u hu').2
    have hfu : DifferentiableAt ℝ f u := huC.differentiableAt (by norm_num)
    have hdg : fderiv ℝ g u = fderiv ℝ f u - A := by
      have := hfu.hasFDerivAt.sub A.hasFDerivAt
      exact this.fderiv
    have huRle : ‖u - a‖ ≤ ‖x - a‖ + ‖z - a‖ := by
      have := Metric.mem_closedBall.mp huR
      rw [dist_eq_norm] at this
      have hRle : R ≤ ‖x - a‖ + ‖z - a‖ := by
        dsimp [R]
        exact max_le (by linarith [norm_nonneg (z - a)]) (by linarith [norm_nonneg (x - a)])
      linarith
    rw [hdg]
    calc ‖fderiv ℝ f u - A‖ ≤ M1 * ‖u - a‖ := huLip
      _ ≤ M1 * (‖x - a‖ + ‖z - a‖) :=
          mul_le_mul_of_nonneg_left huRle hM1pos.le
  have hmvt := (convex_segment x z).norm_image_sub_le_of_norm_fderiv_le
    hdiff hbound (left_mem_segment ℝ x z) (right_mem_segment ℝ x z)
  have hsub : f x - f z - A (x - z) = -(g z - g x) := by
    dsimp [g, A]
    rw [map_sub]
    abel
  rw [hsub, norm_neg]
  simpa [norm_sub_rev, mul_assoc] using hmvt

/-- Quantitative first-order inverse estimate: the local inverse `A.symm`
approximates `f x - f z` up to a quadratic error controlled by the distance
of `x, z` to the base point. -/
lemma norm_sub_sub_symm_fderiv_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {a : E} (A : E ≃L[ℝ] F)
    (hf : ContDiffAt ℝ 2 f a) (hA : fderiv ℝ f a = (A : E →L[ℝ] F)) :
    ∃ r > 0, ∃ M > 0, ∀ x z, ‖x - a‖ < r → ‖z - a‖ < r →
      ‖x - z - A.symm (f x - f z)‖ ≤
        M * (‖x - a‖ + ‖z - a‖) * ‖x - z‖ := by
  obtain ⟨r, hr, M, hMpos, hM⟩ := norm_sub_sub_fderiv_le hf
  refine ⟨r, hr, ‖(A.symm : F →L[ℝ] E)‖ * M + 1, by positivity, fun x z hx hz => ?_⟩
  have h := hM x z hx hz
  rw [hA] at h
  have hEq : x - z - A.symm (f x - f z) = A.symm (A (x - z) - (f x - f z)) := by
    change x - z - (A.symm : F →L[ℝ] E) (f x - f z) =
      (A.symm : F →L[ℝ] E) ((A : E →L[ℝ] F) (x - z) - (f x - f z))
    rw [map_sub (A.symm : F →L[ℝ] E) ((A : E →L[ℝ] F) (x - z)) (f x - f z)]
    have hAA : (A.symm : F →L[ℝ] E) ((A : E →L[ℝ] F) (x - z)) = x - z := by
      simp
    rw [hAA]
  have hnorm := (A.symm : F →L[ℝ] E).le_opNorm (A (x - z) - (f x - f z))
  have h2 : ‖A (x - z) - (f x - f z)‖ = ‖f x - f z - A (x - z)‖ := by
    rw [← norm_neg]; congr 1; abel
  rw [h2] at hnorm
  have h3 : ‖(A.symm : F →L[ℝ] E)‖ * ‖f x - f z - A (x - z)‖ ≤
      ‖(A.symm : F →L[ℝ] E)‖ * (M * (‖x - a‖ + ‖z - a‖) * ‖x - z‖) :=
    mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have hXnn : 0 ≤ (‖x - a‖ + ‖z - a‖) * ‖x - z‖ := by positivity
  have hfinal : ‖(A.symm : F →L[ℝ] E)‖ * (M * (‖x - a‖ + ‖z - a‖) * ‖x - z‖) ≤
      (‖(A.symm : F →L[ℝ] E)‖ * M + 1) * (‖x - a‖ + ‖z - a‖) * ‖x - z‖ := by
    have hEqcoef : ‖(A.symm : F →L[ℝ] E)‖ * (M * (‖x - a‖ + ‖z - a‖) * ‖x - z‖) =
        (‖(A.symm : F →L[ℝ] E)‖ * M) * ((‖x - a‖ + ‖z - a‖) * ‖x - z‖) := by ring
    rw [hEqcoef]
    have : (‖(A.symm : F →L[ℝ] E)‖ * M + 1) * (‖x - a‖ + ‖z - a‖) * ‖x - z‖ =
        (‖(A.symm : F →L[ℝ] E)‖ * M + 1) * ((‖x - a‖ + ‖z - a‖) * ‖x - z‖) := by ring
    rw [this]
    nlinarith [hXnn]
  calc ‖x - z - A.symm (f x - f z)‖
      = ‖A.symm (A (x - z) - (f x - f z))‖ := by rw [hEq]
    _ ≤ ‖(A.symm : F →L[ℝ] E)‖ * ‖f x - f z - A (x - z)‖ := hnorm
    _ ≤ ‖(A.symm : F →L[ℝ] E)‖ * (M * (‖x - a‖ + ‖z - a‖) * ‖x - z‖) := h3
    _ ≤ (‖(A.symm : F →L[ℝ] E)‖ * M + 1) * (‖x - a‖ + ‖z - a‖) * ‖x - z‖ := hfinal


/-! ### The seven-point slack coordinate change -/

private lemma slack_component_analytic (i : Fin 3) :
    AnalyticAt ℝ (fun p : Facet => -movingLowerGap codeM i (facetLift p)) 0 := by
  have hbase : AnalyticAt ℝ liftBase 0 := analyticAt_const.add (facetLift.analyticAt 0)
  have hbase0 : liftBase 0 = (codeM, (0 : Vec 3)) := by simp [liftBase]
  have h : AnalyticAt ℝ ((fun q : GapParam => lowerChord q.1 q.2 i) ∘ liftBase) 0 :=
    (lowerChord_analytic_at_center i).comp_of_eq hbase hbase0
  have hv : (fun p : Facet => lowerChord (codeM + p.1) (facetLift p).2 i) =
      (fun q : GapParam => lowerChord q.1 q.2 i) ∘ liftBase := by
    funext p
    rw [Function.comp_apply, liftBase_apply]
  have hM : AnalyticAt ℝ (fun p : Facet => codeM + p.1) 0 :=
    analyticAt_const.add (by
      simpa using (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).analyticAt 0)
  rw [← hv] at h
  convert (h.sub hM).neg using 1
  funext p
  simp [movingLowerGap, facetLift_apply]

lemma slackMap_analytic_zero : AnalyticAt ℝ slackMap 0 := by
  have h0 : AnalyticAt ℝ (fun p : Facet => p.1) 0 := by
    simpa using (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).analyticAt 0
  have h1 := slack_component_analytic 1
  have h2 := slack_component_analytic 2
  have hpair : AnalyticAt ℝ (fun p : Facet =>
      (-movingLowerGap codeM 1 (facetLift p), -movingLowerGap codeM 2 (facetLift p))) 0 :=
    h1.prod h2
  have hprod := h0.prod hpair
  convert hprod using 1
  funext p
  rfl

lemma slackMap_contDiffAt_two : ContDiffAt ℝ 2 slackMap 0 :=
  slackMap_analytic_zero.contDiffAt (n := 2)

/-- Explicit linearisation of the slack map at the origin. -/
def slackA : Facet ≃L[ℝ] Facet := by
  let L1 : Facet →L[ℝ] Facet := fderiv ℝ slackMap 0
  let L2 : Facet →L[ℝ] Facet := fderiv ℝ slackInverse 0
  have hmap : HasFDerivAt slackMap L1 0 := by
    simpa [L1] using slackMap_analytic_zero.differentiableAt.hasFDerivAt
  have hinv : HasFDerivAt slackInverse L2 0 := by
    have h := slack_inverse_strict.hasFDerivAt
    rw [← h.fderiv] at h
    simpa [L2] using h
  have hleft : ∀ p : Facet, L2 (L1 p) = p := by
    intro p
    have hdiff_inv : DifferentiableAt ℝ slackInverse (slackMap 0) := by
      rw [slackMap_zero]; exact hinv.differentiableAt
    have hdiff_map : DifferentiableAt ℝ slackMap 0 := hmap.differentiableAt
    have hcomp_eq : (fderiv ℝ slackInverse (slackMap 0)).comp (fderiv ℝ slackMap 0) =
        (1 : Facet →L[ℝ] Facet) := by
      have h := fderiv_comp (g := slackInverse) (f := slackMap) (x := 0) hdiff_inv hdiff_map
      rw [← h]
      have heq : (fun q => slackInverse (slackMap q)) =ᶠ[𝓝 0] id := slack_inverse_left
      change fderiv ℝ (fun q => slackInverse (slackMap q)) 0 = (1 : Facet →L[ℝ] Facet)
      rw [heq.fderiv_eq, fderiv_id]
      apply ContinuousLinearMap.ext
      intro x
      rfl
    rw [slackMap_zero] at hcomp_eq
    have h2 := congrArg (fun T : Facet →L[ℝ] Facet => T p) hcomp_eq
    simpa [L1, L2] using h2
  have hright : ∀ p : Facet, L1 (L2 p) = p := by
    intro p
    have hdiff_map : DifferentiableAt ℝ slackMap (slackInverse 0) := by
      rw [slackInverse_zero]; exact hmap.differentiableAt
    have hdiff_inv : DifferentiableAt ℝ slackInverse 0 := hinv.differentiableAt
    have hcomp_eq : (fderiv ℝ slackMap (slackInverse 0)).comp (fderiv ℝ slackInverse 0) =
        (1 : Facet →L[ℝ] Facet) := by
      have h := fderiv_comp (g := slackMap) (f := slackInverse) (x := 0) hdiff_map hdiff_inv
      rw [← h]
      have heq : (fun q => slackMap (slackInverse q)) =ᶠ[𝓝 0] id := slack_inverse_right
      change fderiv ℝ (fun q => slackMap (slackInverse q)) 0 = (1 : Facet →L[ℝ] Facet)
      rw [heq.fderiv_eq, fderiv_id]
      apply ContinuousLinearMap.ext
      intro x
      rfl
    rw [slackInverse_zero] at hcomp_eq
    have h2 := congrArg (fun T : Facet →L[ℝ] Facet => T p) hcomp_eq
    simpa [L1, L2] using h2
  let e : Facet ≃ₗ[ℝ] Facet :=
    { toFun := L1
      invFun := L2
      left_inv := hleft
      right_inv := hright
      map_add' := L1.map_add
      map_smul' := L1.map_smul }
  exact
    { toLinearEquiv := e
      continuous_toFun := L1.continuous
      continuous_invFun := L2.continuous }

lemma slackA_apply (p : Facet) : slackA p = (fderiv ℝ slackMap 0) p := rfl

lemma slackA_symm_apply (p : Facet) :
    slackA.symm p = (p.1,
      (sevenL * p.1 - p.2.1 / lowerD codeM,
       sevenL * p.1 - p.2.2 / lowerD codeM)) := by
  change (fderiv ℝ slackInverse 0) p = _
  rw [slack_inverse_strict.hasFDerivAt.fderiv]
  exact slack_inverse_deriv_apply p

/-- Quantitative expansion of the slack map around the origin. -/
lemma slackMap_expansion :
    ∃ r > 0, ∃ M > 0, ∀ p q : Facet, ‖p‖ < r → ‖q‖ < r →
      ‖p - q - slackA.symm (slackMap p - slackMap q)‖ ≤
        M * (‖p‖ + ‖q‖) * ‖p - q‖ := by
  obtain ⟨r, hr, M, hM, h⟩ :=
    norm_sub_sub_symm_fderiv_le (f := slackMap) (a := 0) slackA
      slackMap_contDiffAt_two rfl
  refine ⟨r, hr, M, hM, fun p q hp hq => ?_⟩
  simpa [sub_zero] using h p q (by simpa using hp) (by simpa using hq)

/-- First-order bound for the local inverse of the slack map at the origin. -/
lemma slackInverse_bound :
    ∃ r > 0, ∃ C > 0, ∀ y : Facet, ‖y‖ < r → ‖slackInverse y‖ ≤ C * ‖y‖ := by
  let A0 : Facet →L[ℝ] Facet := fderiv ℝ slackInverse 0
  have hfd : HasFDerivAt slackInverse A0 0 := by
    have h := slack_inverse_strict.hasFDerivAt
    rw [← h.fderiv] at h
    simpa [A0] using h
  have hlit : (fun y => slackInverse y - slackInverse 0 - A0 (y - 0))
      =o[𝓝 0] (fun y => y - 0) := hfd.isLittleO
  obtain ⟨r, hr, hb⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hlit.bound (by norm_num : (0:ℝ) < 1))
  refine ⟨r, hr, ‖A0‖ + 1, by positivity, fun y hy => ?_⟩
  have hb' := hb y (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  have hrest : ‖slackInverse y - slackInverse 0 - A0 (y - 0)‖ ≤ ‖y - 0‖ := by
    have := hb'
    simpa [Real.norm_eq_abs] using this
  have h0 : slackInverse 0 = 0 := slackInverse_zero
  rw [h0, sub_zero, sub_zero] at hrest
  have hsplit : slackInverse y = A0 y + (slackInverse y - A0 y) := by abel
  rw [hsplit]
  calc ‖A0 y + (slackInverse y - A0 y)‖ ≤ ‖A0 y‖ + ‖slackInverse y - A0 y‖ :=
        norm_add_le _ _
    _ ≤ ‖A0‖ * ‖y‖ + ‖y‖ := by
        gcongr
        exact A0.le_opNorm y
    _ = (‖A0‖ + 1) * ‖y‖ := by ring


/-- Uniform bound for the second derivative on a ball around a `C^2` point. -/
lemma fderiv_fderiv_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {a : E} (hF : ContDiffAt ℝ 2 F a) :
    ∃ r > 0, ∃ M > 0, ∀ u, ‖u - a‖ < r →
      ‖fderiv ℝ (fderiv ℝ F) u‖ ≤ M := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ F) a := hF.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ F)) a :=
    h1.fderiv_right (m := 0) (by norm_num)
  have hcont : ContinuousAt (fun u => fderiv ℝ (fderiv ℝ F) u) a := h2.continuousAt
  let M : ℝ := 2 * ‖fderiv ℝ (fderiv ℝ F) a‖ + 1
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hev : ∀ᶠ u in 𝓝 a, ‖fderiv ℝ (fderiv ℝ F) u‖ < M := by
    have hc : ContinuousAt (fun u => ‖fderiv ℝ (fderiv ℝ F) u‖) a :=
      ContinuousAt.norm (f := fun u => fderiv ℝ (fderiv ℝ F) u) hcont
    have hB : 0 < ‖fderiv ℝ (fderiv ℝ F) a‖ + 1 := by positivity
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hc (‖fderiv ℝ (fderiv ℝ F) a‖ + 1) hB
    filter_upwards [Metric.ball_mem_nhds a hδpos] with u hu
    have hu' : dist u a < δ := by simpa [Metric.mem_ball] using hu
    have hu2 := hδ hu'
    rw [Real.dist_eq] at hu2
    have h3 := (abs_lt.mp hu2).2
    dsimp [M]
    have h2 := norm_nonneg (fderiv ℝ (fderiv ℝ F) a)
    linarith
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨r, hr, M, hMpos, fun u hu => ?_⟩
  exact (hb u (by simpa [Metric.mem_ball, dist_eq_norm] using hu)).le

/-- Uniform Lipschitz bound for `fderiv F` on a ball around a `C^2` point. -/
lemma fderiv_lipschitz_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {a : E} (hF : ContDiffAt ℝ 2 F a) :
    ∃ r > 0, ∃ M > 0, ∀ x z, ‖x - a‖ < r → ‖z - a‖ < r →
      ‖fderiv ℝ F x - fderiv ℝ F z‖ ≤ M * ‖x - z‖ := by
  obtain ⟨r1, hr1, M1, hM1, hb⟩ := fderiv_fderiv_bound hF
  obtain ⟨r2, hr2, h2⟩ := Metric.eventually_nhds_iff_ball.mp (hF.eventually (by simp))
  have hminpos : 0 < min r1 r2 := lt_min hr1 hr2
  refine ⟨min r1 r2 / 2, half_pos hminpos, M1, hM1, fun x z hx hz => ?_⟩
  let R : ℝ := max ‖x - a‖ ‖z - a‖
  have hRlt : R < min r1 r2 := by
    have h1 : R < min r1 r2 / 2 := max_lt hx hz
    linarith
  have hxball : x ∈ Metric.closedBall a R := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact le_max_left _ _
  have hzball : z ∈ Metric.closedBall a R := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact le_max_right _ _
  have hdiff : ∀ u ∈ segment ℝ x z, DifferentiableAt ℝ (fderiv ℝ F) u := by
    intro u hu
    have huR : u ∈ Metric.closedBall a R :=
      (convex_closedBall a R).segment_subset hxball hzball hu
    have hu' : ‖u - a‖ < r2 := by
      have := Metric.mem_closedBall.mp huR
      rw [dist_eq_norm] at this
      exact lt_of_le_of_lt this (by linarith [min_le_right r1 r2, hRlt])
    have huC := h2 u (by simpa [Metric.mem_ball, dist_eq_norm] using hu')
    exact ((huC.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  have hbound : ∀ u ∈ segment ℝ x z, ‖fderiv ℝ (fderiv ℝ F) u‖ ≤ M1 := by
    intro u hu
    have huR : u ∈ Metric.closedBall a R :=
      (convex_closedBall a R).segment_subset hxball hzball hu
    have hu' : ‖u - a‖ < r1 := by
      have := Metric.mem_closedBall.mp huR
      rw [dist_eq_norm] at this
      exact lt_of_le_of_lt this (by linarith [min_le_left r1 r2, hRlt])
    exact hb u hu'
  have hmvt := (convex_segment x z).norm_image_sub_le_of_norm_fderiv_le
    hdiff hbound (left_mem_segment ℝ x z) (right_mem_segment ℝ x z)
  simpa [norm_sub_rev] using hmvt

/-- Second-order Taylor bound with a uniform constant on a ball. -/
lemma local_taylor2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {a : E} (hF : ContDiffAt ℝ 2 F a) :
    ∃ r > 0, ∃ M > 0, ∀ x z, ‖x - a‖ < r → ‖z - a‖ < r →
      ‖F x - F z - fderiv ℝ F z (x - z)‖ ≤ M * ‖x - z‖ ^ 2 := by
  obtain ⟨r1, hr1, M1, hM1pos, hM1⟩ := fderiv_lipschitz_ball hF
  obtain ⟨r2, hr2, h2⟩ := Metric.eventually_nhds_iff_ball.mp (hF.eventually (by simp))
  have hminpos : 0 < min r1 r2 := lt_min hr1 hr2
  refine ⟨min r1 r2 / 2, half_pos hminpos, M1, hM1pos, fun x z hx hz => ?_⟩
  let R : ℝ := max ‖x - a‖ ‖z - a‖
  have hRlt : R < min r1 r2 := by
    have h1 : R < min r1 r2 / 2 := max_lt hx hz
    linarith
  have hxball : x ∈ Metric.closedBall a R := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact le_max_left _ _
  have hzball : z ∈ Metric.closedBall a R := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact le_max_right _ _
  let L : E →L[ℝ] ℝ := fderiv ℝ F z
  let g : E → ℝ := fun u => F u - L u
  have hdiff : ∀ u ∈ segment ℝ x z, DifferentiableAt ℝ g u := by
    intro u hu
    have huR : u ∈ Metric.closedBall a R :=
      (convex_closedBall a R).segment_subset hxball hzball hu
    have hu' : ‖u - a‖ < r2 := by
      have := Metric.mem_closedBall.mp huR
      rw [dist_eq_norm] at this
      exact lt_of_le_of_lt this (by linarith [min_le_right r1 r2, hRlt])
    have huC := h2 u (by simpa [Metric.mem_ball, dist_eq_norm] using hu')
    exact (huC.differentiableAt (by norm_num)).sub L.differentiableAt
  have hbound : ∀ u ∈ segment ℝ x z, ‖fderiv ℝ g u‖ ≤ M1 * ‖x - z‖ := by
    intro u hu
    have huR : u ∈ Metric.closedBall a R :=
      (convex_closedBall a R).segment_subset hxball hzball hu
    have hu1 : ‖u - a‖ < r1 := by
      have := Metric.mem_closedBall.mp huR
      rw [dist_eq_norm] at this
      exact lt_of_le_of_lt this (by linarith [min_le_left r1 r2, hRlt])
    have hu2 : ‖u - a‖ < r2 := by
      have := Metric.mem_closedBall.mp huR
      rw [dist_eq_norm] at this
      exact lt_of_le_of_lt this (by linarith [min_le_right r1 r2, hRlt])
    have huC := h2 u (by simpa [Metric.mem_ball, dist_eq_norm] using hu2)
    have hfu : DifferentiableAt ℝ F u := huC.differentiableAt (by norm_num)
    have hdg : fderiv ℝ g u = fderiv ℝ F u - L := by
      have := hfu.hasFDerivAt.sub L.hasFDerivAt
      exact this.fderiv
    have hule : ‖u - z‖ ≤ ‖x - z‖ := by
      have hball := (convex_closedBall z ‖x - z‖).segment_subset
        (by simp [Metric.mem_closedBall, dist_eq_norm])
        (by simp [Metric.mem_closedBall]) hu
      simpa [Metric.mem_closedBall, dist_eq_norm] using hball
    have hzr1 : ‖z - a‖ < r1 := by
      have := le_max_right ‖x - a‖ ‖z - a‖
      dsimp [R] at hRlt
      linarith [min_le_left r1 r2]
    have hzr2 : ‖z - a‖ < r2 := by
      have := le_max_right ‖x - a‖ ‖z - a‖
      dsimp [R] at hRlt
      linarith [min_le_right r1 r2]
    rw [hdg]
    calc ‖fderiv ℝ F u - fderiv ℝ F z‖ ≤ M1 * ‖u - z‖ := hM1 u z hu1 hzr1
      _ ≤ M1 * ‖x - z‖ := mul_le_mul_of_nonneg_left hule hM1pos.le
  have hmvt := (convex_segment x z).norm_image_sub_le_of_norm_fderiv_le
    hdiff hbound (left_mem_segment ℝ x z) (right_mem_segment ℝ x z)
  have hsub : F x - F z - fderiv ℝ F z (x - z) = -(g z - g x) := by
    dsimp [g, L]
    rw [map_sub]
    abel
  rw [hsub, norm_neg]
  have hmvt' : ‖g z - g x‖ ≤ M1 * ‖x - z‖ * ‖z - x‖ := by
    simpa using hmvt
  calc ‖g z - g x‖ ≤ M1 * ‖x - z‖ * ‖z - x‖ := hmvt'
    _ = M1 * ‖x - z‖ ^ 2 := by
        rw [norm_sub_rev z x]; ring


/-- Quantitative ball version of the inverse function theorem: the local
inverse is defined on a ball, is a right inverse there, and approximates
`A.symm` up to a quadratic error. -/
theorem localInverse_expansion {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {a : E} {A : E ≃L[ℝ] F}
    (hstrict : HasStrictFDerivAt f (A : E →L[ℝ] F) a)
    (hf : ContDiffAt ℝ 2 f a) :
    ∃ ρ > 0, ∃ C > 0, ∀ y : F, ‖y - f a‖ < ρ →
      f (hstrict.localInverse f A a y) = y ∧
      ‖hstrict.localInverse f A a y - a -
          A.symm (y - f a)‖ ≤ C * ‖y - f a‖ ^ 2 ∧
      ‖hstrict.localInverse f A a y - a‖ ≤ C * ‖y - f a‖ := by
  let g : F → E := hstrict.localInverse f A a
  have hg_strict : HasStrictFDerivAt g (A.symm : F →L[ℝ] E) (f a) := by
    simpa [g] using hstrict.to_localInverse
  have hg_at : HasFDerivAt g (A.symm : F →L[ℝ] E) (f a) := hg_strict.hasFDerivAt
  have hg0 : g (f a) = a := by
    simp [g]
  have hA : fderiv ℝ f a = (A : E →L[ℝ] F) := by
    simpa using hstrict.hasFDerivAt.fderiv
  obtain ⟨r0, hr0, M0, hM0, hexp0⟩ :=
    norm_sub_sub_symm_fderiv_le (f := f) (a := a) A hf hA
  obtain ⟨r2, hr2, h2⟩ := Metric.eventually_nhds_iff_ball.mp hstrict.eventually_right_inverse
  have hlit : (fun y => g y - g (f a) - (A.symm : F →L[ℝ] E) (y - f a))
      =o[𝓝 (f a)] (fun y => y - f a) := hg_at.isLittleO
  obtain ⟨r3, hr3, h3⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hlit.bound (by norm_num : (0:ℝ) < 1))
  let B : ℝ := ‖(A.symm : F →L[ℝ] E)‖ + 1
  have hBpos : 0 < B := by dsimp [B]; positivity
  let ρ : ℝ := min (r2 / 2) (min (r3 / 2) (r0 / (2 * (B + 1) + 1)))
  have hρpos : 0 < ρ := by
    dsimp [ρ]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hρr2 : ρ ≤ r2 := (min_le_left _ _).trans (by linarith)
  have hρr3 : ρ ≤ r3 := (min_le_right _ _).trans (min_le_left _ _) |>.trans (by linarith)
  have hρr0 : ρ ≤ r0 / (2 * (B + 1) + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ, hρpos, M0 * B ^ 2 + B + 1, by positivity, fun y hy => ?_⟩
  have h2y : f (g y) = y := by
    have h := h2 y (by simpa [Metric.mem_ball, dist_eq_norm] using (lt_of_lt_of_le hy hρr2))
    simpa [g] using h
  have h3y : ‖g y - a - A.symm (y - f a)‖ ≤ ‖y - f a‖ := by
    have h := h3 y (by simpa [Metric.mem_ball, dist_eq_norm] using (lt_of_lt_of_le hy hρr3))
    have h' : ‖g y - g (f a) - (A.symm : F →L[ℝ] E) (y - f a)‖ ≤ 1 * ‖y - f a‖ := by
      simpa [Real.norm_eq_abs] using h
    simpa [hg0] using h'
  have hgy_le : ‖g y - a‖ ≤ B * ‖y - f a‖ := by
    have htri : ‖g y - a‖ ≤ ‖A.symm (y - f a)‖ + ‖g y - a - A.symm (y - f a)‖ := by
      have heq : g y - a = A.symm (y - f a) + (g y - a - A.symm (y - f a)) := by abel
      calc ‖g y - a‖ = ‖A.symm (y - f a) + (g y - a - A.symm (y - f a))‖ :=
            congrArg norm heq
        _ ≤ _ := norm_add_le _ _
    have hop : ‖A.symm (y - f a)‖ ≤ ‖(A.symm : F →L[ℝ] E)‖ * ‖y - f a‖ :=
      (A.symm : F →L[ℝ] E).le_opNorm (y - f a)
    dsimp [B]
    nlinarith [htri, hop, h3y, norm_nonneg (y - f a)]
  have hxr0 : ‖g y - a‖ < r0 := by
    have hy' : ‖y - f a‖ < ρ := hy
    have hBle : B * ‖y - f a‖ ≤ B * ρ :=
      mul_le_mul_of_nonneg_left hy'.le hBpos.le
    have hρbound : B * ρ ≤ r0 / 2 := by
      have h1' : ρ ≤ r0 / (2 * (B + 1) + 1) := hρr0
      have hdenpos : 0 < 2 * (B + 1) + 1 := by positivity
      have hmul : B * ρ ≤ B * (r0 / (2 * (B + 1) + 1)) :=
        mul_le_mul_of_nonneg_left h1' hBpos.le
      have h2' : B * (r0 / (2 * (B + 1) + 1)) ≤ r0 / 2 := by
        rw [mul_div_assoc']
        rw [div_le_div_iff₀ hdenpos (by norm_num)]
        nlinarith [hBpos]
      linarith
    linarith
  have hmain := hexp0 (g y) a hxr0 (by simpa using hr0)
  rw [h2y] at hmain
  refine ⟨h2y, ?_, ?_⟩
  · have hbound : M0 * (‖g y - a‖ + ‖a - a‖) * ‖g y - a‖ ≤
        M0 * (B * ‖y - f a‖) * (B * ‖y - f a‖) := by
      rw [sub_self, norm_zero, add_zero]
      have hnn := norm_nonneg (y - f a)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hgy_le hM0.le) hgy_le (norm_nonneg _) (by positivity)
    have hsq : M0 * (B * ‖y - f a‖) * (B * ‖y - f a‖) =
        (M0 * B ^ 2) * ‖y - f a‖ ^ 2 := by ring
    have hcoef : M0 * B ^ 2 ≤ M0 * B ^ 2 + B + 1 := by linarith
    have hpow : 0 ≤ ‖y - f a‖ ^ 2 := sq_nonneg _
    calc ‖g y - a - A.symm (y - f a)‖
        ≤ M0 * (‖g y - a‖ + ‖a - a‖) * ‖g y - a‖ := by
          simpa [sub_eq_add_neg, norm_sub_rev] using hmain
      _ ≤ M0 * (B * ‖y - f a‖) * (B * ‖y - f a‖) := hbound
      _ = (M0 * B ^ 2) * ‖y - f a‖ ^ 2 := hsq
      _ ≤ (M0 * B ^ 2 + B + 1) * ‖y - f a‖ ^ 2 := by
          exact mul_le_mul_of_nonneg_right hcoef hpow
  · exact hgy_le.trans (by
      have hcoef : B ≤ M0 * B ^ 2 + B + 1 := by
        have hnn : 0 ≤ M0 * B ^ 2 := by positivity
        linarith
      exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))

end Sphere.Proofs.M528Work.M3Inv
