import SphereWork.M528.M3P.Slice
import SphereWork.M528.KKT.ChartQuant

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.Finish

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P

set_option maxHeartbeats 4000000

/-- Joint smoothness of the spherical point map in `(x,v)` for `‖v‖ < 1`. -/
lemma point_joint_contDiffAt (p : E × E) (hv : ‖p.2‖ < 1) :
    ContDiffAt ℝ 2 (fun q : E × E => point q.1 q.2) p := by
  have hfun : (fun q : E × E => point q.1 q.2) =
      fun q : E × E => cosR (‖q.2‖ ^ 2) • q.1 + sincR (‖q.2‖ ^ 2) • q.2 := by
    funext q; exact point_series q.1 q.2
  rw [hfun]
  have hn : |‖p.2‖ ^ 2| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [norm_nonneg p.2]
  have h1 : ContDiffAt ℝ 2 (fun q : E × E => ‖q.2‖ ^ 2) p := by
    have : (fun q : E × E => ‖q.2‖ ^ 2) = fun q : E × E => ⟪q.2, q.2⟫ := by
      funext q; rw [real_inner_self_eq_norm_sq]
    rw [this]
    exact (contDiff_snd.inner ℝ contDiff_snd).contDiffAt
  have hc : ContDiffAt ℝ 2 (fun q : E × E => cosR (‖q.2‖ ^ 2)) p :=
    (analyticAt_series cosC (fun k => coef_bound k) hn).contDiffAt.comp p h1
  have hs : ContDiffAt ℝ 2 (fun q : E × E => sincR (‖q.2‖ ^ 2)) p :=
    (analyticAt_series sincC (fun k => coef_bound k) hn).contDiffAt.comp p h1
  exact (hc.smul contDiffAt_fst).add (hs.smul contDiffAt_snd)

abbrev P7 := (Points 7 × (Vec 11 →L[ℝ] Points 7)) × M3P.Dom 7

/-- The chart `chart X L u` as a function of `(X, L, u)`. -/
def chartJoint (q : P7) : M3P.Cod 7 :=
  M3P.chart q.1.1 q.1.2.toLinearMap q.2

/-- projection helper `(X,L,u) ↦ f` -/
lemma cd_apply {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (q : P7) (f : P7 → α) (hf : ContDiffAt ℝ 2 f q) : ContDiffAt ℝ 2 f q := hf

lemma chartJoint_contDiffAt (q : P7) (hL : ‖q.1.2‖ ≤ 10) (hu : ‖q.2‖ ≤ 1 / 20) :
    ContDiffAt ℝ 2 chartJoint q := by
  -- basic component smoothness
  have hP0 : ContDiffAt ℝ 2 (fun r : P7 => r.1) q := contDiffAt_fst
  have hP00 : ContDiffAt ℝ 2 (fun r : P7 => r.1.1) q := contDiffAt_fst.comp q hP0
  have hL0 : ContDiffAt ℝ 2 (fun r : P7 => r.1.2) q := contDiffAt_snd.comp q hP0
  have hu0 : ContDiffAt ℝ 2 (fun r : P7 => r.2) q := contDiffAt_snd
  have hA : ContDiffAt ℝ 2 (fun r : P7 => r.2.1) q := contDiffAt_fst.comp q hu0
  have huz : ContDiffAt ℝ 2 (fun r : P7 => r.2.2) q := contDiffAt_snd.comp q hu0
  have hz : ContDiffAt ℝ 2 (fun r : P7 => r.2.2.1) q := contDiffAt_fst.comp q huz
  have huzs : ContDiffAt ℝ 2 (fun r : P7 => r.2.2.2) q := contDiffAt_snd.comp q huz
  have hs : ContDiffAt ℝ 2 (fun r : P7 => r.2.2.2.1) q := contDiffAt_fst.comp q huzs
  have hw : ContDiffAt ℝ 2 (fun r : P7 => r.2.2.2.2) q := contDiffAt_snd.comp q huzs
  have hXi : ∀ i : Fin 7, ContDiffAt ℝ 2 (fun r : P7 => r.1.1 i) q := by
    intro i
    exact (contDiff_apply ℝ (fun _ : Fin 7 => E) i).contDiffAt.comp q hP00
  have hsi : ∀ i : Fin 7, ContDiffAt ℝ 2 (fun r : P7 => r.2.2.2.1 i) q := by
    intro i
    exact (contDiff_apply ℝ (fun _ : Fin 7 => ℝ) i).contDiffAt.comp q hs
  -- the norm bound on z
  have hz_norm : ‖q.2.2.1‖ ≤ 1 / 20 := by
    have hmem : ‖q.2.2.1‖ ≤ ‖q.2‖ := by
      simp only [M3P.Dom, Prod.norm_def]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    exact hmem.trans hu
  have hVnorm : ∀ i : Fin 7, ‖(q.1.2 q.2.2.1) i‖ < 1 := by
    intro i
    calc ‖(q.1.2 q.2.2.1) i‖ ≤ ‖q.1.2 q.2.2.1‖ := norm_le_pi_norm _ i
      _ ≤ ‖q.1.2‖ * ‖q.2.2.1‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 10 * (1 / 20) := by gcongr
      _ < 1 := by norm_num
  -- point map component smoothness
  have hP : ∀ i : Fin 7, ContDiffAt ℝ 2
      (fun r : P7 => point (r.1.1 i) ((r.1.2 r.2.2.1) i)) q := by
    intro i
    have hV : ContDiffAt ℝ 2 (fun r : P7 => (r.1.2 r.2.2.1) i) q := by
      have hclm : ContDiffAt ℝ 2 (fun r : P7 => r.1.2 r.2.2.1) q := hL0.clm_apply hz
      exact (contDiff_apply ℝ (fun _ : Fin 7 => E) i).contDiffAt.comp q hclm
    have hV2 : ContDiffAt ℝ 2 (fun r : P7 => ‖(r.1.2 r.2.2.1) i‖ ^ 2) q :=
      (contDiff_norm_sq ℝ).contDiffAt.comp q hV
    have hns : |‖(q.1.2 q.2.2.1) i‖ ^ 2| < 1 := by
      rw [abs_of_nonneg (by positivity)]
      have h := hVnorm i
      nlinarith [norm_nonneg ((q.1.2 q.2.2.1) i)]
    have hc : ContDiffAt ℝ 2 (fun r : P7 => cosR (‖(r.1.2 r.2.2.1) i‖ ^ 2)) q :=
      (analyticAt_series cosC (fun k => coef_bound k) hns).contDiffAt.comp q hV2
    have hs : ContDiffAt ℝ 2 (fun r : P7 => sincR (‖(r.1.2 r.2.2.1) i‖ ^ 2)) q :=
      (analyticAt_series sincC (fun k => coef_bound k) hns).contDiffAt.comp q hV2
    have hfun : (fun r : P7 => point (r.1.1 i) ((r.1.2 r.2.2.1) i)) =
        fun r : P7 => cosR (‖(r.1.2 r.2.2.1) i‖ ^ 2) • (r.1.1 i) +
          sincR (‖(r.1.2 r.2.2.1) i‖ ^ 2) • ((r.1.2 r.2.2.1) i) := by
      funext r; exact point_series _ _
    rw [hfun]
    exact (hc.smul (hXi i)).add (hs.smul hV)
  -- first component
  have hfirst : ContDiffAt ℝ 2 (fun r : P7 =>
      fun i : Fin 7 => M3P.Q r.2 ((1 + r.2.2.2.1 i) • point (r.1.1 i) ((r.1.2 r.2.2.1) i))) q := by
    refine contDiffAt_pi.mpr fun i => ?_
    have hQ : ContDiffAt ℝ 2 (fun r : P7 => M3P.Q r.2) q := by
      simpa [M3P.Q] using contDiffAt_const.add hA
    have hscaled : ContDiffAt ℝ 2 (fun r : P7 =>
        (1 + r.2.2.2.1 i) • point (r.1.1 i) ((r.1.2 r.2.2.1) i)) q :=
      (contDiffAt_const.add (hsi i)).smul (hP i)
    exact hQ.clm_apply hscaled
  -- second component
  have hsecond : ContDiffAt ℝ 2 (fun r : P7 =>
      (adj (M3P.Q r.2)).comp (M3P.Q r.2) - (1 : M3P.Mat) + M3P.spinL r.2.2.2.2) q := by
    have hQ : ContDiffAt ℝ 2 (fun r : P7 => M3P.Q r.2) q := by
      simpa [M3P.Q] using contDiffAt_const.add hA
    have hadj : ContDiffAt ℝ 2 (fun r : P7 => adj (M3P.Q r.2)) q :=
      (ContinuousLinearMap.contDiff adj).contDiffAt.comp q hQ
    have hcomp : ContDiffAt ℝ 2 (fun r : P7 => (adj (M3P.Q r.2)).comp (M3P.Q r.2)) q :=
      hadj.clm_comp hQ
    have hspin : ContDiffAt ℝ 2 (fun r : P7 => M3P.spinL r.2.2.2.2) q :=
      (ContinuousLinearMap.contDiff M3P.spinL).contDiffAt.comp q hw
    exact (hcomp.sub contDiffAt_const).add hspin
  have heq : chartJoint = fun r : P7 =>
      ((fun i : Fin 7 => M3P.Q r.2 ((1 + r.2.2.2.1 i) • point (r.1.1 i) ((r.1.2 r.2.2.1) i))),
      (adj (M3P.Q r.2)).comp (M3P.Q r.2) - (1 : M3P.Mat) + M3P.spinL r.2.2.2.2) := by
    funext r; rfl
  rw [heq]
  exact hfirst.prodMk hsecond

end Sphere.Proofs.M528Work.Finish


namespace Sphere.Proofs.M528Work.Finish

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P

section PartialDeriv

variable {P U F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The partial derivative in the second variable. -/
def pderiv (Φ : P × U → F) (q : P × U) : U →L[ℝ] F :=
  fderiv ℝ (fun u : U => Φ (q.1, u)) q.2

lemma pderiv_eq_comp (Φ : P × U → F) (q : P × U) (hΦ : DifferentiableAt ℝ Φ q) :
    pderiv Φ q = (fderiv ℝ Φ q).comp (ContinuousLinearMap.inr ℝ P U) := by
  have h := hΦ.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
  simpa [pderiv, Function.comp_def] using h.fderiv

/-- If `Φ` is `C²`, the partial derivative `pderiv Φ` is `C¹`. -/
lemma contDiffAt_pderiv_two (Φ : P × U → F) {q : P × U}
    (hΦ : ContDiffAt ℝ 2 Φ q) :
    ContDiffAt ℝ 1 (fun q : P × U => pderiv Φ q) q := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ Φ) q := by
    simpa using hΦ.fderiv_right (m := 1) (by norm_num)
  have hlin : ContDiff ℝ 1
      (fun A : (P × U) →L[ℝ] F => A.comp (ContinuousLinearMap.inr ℝ P U)) :=
    (((ContinuousLinearMap.compL ℝ U (P × U) F).flip
      (ContinuousLinearMap.inr ℝ P U)).contDiff)
  have hcomp : ContDiffAt ℝ 1
      (fun q : P × U => (fderiv ℝ Φ q).comp (ContinuousLinearMap.inr ℝ P U)) q :=
    hlin.contDiffAt.comp q hfd
  have hev : ∀ᶠ q' in 𝓝 q, DifferentiableAt ℝ Φ q' := by
    filter_upwards [hΦ.eventually (by simp)] with q' hq'
    exact hq'.differentiableAt (by norm_num)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hev] with q' hq'
  exact pderiv_eq_comp Φ q' hq'

/-- If `Φ` is `C¹`, the partial derivative `pderiv Φ` is continuous. -/
lemma contDiffAt_pderiv_one (Φ : P × U → F) {q : P × U}
    (hΦ : ContDiffAt ℝ 1 Φ q) :
    ContDiffAt ℝ 0 (fun q : P × U => pderiv Φ q) q := by
  have hfd : ContDiffAt ℝ 0 (fderiv ℝ Φ) q := by
    simpa using hΦ.fderiv_right (m := 0) (by norm_num)
  have hlin : ContDiff ℝ 0
      (fun A : (P × U) →L[ℝ] F => A.comp (ContinuousLinearMap.inr ℝ P U)) :=
    (((ContinuousLinearMap.compL ℝ U (P × U) F).flip
      (ContinuousLinearMap.inr ℝ P U)).contDiff)
  have hcomp : ContDiffAt ℝ 0
      (fun q : P × U => (fderiv ℝ Φ q).comp (ContinuousLinearMap.inr ℝ P U)) q :=
    hlin.contDiffAt.comp q hfd
  have hev : ∀ᶠ q' in 𝓝 q, DifferentiableAt ℝ Φ q' := by
    filter_upwards [hΦ.eventually (by simp)] with q' hq'
    exact hq'.differentiableAt (by norm_num)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hev] with q' hq'
  exact pderiv_eq_comp Φ q' hq'

/-- Second partial derivative in the second variable. -/
def pderiv2 (Φ : P × U → F) (q : P × U) : U →L[ℝ] (U →L[ℝ] F) :=
  pderiv (fun q : P × U => pderiv Φ q) q

lemma continuousAt_pderiv2 (Φ : P × U → F) {q : P × U}
    (hΦ : ContDiffAt ℝ 2 Φ q) :
    ContinuousAt (fun q : P × U => pderiv2 Φ q) q := by
  have h1 := contDiffAt_pderiv_two Φ hΦ
  have h2 := contDiffAt_pderiv_one (fun q : P × U => pderiv Φ q) h1
  have h2' : ContDiffAt ℝ 0 (fun q : P × U => pderiv2 Φ q) q := by
    simpa [pderiv2] using h2
  exact h2'.continuousAt

end PartialDeriv

noncomputable instance instSemiCLMSingle :
    SeminormedAddCommGroup (M3P.Dom 7 →L[ℝ] M3P.Cod 7) :=
  @ContinuousLinearMap.toSeminormedAddCommGroup ℝ ℝ (M3P.Dom 7) (M3P.Cod 7)
    _ _ _ _ _ _ (RingHom.id ℝ) _

noncomputable instance instNormCLMSingle :
    NormedAddCommGroup (M3P.Dom 7 →L[ℝ] M3P.Cod 7) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (M3P.Dom 7) (M3P.Cod 7)
    _ _ _ _ _ _ (RingHom.id ℝ) _

noncomputable instance instSpaceCLMSingle :
    NormedSpace ℝ (M3P.Dom 7 →L[ℝ] M3P.Cod 7) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (M3P.Dom 7) (M3P.Cod 7)
    _ _ _ _ _ _ (RingHom.id ℝ) _ ℝ _ _ _

noncomputable instance instSemiCLM2DomCod :
    SeminormedAddCommGroup (M3P.Dom 7 →L[ℝ] (M3P.Dom 7 →L[ℝ] M3P.Cod 7)) :=
  @ContinuousLinearMap.toSeminormedAddCommGroup ℝ ℝ (M3P.Dom 7) (M3P.Dom 7 →L[ℝ] M3P.Cod 7)
    _ _ _ _ _ _ (RingHom.id ℝ) _

noncomputable instance instNormCLM2DomCod :
    NormedAddCommGroup (M3P.Dom 7 →L[ℝ] (M3P.Dom 7 →L[ℝ] M3P.Cod 7)) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (M3P.Dom 7) (M3P.Dom 7 →L[ℝ] M3P.Cod 7)
    _ _ _ _ _ _ (RingHom.id ℝ) _

noncomputable instance instSpaceCLM2DomCod :
    NormedSpace ℝ (M3P.Dom 7 →L[ℝ] (M3P.Dom 7 →L[ℝ] M3P.Cod 7)) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (M3P.Dom 7) (M3P.Dom 7 →L[ℝ] M3P.Cod 7)
    _ _ _ _ _ _ (RingHom.id ℝ) _ ℝ _ _ _

/-- Uniform derivative bounds for the slice chart in the slice coordinate. -/
theorem chart_deriv_bounds_uniform :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
      ∀ (X : Points 7) (L : Vec 11 →L[ℝ] Points 7) (u : M3P.Dom 7),
        ‖X‖ ≤ 1 → ‖L‖ ≤ 10 → ‖u‖ ≤ 1 / 20 →
        ‖fderiv ℝ (M3P.chart X L.toLinearMap) u‖ ≤ C1 ∧
        ‖fderiv ℝ (fderiv ℝ (M3P.chart X L.toLinearMap)) u‖ ≤ C2 := by
  let KZ : Set (Points 7) := Metric.closedBall 0 1
  let KL : Set (Vec 11 →L[ℝ] Points 7) := Metric.closedBall 0 10
  let KU : Set (M3P.Dom 7) := Metric.closedBall 0 (1 / 20)
  let K : Set P7 := (KZ ×ˢ KL) ×ˢ KU
  have hK : IsCompact K :=
    ((isCompact_closedBall (0 : Points 7) 1).prod
      (isCompact_closedBall (0 : Vec 11 →L[ℝ] Points 7) 10)).prod
      (isCompact_closedBall (0 : M3P.Dom 7) (1 / 20))
  have hmem : ∀ q ∈ K, ‖q.1.2‖ ≤ 10 ∧ ‖q.2‖ ≤ 1 / 20 := by
    rintro q ⟨⟨hX, hL⟩, hU⟩
    constructor
    · simpa [KL, Metric.mem_closedBall, dist_zero_right] using hL
    · simpa [KU, Metric.mem_closedBall, dist_zero_right] using hU
  let F1 : P7 → (M3P.Dom 7 →L[ℝ] M3P.Cod 7) := fun q => pderiv chartJoint q
  let F2 : P7 → (M3P.Dom 7 →L[ℝ] (M3P.Dom 7 →L[ℝ] M3P.Cod 7)) :=
    fun q => pderiv2 chartJoint q
  have hF1cont : ContinuousOn F1 K := by
    intro q hq
    obtain ⟨hL, hu⟩ := hmem q hq
    have hc2 := chartJoint_contDiffAt q hL hu
    exact (contDiffAt_pderiv_two chartJoint hc2).continuousAt.continuousWithinAt
  have hF2cont : ContinuousOn F2 K := by
    intro q hq
    obtain ⟨hL, hu⟩ := hmem q hq
    have hc2 := chartJoint_contDiffAt q hL hu
    exact (continuousAt_pderiv2 chartJoint hc2).continuousWithinAt
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn hF1cont
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn hF2cont
  refine ⟨max C1 0, max C2 0, le_max_right _ _, le_max_right _ _, ?_⟩
  intro X L u hX hL hu
  have hq : ((X, L), u) ∈ K := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [KZ, Metric.mem_closedBall, dist_zero_right] using hX
    · simpa [KL, Metric.mem_closedBall, dist_zero_right] using hL
    · simpa [KU, Metric.mem_closedBall, dist_zero_right] using hu
  have h1 := hC1 ((X, L), u) hq
  have h2 := hC2 ((X, L), u) hq
  have hF1eq : F1 ((X, L), u) = fderiv ℝ (M3P.chart X L.toLinearMap) u := rfl
  have hF2eq : F2 ((X, L), u) =
      fderiv ℝ (fderiv ℝ (M3P.chart X L.toLinearMap)) u := rfl
  rw [hF1eq] at h1
  rw [hF2eq] at h2
  exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _)⟩

end Sphere.Proofs.M528Work.Finish
