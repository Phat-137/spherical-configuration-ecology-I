import SphereWork.M528.M2Analytic

noncomputable section
set_option maxHeartbeats 400000
open scoped Topology BigOperators
namespace Sphere.Proofs.M528Work

open Sphere Sphere.Tasks Sphere.Proofs.M526Work Filter

/-- The critical exponent is positive. -/
lemma sevenThreshold_pos (h523 : M523) : 0 < sevenThreshold := by
  have h := h523.1
  linarith

/-- The critical exponent is nonzero. -/
lemma sevenThreshold_ne_zero (h523 : M523) : sevenThreshold ≠ 0 :=
  (sevenThreshold_pos h523).ne'

/-- `sevenCoef 2 sevenThreshold codeM = 0`. -/
lemma sevenCoef_two_threshold_zero (h523 : M523) :
    sevenCoef 2 sevenThreshold codeM = 0 :=
  (h523.2.2.2 sevenThreshold (sevenThreshold_pos h523)).2.1.mpr rfl

/-- The s-derivative `A_s` at the critical exponent is positive. -/
lemma sevenCoef_two_threshold_deriv_pos (h523 : M523) :
    0 < deriv (fun s : ℝ => sevenCoef 2 s codeM) sevenThreshold :=
  h523.2.2.1

/-- The M-derivative `K` of the quadratic coefficient. -/
def sevenK : ℝ := deriv (sevenCoef 2 sevenThreshold) codeM

/-- The s-derivative `A_s` of the quadratic coefficient at the threshold. -/
def sevenAs : ℝ := deriv (fun s : ℝ => sevenCoef 2 s codeM) sevenThreshold

/-- `Ξ = K - L B` is positive. -/
lemma sevenXi_pos (h523 : M523) (h524 : M524) : 0 < sevenXi sevenThreshold := by
  have h := h524.1
  have he : 0 < Real.exp (-codeM * sevenThreshold) := Real.exp_pos _
  nlinarith only [h, he]

lemma sevenAs_pos (h523 : M523) : 0 < sevenAs :=
  sevenCoef_two_threshold_deriv_pos h523

/-- The derivative of the joint Taylor coefficient along `(ρ,1)`. -/
lemma sevenCoef_two_joint_fderiv_apply {s0 : ℝ} (hs : s0 ≠ 0) (ρ : ℝ) :
    fderiv ℝ (fun q : P2 => sevenCoef 2 q.1 q.2) (s0, codeM) (ρ, 1) =
      ρ * fderiv ℝ (fun q : P2 => sevenCoef 2 q.1 q.2) (s0, codeM) (1, 0) +
        fderiv ℝ (fun q : P2 => sevenCoef 2 q.1 q.2) (s0, codeM) (0, 1) := by
  let D := fderiv ℝ (fun q : P2 => sevenCoef 2 q.1 q.2) (s0, codeM)
  have h : (ρ, (1 : ℝ)) = ρ • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [h, map_add, map_smul, smul_eq_mul]

/-- The `s`-direction partial derivative at `(s0, codeM)` is the derivative
in `s` of `sevenCoef 2 s codeM`. -/
lemma sevenCoef_two_fderiv_fst {s0 : ℝ} (hs : s0 ≠ 0) :
    fderiv ℝ (fun q : P2 => sevenCoef 2 q.1 q.2) (s0, codeM) (1, 0) =
      deriv (fun s : ℝ => sevenCoef 2 s codeM) s0 := by
  let F : P2 → ℝ := fun q => sevenCoef 2 q.1 q.2
  have hF : HasFDerivAt F (fderiv ℝ F (s0, codeM)) (s0, codeM) :=
    sevenCoef_joint_hasFDerivAt 2 hs
  let c : ℝ → P2 := fun s => (s, codeM)
  have hc : HasDerivAt c (1, (0 : ℝ)) s0 := by
    dsimp [c]
    exact (hasDerivAt_id s0).prodMk (hasDerivAt_const s0 codeM)
  have hcomp := hF.comp_hasDerivAt s0 hc
  have hfun : F ∘ c = fun s : ℝ => sevenCoef 2 s codeM := rfl
  rw [hfun] at hcomp
  have hdiff : DifferentiableAt ℝ (fun s : ℝ => sevenCoef 2 s codeM) s0 := by
    by_contra hnd
    have hz := deriv_zero_of_not_differentiableAt hnd
    -- the function is differentiable since the joint coefficient is analytic
    have hFd : DifferentiableAt ℝ F (s0, codeM) := (sevenCoef_joint_analytic 2 hs).differentiableAt
    have hc' : HasDerivAt c (1, (0 : ℝ)) s0 := hc
    have := hFd.hasFDerivAt.comp_hasDerivAt s0 hc'
    rw [hfun] at this
    exact hnd this.differentiableAt
  have h2 : HasDerivAt (fun s : ℝ => sevenCoef 2 s codeM)
      (deriv (fun s : ℝ => sevenCoef 2 s codeM) s0) s0 := hdiff.hasDerivAt
  exact hcomp.unique h2

/-- The `M`-direction partial derivative at `(s0, codeM)` is `∂_M sevenCoef`. -/
lemma sevenCoef_two_fderiv_snd {s0 : ℝ} (hs : s0 ≠ 0) :
    fderiv ℝ (fun q : P2 => sevenCoef 2 q.1 q.2) (s0, codeM) (0, 1) =
      deriv (sevenCoef 2 s0) codeM := by
  let F : P2 → ℝ := fun q => sevenCoef 2 q.1 q.2
  have hF : HasFDerivAt F (fderiv ℝ F (s0, codeM)) (s0, codeM) :=
    sevenCoef_joint_hasFDerivAt 2 hs
  let c : ℝ → P2 := fun m => (s0, m)
  have hc : HasDerivAt c ((0 : ℝ), (1 : ℝ)) codeM := by
    dsimp [c]
    exact (hasDerivAt_const codeM s0).prodMk (hasDerivAt_id codeM)
  have hcomp := hF.comp_hasDerivAt codeM hc
  have hfun : F ∘ c = fun m : ℝ => sevenCoef 2 s0 m := rfl
  rw [hfun] at hcomp
  have h2 : HasDerivAt (fun m : ℝ => sevenCoef 2 s0 m)
      (deriv (sevenCoef 2 s0) codeM) codeM :=
    (sevenCoef_differentiableAt 2 s0).hasDerivAt
  exact hcomp.unique h2

/-- Linear expansion of `sevenCoef 2` along `s = s_7 + ρδ`, `M = codeM + δ`. -/
lemma sevenCoef_two_window_tendsto (h523 : M523) (ρ : ℝ) :
    Tendsto (fun δ : ℝ => sevenCoef 2 (sevenThreshold + ρ * δ) (codeM + δ) / δ)
      (𝓝[>] (0 : ℝ)) (𝓝 (sevenK + ρ * sevenAs)) := by
  let F : P2 → ℝ := fun q => sevenCoef 2 q.1 q.2
  have hs : sevenThreshold ≠ 0 := sevenThreshold_ne_zero h523
  have hFd : HasFDerivAt F (fderiv ℝ F (sevenThreshold, codeM)) (sevenThreshold, codeM) :=
    sevenCoef_joint_hasFDerivAt 2 hs
  let c : ℝ → P2 := fun δ => (sevenThreshold + ρ * δ, codeM + δ)
  have hc : HasDerivAt c (ρ, (1 : ℝ)) 0 := by
    dsimp [c]
    have h1 : HasDerivAt (fun δ : ℝ => sevenThreshold + ρ * δ) ρ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ρ).const_add sevenThreshold
    exact h1.prodMk ((hasDerivAt_id (0 : ℝ)).const_add codeM)
  have hFd' : HasFDerivAt F (fderiv ℝ F (sevenThreshold, codeM)) (c 0) := by
    simpa [c] using hFd
  have hcomp := hFd'.comp_hasDerivAt 0 hc
  have hderiv : fderiv ℝ F (sevenThreshold, codeM) (ρ, 1) = sevenK + ρ * sevenAs := by
    rw [sevenCoef_two_joint_fderiv_apply hs ρ, sevenCoef_two_fderiv_fst hs,
      sevenCoef_two_fderiv_snd hs]
    dsimp [sevenK, sevenAs]
    ring
  rw [hderiv] at hcomp
  have h0 : F (c 0) = 0 := by
    dsimp [F, c]
    simpa using sevenCoef_two_threshold_zero h523
  have hslope := hcomp.tendsto_slope_zero_right
  have hlim : Tendsto (fun δ : ℝ => (F (c δ) - F (c 0)) / δ) (𝓝[>] (0 : ℝ))
      (𝓝 (sevenK + ρ * sevenAs)) := by
    simpa [zero_add, zero_sub, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using hslope
  simpa [F, c, sevenCoef_two_threshold_zero h523, sub_zero] using hlim

/-- Continuity of `sevenCoef 3` along the window. -/
lemma sevenCoef_three_window_tendsto (h523 : M523) (ρ : ℝ) :
    Tendsto (fun δ : ℝ => sevenCoef 3 (sevenThreshold + ρ * δ) (codeM + δ))
      (𝓝[>] (0 : ℝ)) (𝓝 (sevenCoef 3 sevenThreshold codeM)) := by
  have hs : sevenThreshold ≠ 0 := sevenThreshold_ne_zero h523
  have hc : Continuous (fun δ : ℝ => (sevenThreshold + ρ * δ, codeM + δ)) :=
    (continuous_const.add (continuous_const.mul continuous_id)).prodMk
      (continuous_const.add continuous_id)
  have hc0 : ContinuousAt (fun δ : ℝ => (sevenThreshold + ρ * δ, codeM + δ)) (0:ℝ) :=
    hc.continuousAt
  have hg0 : ContinuousAt (fun q : P2 => sevenCoef 3 q.1 q.2)
      ((fun δ : ℝ => (sevenThreshold + ρ * δ, codeM + δ)) 0) := by
    have hp : (fun δ : ℝ => (sevenThreshold + ρ * δ, codeM + δ)) 0 = (sevenThreshold, codeM) := by
      ext <;> simp
    rw [hp]
    exact (sevenCoef_joint_analytic 3 hs).continuousAt
  have hcomp : ContinuousAt (fun δ : ℝ => sevenCoef 3 (sevenThreshold + ρ * δ) (codeM + δ)) 0 :=
    ContinuousAt.comp (g := fun q : P2 => sevenCoef 3 q.1 q.2)
      (f := fun δ : ℝ => (sevenThreshold + ρ * δ, codeM + δ)) hg0 hc0
  have ht := hcomp.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ))
  simpa only [mul_zero, add_zero] using ht

end Sphere.Proofs.M528Work
