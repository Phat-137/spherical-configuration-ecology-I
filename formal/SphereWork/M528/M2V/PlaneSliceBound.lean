import SphereWork.M528.M2V.PlaneJoint
import SphereWork.M528.M2V.QuarticDerivBound

/-!
# Uniform first-derivative bound for the plane Taylor remainder

From the joint analyticity of `(s,m,u) ↦ planeR s m u` we get a uniform
bound `‖fderiv (planeR s m) u‖ ≤ C ‖u‖³` on a fixed small ball around `u = 0`,
uniform over the parameter window.
-/

set_option maxHeartbeats 4000000

noncomputable section
open scoped Topology BigOperators Filter
open Filter Set

namespace Sphere.Proofs.M528Work.M2V

open Sphere Sphere.Tasks
open Sphere.Proofs.M527Work

private def shiftL : V2 →L[ℝ] Q4 :=
  (0 : V2 →L[ℝ] ℝ).prod
    ((0 : V2 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ V2))

private lemma shiftL_apply (u : V2) : shiftL u = (0, (0, u)) := by
  ext <;> simp [shiftL]

private lemma norm_shiftL_le : ‖shiftL‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound shiftL (by norm_num) ?_
  intro u
  rw [shiftL_apply]
  simp [Prod.norm_def]

private lemma q4_norm_le (s m : ℝ) (u : V2) (a b c : ℝ)
    (hs : |s - sevenThreshold| ≤ a) (hm : |m - codeM| ≤ b) (hu : ‖u‖ ≤ c) :
    ‖((s, (m, u)) : Q4) - (sevenThreshold, (codeM, (0 : V2)))‖ ≤ max a (max b c) := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · have h : ‖s - sevenThreshold‖ ≤ a := by simpa [Real.norm_eq_abs] using hs
    exact le_trans h (le_max_left _ _)
  · rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have h : ‖m - codeM‖ ≤ b := by simpa [Real.norm_eq_abs] using hm
      exact le_trans h (le_trans (le_max_left _ _) (le_max_right _ _))
    · have h : ‖u - (0 : V2)‖ ≤ c := by simpa using hu
      exact le_trans h (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Uniform third-order bound for the derivative of the plane Taylor
remainder: there are constants `r0, R0, C > 0` such that for every parameter
in the window and every `‖u‖ ≤ R0`,
`‖fderiv (planeR s m) u‖ ≤ C ‖u‖³`. -/
theorem planeR_fderiv_bound_uniform (hM523 : M523) :
    ∃ r0 R0 C : ℝ, 0 < r0 ∧ 0 < R0 ∧ 0 < C ∧
      ∀ (s m : ℝ) (u : V2),
        |s - sevenThreshold| < r0 → |m - codeM| < r0 → ‖u‖ ≤ R0 →
          ‖fderiv ℝ (planeR s m) u‖ ≤ C * ‖u‖ ^ 3 := by
  obtain ⟨rJ, CJ, hrJ, hCJ, hAnJ, h4J⟩ :=
    analytic_fourth_bound_ball (jointR_analytic hM523)
  obtain ⟨rQ, CQ, hrQ, hCQ, hQuad⟩ := planeR_quartic hM523
  have hcode0 : 0 < codeM := Sphere.Proofs.M526Work.codeM_pos
  have hcodeq : 0 < 1 / 4 - codeM := sub_pos.mpr Sphere.Proofs.M526Work.codeM_quarter
  let r0 : ℝ := min (rJ / 4) (min rQ (min (codeM / 2) (1 / 4 - codeM)))
  have hr0 : 0 < r0 := by
    refine lt_min (div_pos hrJ (by norm_num)) ?_
    exact lt_min hrQ (lt_min (by positivity) hcodeq)
  let R0 : ℝ := r0 / 4
  have hR0 : 0 < R0 := by positivity
  let C1 : ℝ := CJ + 1
  have hC1pos : 0 < C1 := by dsimp [C1]; linarith
  refine ⟨r0, R0, C1, hr0, hR0, hC1pos, ?_⟩
  intro s m u hs hm hu
  have hsJ : |s - sevenThreshold| < rJ := by
    have hle : r0 ≤ rJ / 4 := min_le_left _ _
    have := lt_of_lt_of_le hs hle
    linarith [hrJ]
  have hmJ : |m - codeM| < rJ := by
    have hle : r0 ≤ rJ / 4 := min_le_left _ _
    have := lt_of_lt_of_le hm hle
    linarith [hrJ]
  -- membership in the joint analyticity ball
  let q0 : Q4 := (sevenThreshold, (codeM, (0 : V2)))
  let p0 : Q4 := (s, (m, (0 : V2)))
  have hr0_le_J : r0 ≤ rJ / 4 := min_le_left _ _
  have hslice_eq : ∀ (s m : ℝ),
      (fun v : V2 => jointR ((s, (m, (0 : V2))) + shiftL v)) = planeR s m := by
    intro s m
    funext v
    have hp : ((s, (m, (0 : V2))) : Q4) + shiftL v = (s, (m, v)) := by
      ext <;> simp [shiftL_apply]
    rw [hp]
    rfl
  have hmem_of : ∀ v : V2, ‖v‖ < r0 → p0 + shiftL v ∈ Metric.ball q0 rJ := by
    intro v hv
    have hv0 : ‖v‖ < r0 := hv
    have hplus : p0 + shiftL v = (s, (m, v)) := by
      ext <;> simp [p0, shiftL_apply]
    rw [Metric.mem_ball, dist_eq_norm, hplus]
    have h := q4_norm_le (s := s) (m := m) (u := v) (a := r0) (b := r0) (c := r0)
      (le_of_lt hs) (le_of_lt hm) (le_of_lt hv0)
    have hrlt : max r0 (max r0 r0) < rJ := by
      have : max r0 (max r0 r0) = r0 := by simp
      rw [this]
      linarith [hrJ, hr0_le_J]
    exact lt_of_le_of_lt h hrlt
  have hslice_an : ∀ v ∈ Metric.ball (0 : V2) r0, AnalyticAt ℝ (planeR s m) v := by
    intro v hv
    have hv0 : ‖v‖ < r0 := by simpa [Metric.mem_ball, dist_zero_right] using hv
    have hmem : p0 + shiftL v ∈ Metric.ball q0 rJ := hmem_of v hv0
    have hcomp : AnalyticAt ℝ (fun w : V2 => jointR (p0 + shiftL w)) v :=
      analyticAt_comp_affine (x := v) (p0 := p0) (L := shiftL) (hAnJ (p0 + shiftL v) hmem)
    have heq : (fun w : V2 => jointR (p0 + shiftL w)) = planeR s m := by
      simpa [p0] using hslice_eq s m
    rwa [heq] at hcomp
  have hslice_h4 : ∀ v ∈ Metric.ball (0 : V2) r0,
      ‖iteratedFDeriv ℝ 4 (planeR s m) v‖ ≤ CJ := by
    intro v hv
    have hv0 : ‖v‖ < r0 := by simpa [Metric.mem_ball, dist_zero_right] using hv
    have hmem : p0 + shiftL v ∈ Metric.ball q0 rJ := hmem_of v hv0
    have hcd : ContDiffOn ℝ 4 jointR (Metric.ball q0 rJ) := by
      intro q hq
      exact (hAnJ q hq).contDiffAt (n := 4) |>.contDiffWithinAt
    have hbound := norm_iteratedFDeriv_four_comp_affine_le (s := Metric.ball q0 rJ)
      Metric.isOpen_ball hcd hmem
    have heq : (fun w : V2 => jointR (p0 + shiftL w)) = planeR s m := by
      simpa [p0] using hslice_eq s m
    rw [heq] at hbound
    have hL : ‖shiftL‖ ^ 4 ≤ 1 := by
      have hle := norm_shiftL_le
      have hpow : ‖shiftL‖ ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hle 4
      norm_num at hpow ⊢
      exact hpow
    have hJ := h4J (p0 + shiftL v) hmem
    calc ‖iteratedFDeriv ℝ 4 (planeR s m) v‖
        ≤ ‖iteratedFDeriv ℝ 4 jointR (p0 + shiftL v)‖ * ‖shiftL‖ ^ 4 := hbound
      _ ≤ CJ * 1 := by
          exact mul_le_mul hJ hL (by positivity) hCJ
      _ = CJ := mul_one _
  -- smallness of m for the quartic bound
  have hr0_le_q : r0 ≤ rQ := (min_le_right _ _).trans (min_le_left _ _)
  have hr0_le_m : r0 ≤ codeM / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr0_le_q4 : r0 ≤ 1 / 4 - codeM :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmpos : 0 < m := by
    have hlt : |m - codeM| < codeM / 2 := lt_of_lt_of_le hm hr0_le_m
    have h := (abs_lt.mp hlt).1
    linarith
  have hmq : m < 1 / 4 := by
    have hlt : |m - codeM| < 1 / 4 - codeM := lt_of_lt_of_le hm hr0_le_q4
    have h := (abs_lt.mp hlt).2
    linarith
  have hs_lt_q : |s - sevenThreshold| < rQ := lt_of_lt_of_le hs hr0_le_q
  have hm_lt_q : |m - codeM| < rQ := lt_of_lt_of_le hm hr0_le_q
  -- zero value at origin
  have hzero : planeR s m 0 = 0 := by
    have hpc0 : planeCoordCLM (0 : V2) = 0 := by
      ext i
      fin_cases i <;> simp [planeCoordCLM_apply, facetPoint]
    have hsq0 : Sphere.Proofs.M526Work.gapSquare (0 : Vec 3) = 0 := by
      simp [Sphere.Proofs.M526Work.gapSquare]
    have hpr0 : Sphere.Proofs.M526Work.gapProduct (0 : Vec 3) = 0 := by
      simp [Sphere.Proofs.M526Work.gapProduct]
    simp [planeR, planeQ, hpc0, hsq0, hpr0]
  have hRlt : 2 * R0 < r0 := by dsimp [R0]; linarith
  have hquartic_ball : ∀ v ∈ Metric.ball (0 : V2) r0,
      |planeR s m v| ≤ CQ * ‖v‖ ^ 4 := by
    intro v hv
    have hv0 : ‖v‖ < r0 := by simpa [Metric.mem_ball, dist_zero_right] using hv
    exact hQuad s m v hs_lt_q hm_lt_q (lt_of_lt_of_le hv0 hr0_le_q) hmpos hmq
  have hbound := fderiv_bound_of_quartic (f := planeR s m) (r := r0) (R := R0)
    (C4 := CJ) (C0 := CQ) hr0 (by positivity) hRlt hCJ hCQ hslice_an hslice_h4
    hquartic_ball hzero u hu
  have hCJle : CJ ≤ C1 := by dsimp [C1]; linarith
  calc ‖fderiv ℝ (planeR s m) u‖ ≤ CJ * ‖u‖ ^ 3 := hbound
    _ ≤ C1 * ‖u‖ ^ 3 := by
        gcongr

end Sphere.Proofs.M528Work.M2V
