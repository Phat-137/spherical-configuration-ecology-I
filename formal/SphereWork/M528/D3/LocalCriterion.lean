import SphereWork.M528.D3.PenaltyHessian

/-!
# Localization of ball minimizers for the exponential penalty

This proves the quantitative localization part of Section 7.2 uniformly in the
parameter `s ∈ K`.
-/

noncomputable section
open scoped BigOperators Topology
open Filter Set

namespace Sphere.Proofs.M528Work.D3
open Sphere Sphere.Tasks

set_option maxHeartbeats 4000000

variable {d k : ℕ} (D : LocalData d k)

/-- First-order remainder estimate for one constraint function. -/
lemma delta_deriv_bound (i : Fin k) {R : ℝ} (hR : R ≤ D.r0) {x y : Vec d}
    (hx : x ∈ Metric.closedBall (0 : Vec d) R)
    (hy : y ∈ Metric.closedBall (0 : Vec d) R) :
    |(D.a i x - D.a i y) - fderiv ℝ (D.a i) 0 (x - y)| ≤ D.A2 * R * ‖x - y‖ := by
  have hsub : Metric.closedBall (0 : Vec d) R ⊆ Metric.closedBall (0 : Vec d) D.r0 :=
    Metric.closedBall_subset_closedBall hR
  let F : Vec d → ℝ := fun z => D.a i z - fderiv ℝ (D.a i) 0 z
  have hdiff : ∀ z ∈ Metric.closedBall (0 : Vec d) R, DifferentiableAt ℝ F z := by
    intro z hz
    have hz0 := hsub hz
    have ha : DifferentiableAt ℝ (D.a i) z :=
      (D.haC2 i z hz0).differentiableAt (by norm_num)
    have hl : DifferentiableAt ℝ (fun w => fderiv ℝ (D.a i) 0 w) z :=
      (fderiv ℝ (D.a i) 0).differentiableAt
    exact ha.sub hl
  have hfd : ∀ z ∈ Metric.closedBall (0 : Vec d) R, ‖fderiv ℝ F z‖ ≤ D.A2 * R := by
    intro z hz
    have hz0 := hsub hz
    have ha : DifferentiableAt ℝ (D.a i) z :=
      (D.haC2 i z hz0).differentiableAt (by norm_num)
    have hl : DifferentiableAt ℝ (fun w => fderiv ℝ (D.a i) 0 w) z :=
      (fderiv ℝ (D.a i) 0).differentiableAt
    have hder : fderiv ℝ F z = fderiv ℝ (D.a i) z - fderiv ℝ (D.a i) 0 := by
      unfold F
      rw [fderiv_fun_sub ha hl]
      rw [ContinuousLinearMap.fderiv]
    have hzb : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    rw [hder]
    exact (grad_a_diff_bound D i hz0).trans (mul_le_mul_of_nonneg_left hzb D.hA2)
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := F) (s := Metric.closedBall (0 : Vec d) R) (C := D.A2 * R)
    hdiff hfd (convex_closedBall 0 R) hy hx
  have hrel : (D.a i x - D.a i y) - fderiv ℝ (D.a i) 0 (x - y) = F x - F y := by
    dsimp [F]
    rw [map_sub]
    ring
  rw [hrel, ← Real.norm_eq_abs]
  simpa [norm_sub_rev] using hmv

/-- If the exponential remainder at `t` is at most a small `ε`, then `|t| ≤ 2√ε`. -/
lemma abs_le_two_sqrt_of_exp_sub_le {t ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (h : Real.exp t - 1 - t ≤ ε) : |t| ≤ 2 * Real.sqrt ε := by
  have hge := exp_sub_linear_ge t
  by_cases ht : |t| ≤ 1
  · have hden : 1 + |t| ≤ 2 := by linarith
    have hle1 : t ^ 2 / (2 * (1 + |t|)) ≥ t ^ 2 / 4 := by
      have hpos : 0 < 2 * (1 + |t|) := by positivity
      calc t ^ 2 / 4 = t ^ 2 / (2 * 2) := by ring
        _ ≤ t ^ 2 / (2 * (1 + |t|)) := by
          exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by nlinarith)
    have hsq : t ^ 2 ≤ 4 * ε := by
      have h1 : t ^ 2 / 4 ≤ ε := hle1.trans (hge.trans h)
      nlinarith
    have habs : |t| ^ 2 ≤ (2 * Real.sqrt ε) ^ 2 := by
      rw [sq_abs]
      have hsqrt : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt hε
      nlinarith
    have hnon : 0 ≤ 2 * Real.sqrt ε := by positivity
    exact le_of_sq_le_sq habs hnon
  · push Not at ht
    have hden : 1 + |t| ≤ 2 * |t| := by linarith
    have hfrac : |t| / 4 ≤ t ^ 2 / (2 * (1 + |t|)) := by
      have hsq : t ^ 2 = |t| ^ 2 := by rw [sq_abs]
      rw [hsq]
      have hle : |t| ^ 2 / (2 * (1 + |t|)) ≥ |t| ^ 2 / (2 * (2 * |t|)) := by
        apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        linarith
      have he : |t| ^ 2 / (2 * (2 * |t|)) = |t| / 4 := by
        have htpos : 0 < |t| := by linarith
        field_simp [htpos.ne']
        ring
      linarith
    have hle : |t| / 4 ≤ ε := hfrac.trans (hge.trans h)
    have hle1' : |t| ≤ 1 := by linarith
    linarith

/-- Quantitative localization of any ball minimizer: displacement `O(h)`, active
normalized exponents converge to `Da_i(0) y`, and inactive constraints are
strictly separated. -/
theorem localization_facts :
    ∃ r > 0, r ≤ D.r0 ∧ ∃ C1 > 0, ∃ C2 > 0, ∃ h0 > 0,
      ∀ s ∈ D.K, ∀ h ∈ Set.Ioo (0 : ℝ) h0, ∀ x : Vec d,
        minimizesBall (highPenalty (D.g s) D.a D.c (1 / h)) r x →
          ‖x‖ ≤ C1 * h ∧
          (∀ i ∈ D.I, |D.a i x / h - fderiv ℝ (D.a i) 0 (D.y s)| ≤ C2 * Real.sqrt h) ∧
          (∀ i ∉ D.I, D.a i x ≤ -D.η / 4) := by
  obtain ⟨h1, hh1pos, hw⟩ := weight_estimates D
  obtain ⟨h2, hh2pos, hin⟩ := inactive_weight_bound D
  obtain ⟨rcur, hrcurpos, hrcur_r0, hcur, hhcurpos, hHess⟩ := Lh_hessian_lower D
  obtain ⟨Cg, hCgpos, h3, hh3pos, hgrad⟩ := gradient_bound D
  -- The small absorption constant for active displacement.
  let c0 : ℝ := min 1 (D.lmin / (64 * D.Kcoer))
  have hc0pos : 0 < c0 := by
    dsimp [c0]
    exact lt_min zero_lt_one (div_pos D.hlmin (mul_pos (by norm_num) D.hKcoer))
  have hc0le1 : c0 ≤ 1 := min_le_left _ _
  have hc0le_l : c0 ≤ D.lmin / (64 * D.Kcoer) := min_le_right _ _
  let Kabs : ℝ := 256 * D.Kcoer * ((k : ℝ) + 1) * (D.A2 + 1) ^ 2
  have hKabs : 0 < Kabs := by
    dsimp [Kabs]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hA2' : 0 < D.A2 + 1 := by linarith [D.hA2]
    exact mul_pos (mul_pos (mul_pos (by norm_num) D.hKcoer) hk1) (sq_pos_of_pos hA2')
  let r : ℝ := min (min (rcur / 4) (D.r0 / 4))
    (min 1 (min (c0 / (8 * (D.A1 + 1))) (D.c1 / Kabs)))
  have hrpos : 0 < r := by
    dsimp [r]
    have hA1 : 0 < D.A1 + 1 := by linarith [D.hA1]
    refine lt_min (lt_min (div_pos hrcurpos (by norm_num)) (div_pos D.hr0 (by norm_num)))
      (lt_min zero_lt_one (lt_min ?_ (div_pos D.hc1 hKabs)))
    exact div_pos hc0pos (mul_pos (by norm_num) hA1)
  have hr_rcur : r ≤ rcur / 4 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hr_r0 : r ≤ D.r0 / 4 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hr1 : r ≤ 1 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hr_c0 : r ≤ c0 / (8 * (D.A1 + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_abs : r ≤ D.c1 / Kabs :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr_r0le : r ≤ D.r0 := by linarith [hr_r0, D.hr0]
  let Cpos : ℝ := 13 * D.c1 / 128
  have hCpospos : 0 < Cpos := by
    dsimp [Cpos]
    exact div_pos (mul_pos (by norm_num) D.hc1) (by norm_num)
  let C1 : ℝ := Cg / Cpos + D.Y0 + 1
  have hC1pos : 0 < C1 := by
    dsimp [C1]
    have h1 : 0 < Cg / Cpos := div_pos hCgpos hCpospos
    linarith [D.hY0]
  let C2rem : ℝ := 40 * Cg * C1 / D.lmin + 1
  have hC2rempos : 0 < C2rem := by
    dsimp [C2rem]
    have h1 : 0 < 40 * Cg * C1 := mul_pos (mul_pos (by norm_num) hCgpos) hC1pos
    have h2 : 0 < 40 * Cg * C1 / D.lmin := div_pos h1 D.hlmin
    linarith
  have hC2rem1 : 1 ≤ C2rem := by
    dsimp [C2rem]
    have h1 : 0 ≤ 40 * Cg * C1 / D.lmin := by
      have h0' : 0 < 40 * Cg * C1 := mul_pos (mul_pos (by norm_num) hCgpos) hC1pos
      exact (div_pos h0' D.hlmin).le
    linarith
  let C2 : ℝ := D.A2 * D.Y0 ^ 2 + 2 * Real.sqrt C2rem + 1
  have hC2pos : 0 < C2 := by
    dsimp [C2]
    have h1 : 0 ≤ D.A2 * D.Y0 ^ 2 := mul_nonneg D.hA2 (sq_nonneg _)
    have h2 := Real.sqrt_nonneg C2rem
    linarith
  let h4 : ℝ := min (r / (2 * (D.Y0 + 1)))
    (min (D.η / (4 * (D.A1 * C1 + 1))) (min c0 1))
  have hh4pos : 0 < h4 := by
    dsimp [h4]
    have hA1C1 : 0 ≤ D.A1 * C1 := mul_nonneg D.hA1 hC1pos.le
    refine lt_min (div_pos hrpos (mul_pos (by norm_num) (by linarith [D.hY0])))
      (lt_min (div_pos D.hη (mul_pos (by norm_num) (by linarith [hA1C1])))
        (lt_min hc0pos zero_lt_one))
  let h0 : ℝ := min h1 (min h2 (min hcur (min h3 (min h4 (1 / (4 * C2rem))))))
  have hh0pos : 0 < h0 := by
    dsimp [h0]
    refine lt_min hh1pos (lt_min hh2pos (lt_min hhcurpos (lt_min hh3pos
      (lt_min hh4pos (div_pos one_pos (mul_pos (by norm_num) hC2rempos))))))
  refine ⟨r, hrpos, hr_r0le, C1, hC1pos, C2, hC2pos, h0, hh0pos, ?_⟩
  intro s hs h hh x hxmin
  obtain ⟨hhpos, hhh0⟩ := hh
  have h0_le_h1 : h0 ≤ h1 := min_le_left _ _
  have h0_le_h2 : h0 ≤ h2 := (min_le_right _ _).trans (min_le_left _ _)
  have h0_le_hcur : h0 ≤ hcur :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h0_le_h3 : h0 ≤ h3 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have h0_le_h4 : h0 ≤ h4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have h0_le_C2 : h0 ≤ 1 / (4 * C2rem) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hh1 : h < h1 := lt_of_lt_of_le hhh0 h0_le_h1
  have hh2 : h < h2 := lt_of_lt_of_le hhh0 h0_le_h2
  have hhcur : h < hcur := lt_of_lt_of_le hhh0 h0_le_hcur
  have hh3 : h < h3 := lt_of_lt_of_le hhh0 h0_le_h3
  have hh4 : h < h4 := lt_of_lt_of_le hhh0 h0_le_h4
  have hhC2 : h < 1 / (4 * C2rem) := lt_of_lt_of_le hhh0 h0_le_C2
  -- basic norms and membership
  have hx_r : x ∈ Metric.closedBall (0 : Vec d) r := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hxmin.1
  have hxnorm : ‖x‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx_r
  have hx_r0 : x ∈ Metric.closedBall (0 : Vec d) D.r0 :=
    Metric.closedBall_subset_closedBall hr_r0le hx_r
  let u : Vec d := x - zstar D s h
  have hhr2 : h < r / (2 * (D.Y0 + 1)) := lt_of_lt_of_le hh4 (min_le_left _ _)
  have hzstar_norm_le : ‖zstar D s h‖ ≤ h * D.Y0 := by
    rw [zstar, norm_smul, Real.norm_eq_abs, abs_of_pos hhpos]
    exact mul_le_mul_of_nonneg_left (D.hy s hs) hhpos.le
  have hzstar_half : ‖zstar D s h‖ ≤ r / 2 := by
    have hYpos : 0 ≤ D.Y0 := D.hY0
    have hmul := (le_div_iff₀ (mul_pos (by norm_num) (by linarith : 0 < D.Y0 + 1))).mp hhr2.le
    have h1 : h * (D.Y0 + 1) ≤ r / 2 := by nlinarith
    have h2 : h * D.Y0 ≤ h * (D.Y0 + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hhpos.le
    linarith
  have hzstar_r : zstar D s h ∈ Metric.closedBall (0 : Vec d) r := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [hzstar_half, hrpos]
  have hh_r0bound : h ≤ D.r0 / (2 * (D.Y0 + 1)) := by
    have h1 : r ≤ D.r0 := hr_r0le
    have hden : 0 ≤ 2 * (D.Y0 + 1) := by linarith [D.hY0]
    exact hhr2.le.trans (div_le_div_of_nonneg_right h1 hden)
  have hzstar_r0 : zstar D s h ∈ Metric.closedBall (0 : Vec d) D.r0 :=
    zstar_mem_closedBall D hs hhpos hh_r0bound
  have hzstar_ball : zstar D s h ∈ Metric.ball (0 : Vec d) D.r0 := by
    rw [Metric.mem_ball, dist_zero_right]
    have : ‖zstar D s h‖ ≤ r / 2 := hzstar_half
    linarith [hr_r0le, D.hr0]
  have hunorm : ‖u‖ ≤ r + r / 2 := by
    dsimp [u]
    exact (norm_sub_le x (zstar D s h)).trans (add_le_add hxnorm hzstar_half)
  have hseg_r : ∀ t ∈ Set.Icc (0 : ℝ) 1, zstar D s h + t • u ∈ Metric.closedBall (0 : Vec d) r := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    have hconv : zstar D s h + t • u = (1 - t) • zstar D s h + t • x := by
      dsimp [u]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hconv]
    calc ‖(1 - t) • zstar D s h + t • x‖
        ≤ ‖(1 - t) • zstar D s h‖ + ‖t • x‖ := norm_add_le _ _
      _ = |1 - t| * ‖zstar D s h‖ + |t| * ‖x‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (1 - t) * (r / 2) + t * r := by
            have ht0 : 0 ≤ t := ht.1
            have ht1 : t ≤ 1 := ht.2
            have h1t : 0 ≤ 1 - t := by linarith
            rw [abs_of_nonneg h1t, abs_of_nonneg ht0]
            have := mul_le_mul_of_nonneg_left hzstar_half h1t
            have := mul_le_mul_of_nonneg_left hxnorm ht0
            nlinarith
      _ ≤ r := by nlinarith [ht.1, ht.2, hrpos]
  have hr_rcur : r ≤ rcur := by
    have := hr_rcur
    linarith [hrcurpos]
  have hseg_rcur : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      zstar D s h + t • u ∈ Metric.closedBall (0 : Vec d) rcur :=
    fun t ht => Metric.closedBall_subset_closedBall hr_rcur (hseg_r t ht)
  -- exact energy decomposition
  let Rfun : ℝ → ℝ := fun t => Real.exp t - 1 - t
  let Δ : Fin k → ℝ := fun i => D.a i x - D.a i (zstar D s h)
  let rem : Fin k → ℝ := fun i => h * wgt D s h i * Rfun (Δ i / h)
  have hsplit := highPenalty_split_identity D (s := s) hhpos x
  have hsplit' : highPenalty (D.g s) D.a D.c (1 / h) x -
        highPenalty (D.g s) D.a D.c (1 / h) (zstar D s h) =
      (Lh D s h x - Lh D s h (zstar D s h)) + ∑ i : Fin k, rem i := by
    rw [hsplit]
    congr 1
    dsimp [rem, Rfun, Δ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hmin_le : highPenalty (D.g s) D.a D.c (1 / h) x ≤
      highPenalty (D.g s) D.a D.c (1 / h) (zstar D s h) :=
    hxmin.2 (zstar D s h) (by simpa [Metric.mem_closedBall, dist_zero_right] using hzstar_r)
  -- Taylor lower bound for Lh
  have hC2Lh : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (Lh D s h) (zstar D s h + t • u) := by
    intro t ht
    exact Lh_contDiffAt2 D hs (Metric.closedBall_subset_closedBall hrcur_r0 (hseg_rcur t ht))
  have hHess_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (7 * D.c1 / 32) * ‖u‖ ^ 2 -
          2 * D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 u) ^ 2) ≤
        hessAt (Lh D s h) (zstar D s h + t • u) u := by
    intro t ht
    exact hHess s hs h ⟨hhpos, hhcur⟩ _ (hseg_rcur t ht) u
  have hTaylor := taylor2_ge_line (G := Lh D s h) (x := zstar D s h) (v := u) hC2Lh hHess_seg
  have hLh_lb : fderiv ℝ (Lh D s h) (zstar D s h) u +
        (7 * D.c1 / 64) * ‖u‖ ^ 2 -
        D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 u) ^ 2) ≤
      Lh D s h x - Lh D s h (zstar D s h) := by
    have hxx : zstar D s h + u = x := by dsimp [u]; abel
    rw [hxx] at hTaylor
    have e : (7 * D.c1 / 32) * ‖u‖ ^ 2 -
          2 * D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 u) ^ 2) =
        2 * ((7 * D.c1 / 64) * ‖u‖ ^ 2 -
          D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 u) ^ 2)) := by ring
    rw [e] at hTaylor
    linarith
  -- gradient term
  have hgrad_le : |fderiv ℝ (Lh D s h) (zstar D s h) u| ≤ Cg * h * ‖u‖ :=
    hgrad s hs h ⟨hhpos, hh3⟩ u
  -- compare derivatives with finite differences
  have hdelta_lip : ∀ i : Fin k, |Δ i| ≤ D.A1 * ‖u‖ := by
    intro i
    dsimp [Δ, u]
    exact a_lipschitz D i hx_r0 hzstar_r0
  have hdelta_deriv : ∀ i : Fin k,
      |Δ i - fderiv ℝ (D.a i) 0 u| ≤ D.A2 * r * ‖u‖ := by
    intro i
    dsimp [Δ, u]
    exact delta_deriv_bound D i (R := r) hr_r0le hx_r (by
      simpa [Metric.mem_closedBall, dist_zero_right] using hzstar_r)
  have hDa_le : ∀ i : Fin k, |fderiv ℝ (D.a i) 0 u| ≤ |Δ i| + D.A2 * r * ‖u‖ := by
    intro i
    have h := hdelta_deriv i
    have hEq : fderiv ℝ (D.a i) 0 u = Δ i + (-(Δ i - fderiv ℝ (D.a i) 0 u)) := by ring
    rw [hEq]
    calc |Δ i + (-(Δ i - fderiv ℝ (D.a i) 0 u))|
        ≤ |Δ i| + |-(Δ i - fderiv ℝ (D.a i) 0 u)| := abs_add_le _ _
      _ = |Δ i| + |Δ i - fderiv ℝ (D.a i) 0 u| := by rw [abs_neg]
      _ ≤ |Δ i| + D.A2 * r * ‖u‖ := by linarith
  have hDa_sq : ∀ i : Fin k, (fderiv ℝ (D.a i) 0 u) ^ 2 ≤
      2 * (Δ i) ^ 2 + 2 * (D.A2 * r) ^ 2 * ‖u‖ ^ 2 := by
    intro i
    have h := hDa_le i
    have hsq_abs : |fderiv ℝ (D.a i) 0 u| ^ 2 ≤ (|Δ i| + D.A2 * r * ‖u‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h 2
    have hsq_rhs : (|Δ i| + D.A2 * r * ‖u‖) ^ 2 ≤
        2 * (Δ i) ^ 2 + 2 * (D.A2 * r) ^ 2 * ‖u‖ ^ 2 := by
      have e1 : |Δ i| ^ 2 = (Δ i) ^ 2 := sq_abs _
      have e2 : (D.A2 * r * ‖u‖) ^ 2 = (D.A2 * r) ^ 2 * ‖u‖ ^ 2 := by ring
      nlinarith only [sq_nonneg (|Δ i| - D.A2 * r * ‖u‖), e1]
    calc (fderiv ℝ (D.a i) 0 u) ^ 2
        = |fderiv ℝ (D.a i) 0 u| ^ 2 := (sq_abs _).symm
      _ ≤ (|Δ i| + D.A2 * r * ‖u‖) ^ 2 := hsq_abs
      _ ≤ _ := hsq_rhs
  have hsumDa_le : ∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 u) ^ 2 ≤
      2 * ∑ i ∈ D.I, (Δ i) ^ 2 +
        2 * (D.I.card : ℝ) * (D.A2 * r) ^ 2 * ‖u‖ ^ 2 := by
    calc ∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 u) ^ 2
        ≤ ∑ i ∈ D.I, (2 * (Δ i) ^ 2 + 2 * (D.A2 * r) ^ 2 * ‖u‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hDa_sq i
      _ = 2 * ∑ i ∈ D.I, (Δ i) ^ 2 +
            2 * (D.I.card : ℝ) * (D.A2 * r) ^ 2 * ‖u‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
  have hcard_le : (D.I.card : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Finset.card_le_univ D.I).trans_eq (Fintype.card_fin k)
  have hr2le : r ^ 2 ≤ r := by
    rw [sq]; exact mul_le_of_le_one_right hrpos.le hr1
  have hA2r_coef : 2 * D.Kcoer * (k : ℝ) * (D.A2 * r) ^ 2 ≤ D.c1 / 128 := by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hA2p : 0 < D.A2 + 1 := by linarith [D.hA2]
    have h2Knn : 0 ≤ 2 * D.Kcoer := mul_nonneg (by norm_num) D.hKcoer.le
    have hstep : (k : ℝ) * D.A2 ^ 2 ≤ ((k : ℝ) + 1) * (D.A2 + 1) ^ 2 := by
      have hkl : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
      have hA2sq : D.A2 ^ 2 ≤ (D.A2 + 1) ^ 2 := by
        nlinarith [D.hA2]
      exact mul_le_mul hkl hA2sq (sq_nonneg _) (by positivity)
    have hmono1 : 2 * D.Kcoer * ((k : ℝ) * D.A2 ^ 2) ≤
        2 * D.Kcoer * (((k : ℝ) + 1) * (D.A2 + 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hstep h2Knn
    have hmono2 : (2 * D.Kcoer * ((k : ℝ) * D.A2 ^ 2)) * r ^ 2 ≤
        (2 * D.Kcoer * (((k : ℝ) + 1) * (D.A2 + 1) ^ 2)) * r := by
      have hcoefnn : 0 ≤ 2 * D.Kcoer * (((k : ℝ) + 1) * (D.A2 + 1) ^ 2) :=
        mul_nonneg h2Knn (mul_nonneg (by positivity) (sq_nonneg _))
      calc (2 * D.Kcoer * ((k : ℝ) * D.A2 ^ 2)) * r ^ 2
          ≤ (2 * D.Kcoer * (((k : ℝ) + 1) * (D.A2 + 1) ^ 2)) * r ^ 2 :=
            mul_le_mul_of_nonneg_right hmono1 (sq_nonneg _)
        _ ≤ (2 * D.Kcoer * (((k : ℝ) + 1) * (D.A2 + 1) ^ 2)) * r :=
            mul_le_mul_of_nonneg_left hr2le hcoefnn
    have hcoefnn2 : 0 ≤ 2 * D.Kcoer * (((k : ℝ) + 1) * (D.A2 + 1) ^ 2) :=
      mul_nonneg h2Knn (mul_nonneg (by positivity) (sq_nonneg _))
    have hstep3 : (2 * D.Kcoer * (((k : ℝ) + 1) * (D.A2 + 1) ^ 2)) * r ≤
        (2 * D.Kcoer * (((k : ℝ) + 1) * (D.A2 + 1) ^ 2)) * (D.c1 / Kabs) :=
      mul_le_mul_of_nonneg_left hr_abs hcoefnn2
    have he : (2 * D.Kcoer * (((k : ℝ) + 1) * (D.A2 + 1) ^ 2)) * (D.c1 / Kabs) =
        D.c1 / 128 := by
      dsimp [Kabs]
      field_simp [D.hKcoer.ne', hk1.ne', hA2p.ne']
      ring
    calc 2 * D.Kcoer * (k : ℝ) * (D.A2 * r) ^ 2
        = (2 * D.Kcoer * ((k : ℝ) * D.A2 ^ 2)) * r ^ 2 := by ring
      _ ≤ (2 * D.Kcoer * (((k : ℝ) + 1) * (D.A2 + 1) ^ 2)) * r := hmono2
      _ ≤ (2 * D.Kcoer * (((k : ℝ) + 1) * (D.A2 + 1) ^ 2)) * (D.c1 / Kabs) := hstep3
      _ = D.c1 / 128 := he
  have hKsum : D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 u) ^ 2) ≤
      2 * D.Kcoer * (∑ i ∈ D.I, (Δ i) ^ 2) + (D.c1 / 128) * ‖u‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hsumDa_le D.hKcoer.le
    have hcardterm : 2 * D.Kcoer * (D.I.card : ℝ) * (D.A2 * r) ^ 2 ≤ D.c1 / 128 := by
      have h1 : 2 * D.Kcoer * (D.I.card : ℝ) * (D.A2 * r) ^ 2 ≤
          2 * D.Kcoer * (k : ℝ) * (D.A2 * r) ^ 2 := by
        have h2Knn : 0 ≤ 2 * D.Kcoer := mul_nonneg (by norm_num) D.hKcoer.le
        have h2Kcard : 2 * D.Kcoer * (D.I.card : ℝ) ≤ 2 * D.Kcoer * (k : ℝ) :=
          mul_le_mul_of_nonneg_left hcard_le h2Knn
        exact mul_le_mul_of_nonneg_right h2Kcard (sq_nonneg _)
      exact h1.trans hA2r_coef
    calc D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 u) ^ 2)
        ≤ D.Kcoer * (2 * ∑ i ∈ D.I, (Δ i) ^ 2 +
            2 * (D.I.card : ℝ) * (D.A2 * r) ^ 2 * ‖u‖ ^ 2) := hm
      _ = 2 * D.Kcoer * (∑ i ∈ D.I, (Δ i) ^ 2) +
            (2 * D.Kcoer * (D.I.card : ℝ) * (D.A2 * r) ^ 2) * ‖u‖ ^ 2 := by ring
      _ ≤ 2 * D.Kcoer * (∑ i ∈ D.I, (Δ i) ^ 2) + (D.c1 / 128) * ‖u‖ ^ 2 := by
            have := mul_le_mul_of_nonneg_right hcardterm (sq_nonneg ‖u‖)
            linarith
  -- lower bound on the active exponential remainders
  have hdelta_bound_c0 : ∀ i : Fin k, |Δ i| ≤ c0 := by
    intro i
    have h1 := hdelta_lip i
    have hden : 0 < 8 * (D.A1 + 1) := by linarith [D.hA1]
    have hmul := (le_div_iff₀ hden).mp hr_c0
    have hA1r : D.A1 * r ≤ c0 / 8 := by nlinarith [D.hA1, hrpos]
    have hu_le : ‖u‖ ≤ 3 * r / 2 := by linarith [hunorm]
    calc |Δ i| ≤ D.A1 * ‖u‖ := h1
      _ ≤ D.A1 * (3 * r / 2) := mul_le_mul_of_nonneg_left hu_le D.hA1
      _ = (3 / 2) * (D.A1 * r) := by ring
      _ ≤ (3 / 2) * (c0 / 8) := by gcongr
      _ ≤ c0 := by linarith [hc0pos]
  have hRnonneg : ∀ t : ℝ, 0 ≤ Rfun t := fun t => exp_remainder_nonneg t
  have hrem_nonneg : ∀ i : Fin k, 0 ≤ rem i := by
    intro i
    dsimp [rem]
    have hwpos : 0 ≤ wgt D s h i := by
      unfold wgt
      exact mul_nonneg D.hc.le (Real.exp_pos _).le
    exact mul_nonneg (mul_nonneg hhpos.le hwpos) (hRnonneg _)
  have hrem_inactive_sum_nonneg : 0 ≤ ∑ i ∈ D.Iᶜ, rem i :=
    Finset.sum_nonneg fun i _ => hrem_nonneg i
  have hrem_active_eq : ∑ i : Fin k, rem i =
      ∑ i ∈ D.I, rem i + ∑ i ∈ D.Iᶜ, rem i := by
    rw [Finset.sum_add_sum_compl]
  have hrem_lower : ∀ i ∈ D.I, 8 * D.Kcoer * (Δ i) ^ 2 ≤ rem i := by
    intro i hi
    have hwb := hw s hs h ⟨hhpos, hh1⟩ i hi
    have hwlo : D.lmin / 2 ≤ wgt D s h i := hwb.1
    have hExp := exp_sub_linear_ge (Δ i / h)
    have hwR : h * (D.lmin / 2) * Rfun (Δ i / h) ≤ rem i := by
      dsimp [rem, Rfun]
      have h1 : h * (D.lmin / 2) ≤ h * wgt D s h i :=
        mul_le_mul_of_nonneg_left hwlo hhpos.le
      exact mul_le_mul_of_nonneg_right h1 (exp_remainder_nonneg _)
    have hExp' : h * (D.lmin / 2) * ((Δ i / h) ^ 2 / (2 * (1 + |Δ i / h|))) ≤
        h * (D.lmin / 2) * Rfun (Δ i / h) :=
      mul_le_mul_of_nonneg_left hExp (mul_nonneg hhpos.le (by linarith [D.hlmin]))
    have halg : h * (D.lmin / 2) * ((Δ i / h) ^ 2 / (2 * (1 + |Δ i / h|))) =
        D.lmin * (Δ i) ^ 2 / (4 * (h + |Δ i|)) := by
      rw [abs_div, abs_of_pos hhpos]
      field_simp [hhpos.ne']
      ring
    have hplus_le : h + |Δ i| ≤ 2 * c0 := by
      have hc0mem : h ≤ c0 := by
        have := lt_of_lt_of_le hh4 (min_le_right _ _ |>.trans (min_le_right _ _ |>.trans (min_le_left _ _)))
        exact le_of_lt this
      linarith [hdelta_bound_c0 i]
    have hfrac_ge : D.lmin * (Δ i) ^ 2 / (4 * (h + |Δ i|)) ≥
        D.lmin * (Δ i) ^ 2 / (8 * c0) := by
      have hdenpos : 0 < 4 * (h + |Δ i|) := by
        have := abs_nonneg (Δ i)
        nlinarith [hhpos]
      have hdenle : 4 * (h + |Δ i|) ≤ 8 * c0 := by linarith [hplus_le]
      exact div_le_div_of_nonneg_left (mul_nonneg D.hlmin.le (sq_nonneg _)) hdenpos hdenle
    have hcoef : D.lmin / (8 * c0) ≥ 8 * D.Kcoer := by
      have hden64 : 0 < 64 * D.Kcoer := mul_pos (by norm_num) D.hKcoer
      have h1 := (le_div_iff₀ hden64).mp hc0le_l
      -- c0 * (64*Kcoer) ≤ lmin
      rw [ge_iff_le]
      have hden : 0 < 8 * c0 := mul_pos (by norm_num) hc0pos
      rw [le_div_iff₀ hden]
      nlinarith
    have hcoefmul : 8 * D.Kcoer * (Δ i) ^ 2 ≤ D.lmin * (Δ i) ^ 2 / (8 * c0) := by
      have := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (Δ i))
      have e : (D.lmin / (8 * c0)) * (Δ i) ^ 2 = D.lmin * (Δ i) ^ 2 / (8 * c0) := by ring
      nlinarith
    calc 8 * D.Kcoer * (Δ i) ^ 2
        ≤ D.lmin * (Δ i) ^ 2 / (8 * c0) := hcoefmul
      _ ≤ D.lmin * (Δ i) ^ 2 / (4 * (h + |Δ i|)) := hfrac_ge
      _ = h * (D.lmin / 2) * ((Δ i / h) ^ 2 / (2 * (1 + |Δ i / h|))) := halg.symm
      _ ≤ h * (D.lmin / 2) * Rfun (Δ i / h) := hExp'
      _ ≤ rem i := hwR
  -- absorb the derivative squares by the exponential remainders
  have hrem_sum_ge : 8 * D.Kcoer * (∑ i ∈ D.I, (Δ i) ^ 2) ≤
      ∑ i ∈ D.I, rem i := by
    have := Finset.sum_le_sum hrem_lower
    calc 8 * D.Kcoer * (∑ i ∈ D.I, (Δ i) ^ 2)
        = ∑ i ∈ D.I, 8 * D.Kcoer * (Δ i) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ D.I, rem i := this
  have hrem_absorb : 2 * D.Kcoer * (∑ i ∈ D.I, (Δ i) ^ 2) ≤
      (1 / 4) * (∑ i ∈ D.I, rem i) := by
    nlinarith [hrem_sum_ge]
  have hsumI_nonneg : 0 ≤ ∑ i ∈ D.I, rem i :=
    Finset.sum_nonneg fun i hi => hrem_nonneg i
  -- main a priori inequality
  have hmain : -Cg * h * ‖u‖ + Cpos * ‖u‖ ^ 2 +
      (3 / 4) * (∑ i ∈ D.I, rem i) ≤ 0 := by
    have hLh_lb' : -Cg * h * ‖u‖ + Cpos * ‖u‖ ^ 2 -
        2 * D.Kcoer * (∑ i ∈ D.I, (Δ i) ^ 2) ≤
        Lh D s h x - Lh D s h (zstar D s h) := by
      have hgrad_ge : -Cg * h * ‖u‖ ≤ fderiv ℝ (Lh D s h) (zstar D s h) u := by
        have := (abs_le.mp hgrad_le).1
        linarith
      have hKsum' := hKsum
      dsimp [Cpos]
      linarith [hLh_lb, hgrad_ge, hKsum']
    have hF_lower : -Cg * h * ‖u‖ + Cpos * ‖u‖ ^ 2 +
        (3 / 4) * (∑ i ∈ D.I, rem i) ≤
        highPenalty (D.g s) D.a D.c (1 / h) x -
          highPenalty (D.g s) D.a D.c (1 / h) (zstar D s h) := by
      rw [hsplit']
      have hsum_all_eq := hrem_active_eq
      rw [hsum_all_eq]
      have hrem_absorb' := hrem_absorb
      linarith [hLh_lb', hrem_inactive_sum_nonneg, hrem_absorb']
    linarith [hF_lower, hmin_le]
  -- displacement estimate
  have hCpos_le : Cpos * ‖u‖ ^ 2 ≤ Cg * h * ‖u‖ := by
    have hnon : 0 ≤ (3 / 4) * (∑ i ∈ D.I, rem i) := mul_nonneg (by norm_num) hsumI_nonneg
    linarith [hmain]
  have hu_le : ‖u‖ ≤ (Cg / Cpos) * h := by
    by_cases hu0 : ‖u‖ = 0
    · rw [hu0]
      have h1 : 0 ≤ Cg / Cpos := div_nonneg hCgpos.le hCpospos.le
      exact mul_nonneg h1 hhpos.le
    · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
      have hdiv : ‖u‖ ^ 2 ≤ (Cg * h * ‖u‖) / Cpos := by
        rw [le_div_iff₀ hCpospos]
        linarith [hCpos_le]
      have hdiv' : ‖u‖ ^ 2 ≤ ((Cg / Cpos) * h) * ‖u‖ := by
        calc ‖u‖ ^ 2 ≤ (Cg * h * ‖u‖) / Cpos := hdiv
          _ = ((Cg / Cpos) * h) * ‖u‖ := by field_simp [hCpospos.ne']
      have hmul : ‖u‖ * ‖u‖ ≤ ‖u‖ * ((Cg / Cpos) * h) := by
        rw [sq] at hdiv'
        nlinarith [hdiv']
      exact le_of_mul_le_mul_left hmul hupos
  have hu_le_C1 : ‖u‖ ≤ C1 * h := by
    have h1 : (Cg / Cpos) * h ≤ C1 * h := by
      have hle : Cg / Cpos ≤ C1 := by
        dsimp [C1]
        have hY : 0 ≤ D.Y0 := D.hY0
        linarith
      exact mul_le_mul_of_nonneg_right hle hhpos.le
    exact hu_le.trans h1
  have hx_le_C1 : ‖x‖ ≤ C1 * h := by
    have hxeq : x = u + zstar D s h := by dsimp [u]; abel
    rw [hxeq]
    calc ‖u + zstar D s h‖ ≤ ‖u‖ + ‖zstar D s h‖ := norm_add_le _ _
      _ ≤ (Cg / Cpos) * h + h * D.Y0 := by
            exact add_le_add hu_le hzstar_norm_le
      _ ≤ C1 * h := by
            have h1 : Cg / Cpos + D.Y0 ≤ C1 := by dsimp [C1]; linarith
            have := mul_le_mul_of_nonneg_right h1 hhpos.le
            nlinarith
  -- exponential remainder is O(h) for active constraints
  have hεnonneg : 0 ≤ C2rem * h := mul_nonneg hC2rempos.le hhpos.le
  have hεle : C2rem * h ≤ 1 / 4 := by
    have hden : 0 < 4 * C2rem := mul_pos (by norm_num) hC2rempos
    have hm := (le_div_iff₀ hden).mp hhC2.le
    nlinarith
  have hremI_le : ∑ i ∈ D.I, rem i ≤ (4 / 3) * (Cg * h * ‖u‖) := by
    have hnon : 0 ≤ Cpos * ‖u‖ ^ 2 := mul_nonneg hCpospos.le (sq_nonneg _)
    nlinarith [hmain]
  have hRrem_bound : ∀ i ∈ D.I, Rfun (Δ i / h) ≤ C2rem * h := by
    intro i hi
    have hremi_le_sum : rem i ≤ ∑ j ∈ D.I, rem j := by
      exact Finset.single_le_sum (f := fun j => rem j) (fun j _ => hrem_nonneg j) hi
    have hremi_le : rem i ≤ (4 / 3) * (Cg * h * ‖u‖) := hremi_le_sum.trans hremI_le
    have hwb := hw s hs h ⟨hhpos, hh1⟩ i hi
    have hwlo : D.lmin / 2 ≤ wgt D s h i := hwb.1
    have hRnn : 0 ≤ Rfun (Δ i / h) := hRnonneg _
    have h1 : h * (D.lmin / 2) * Rfun (Δ i / h) ≤ rem i := by
      dsimp [rem]
      have hhcoef : h * (D.lmin / 2) ≤ h * wgt D s h i :=
        mul_le_mul_of_nonneg_left hwlo hhpos.le
      exact mul_le_mul_of_nonneg_right hhcoef hRnn
    have h2 : h * (D.lmin / 2) * Rfun (Δ i / h) ≤ (4 / 3) * (Cg * h * ‖u‖) :=
      h1.trans hremi_le
    have hlmin2 : 0 < D.lmin / 2 := by linarith [D.hlmin]
    have h3 : (D.lmin / 2) * Rfun (Δ i / h) ≤ (4 / 3) * Cg * ‖u‖ := by
      have h2' : h * ((D.lmin / 2) * Rfun (Δ i / h)) ≤ h * ((4 / 3) * Cg * ‖u‖) := by
        calc h * ((D.lmin / 2) * Rfun (Δ i / h))
            = h * (D.lmin / 2) * Rfun (Δ i / h) := by ring
          _ ≤ (4 / 3) * (Cg * h * ‖u‖) := h2
          _ = h * ((4 / 3) * Cg * ‖u‖) := by ring
      exact (mul_le_mul_iff_of_pos_left hhpos).mp h2'
    have hRle_div : Rfun (Δ i / h) ≤ ((4 / 3) * Cg * ‖u‖) / (D.lmin / 2) :=
      (le_div_iff₀ hlmin2).mpr (by simpa [mul_comm] using h3)
    have hCgC1nn : 0 ≤ Cg * C1 := mul_nonneg hCgpos.le hC1pos.le
    have hdiv_le : ((4 / 3) * Cg * ‖u‖) / (D.lmin / 2) ≤ C2rem * h := by
      rw [div_le_iff₀ hlmin2]
      have hC2ge : 40 * Cg * C1 / D.lmin ≤ C2rem := by
        dsimp [C2rem]
        exact le_add_of_nonneg_right zero_le_one
      have h20 : 20 * Cg * C1 * h ≤ C2rem * h * (D.lmin / 2) := by
        have hmul := mul_le_mul_of_nonneg_right hC2ge (mul_nonneg hhpos.le hlmin2.le)
        calc 20 * Cg * C1 * h = (40 * Cg * C1 / D.lmin) * (h * (D.lmin / 2)) := by
              field_simp [D.hlmin.ne']; ring
          _ ≤ C2rem * (h * (D.lmin / 2)) := hmul
          _ = C2rem * h * (D.lmin / 2) := by ring
      have h43 : (4 / 3) * Cg * ‖u‖ ≤ 20 * Cg * C1 * h := by
        have hcoef : 0 ≤ (4 / 3) * Cg := mul_nonneg (by norm_num) hCgpos.le
        have h1 : (4 / 3) * Cg * ‖u‖ ≤ (4 / 3) * Cg * (C1 * h) :=
          mul_le_mul_of_nonneg_left hu_le_C1 hcoef
        have hcoef2 : 0 ≤ Cg * C1 * h := mul_nonneg hCgC1nn hhpos.le
        have h2 : (4 / 3) * Cg * (C1 * h) ≤ 20 * Cg * C1 * h := by
          calc (4 / 3) * Cg * (C1 * h) = (4 / 3) * (Cg * C1 * h) := by ring
            _ ≤ 20 * (Cg * C1 * h) :=
                mul_le_mul_of_nonneg_right (by norm_num : (4 / 3 : ℝ) ≤ 20) hcoef2
            _ = 20 * Cg * C1 * h := by ring
        exact h1.trans h2
      exact h43.trans h20
    exact hRle_div.trans hdiv_le
  have hroot_bound : ∀ i ∈ D.I,
      |D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s)| ≤
        D.A2 * D.Y0 ^ 2 * h := by
    intro i hi
    have hai0 : D.a i 0 = 0 := (D.haI i).mpr hi
    have htay := taylor1_bound (G := D.a i) (x0 := (0 : Vec d)) (R := D.r0) (M := D.A2)
      (fun z hz => D.haC2 i z hz) (fun z hz => D.ha2 i z hz) D.hA2 hzstar_r0
    have htay' : |D.a i (zstar D s h) - fderiv ℝ (D.a i) 0 (zstar D s h)| ≤
        D.A2 * ‖zstar D s h‖ ^ 2 := by
      have hsub : zstar D s h - 0 = zstar D s h := by simp
      simpa [hai0, hsub, Real.norm_eq_abs] using htay
    have hlin : fderiv ℝ (D.a i) 0 (zstar D s h) =
        h * fderiv ℝ (D.a i) 0 (D.y s) := by
      rw [zstar, map_smul, smul_eq_mul]
    have heq : D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s) =
        (D.a i (zstar D s h) - fderiv ℝ (D.a i) 0 (zstar D s h)) / h := by
      rw [hlin]
      field_simp [hhpos.ne']
    rw [heq, abs_div, abs_of_pos hhpos]
    have hnsq : ‖zstar D s h‖ ^ 2 ≤ (h * D.Y0) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hzstar_norm_le 2
    have hle : D.A2 * ‖zstar D s h‖ ^ 2 ≤ D.A2 * (h * D.Y0) ^ 2 :=
      mul_le_mul_of_nonneg_left hnsq D.hA2
    have hdiv1 : |D.a i (zstar D s h) - fderiv ℝ (D.a i) 0 (zstar D s h)| / h ≤
        (D.A2 * ‖zstar D s h‖ ^ 2) / h := div_le_div_of_nonneg_right htay' hhpos.le
    have hdiv2 : (D.A2 * ‖zstar D s h‖ ^ 2) / h ≤ (D.A2 * (h * D.Y0) ^ 2) / h :=
      div_le_div_of_nonneg_right hle hhpos.le
    calc |D.a i (zstar D s h) - fderiv ℝ (D.a i) 0 (zstar D s h)| / h
        ≤ (D.A2 * ‖zstar D s h‖ ^ 2) / h := hdiv1
      _ ≤ (D.A2 * (h * D.Y0) ^ 2) / h := hdiv2
      _ = D.A2 * D.Y0 ^ 2 * h := by field_simp [hhpos.ne']
  -- active normalized exponents converge to Da_i(0) y
  have hactive_bound : ∀ i ∈ D.I,
      |D.a i x / h - fderiv ℝ (D.a i) 0 (D.y s)| ≤ C2 * Real.sqrt h := by
    intro i hi
    have hΔ := hRrem_bound i hi
    have hsqrt_h := abs_le_two_sqrt_of_exp_sub_le hεnonneg hεle hΔ
    have hroot := hroot_bound i hi
    have hsplit : D.a i x / h - fderiv ℝ (D.a i) 0 (D.y s) =
        (D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s)) + (Δ i / h) := by
      dsimp [Δ]
      field_simp [hhpos.ne']
      ring
    have hh_le_one : h ≤ 1 := by
      have hden : 0 < 4 * C2rem := mul_pos (by norm_num) hC2rempos
      have hm := (le_div_iff₀ hden).mp hhC2.le
      nlinarith only [hm, hC2rem1, hhpos]
    have hle_sqrt : h ≤ Real.sqrt h := by
      have hs := Real.sqrt_nonneg h
      have hsq := Real.sq_sqrt hhpos.le
      nlinarith only [hs, hsq, hh_le_one]
    have hsqrt_mul : 2 * Real.sqrt (C2rem * h) =
        2 * Real.sqrt C2rem * Real.sqrt h := by
      rw [Real.sqrt_mul hC2rempos.le]; ring
    calc |D.a i x / h - fderiv ℝ (D.a i) 0 (D.y s)|
        = |(D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s)) + (Δ i / h)| := by rw [hsplit]
      _ ≤ |D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s)| + |Δ i / h| :=
            abs_add_le _ _
      _ ≤ D.A2 * D.Y0 ^ 2 * h + 2 * Real.sqrt (C2rem * h) := add_le_add hroot hsqrt_h
      _ = D.A2 * D.Y0 ^ 2 * h + 2 * Real.sqrt C2rem * Real.sqrt h := by rw [hsqrt_mul]
      _ ≤ D.A2 * D.Y0 ^ 2 * Real.sqrt h + 2 * Real.sqrt C2rem * Real.sqrt h := by
            have hcoefnn : 0 ≤ D.A2 * D.Y0 ^ 2 := mul_nonneg D.hA2 (sq_nonneg _)
            have h1 := mul_le_mul_of_nonneg_left hle_sqrt hcoefnn
            linarith only [h1]
      _ ≤ C2 * Real.sqrt h := by
            rw [← add_mul]
            apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg h)
            dsimp [C2]
            linarith only [Real.sqrt_nonneg C2rem]
  -- inactive constraints stay strictly negative
  have hinactive_bound : ∀ i ∉ D.I, D.a i x ≤ -D.η / 4 := by
    intro i hi
    have hinact := (hin s hs h ⟨hhpos, hh2⟩ i hi).1
    have hΔabs := hdelta_lip i
    have hΔ_le : |Δ i| ≤ D.A1 * (C1 * h) := by
      exact hΔabs.trans (mul_le_mul_of_nonneg_left hu_le_C1 D.hA1)
    have heta : h < D.η / (4 * (D.A1 * C1 + 1)) := by
      have h4le : h4 ≤ D.η / (4 * (D.A1 * C1 + 1)) :=
        (min_le_right _ _).trans (min_le_left _ _)
      exact lt_of_lt_of_le hh4 h4le
    have hden : 0 < 4 * (D.A1 * C1 + 1) := by
      have hA1C1 : 0 ≤ D.A1 * C1 := mul_nonneg D.hA1 hC1pos.le
      exact mul_pos (by norm_num) (by linarith only [hA1C1])
    have hm := (le_div_iff₀ hden).mp heta.le
    have hsmall : D.A1 * (C1 * h) ≤ D.η / 4 := by
      nlinarith only [D.hA1, hC1pos.le, hhpos, hm, mul_nonneg D.hA1 hC1pos.le]
    calc D.a i x = D.a i (zstar D s h) + Δ i := by dsimp [Δ]; ring
      _ ≤ -D.η / 2 + |Δ i| := by
            have hle : Δ i ≤ |Δ i| := le_abs_self _
            linarith only [hle, hinact]
      _ ≤ -D.η / 2 + D.A1 * (C1 * h) := add_le_add le_rfl hΔ_le
      _ ≤ -D.η / 4 := by linarith only [hsmall]
  exact ⟨hx_le_C1, hactive_bound, hinactive_bound⟩

end Sphere.Proofs.M528Work.D3
