import SphereWork.M528.D3.LocalCriterion
import SphereWork.M528.D3.BallLemma

/-!
# Existence, uniqueness and the uniform local criterion

We combine the localization estimates with the frozen-weight Hessian lower bound
to prove the parametric local criterion of Section 7.2 uniformly on `s ∈ K`.
-/

noncomputable section
open scoped BigOperators Topology
open Filter Set

namespace Sphere.Proofs.M528Work.D3
open Sphere Sphere.Tasks

set_option maxHeartbeats 3000000

variable {d k : ℕ} (D : LocalData d k)

/-- Lipschitz estimate for `exp` in terms of the smaller image, valid when the
exponent difference has absolute value at most `1`. -/
lemma abs_exp_sub_le_of_abs_sub_le_one {u v : ℝ} (huv : |u - v| ≤ 1) :
    |Real.exp u - Real.exp v| ≤ 2 * Real.exp v * |u - v| := by
  have hrew : Real.exp u - Real.exp v = Real.exp v * (Real.exp (u - v) - 1) := by
    rw [Real.exp_sub]
    field_simp [Real.exp_ne_zero]
  rw [hrew, abs_mul, abs_of_pos (Real.exp_pos v)]
  have h := Real.abs_exp_sub_one_le huv
  have hnn : 0 ≤ |u - v| := abs_nonneg _
  have := mul_le_mul_of_nonneg_left h (Real.exp_pos v).le
  nlinarith

/-- Error of linear interpolation for a `C^2` function on a ball: on the ball of
radius `R`, the interpolation error is at most `2 A₂ R²`. -/
lemma interp_error_bound (i : Fin k) {R t : ℝ} {x y : Vec d} (hR : R ≤ D.r0)
    (hx : x ∈ Metric.closedBall (0 : Vec d) R)
    (hy : y ∈ Metric.closedBall (0 : Vec d) R)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |D.a i ((1 - t) • x + t • y) - ((1 - t) * D.a i x + t * D.a i y)| ≤
      2 * D.A2 * R ^ 2 := by
  have hRnn : 0 ≤ R := by
    have := norm_nonneg x
    have hx' : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    linarith
  let ξ : Vec d := (1 - t) • x + t • y
  have hξR : ξ ∈ Metric.closedBall (0 : Vec d) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have h2 : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    calc ‖ξ‖ ≤ ‖(1 - t) • x‖ + ‖t • y‖ := norm_add_le _ _
      _ = |1 - t| * ‖x‖ + |t| * ‖y‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (1 - t) * R + t * R := by
            have h1t : 0 ≤ 1 - t := by linarith
            rw [abs_of_nonneg h1t, abs_of_nonneg ht0]
            gcongr
      _ = R := by ring
  have hξr0 : ξ ∈ Metric.closedBall (0 : Vec d) D.r0 :=
    Metric.closedBall_subset_closedBall hR hξR
  have hxr0 : x ∈ Metric.closedBall (0 : Vec d) D.r0 :=
    Metric.closedBall_subset_closedBall hR hx
  have hyr0 : y ∈ Metric.closedBall (0 : Vec d) D.r0 :=
    Metric.closedBall_subset_closedBall hR hy
  let E : Vec d → ℝ := fun w => D.a i w - D.a i 0 - fderiv ℝ (D.a i) 0 w
  have hE : ∀ w ∈ Metric.closedBall (0 : Vec d) D.r0,
      |E w| ≤ D.A2 * ‖w‖ ^ 2 := by
    intro w hw
    have htay := taylor1_bound (G := D.a i) (x0 := (0 : Vec d)) (R := D.r0) (M := D.A2)
      (fun z hz => D.haC2 i z hz) (fun z hz => D.ha2 i z hz) D.hA2 hw
    have hsub : w - 0 = w := by simp
    simpa [E, hsub, Real.norm_eq_abs] using htay
  have hlinmap : fderiv ℝ (D.a i) 0 ξ =
      (1 - t) * fderiv ℝ (D.a i) 0 x + t * fderiv ℝ (D.a i) 0 y := by
    dsimp [ξ]
    rw [map_add, map_smul, map_smul]
    simp [smul_eq_mul]
  have hdiff : D.a i ξ - ((1 - t) * D.a i x + t * D.a i y) =
      E ξ - ((1 - t) * E x + t * E y) := by
    dsimp [E]
    rw [hlinmap]
    ring
  have hξnorm : ‖ξ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hξR
  have hxnorm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hynorm : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hEξ : |E ξ| ≤ D.A2 * R ^ 2 := by
    refine (hE ξ hξr0).trans ?_
    have := pow_le_pow_left₀ (norm_nonneg ξ) hξnorm 2
    exact mul_le_mul_of_nonneg_left this D.hA2
  have hEx : |E x| ≤ D.A2 * R ^ 2 := by
    refine (hE x hxr0).trans ?_
    have := pow_le_pow_left₀ (norm_nonneg x) hxnorm 2
    exact mul_le_mul_of_nonneg_left this D.hA2
  have hEy : |E y| ≤ D.A2 * R ^ 2 := by
    refine (hE y hyr0).trans ?_
    have := pow_le_pow_left₀ (norm_nonneg y) hynorm 2
    exact mul_le_mul_of_nonneg_left this D.hA2
  have hcomb : |(1 - t) * E x + t * E y| ≤ D.A2 * R ^ 2 := by
    calc |(1 - t) * E x + t * E y|
        ≤ |(1 - t) * E x| + |t * E y| := abs_add_le _ _
      _ = (1 - t) * |E x| + t * |E y| := by
            have h1t : 0 ≤ 1 - t := by linarith
            rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht0]
      _ ≤ (1 - t) * (D.A2 * R ^ 2) + t * (D.A2 * R ^ 2) := by
            gcongr
      _ = D.A2 * R ^ 2 := by ring
  rw [hdiff]
  calc |E ξ - ((1 - t) * E x + t * E y)|
      ≤ |E ξ| + |(1 - t) * E x + t * E y| := by
        have h := abs_add_le (E ξ) (-((1 - t) * E x + t * E y))
        have hneg : |(-((1 - t) * E x + t * E y))| = |(1 - t) * E x + t * E y| :=
          abs_neg _
        rw [← sub_eq_add_neg, hneg] at h
        exact h
    _ ≤ 2 * D.A2 * R ^ 2 := by linarith

/-- At the comparison point `z* = h y(s)`, active normalized exponents are
within `O(h)` of `Da_i(0) y(s)`. -/
lemma active_zstar_exp_bound {s h : ℝ} (hs : s ∈ D.K) (hh : 0 < h) (i : Fin k)
    (hi : i ∈ D.I) (hz : zstar D s h ∈ Metric.closedBall (0 : Vec d) D.r0) :
    |D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s)| ≤
      D.A2 * D.Y0 ^ 2 * h := by
  have hai0 : D.a i 0 = 0 := (D.haI i).mpr hi
  have htay := taylor1_bound (G := D.a i) (x0 := (0 : Vec d)) (R := D.r0) (M := D.A2)
    (fun z hz => D.haC2 i z hz) (fun z hz => D.ha2 i z hz) D.hA2 hz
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
    field_simp [hh.ne']
  rw [heq, abs_div, abs_of_pos hh]
  have hzstar_norm : ‖zstar D s h‖ ≤ h * D.Y0 := by
    rw [zstar, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left (D.hy s hs) hh.le
  have hnsq : ‖zstar D s h‖ ^ 2 ≤ (h * D.Y0) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hzstar_norm 2
  have hle : D.A2 * ‖zstar D s h‖ ^ 2 ≤ D.A2 * (h * D.Y0) ^ 2 :=
    mul_le_mul_of_nonneg_left hnsq D.hA2
  have hdiv1 : |D.a i (zstar D s h) - fderiv ℝ (D.a i) 0 (zstar D s h)| / h ≤
      (D.A2 * ‖zstar D s h‖ ^ 2) / h := div_le_div_of_nonneg_right htay' hh.le
  have hdiv2 : (D.A2 * ‖zstar D s h‖ ^ 2) / h ≤ (D.A2 * (h * D.Y0) ^ 2) / h :=
    div_le_div_of_nonneg_right hle hh.le
  calc |D.a i (zstar D s h) - fderiv ℝ (D.a i) 0 (zstar D s h)| / h
      ≤ (D.A2 * ‖zstar D s h‖ ^ 2) / h := hdiv1
    _ ≤ (D.A2 * (h * D.Y0) ^ 2) / h := hdiv2
    _ = D.A2 * D.Y0 ^ 2 * h := by field_simp [hh.ne']

/-- Along a segment between two points whose active normalized exponents are
`C₂√h`-close to `Da_i(0)y`, the same holds with constant `C₂ + 2 A₂ C₁²`. -/
lemma active_segment_exp_bound {s h C1 C2 t : ℝ} {i : Fin k} {x1 x2 : Vec d}
    (hh : 0 < h) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hR : C1 * h ≤ D.r0)
    (hx1 : ‖x1‖ ≤ C1 * h) (hx2 : ‖x2‖ ≤ C1 * h)
    (hb1 : |D.a i x1 / h - fderiv ℝ (D.a i) 0 (D.y s)| ≤ C2 * Real.sqrt h)
    (hb2 : |D.a i x2 / h - fderiv ℝ (D.a i) 0 (D.y s)| ≤ C2 * Real.sqrt h)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h_le_sqrt : h ≤ Real.sqrt h) :
    |D.a i ((1 - t) • x1 + t • x2) / h - fderiv ℝ (D.a i) 0 (D.y s)| ≤
      (C2 + 2 * D.A2 * C1 ^ 2) * Real.sqrt h := by
  let ξ : Vec d := (1 - t) • x1 + t • x2
  have hx1mem : x1 ∈ Metric.closedBall (0 : Vec d) (C1 * h) := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx1
  have hx2mem : x2 ∈ Metric.closedBall (0 : Vec d) (C1 * h) := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx2
  have hinterp := interp_error_bound D i (R := C1 * h) hR hx1mem hx2mem ht0 ht1
  have hinterp_div : |D.a i ξ / h - ((1 - t) * (D.a i x1 / h) + t * (D.a i x2 / h))| ≤
      2 * D.A2 * C1 ^ 2 * h := by
    have heq : D.a i ξ / h - ((1 - t) * (D.a i x1 / h) + t * (D.a i x2 / h)) =
        (D.a i ξ - ((1 - t) * D.a i x1 + t * D.a i x2)) / h := by
      dsimp [ξ]
      field_simp [hh.ne']
    rw [heq, abs_div, abs_of_pos hh]
    have hdiv := div_le_div_of_nonneg_right hinterp hh.le
    have he : (2 * D.A2 * (C1 * h) ^ 2) / h = 2 * D.A2 * C1 ^ 2 * h := by
      field_simp [hh.ne']
    rwa [he] at hdiv
  have hcomb : |(1 - t) * (D.a i x1 / h) + t * (D.a i x2 / h) -
        ((1 - t) * fderiv ℝ (D.a i) 0 (D.y s) + t * fderiv ℝ (D.a i) 0 (D.y s))| ≤
      C2 * Real.sqrt h := by
    have heq : (1 - t) * (D.a i x1 / h) + t * (D.a i x2 / h) -
        ((1 - t) * fderiv ℝ (D.a i) 0 (D.y s) + t * fderiv ℝ (D.a i) 0 (D.y s)) =
        (1 - t) * (D.a i x1 / h - fderiv ℝ (D.a i) 0 (D.y s)) +
          t * (D.a i x2 / h - fderiv ℝ (D.a i) 0 (D.y s)) := by ring
    rw [heq]
    calc |(1 - t) * (D.a i x1 / h - fderiv ℝ (D.a i) 0 (D.y s)) +
          t * (D.a i x2 / h - fderiv ℝ (D.a i) 0 (D.y s))|
        ≤ |(1 - t) * (D.a i x1 / h - fderiv ℝ (D.a i) 0 (D.y s))| +
            |t * (D.a i x2 / h - fderiv ℝ (D.a i) 0 (D.y s))| := abs_add_le _ _
      _ = (1 - t) * |D.a i x1 / h - fderiv ℝ (D.a i) 0 (D.y s)| +
            t * |D.a i x2 / h - fderiv ℝ (D.a i) 0 (D.y s)| := by
            have h1t : 0 ≤ 1 - t := by linarith
            rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht0]
      _ ≤ (1 - t) * (C2 * Real.sqrt h) + t * (C2 * Real.sqrt h) := by
            gcongr
      _ = C2 * Real.sqrt h := by ring
  have hsplit : D.a i ξ / h - fderiv ℝ (D.a i) 0 (D.y s) =
      (D.a i ξ / h - ((1 - t) * (D.a i x1 / h) + t * (D.a i x2 / h))) +
        ((1 - t) * (D.a i x1 / h) + t * (D.a i x2 / h) -
          fderiv ℝ (D.a i) 0 (D.y s)) := by ring
  rw [hsplit]
  calc |(D.a i ξ / h - ((1 - t) * (D.a i x1 / h) + t * (D.a i x2 / h))) +
        ((1 - t) * (D.a i x1 / h) + t * (D.a i x2 / h) -
          fderiv ℝ (D.a i) 0 (D.y s))|
      ≤ |D.a i ξ / h - ((1 - t) * (D.a i x1 / h) + t * (D.a i x2 / h))| +
          |(1 - t) * (D.a i x1 / h) + t * (D.a i x2 / h) -
            fderiv ℝ (D.a i) 0 (D.y s)| := abs_add_le _ _
    _ ≤ 2 * D.A2 * C1 ^ 2 * h + C2 * Real.sqrt h := by
          have h2 : |(1 - t) * (D.a i x1 / h) + t * (D.a i x2 / h) -
              fderiv ℝ (D.a i) 0 (D.y s)| ≤ C2 * Real.sqrt h := by
            have heq : (1 - t) * (D.a i x1 / h) + t * (D.a i x2 / h) -
                fderiv ℝ (D.a i) 0 (D.y s) =
                (1 - t) * (D.a i x1 / h) + t * (D.a i x2 / h) -
                  ((1 - t) * fderiv ℝ (D.a i) 0 (D.y s) +
                    t * fderiv ℝ (D.a i) 0 (D.y s)) := by ring
            rw [heq]
            exact hcomb
          linarith only [hinterp_div, h2]
    _ ≤ 2 * D.A2 * C1 ^ 2 * Real.sqrt h + C2 * Real.sqrt h := by
          have hcoef : 0 ≤ 2 * D.A2 * C1 ^ 2 := by
            exact mul_nonneg (mul_nonneg (by norm_num) D.hA2) (sq_nonneg C1)
          have := mul_le_mul_of_nonneg_left h_le_sqrt hcoef
          linarith
    _ = (C2 + 2 * D.A2 * C1 ^ 2) * Real.sqrt h := by ring

/-- Two ball minimizers of the exponential penalty coincide, uniformly in the
parameter `s ∈ K`. -/
private lemma unique_ball_minimizer {r C1 C2 hloc : ℝ}
    (hr : 0 < r) (hr_r0 : r ≤ D.r0)
    (hC1 : 0 < C1) (hC2 : 0 < C2) (hhloc : 0 < hloc)
    (hloc_facts : ∀ s ∈ D.K, ∀ h ∈ Set.Ioo (0 : ℝ) hloc, ∀ x : Vec d,
      minimizesBall (highPenalty (D.g s) D.a D.c (1 / h)) r x →
        ‖x‖ ≤ C1 * h ∧
        (∀ i ∈ D.I, |D.a i x / h - fderiv ℝ (D.a i) 0 (D.y s)| ≤ C2 * Real.sqrt h) ∧
        (∀ i ∉ D.I, D.a i x ≤ -D.η / 4)) :
    ∃ hU > 0, ∀ s ∈ D.K, ∀ h ∈ Set.Ioo (0 : ℝ) hU, ∀ x1 x2 : Vec d,
      minimizesBall (highPenalty (D.g s) D.a D.c (1 / h)) r x1 →
      minimizesBall (highPenalty (D.g s) D.a D.c (1 / h)) r x2 → x1 = x2 := by
  obtain ⟨h1, hh1pos, hw⟩ := weight_estimates D
  obtain ⟨h2, hh2pos, hin⟩ := inactive_weight_bound D
  obtain ⟨rcur, hrcurpos, hrcur_r0, hcur, hhcurpos, hHess⟩ := Lh_hessian_lower D
  let Cexp : ℝ := C2 + 2 * D.A2 * C1 ^ 2
  have hCexp_pos : 0 < Cexp := by
    dsimp [Cexp]
    have h1 := mul_nonneg D.hA2 (sq_nonneg C1)
    have h2 : 0 ≤ 2 * D.A2 * C1 ^ 2 := by
      exact mul_nonneg (mul_nonneg (by norm_num) D.hA2) (sq_nonneg C1)
    linarith
  let Bexp : ℝ := Cexp + D.A2 * D.Y0 ^ 2
  have hBexp_pos : 0 < Bexp := by
    dsimp [Bexp]
    have h1 : 0 ≤ D.A2 * D.Y0 ^ 2 := mul_nonneg D.hA2 (sq_nonneg _)
    linarith
  let Cw : ℝ := 4 * D.lmax * Bexp + 10 * D.c / D.η + 1
  have hCw_pos : 0 < Cw := by
    dsimp [Cw]
    have h1 : 0 ≤ 4 * D.lmax * Bexp :=
      mul_nonneg (mul_nonneg (by norm_num) D.hlmax.le) hBexp_pos.le
    have h2 : 0 ≤ 10 * D.c / D.η :=
      div_nonneg (mul_nonneg (by norm_num) D.hc.le) D.hη.le
    linarith
  let Cdiff : ℝ := (k : ℝ) * Cw * D.A2
  have hCdiff_nonneg : 0 ≤ Cdiff := by
    dsimp [Cdiff]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCw_pos.le) D.hA2
  let Crec : ℝ := 4 * D.Kcoer * ((k : ℝ) + 1) * (D.A2 * C1 + 1) ^ 2
  have hCrec_nonneg : 0 ≤ Crec := by
    dsimp [Crec]
    have hk1 : 0 ≤ (k : ℝ) + 1 := by positivity
    have hA1 : 0 ≤ D.A2 * C1 + 1 := by
      have := mul_nonneg D.hA2 hC1.le
      linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) D.hKcoer.le) hk1) (sq_nonneg _)
  let hA : ℝ := min hloc (min h1 (min h2 (min hcur 1)))
  have hApos : 0 < hA := by
    dsimp [hA]
    exact lt_min hhloc (lt_min hh1pos (lt_min hh2pos (lt_min hhcurpos zero_lt_one)))
  let hB : ℝ := min (r / (4 * (C1 + 1)))
    (min (rcur / (2 * (C1 + 1)))
      (min (D.η / (16 * (D.A2 * C1 ^ 2 + 1)))
        (min (D.lmin / (16 * D.Kcoer)) (D.r0 / (4 * (D.Y0 + 1))))))
  have hBpos : 0 < hB := by
    dsimp [hB]
    refine lt_min (div_pos hr (by linarith)) (lt_min (div_pos hrcurpos (by linarith))
      (lt_min ?_ (lt_min (div_pos D.hlmin (mul_pos (by norm_num) D.hKcoer))
        (div_pos D.hr0 (mul_pos (by norm_num) (by linarith [D.hY0]))))))
    have h1 : 0 ≤ D.A2 * C1 ^ 2 := mul_nonneg D.hA2 (sq_nonneg _)
    exact div_pos D.hη (mul_pos (by norm_num) (by linarith))
  let hC : ℝ := min ((D.c1 / (128 * (Cdiff + 1))) ^ 2)
    (min ((1 / (2 * (Cexp + 1))) ^ 2)
      (min ((1 / (Bexp + 1)) ^ 2) (D.c1 / (128 * (Crec + 1)))))
  have hCpos : 0 < hC := by
    dsimp [hC]
    refine lt_min ?_ (lt_min ?_ (lt_min ?_ ?_))
    · exact sq_pos_of_pos (div_pos D.hc1 (mul_pos (by norm_num) (by linarith)))
    · exact sq_pos_of_pos (div_pos one_pos (mul_pos (by norm_num) (by linarith [hCexp_pos])))
    · exact sq_pos_of_pos (div_pos one_pos (by linarith [hBexp_pos]))
    · exact div_pos D.hc1 (mul_pos (by norm_num) (by linarith [hCrec_nonneg]))
  let hU : ℝ := min hA (min hB hC)
  have hUpos : 0 < hU := by
    dsimp [hU]
    exact lt_min hApos (lt_min hBpos hCpos)
  refine ⟨hU, hUpos, ?_⟩
  intro s hs h hh x1 x2 hx1 hx2
  obtain ⟨hhpos, hhhU⟩ := hh
  have hU_le_hA : hU ≤ hA := min_le_left _ _
  have hU_le_hB : hU ≤ hB := (min_le_right _ _).trans (min_le_left _ _)
  have hU_le_hC : hU ≤ hC := (min_le_right _ _).trans (min_le_right _ _)
  -- extract bounds from hA, hB, hC
  have h_lt_hloc : h < hloc := lt_of_lt_of_le hhhU (hU_le_hA.trans (min_le_left _ _))
  have h_lt_h1 : h < h1 := lt_of_lt_of_le hhhU (hU_le_hA.trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have h_lt_h2 : h < h2 := lt_of_lt_of_le hhhU (hU_le_hA.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have h_lt_hcur : h < hcur := lt_of_lt_of_le hhhU (hU_le_hA.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
  have h_le_one : h ≤ 1 := le_of_lt (lt_of_lt_of_le hhhU (hU_le_hA.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))))
  have h_lt_r4 : h < r / (4 * (C1 + 1)) := lt_of_lt_of_le hhhU (hU_le_hB.trans
    (min_le_left _ _))
  have h_lt_rcur2 : h < rcur / (2 * (C1 + 1)) := lt_of_lt_of_le hhhU (hU_le_hB.trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have h_lt_eta : h < D.η / (16 * (D.A2 * C1 ^ 2 + 1)) :=
    lt_of_lt_of_le hhhU (hU_le_hB.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have h_lt_lmin : h < D.lmin / (16 * D.Kcoer) :=
    lt_of_lt_of_le hhhU (hU_le_hB.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have h_lt_zstar : h < D.r0 / (4 * (D.Y0 + 1)) :=
    lt_of_lt_of_le hhhU (hU_le_hB.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have h_lt_sqdiff : h < (D.c1 / (128 * (Cdiff + 1))) ^ 2 :=
    lt_of_lt_of_le hhhU (hU_le_hC.trans (min_le_left _ _))
  have h_lt_sqexp : h < (1 / (2 * (Cexp + 1))) ^ 2 :=
    lt_of_lt_of_le hhhU (hU_le_hC.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h_lt_sqB : h < (1 / (Bexp + 1)) ^ 2 :=
    lt_of_lt_of_le hhhU (hU_le_hC.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have h_lt_rec : h < D.c1 / (128 * (Crec + 1)) :=
    lt_of_lt_of_le hhhU (hU_le_hC.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  -- basic consequences
  have h_le_sqrt_h : h ≤ Real.sqrt h := by
    have hs := Real.sqrt_nonneg h
    have hsq := Real.sq_sqrt hhpos.le
    have hsqrt1 : Real.sqrt h ≤ 1 := by
      have := Real.sqrt_le_sqrt h_le_one
      simpa using this
    nlinarith only [hs, hsq, hsqrt1]
  have hC1h_r4 : C1 * h < r / 4 := by
    have hden : 0 < 4 * (C1 + 1) := by linarith
    have hm := (lt_div_iff₀ hden).mp h_lt_r4
    nlinarith only [hm, hC1, hhpos]
  have hC1h_rcur : C1 * h < rcur / 2 := by
    have hden : 0 < 2 * (C1 + 1) := by linarith
    have hm := (lt_div_iff₀ hden).mp h_lt_rcur2
    nlinarith only [hm, hC1, hhpos]
  have hC1h_r0 : C1 * h ≤ D.r0 := by
    have hC1h_r : C1 * h ≤ r := by linarith [hC1h_r4, hr]
    exact hC1h_r.trans hr_r0
  have hsqrtC_le : Cexp * Real.sqrt h ≤ 1 / 2 := by
    have hsqrtC : Real.sqrt h ≤ 1 / (2 * (Cexp + 1)) := by
      have hle : h ≤ (1 / (2 * (Cexp + 1))) ^ 2 := h_lt_sqexp.le
      calc Real.sqrt h ≤ Real.sqrt ((1 / (2 * (Cexp + 1))) ^ 2) := Real.sqrt_le_sqrt hle
        _ = |1 / (2 * (Cexp + 1))| := Real.sqrt_sq_eq_abs _
        _ = 1 / (2 * (Cexp + 1)) := by
              exact abs_of_pos (div_pos one_pos (mul_pos (by norm_num) (by linarith [hCexp_pos])))
    have h1 := mul_le_mul_of_nonneg_left hsqrtC hCexp_pos.le
    have h2 : Cexp * (1 / (2 * (Cexp + 1))) ≤ 1 / 2 := by
      rw [mul_one_div]
      have hden : 0 < 2 * (Cexp + 1) := mul_pos (by norm_num) (by linarith [hCexp_pos])
      rw [div_le_div_iff₀ hden (by norm_num)]
      nlinarith only [hCexp_pos]
    exact h1.trans h2
  have hsqrtB_le_one : Bexp * Real.sqrt h ≤ 1 := by
    have hsqrtB : Real.sqrt h ≤ 1 / (Bexp + 1) := by
      have hle : h ≤ (1 / (Bexp + 1)) ^ 2 := h_lt_sqB.le
      calc Real.sqrt h ≤ Real.sqrt ((1 / (Bexp + 1)) ^ 2) := Real.sqrt_le_sqrt hle
        _ = |1 / (Bexp + 1)| := Real.sqrt_sq_eq_abs _
        _ = 1 / (Bexp + 1) := by
              exact abs_of_pos (div_pos one_pos (by linarith [hBexp_pos]))
    have h1 := mul_le_mul_of_nonneg_left hsqrtB hBexp_pos.le
    have h2 : Bexp * (1 / (Bexp + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith [hBexp_pos])]
      linarith
    exact h1.trans h2
  have hCdiff_sqrt_le : Cdiff * Real.sqrt h ≤ D.c1 / 128 := by
    have hsqrtD : Real.sqrt h ≤ D.c1 / (128 * (Cdiff + 1)) := by
      have hle : h ≤ (D.c1 / (128 * (Cdiff + 1))) ^ 2 := h_lt_sqdiff.le
      calc Real.sqrt h ≤ Real.sqrt ((D.c1 / (128 * (Cdiff + 1))) ^ 2) := Real.sqrt_le_sqrt hle
        _ = |D.c1 / (128 * (Cdiff + 1))| := Real.sqrt_sq_eq_abs _
        _ = D.c1 / (128 * (Cdiff + 1)) := by
              exact abs_of_pos (div_pos D.hc1 (mul_pos (by norm_num) (by linarith)))
    have h1 := mul_le_mul_of_nonneg_left hsqrtD hCdiff_nonneg
    have h2 : Cdiff * (D.c1 / (128 * (Cdiff + 1))) ≤ D.c1 / 128 := by
      have hfrac : Cdiff / (Cdiff + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      calc Cdiff * (D.c1 / (128 * (Cdiff + 1)))
          = (Cdiff / (Cdiff + 1)) * (D.c1 / 128) := by
              field_simp [show Cdiff + 1 ≠ 0 by linarith]
        _ ≤ 1 * (D.c1 / 128) := by
              exact mul_le_mul_of_nonneg_right hfrac (div_nonneg D.hc1.le (by norm_num))
        _ = D.c1 / 128 := one_mul _
    exact h1.trans h2
  have hrec_coef : 4 * D.Kcoer * (k : ℝ) * (D.A2 * C1 * h) ^ 2 ≤ D.c1 / 128 := by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hden : 0 < 128 * (Crec + 1) := mul_pos (by norm_num) (by linarith)
    have hm := (lt_div_iff₀ hden).mp h_lt_rec
    have hstep1 : (D.A2 * C1 * h) ^ 2 ≤ (D.A2 * C1 + 1) ^ 2 * h := by
      have hA1nn : 0 ≤ D.A2 * C1 := mul_nonneg D.hA2 hC1.le
      have hsq : h ^ 2 ≤ h := by
        nlinarith only [hhpos, h_le_one]
      have hcoef : (D.A2 * C1) ^ 2 ≤ (D.A2 * C1 + 1) ^ 2 := by
        nlinarith only [hA1nn]
      calc (D.A2 * C1 * h) ^ 2 = (D.A2 * C1) ^ 2 * h ^ 2 := by ring
        _ ≤ (D.A2 * C1 + 1) ^ 2 * h ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg h)
        _ ≤ (D.A2 * C1 + 1) ^ 2 * h := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    have hstep2 : 4 * D.Kcoer * (k : ℝ) * (D.A2 * C1 * h) ^ 2 ≤
        4 * D.Kcoer * ((k : ℝ) + 1) * (D.A2 * C1 + 1) ^ 2 * h := by
      have hcoefnn : 0 ≤ 4 * D.Kcoer * (k : ℝ) :=
        mul_nonneg (mul_nonneg (by norm_num) D.hKcoer.le) (Nat.cast_nonneg _)
      have hA1nn : 0 ≤ (D.A2 * C1 + 1) ^ 2 := sq_nonneg _
      calc 4 * D.Kcoer * (k : ℝ) * (D.A2 * C1 * h) ^ 2
          ≤ 4 * D.Kcoer * (k : ℝ) * ((D.A2 * C1 + 1) ^ 2 * h) :=
            mul_le_mul_of_nonneg_left hstep1 hcoefnn
        _ ≤ 4 * D.Kcoer * ((k : ℝ) + 1) * (D.A2 * C1 + 1) ^ 2 * h := by
            have hk := Nat.cast_nonneg (α := ℝ) k
            have hcoef2 : 0 ≤ 4 * D.Kcoer * (D.A2 * C1 + 1) ^ 2 :=
              mul_nonneg (mul_nonneg (by norm_num) D.hKcoer.le) hA1nn
            nlinarith only [hk, hcoef2, hhpos]
    have hstep3 : 4 * D.Kcoer * ((k : ℝ) + 1) * (D.A2 * C1 + 1) ^ 2 * h = Crec * h := by
      dsimp [Crec]
    have hstep4 : Crec * h ≤ D.c1 / 128 := by
      have h1 := mul_le_mul_of_nonneg_left h_lt_rec.le hCrec_nonneg
      have hfrac : Crec / (Crec + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      have he : Crec * (D.c1 / (128 * (Crec + 1))) = (Crec / (Crec + 1)) * (D.c1 / 128) := by
        field_simp [show Crec + 1 ≠ 0 by linarith]
      have hle : Crec * (D.c1 / (128 * (Crec + 1))) ≤ D.c1 / 128 := by
        rw [he]
        calc (Crec / (Crec + 1)) * (D.c1 / 128)
            ≤ 1 * (D.c1 / 128) := by
              exact mul_le_mul_of_nonneg_right hfrac (div_nonneg D.hc1.le (by norm_num))
          _ = D.c1 / 128 := one_mul _
      exact h1.trans hle
    exact hstep2.trans (hstep3.trans_le hstep4)
  have hpos_coef : 8 * D.Kcoer ≤ D.lmin / (2 * h) := by
    have hden : 0 < 16 * D.Kcoer := mul_pos (by norm_num) D.hKcoer
    have hm := (lt_div_iff₀ hden).mp h_lt_lmin
    have h2h : 0 < 2 * h := mul_pos (by norm_num) hhpos
    rw [le_div_iff₀ h2h]
    nlinarith only [hm, D.hKcoer, hhpos]
  have hinterp_small : 2 * D.A2 * C1 ^ 2 * h ≤ D.η / 8 := by
    have hden : 0 < 16 * (D.A2 * C1 ^ 2 + 1) := by
      have : 0 ≤ D.A2 * C1 ^ 2 := mul_nonneg D.hA2 (sq_nonneg _)
      positivity
    have hm := (lt_div_iff₀ hden).mp h_lt_eta
    have hA2C1 : 0 ≤ D.A2 * C1 ^ 2 := mul_nonneg D.hA2 (sq_nonneg _)
    nlinarith only [hm, hA2C1, hhpos]
  -- localization facts
  have hL1 := hloc_facts s hs h ⟨hhpos, h_lt_hloc⟩ x1 hx1
  have hL2 := hloc_facts s hs h ⟨hhpos, h_lt_hloc⟩ x2 hx2
  have hx1_C1h : x1 ∈ Metric.closedBall (0 : Vec d) (C1 * h) := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hL1.1
  have hx2_C1h : x2 ∈ Metric.closedBall (0 : Vec d) (C1 * h) := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hL2.1
  have hzstar_r0 : zstar D s h ∈ Metric.closedBall (0 : Vec d) D.r0 := by
    apply zstar_mem_closedBall D hs hhpos
    have hden : 0 ≤ 4 * (D.Y0 + 1) := by linarith [D.hY0]
    have h1 := div_le_div_of_nonneg_right hr_r0 hden
    -- h < r0/(4(Y0+1)) ≤ r0/(2(Y0+1))
    have h2 : D.r0 / (4 * (D.Y0 + 1)) ≤ D.r0 / (2 * (D.Y0 + 1)) := by
      have hpos : 0 < 2 * (D.Y0 + 1) := by linarith [D.hY0]
      exact div_le_div_of_nonneg_left D.hr0.le (by linarith) (by linarith [D.hY0])
    exact h_lt_zstar.le.trans h2
  let v : Vec d := x2 - x1
  have hv_norm : ‖v‖ ≤ 2 * C1 * h := by
    dsimp [v]
    exact (norm_sub_le x2 x1).trans (by linarith [hL1.1, hL2.1])
  -- curvature on the whole segment
  have hcurv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (D.c1 / 8) * ‖v‖ ^ 2 ≤
        hessAt (highPenalty (D.g s) D.a D.c (1 / h)) (x1 + t • v) v := by
    intro t ht
    let ξ : Vec d := x1 + t • v
    have hξ_comb : ξ = (1 - t) • x1 + t • x2 := by
      dsimp [ξ, v]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hξC1 : ‖ξ‖ ≤ C1 * h := by
      rw [hξ_comb]
      have h1t : 0 ≤ 1 - t := by linarith [ht.2]
      calc ‖(1 - t) • x1 + t • x2‖
          ≤ ‖(1 - t) • x1‖ + ‖t • x2‖ := norm_add_le _ _
        _ = |1 - t| * ‖x1‖ + |t| * ‖x2‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (1 - t) * (C1 * h) + t * (C1 * h) := by
              rw [abs_of_nonneg h1t, abs_of_nonneg ht.1]
              have ha := mul_le_mul_of_nonneg_left hL1.1 h1t
              have hb := mul_le_mul_of_nonneg_left hL2.1 ht.1
              linarith only [ha, hb]
        _ = C1 * h := by ring
    have hξ_r0 : ξ ∈ Metric.closedBall (0 : Vec d) D.r0 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hξC1.trans hC1h_r0
    have hξ_ball : ξ ∈ Metric.ball (0 : Vec d) D.r0 := by
      rw [Metric.mem_ball, dist_zero_right]
      have hlt : C1 * h < D.r0 := by
        nlinarith only [hC1h_r4, hr, hr_r0]
      exact lt_of_le_of_lt hξC1 hlt
    have hξ_rcur : ξ ∈ Metric.closedBall (0 : Vec d) rcur := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hξC1.trans (le_of_lt (lt_trans hC1h_rcur (by linarith [hrcurpos])))
    -- active exponent comparison along the segment
    have hactive_seg : ∀ i ∈ D.I,
        |D.a i ξ / h - fderiv ℝ (D.a i) 0 (D.y s)| ≤ Cexp * Real.sqrt h := by
      intro i hi
      have hb := active_segment_exp_bound D (s := s) hhpos hC1.le hC2.le hC1h_r0
        hL1.1 hL2.1 (hL1.2.1 i hi) (hL2.2.1 i hi) ht.1 ht.2 h_le_sqrt_h
      simpa [Cexp, hξ_comb] using hb
    -- weights along the segment
    let q : Fin k → ℝ := fun i => D.c * Real.exp (D.a i ξ / h)
    have hqdiff : ∀ i : Fin k, |q i - wgt D s h i| ≤ Cw * Real.sqrt h := by
      intro i
      by_cases hi : i ∈ D.I
      · have hseg := hactive_seg i hi
        have hroot := active_zstar_exp_bound D hs hhpos i hi hzstar_r0
        have hroot_sqrt : |D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s)| ≤
            D.A2 * D.Y0 ^ 2 * Real.sqrt h := by
          have hcoef : 0 ≤ D.A2 * D.Y0 ^ 2 := mul_nonneg D.hA2 (sq_nonneg _)
          have := mul_le_mul_of_nonneg_left h_le_sqrt_h hcoef
          linarith only [hroot, this]
        have hu_close : |D.a i ξ / h - D.a i (zstar D s h) / h| ≤ Bexp * Real.sqrt h := by
          have heq : D.a i ξ / h - D.a i (zstar D s h) / h =
              (D.a i ξ / h - fderiv ℝ (D.a i) 0 (D.y s)) -
                (D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s)) := by ring
          have htri : |D.a i ξ / h - D.a i (zstar D s h) / h| ≤
              |D.a i ξ / h - fderiv ℝ (D.a i) 0 (D.y s)| +
                |D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s)| := by
            rw [heq]
            have htri' := abs_add_le (D.a i ξ / h - fderiv ℝ (D.a i) 0 (D.y s))
              (-(D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s)))
            have hneg : |-(D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s))| =
                |D.a i (zstar D s h) / h - fderiv ℝ (D.a i) 0 (D.y s)| := abs_neg _
            rw [← sub_eq_add_neg, hneg] at htri'
            exact htri'
          calc |D.a i ξ / h - D.a i (zstar D s h) / h|
              ≤ Cexp * Real.sqrt h + D.A2 * D.Y0 ^ 2 * Real.sqrt h := htri.trans (add_le_add hseg hroot_sqrt)
            _ = Bexp * Real.sqrt h := by dsimp [Bexp]; ring
        have hu_le_one : |D.a i ξ / h - D.a i (zstar D s h) / h| ≤ 1 :=
          hu_close.trans hsqrtB_le_one
        have hexp := abs_exp_sub_le_of_abs_sub_le_one hu_le_one
        have hw_le : wgt D s h i ≤ 2 * D.lmax := (hw s hs h ⟨hhpos, h_lt_h1⟩ i hi).2.1
        have hwpos : 0 ≤ wgt D s h i := by
          unfold wgt; exact mul_nonneg D.hc.le (Real.exp_pos _).le
        have hqrew : |q i - wgt D s h i| =
            D.c * |Real.exp (D.a i ξ / h) - Real.exp (D.a i (zstar D s h) / h)| := by
          dsimp [q, wgt]
          rw [← mul_sub, abs_mul, abs_of_pos D.hc]
        calc |q i - wgt D s h i|
            = D.c * |Real.exp (D.a i ξ / h) - Real.exp (D.a i (zstar D s h) / h)| := hqrew
          _ ≤ D.c * (2 * Real.exp (D.a i (zstar D s h) / h) *
                |D.a i ξ / h - D.a i (zstar D s h) / h|) := by
              exact mul_le_mul_of_nonneg_left hexp D.hc.le
          _ = 2 * wgt D s h i *
                |D.a i ξ / h - D.a i (zstar D s h) / h| := by
              dsimp [wgt]; ring
          _ ≤ 2 * (2 * D.lmax) * (Bexp * Real.sqrt h) := by
              have hleft : 2 * wgt D s h i ≤ 2 * (2 * D.lmax) := by
                nlinarith only [hw_le]
              have hright : 0 ≤ 2 * (2 * D.lmax) := by
                nlinarith only [D.hlmax.le]
              exact mul_le_mul hleft hu_close (abs_nonneg _) hright
          _ = (4 * D.lmax * Bexp) * Real.sqrt h := by ring
          _ ≤ Cw * Real.sqrt h := by
              have hCwge : 4 * D.lmax * Bexp ≤ Cw := by
                dsimp [Cw]
                have h2 : 0 ≤ 10 * D.c / D.η :=
                  div_nonneg (mul_nonneg (by norm_num) D.hc.le) D.hη.le
                linarith
              exact mul_le_mul_of_nonneg_right hCwge (Real.sqrt_nonneg h)
      · -- inactive
        have hx1_le := hL1.2.2 i hi
        have hx2_le := hL2.2.2 i hi
        have hinterp := interp_error_bound D i (R := C1 * h) hC1h_r0 hx1_C1h hx2_C1h ht.1 ht.2
        have hξ_le : D.a i ξ ≤ -D.η / 4 + 2 * D.A2 * C1 ^ 2 * h ^ 2 := by
          have hconv : D.a i ξ - ((1 - t) * D.a i x1 + t * D.a i x2) ≤
              2 * D.A2 * (C1 * h) ^ 2 := (abs_le.mp (by simpa [hξ_comb] using hinterp)).2
          have h1t : 0 ≤ 1 - t := by linarith [ht.2]
          have hlin : (1 - t) * D.a i x1 + t * D.a i x2 ≤ -D.η / 4 := by
            have hA := mul_le_mul_of_nonneg_left hx1_le h1t
            have hB := mul_le_mul_of_nonneg_left hx2_le ht.1
            nlinarith only [hA, hB, ht.1, ht.2]
          have he : 2 * D.A2 * (C1 * h) ^ 2 = 2 * D.A2 * C1 ^ 2 * h ^ 2 := by ring
          linarith only [hconv, hlin, he]
        have hξ_le' : D.a i ξ ≤ -D.η / 8 := by
          have hsq : h ^ 2 ≤ h := by nlinarith only [hhpos, h_le_one]
          have hA2C1nn : 0 ≤ 2 * D.A2 * C1 ^ 2 := by
            exact mul_nonneg (mul_nonneg (by norm_num) D.hA2) (sq_nonneg _)
          have hsmall := mul_le_mul_of_nonneg_left hsq hA2C1nn
          linarith only [hξ_le, hsmall, hinterp_small, D.hη]
        have hexp_le : Real.exp (D.a i ξ / h) ≤ Real.exp (-D.η / (8 * h)) := by
          apply Real.exp_le_exp.mpr
          have := div_le_div_of_nonneg_right hξ_le' hhpos.le
          field_simp [hhpos.ne'] at this ⊢
          linarith only [this]
        have hq_le_exp := (mul_le_mul_of_nonneg_left hexp_le D.hc.le)
        have hexp2 := exp_neg_le_two_mul_div (η := D.η / 4) (h := h) (by linarith [D.hη]) hhpos
        have hexp2' : Real.exp (-D.η / (8 * h)) ≤ (8 / D.η) * h := by
          have he : -D.η / (8 * h) = -(D.η / 4) / (2 * h) := by ring
          rw [he]
          have := exp_neg_le_two_mul_div (η := D.η / 4) (h := h) (by linarith [D.hη]) hhpos
          convert this using 1
          field_simp [D.hη.ne']
          ring
        have hq_le : q i ≤ (8 * D.c / D.η) * h := by
          dsimp [q]
          calc D.c * Real.exp (D.a i ξ / h)
              ≤ D.c * Real.exp (-D.η / (8 * h)) := hq_le_exp
            _ ≤ D.c * ((8 / D.η) * h) := mul_le_mul_of_nonneg_left hexp2' D.hc.le
            _ = (8 * D.c / D.η) * h := by ring
        have hw_le : wgt D s h i ≤ (2 * D.c / D.η) * h :=
          (hin s hs h ⟨hhpos, h_lt_h2⟩ i hi).2
        have hqnn : 0 ≤ q i := by dsimp [q]; exact mul_nonneg D.hc.le (Real.exp_pos _).le
        have hwnn : 0 ≤ wgt D s h i := by
          unfold wgt; exact mul_nonneg D.hc.le (Real.exp_pos _).le
        have habs : |q i - wgt D s h i| ≤ (10 * D.c / D.η) * h := by
          have h1 : |q i - wgt D s h i| ≤ q i + wgt D s h i := by
            have := abs_sub (q i) (wgt D s h i)
            rw [abs_of_nonneg hqnn, abs_of_nonneg hwnn] at this
            exact this
          have hsum := add_le_add hq_le hw_le
          have he : (8 * D.c / D.η) * h + (2 * D.c / D.η) * h =
              (10 * D.c / D.η) * h := by ring
          exact h1.trans (hsum.trans_eq he)
        have hCwge : 10 * D.c / D.η ≤ Cw := by
          dsimp [Cw]
          have h1 : 0 ≤ 4 * D.lmax * Bexp :=
            mul_nonneg (mul_nonneg (by norm_num) D.hlmax.le) hBexp_pos.le
          linarith
        have h1 : (10 * D.c / D.η) * h ≤ (10 * D.c / D.η) * Real.sqrt h :=
          mul_le_mul_of_nonneg_left h_le_sqrt_h
            (div_nonneg (mul_nonneg (by norm_num) D.hc.le) D.hη.le)
        have h2 : (10 * D.c / D.η) * Real.sqrt h ≤ Cw * Real.sqrt h :=
          mul_le_mul_of_nonneg_right hCwge (Real.sqrt_nonneg _)
        exact habs.trans (h1.trans h2)
    -- lower bound for the positive-definite term
    have hqlow : ∀ i ∈ D.I, D.lmin / 2 ≤ q i := by
      intro i hi
      have hδ := hactive_seg i hi
      have hδle := hδ.trans hsqrtC_le
      have hexp_ge : 1 / 2 ≤ Real.exp (D.a i ξ / h - fderiv ℝ (D.a i) 0 (D.y s)) := by
        have hlin := Real.add_one_le_exp (D.a i ξ / h - fderiv ℝ (D.a i) 0 (D.y s))
        have hlow := neg_abs_le (D.a i ξ / h - fderiv ℝ (D.a i) 0 (D.y s))
        linarith only [hlin, hlow, hδle]
      have hqeq : q i = (D.c * Real.exp (fderiv ℝ (D.a i) 0 (D.y s))) *
          Real.exp (D.a i ξ / h - fderiv ℝ (D.a i) 0 (D.y s)) := by
        dsimp [q]
        have hexp : Real.exp (D.a i ξ / h) =
            Real.exp (fderiv ℝ (D.a i) 0 (D.y s)) *
              Real.exp (D.a i ξ / h - fderiv ℝ (D.a i) 0 (D.y s)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp]
        ring
      have hlam := D.hlam s hs i hi
      rw [hqeq]
      calc D.lmin / 2 ≤ (D.c * Real.exp (fderiv ℝ (D.a i) 0 (D.y s))) * (1 / 2) := by
            have := hlam.1
            nlinarith only [this]
        _ ≤ (D.c * Real.exp (fderiv ℝ (D.a i) 0 (D.y s))) *
              Real.exp (D.a i ξ / h - fderiv ℝ (D.a i) 0 (D.y s)) := by
            exact mul_le_mul_of_nonneg_left hexp_ge
              (mul_nonneg D.hc.le (Real.exp_pos _).le)
    -- Hessian decomposition
    have hLh_hess : hessAt (Lh D s h) ξ v =
        hessAt (D.g s) ξ v + ∑ i : Fin k, wgt D s h i * hessAt (D.a i) ξ v := by
      unfold Lh
      exact hessAt_add_sum_fin (D.g s) (wgt D s h) D.a (D.hgC2 s hs ξ hξ_r0)
        (fun i => D.haC2 i ξ hξ_r0) v
    let Lq : Vec d → ℝ := fun y => D.g s y + ∑ i : Fin k, q i * D.a i y
    have hLq_hess : hessAt Lq ξ v =
        hessAt (D.g s) ξ v + ∑ i : Fin k, q i * hessAt (D.a i) ξ v := by
      dsimp [Lq]
      exact hessAt_add_sum_fin (D.g s) q D.a (D.hgC2 s hs ξ hξ_r0)
        (fun i => D.haC2 i ξ hξ_r0) v
    have hdiff_hess : |hessAt Lq ξ v - hessAt (Lh D s h) ξ v| ≤
        (D.c1 / 128) * ‖v‖ ^ 2 := by
      rw [hLq_hess, hLh_hess]
      have hadd : (hessAt (D.g s) ξ v + ∑ i : Fin k, q i * hessAt (D.a i) ξ v) -
          (hessAt (D.g s) ξ v + ∑ i : Fin k, wgt D s h i * hessAt (D.a i) ξ v) =
          ∑ i : Fin k, (q i - wgt D s h i) * hessAt (D.a i) ξ v := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hadd, ← Real.norm_eq_abs]
      calc ‖∑ i : Fin k, (q i - wgt D s h i) * hessAt (D.a i) ξ v‖
          ≤ ∑ i : Fin k, ‖(q i - wgt D s h i) * hessAt (D.a i) ξ v‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin k, (Cw * Real.sqrt h) * (D.A2 * ‖v‖ ^ 2) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
              exact mul_le_mul (hqdiff i) (abs_hessAt_le (D.ha2 i ξ hξ_r0))
                (abs_nonneg _) (mul_nonneg hCw_pos.le (Real.sqrt_nonneg h))
        _ = ((k : ℝ) * Cw * D.A2 * Real.sqrt h) * ‖v‖ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
        _ ≤ (D.c1 / 128) * ‖v‖ ^ 2 := by
              apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
              dsimp [Cdiff] at hCdiff_sqrt_le
              nlinarith only [hCdiff_sqrt_le]
    have hHigh := hessAt_highPenalty_eval D hs (h := h) hhpos.ne' hξ_ball v
    have hHigh' : hessAt (highPenalty (D.g s) D.a D.c (1 / h)) ξ v =
        hessAt Lq ξ v + (1 / h) * ∑ i : Fin k, q i * (fderiv ℝ (D.a i) ξ v) ^ 2 := by
      rw [hHigh, hLq_hess]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have he : (1 / h) * D.a i ξ = D.a i ξ / h := by ring
        rw [he]
      · congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have he : (1 / h) * D.a i ξ = D.a i ξ / h := by ring
        dsimp [q]
        rw [he]
    -- positive term dominates the derivative squares
    have hsum_da0_bound : ∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 v) ^ 2 ≤
        2 * ∑ i ∈ D.I, (fderiv ℝ (D.a i) ξ v) ^ 2 +
          2 * (D.I.card : ℝ) * (D.A2 * C1 * h) ^ 2 * ‖v‖ ^ 2 := by
      have hterm : ∀ i ∈ D.I, (fderiv ℝ (D.a i) 0 v) ^ 2 ≤
          2 * (fderiv ℝ (D.a i) ξ v) ^ 2 + 2 * (D.A2 * C1 * h) ^ 2 * ‖v‖ ^ 2 := by
        intro i hi
        have hgrad := grad_a_diff_bound D i hξ_r0
        have hξle : ‖ξ‖ ≤ C1 * h := hξC1
        have hdiff := (ContinuousLinearMap.le_opNorm
          (fderiv ℝ (D.a i) ξ - fderiv ℝ (D.a i) 0) v)
        have hdiff' : |(fderiv ℝ (D.a i) ξ - fderiv ℝ (D.a i) 0) v| ≤
            (D.A2 * C1 * h) * ‖v‖ := by
          have h1 : |(fderiv ℝ (D.a i) ξ - fderiv ℝ (D.a i) 0) v| ≤
              ‖fderiv ℝ (D.a i) ξ - fderiv ℝ (D.a i) 0‖ * ‖v‖ := by
            simpa [Real.norm_eq_abs] using hdiff
          have h2 : ‖fderiv ℝ (D.a i) ξ - fderiv ℝ (D.a i) 0‖ ≤ D.A2 * C1 * h := by
            have := hgrad
            have hmul : D.A2 * ‖ξ‖ ≤ D.A2 * (C1 * h) :=
              mul_le_mul_of_nonneg_left hξle D.hA2
            nlinarith only [this, hmul]
          exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))
        have htri : |fderiv ℝ (D.a i) 0 v| ≤
            |fderiv ℝ (D.a i) ξ v| + (D.A2 * C1 * h) * ‖v‖ := by
          have hrew : fderiv ℝ (D.a i) 0 v =
              fderiv ℝ (D.a i) ξ v -
                (fderiv ℝ (D.a i) ξ - fderiv ℝ (D.a i) 0) v := by
            simp [ContinuousLinearMap.sub_apply]
          rw [hrew]
          have h := abs_add_le (fderiv ℝ (D.a i) ξ v)
            (-((fderiv ℝ (D.a i) ξ - fderiv ℝ (D.a i) 0) v))
          have hneg : |(-((fderiv ℝ (D.a i) ξ - fderiv ℝ (D.a i) 0) v))| =
              |(fderiv ℝ (D.a i) ξ - fderiv ℝ (D.a i) 0) v| := abs_neg _
          rw [← sub_eq_add_neg, hneg] at h
          linarith only [h, hdiff']
        have hsq_abs : |fderiv ℝ (D.a i) 0 v| ^ 2 ≤
            (|fderiv ℝ (D.a i) ξ v| + (D.A2 * C1 * h) * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) htri 2
        have hsq_rhs : (|fderiv ℝ (D.a i) ξ v| + (D.A2 * C1 * h) * ‖v‖) ^ 2 ≤
            2 * (fderiv ℝ (D.a i) ξ v) ^ 2 + 2 * (D.A2 * C1 * h) ^ 2 * ‖v‖ ^ 2 := by
          have e1 : |fderiv ℝ (D.a i) ξ v| ^ 2 = (fderiv ℝ (D.a i) ξ v) ^ 2 := sq_abs _
          nlinarith only [sq_nonneg (|fderiv ℝ (D.a i) ξ v| - (D.A2 * C1 * h) * ‖v‖), e1]
        calc (fderiv ℝ (D.a i) 0 v) ^ 2
            = |fderiv ℝ (D.a i) 0 v| ^ 2 := (sq_abs _).symm
          _ ≤ _ := hsq_abs
          _ ≤ _ := hsq_rhs
      calc ∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 v) ^ 2
          ≤ ∑ i ∈ D.I, (2 * (fderiv ℝ (D.a i) ξ v) ^ 2 +
              2 * (D.A2 * C1 * h) ^ 2 * ‖v‖ ^ 2) := Finset.sum_le_sum hterm
        _ = 2 * ∑ i ∈ D.I, (fderiv ℝ (D.a i) ξ v) ^ 2 +
              2 * (D.I.card : ℝ) * (D.A2 * C1 * h) ^ 2 * ‖v‖ ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
              ring
    have hcard_le : (D.I.card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Finset.card_le_univ D.I).trans_eq (Fintype.card_fin k)
    have hK_bound : 2 * D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 v) ^ 2) ≤
        4 * D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) ξ v) ^ 2) +
          (D.c1 / 128) * ‖v‖ ^ 2 := by
      have h2Knn : 0 ≤ 2 * D.Kcoer := mul_nonneg (by norm_num) D.hKcoer.le
      have hm := mul_le_mul_of_nonneg_left hsum_da0_bound h2Knn
      have hcardterm : 4 * D.Kcoer * (D.I.card : ℝ) * (D.A2 * C1 * h) ^ 2 ≤ D.c1 / 128 := by
        have h1 : 4 * D.Kcoer * (D.I.card : ℝ) * (D.A2 * C1 * h) ^ 2 ≤
            4 * D.Kcoer * (k : ℝ) * (D.A2 * C1 * h) ^ 2 := by
          have h4K : 0 ≤ 4 * D.Kcoer := mul_nonneg (by norm_num) D.hKcoer.le
          have h := mul_le_mul_of_nonneg_left hcard_le h4K
          exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
        exact h1.trans hrec_coef
      calc 2 * D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 v) ^ 2)
          ≤ 2 * D.Kcoer * (2 * ∑ i ∈ D.I, (fderiv ℝ (D.a i) ξ v) ^ 2 +
              2 * (D.I.card : ℝ) * (D.A2 * C1 * h) ^ 2 * ‖v‖ ^ 2) := hm
        _ = 4 * D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) ξ v) ^ 2) +
              (4 * D.Kcoer * (D.I.card : ℝ) * (D.A2 * C1 * h) ^ 2) * ‖v‖ ^ 2 := by ring
        _ ≤ 4 * D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) ξ v) ^ 2) +
              (D.c1 / 128) * ‖v‖ ^ 2 := by
              have := mul_le_mul_of_nonneg_right hcardterm (sq_nonneg ‖v‖)
              linarith only [this]
    have hsum_daξ_nonneg : 0 ≤ ∑ i ∈ D.I, (fderiv ℝ (D.a i) ξ v) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hsum_active : (D.lmin / (2 * h)) *
          (∑ i ∈ D.I, (fderiv ℝ (D.a i) ξ v) ^ 2) ≤
        (1 / h) * ∑ i : Fin k, q i * (fderiv ℝ (D.a i) ξ v) ^ 2 := by
      have h1 : (D.lmin / 2) * (∑ i ∈ D.I, (fderiv ℝ (D.a i) ξ v) ^ 2) ≤
          ∑ i ∈ D.I, q i * (fderiv ℝ (D.a i) ξ v) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hqlow i hi) (sq_nonneg _)
      have hnonneg_q : ∀ i : Fin k, 0 ≤ q i * (fderiv ℝ (D.a i) ξ v) ^ 2 := fun i =>
        mul_nonneg (mul_nonneg D.hc.le (Real.exp_pos _).le) (sq_nonneg _)
      have hall : ∑ i ∈ D.I, q i * (fderiv ℝ (D.a i) ξ v) ^ 2 ≤
          ∑ i : Fin k, q i * (fderiv ℝ (D.a i) ξ v) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D.I)
          (fun i _ _ => hnonneg_q i)
      calc (D.lmin / (2 * h)) * (∑ i ∈ D.I, (fderiv ℝ (D.a i) ξ v) ^ 2)
          = (1 / h) * ((D.lmin / 2) * (∑ i ∈ D.I, (fderiv ℝ (D.a i) ξ v) ^ 2)) := by
              field_simp [hhpos.ne']
        _ ≤ (1 / h) * (∑ i ∈ D.I, q i * (fderiv ℝ (D.a i) ξ v) ^ 2) := by
              gcongr
        _ ≤ (1 / h) * (∑ i : Fin k, q i * (fderiv ℝ (D.a i) ξ v) ^ 2) := by
              gcongr
    -- final combination
    have hHessLh := hHess s hs h ⟨hhpos, h_lt_hcur⟩ ξ hξ_rcur v
    have hstep1 : hessAt Lq ξ v ≥
        (7 * D.c1 / 32) * ‖v‖ ^ 2 - 2 * D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 v) ^ 2) -
          (D.c1 / 128) * ‖v‖ ^ 2 := by
      have hlow := (abs_le.mp hdiff_hess).1
      linarith only [hHessLh, hlow]
    have hstep2 : hessAt (highPenalty (D.g s) D.a D.c (1 / h)) ξ v ≥
        (D.lmin / (2 * h)) * (∑ i ∈ D.I, (fderiv ℝ (D.a i) ξ v) ^ 2) + hessAt Lq ξ v := by
      rw [hHigh']
      have := add_le_add_left hsum_active (hessAt Lq ξ v)
      simpa [add_comm] using this
    -- combine all estimates
    have hK := hK_bound
    have hpos := hpos_coef
    have hfinal : (D.c1 / 8) * ‖v‖ ^ 2 ≤
        hessAt (highPenalty (D.g s) D.a D.c (1 / h)) ξ v := by
      have hneg : -(2 * D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 v) ^ 2)) ≥
          -(4 * D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) ξ v) ^ 2) +
            (D.c1 / 128) * ‖v‖ ^ 2) := by
        linarith only [hK]
      have hposdom := mul_le_mul_of_nonneg_right hpos hsum_daξ_nonneg
      have hsumdom : (D.lmin / (2 * h)) * (∑ i ∈ D.I, (fderiv ℝ (D.a i) ξ v) ^ 2) ≥
          8 * D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) ξ v) ^ 2) := by
        simpa [mul_assoc] using hposdom
      have hmiddle : (D.lmin / (2 * h)) * (∑ i ∈ D.I, (fderiv ℝ (D.a i) ξ v) ^ 2) +
          ((7 * D.c1 / 32) * ‖v‖ ^ 2 -
            2 * D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 v) ^ 2) -
            (D.c1 / 128) * ‖v‖ ^ 2) ≤
          hessAt (highPenalty (D.g s) D.a D.c (1 / h)) ξ v := by
        have h1 := hstep1
        have h2 := hstep2
        linarith only [h1, h2]
      have hcoef : 7 * D.c1 / 32 - D.c1 / 128 - D.c1 / 128 ≥ D.c1 / 8 := by
        nlinarith only [D.hc1]
      have h4K : 0 ≤ 4 * D.Kcoer := mul_nonneg (by norm_num) D.hKcoer.le
      have h4KS : 0 ≤ 4 * D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) ξ v) ^ 2) :=
        mul_nonneg h4K hsum_daξ_nonneg
      nlinarith only [hmiddle, hneg, hsumdom, hcoef, h4KS, sq_nonneg ‖v‖]
    exact hfinal
  -- uniqueness from strict convexity on the segment
  have hFdiff : ∀ z ∈ Metric.closedBall (0 : Vec d) r,
      ContDiffAt ℝ 2 (highPenalty (D.g s) D.a D.c (1 / h)) z := by
    intro z hz
    exact highPenalty_contDiffAt2 D hs (Metric.closedBall_subset_closedBall hr_r0 hz)
  have hint1 : ‖x1‖ < r := by
    have h1 := hL1.1
    nlinarith only [h1, hC1h_r4, hr]
  have hdF : 0 < D.c1 / 8 := div_pos D.hc1 (by norm_num)
  exact ball_unique_of_curv (F := highPenalty (D.g s) D.a D.c (1 / h))
    hFdiff hx1 hx2 hint1 hdF hcurv

/-- Parametric local criterion: on the compact parameter set `K` and for all
small `h`, the exponential penalty has a unique minimizer in the ball of a
uniform radius. -/
theorem uniform_local_criterion {d k : ℕ} (D : LocalData d k) :
    ∃ r > 0, ∃ h0 > 0, ∀ s ∈ D.K, ∀ h ∈ Set.Ioo (0 : ℝ) h0,
      ∃ x0 : Vec d,
        ‖x0‖ ≤ r ∧
        minimizesBall (highPenalty (D.g s) D.a D.c (1 / h)) r x0 ∧
        (∀ z : Vec d,
          minimizesBall (highPenalty (D.g s) D.a D.c (1 / h)) r z → z = x0) := by
  obtain ⟨r, hrpos, hr_r0, C1, hC1pos, C2, hC2pos, hloc, hhlocpos, hlocfacts⟩ :=
    localization_facts D
  obtain ⟨hU, hhUpos, huniq⟩ := unique_ball_minimizer D hrpos hr_r0 hC1pos hC2pos hhlocpos hlocfacts
  refine ⟨r, hrpos, min hloc hU, lt_min hhlocpos hhUpos, ?_⟩
  intro s hs h hh
  have hh' := hh
  have hhpos : 0 < h := hh'.1
  have hlt : h < min hloc hU := hh'.2
  have h_lt_hloc : h < hloc := lt_of_lt_of_le hlt (min_le_left _ _)
  have h_lt_hU : h < hU := lt_of_lt_of_le hlt (min_le_right _ _)
  let F : Vec d → ℝ := highPenalty (D.g s) D.a D.c (1 / h)
  have hcont : ContinuousOn F (Metric.closedBall (0 : Vec d) r) := by
    intro z hz
    have hz0 := Metric.closedBall_subset_closedBall hr_r0 hz
    exact (highPenalty_contDiffAt2 D hs hz0).continuousAt.continuousWithinAt
  have hne : (Metric.closedBall (0 : Vec d) r).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hrpos.le⟩
  obtain ⟨x0, hx0mem, hx0min⟩ :=
    (isCompact_closedBall (0 : Vec d) r).exists_isMinOn hne hcont
  refine ⟨x0, by simpa [Metric.mem_closedBall, dist_zero_right] using hx0mem, ?_, ?_⟩
  · refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hx0mem, ?_⟩
    intro z hz
    exact hx0min (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
  · intro z hz
    exact huniq s hs h ⟨hhpos, h_lt_hU⟩ z x0 hz
      (by
        refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hx0mem, ?_⟩
        intro y hy
        exact hx0min (by simpa [Metric.mem_closedBall, dist_zero_right] using hy))

end Sphere.Proofs.M528Work.D3
