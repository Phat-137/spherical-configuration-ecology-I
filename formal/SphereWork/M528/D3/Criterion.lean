import SphereWork.M528.D3.Defs

noncomputable section
open scoped BigOperators Topology
open Filter Set

namespace Sphere.Proofs.M528Work.D3
open Sphere Sphere.Tasks

set_option maxHeartbeats 4000000

/-- Gradient bound at the comparison point `z*`. -/
lemma gradient_bound (D : LocalData d k) :
    ∃ Cg > 0, ∃ h3 > 0, ∀ s ∈ D.K, ∀ h ∈ Set.Ioo (0 : ℝ) h3,
      ∀ v : Vec d, |fderiv ℝ (Lh D s h) (zstar D s h) v| ≤ Cg * h * ‖v‖ := by
  obtain ⟨h1, hh1pos, hw⟩ := weight_estimates D
  let Cw : ℝ := 4 * D.lmax * (D.A2 * D.Y0 ^ 2)
  have hCwnn : 0 ≤ Cw := by
    dsimp [Cw]
    have := D.hlmax.le
    have := D.hA2
    positivity
  let Cterm : ℝ := Cw * (D.A1 + D.A2 * D.Y0) + D.lmax * D.A2 * D.Y0 +
    (2 * D.c / D.η) * (D.A1 + D.A2 * D.Y0)
  have hCtermnn : 0 ≤ Cterm := by
    dsimp [Cterm]
    have hcη : 0 ≤ 2 * D.c / D.η :=
      div_nonneg (mul_nonneg (by norm_num) D.hc.le) D.hη.le
    have hAY : 0 ≤ D.A1 + D.A2 * D.Y0 := add_nonneg D.hA1 (mul_nonneg D.hA2 D.hY0)
    exact add_nonneg (add_nonneg (mul_nonneg hCwnn hAY)
      (mul_nonneg (mul_nonneg D.hlmax.le D.hA2) D.hY0)) (mul_nonneg hcη hAY)
  let Cg : ℝ := D.G2 * D.Y0 + k * Cterm + 1
  have hCgpos : 0 < Cg := by
    dsimp [Cg]
    have h1 : 0 ≤ D.G2 * D.Y0 := mul_nonneg D.hG2 D.hY0
    have h2 : 0 ≤ (k : ℝ) * Cterm := mul_nonneg (Nat.cast_nonneg k) hCtermnn
    linarith
  let h3 : ℝ := min h1 (min (D.r0 / (2 * (D.Y0 + 1)))
    (min 1 (min (D.η / (2 * D.c)) (D.η / (4 * (D.A1 * D.Y0 + 1))))))
  have hh3pos : 0 < h3 := by
    dsimp [h3]
    refine lt_min hh1pos (lt_min ?_ (lt_min (by norm_num) (lt_min ?_ ?_)))
    · exact div_pos D.hr0 (by linarith [D.hY0])
    · exact div_pos D.hη (mul_pos (by norm_num) D.hc)
    · have hAY : 0 ≤ D.A1 * D.Y0 := mul_nonneg D.hA1 D.hY0
      exact div_pos D.hη (by positivity)
  refine ⟨Cg, hCgpos, h3, hh3pos, ?_⟩
  intro s hs h hh v
  obtain ⟨hhpos, hhh3⟩ := hh
  have hlt := hhh3
  simp only [h3, lt_min_iff] at hlt
  rcases hlt with ⟨hhh1, hhr0, hh1, hheta, hheta2⟩
  have hhC : h ≤ 1 := le_of_lt hh1
  have hzmem : zstar D s h ∈ Metric.closedBall (0 : Vec d) D.r0 :=
    zstar_mem_closedBall D hs hhpos hhr0.le
  have h0mem : (0 : Vec d) ∈ Metric.closedBall (0 : Vec d) D.r0 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_zero]; exact D.hr0.le
  have hzY : ‖zstar D s h‖ ≤ h * D.Y0 := by
    rw [zstar, norm_smul, Real.norm_eq_abs, abs_of_pos hhpos]
    exact mul_le_mul_of_nonneg_left (D.hy s hs) hhpos.le
  have ha_z_le (i : Fin k) (hi : i ∉ D.I) : D.a i (zstar D s h) ≤ -D.η / 2 := by
    have h0 := D.ha_neg i hi
    have hlip := a_lipschitz D i hzmem h0mem
    have hA1z : D.A1 * ‖zstar D s h‖ ≤ D.A1 * (h * D.Y0) :=
      mul_le_mul_of_nonneg_left hzY D.hA1
    have hsmall : D.A1 * (h * D.Y0) ≤ D.η / 2 := by
      have hden : 0 < 4 * (D.A1 * D.Y0 + 1) := by
        have hAY : 0 ≤ D.A1 * D.Y0 := mul_nonneg D.hA1 D.hY0
        linarith
      have h1 := (lt_div_iff₀ hden).mp hheta2
      have hAY : 0 ≤ D.A1 * D.Y0 := mul_nonneg D.hA1 D.hY0
      nlinarith [hhpos, hAY]
    have hle := (abs_le.mp hlip).2
    simp only [sub_zero] at hle
    linarith
  have hw_inactive (i : Fin k) (hi : i ∉ D.I) :
      wgt D s h i ≤ (2 * D.c / D.η) * h := by
    unfold wgt
    exact mul_exp_le_inactive D.hc D.hη hhpos (ha_z_le i hi)
  have hDa_z_bound (i : Fin k) : ∀ w : Vec d,
      |fderiv ℝ (D.a i) (zstar D s h) w| ≤ (D.A1 + D.A2 * D.Y0) * ‖w‖ := by
    intro w
    have hdiff := grad_a_diff_bound D i hzmem
    have h0 := D.ha1 i 0 h0mem
    have h1 : |fderiv ℝ (D.a i) (zstar D s h) w| ≤
        |(fderiv ℝ (D.a i) (zstar D s h) - fderiv ℝ (D.a i) 0) w| +
          |fderiv ℝ (D.a i) 0 w| := by
      have : fderiv ℝ (D.a i) (zstar D s h) w =
          (fderiv ℝ (D.a i) (zstar D s h) - fderiv ℝ (D.a i) 0) w +
            fderiv ℝ (D.a i) 0 w := by simp
      rw [this]
      exact abs_add_le _ _
    have h2 : |(fderiv ℝ (D.a i) (zstar D s h) - fderiv ℝ (D.a i) 0) w| ≤
        D.A2 * ‖zstar D s h‖ * ‖w‖ := by
      calc |(fderiv ℝ (D.a i) (zstar D s h) - fderiv ℝ (D.a i) 0) w|
          ≤ ‖fderiv ℝ (D.a i) (zstar D s h) - fderiv ℝ (D.a i) 0‖ * ‖w‖ := by
            simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm
              (fderiv ℝ (D.a i) (zstar D s h) - fderiv ℝ (D.a i) 0) w
        _ ≤ (D.A2 * ‖zstar D s h‖) * ‖w‖ :=
            mul_le_mul_of_nonneg_right hdiff (norm_nonneg w)
    have h3 : |fderiv ℝ (D.a i) 0 w| ≤ D.A1 * ‖w‖ := by
      calc |fderiv ℝ (D.a i) 0 w| ≤ ‖fderiv ℝ (D.a i) 0‖ * ‖w‖ := by
            simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm
              (fderiv ℝ (D.a i) 0) w
        _ ≤ D.A1 * ‖w‖ := mul_le_mul_of_nonneg_right h0 (norm_nonneg w)
    have h4 : D.A2 * ‖zstar D s h‖ ≤ D.A2 * (h * D.Y0) :=
      mul_le_mul_of_nonneg_left hzY D.hA2
    have h5 : D.A2 * (h * D.Y0) ≤ D.A2 * D.Y0 := by
      have : h * D.Y0 ≤ 1 * D.Y0 := mul_le_mul_of_nonneg_right hhC D.hY0
      nlinarith [D.hA2]
    have h45 := le_trans h4 h5
    have h45w := mul_le_mul_of_nonneg_right h45 (norm_nonneg w)
    have h2' := le_trans h2 h45w
    linarith
  let Jterm : Fin k → ℝ := fun i =>
    if i ∈ D.I then lam D s i * fderiv ℝ (D.a i) 0 v else 0
  have hzero : fderiv ℝ (D.g s) 0 v + ∑ i : Fin k, Jterm i = 0 := by
    have hstat := D.hstat s hs v
    have hsumJ : (∑ i : Fin k, Jterm i) =
        ∑ i ∈ D.I, lam D s i * fderiv ℝ (D.a i) 0 v := by
      unfold Jterm
      exact sum_ite_mem_eq D.I (fun i => lam D s i * fderiv ℝ (D.a i) 0 v)
    rw [hsumJ]
    exact hstat
  let T : Fin k → ℝ := fun i => wgt D s h i * fderiv ℝ (D.a i) (zstar D s h) v - Jterm i
  have hT_bound (i : Fin k) : |T i| ≤ Cterm * h * ‖v‖ := by
    by_cases hi : i ∈ D.I
    · have hwb := hw s hs h ⟨hhpos, hhh1⟩ i hi
      obtain ⟨hwlo, hwhi, hwdiff⟩ := hwb
      have hDa0 := hDa_z_bound i v
      have hdiff := grad_a_diff_bound D i hzmem
      have hDdiff : |fderiv ℝ (D.a i) (zstar D s h) v - fderiv ℝ (D.a i) 0 v| ≤
          D.A2 * (h * D.Y0) * ‖v‖ := by
        have h1 : |(fderiv ℝ (D.a i) (zstar D s h) - fderiv ℝ (D.a i) 0) v| ≤
            ‖fderiv ℝ (D.a i) (zstar D s h) - fderiv ℝ (D.a i) 0‖ * ‖v‖ := by
          simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm
            (fderiv ℝ (D.a i) (zstar D s h) - fderiv ℝ (D.a i) 0) v
        have h2 := mul_le_mul_of_nonneg_right hdiff (norm_nonneg v)
        have h3 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hzY D.hA2) (norm_nonneg v)
        exact le_trans h1 (le_trans h2 h3)
      have hsp : |T i| ≤ |wgt D s h i * fderiv ℝ (D.a i) (zstar D s h) v -
            lam D s i * fderiv ℝ (D.a i) 0 v| := by
        dsimp [T, Jterm]; simp [hi]
      have hterm : |wgt D s h i * fderiv ℝ (D.a i) (zstar D s h) v -
            lam D s i * fderiv ℝ (D.a i) 0 v| ≤
          |wgt D s h i - lam D s i| * |fderiv ℝ (D.a i) (zstar D s h) v| +
            lam D s i * |fderiv ℝ (D.a i) (zstar D s h) v - fderiv ℝ (D.a i) 0 v| := by
        have e : wgt D s h i * fderiv ℝ (D.a i) (zstar D s h) v -
            lam D s i * fderiv ℝ (D.a i) 0 v =
            (wgt D s h i - lam D s i) * fderiv ℝ (D.a i) (zstar D s h) v +
              lam D s i * (fderiv ℝ (D.a i) (zstar D s h) v - fderiv ℝ (D.a i) 0 v) := by ring
        rw [e]
        calc |(wgt D s h i - lam D s i) * fderiv ℝ (D.a i) (zstar D s h) v +
              lam D s i * (fderiv ℝ (D.a i) (zstar D s h) v - fderiv ℝ (D.a i) 0 v)|
            ≤ |(wgt D s h i - lam D s i) * fderiv ℝ (D.a i) (zstar D s h) v| +
                |lam D s i * (fderiv ℝ (D.a i) (zstar D s h) v - fderiv ℝ (D.a i) 0 v)| := abs_add_le _ _
          _ = |wgt D s h i - lam D s i| * |fderiv ℝ (D.a i) (zstar D s h) v| +
                |lam D s i| * |fderiv ℝ (D.a i) (zstar D s h) v - fderiv ℝ (D.a i) 0 v| := by
              rw [abs_mul, abs_mul]
          _ = |wgt D s h i - lam D s i| * |fderiv ℝ (D.a i) (zstar D s h) v| +
                lam D s i * |fderiv ℝ (D.a i) (zstar D s h) v - fderiv ℝ (D.a i) 0 v| := by
              have hpos : 0 ≤ lam D s i := le_trans D.hlmin.le (D.hlam s hs i hi).1
              rw [abs_of_nonneg hpos]
      have hlam_le : lam D s i ≤ D.lmax := (D.hlam s hs i hi).2
      have h1 : |wgt D s h i - lam D s i| * |fderiv ℝ (D.a i) (zstar D s h) v| ≤
          (Cw * h) * ((D.A1 + D.A2 * D.Y0) * ‖v‖) := by
        exact mul_le_mul hwdiff (hDa_z_bound i v) (abs_nonneg _) (mul_nonneg hCwnn hhpos.le)
      have h2 : lam D s i * |fderiv ℝ (D.a i) (zstar D s h) v - fderiv ℝ (D.a i) 0 v| ≤
          D.lmax * (D.A2 * (h * D.Y0) * ‖v‖) :=
        mul_le_mul hlam_le hDdiff (abs_nonneg _) D.hlmax.le
      have hvn : 0 ≤ ‖v‖ := norm_nonneg v
      have hcoef : Cw * h * ((D.A1 + D.A2 * D.Y0) * ‖v‖) +
            D.lmax * (D.A2 * (h * D.Y0) * ‖v‖) ≤ Cterm * h * ‖v‖ := by
        dsimp [Cterm]
        have hA2Y0 : 0 ≤ D.A2 * D.Y0 := mul_nonneg D.hA2 D.hY0
        have h1 : Cw * h * ((D.A1 + D.A2 * D.Y0) * ‖v‖) =
            (Cw * (D.A1 + D.A2 * D.Y0)) * h * ‖v‖ := by ring
        have h2 : D.lmax * (D.A2 * (h * D.Y0) * ‖v‖) =
            (D.lmax * D.A2 * D.Y0) * h * ‖v‖ := by ring
        have h3 : 0 ≤ (2 * D.c / D.η) * (D.A1 + D.A2 * D.Y0) :=
          mul_nonneg (div_nonneg (mul_nonneg (by norm_num) D.hc.le) D.hη.le)
            (add_nonneg D.hA1 (mul_nonneg D.hA2 D.hY0))
        have h4 : 0 ≤ h * ‖v‖ := mul_nonneg hhpos.le hvn
        rw [h1, h2]
        nlinarith [h3, h4]
      calc |T i| ≤ |wgt D s h i * fderiv ℝ (D.a i) (zstar D s h) v -
            lam D s i * fderiv ℝ (D.a i) 0 v| := hsp
        _ ≤ |wgt D s h i - lam D s i| * |fderiv ℝ (D.a i) (zstar D s h) v| +
            lam D s i * |fderiv ℝ (D.a i) (zstar D s h) v - fderiv ℝ (D.a i) 0 v| := hterm
        _ ≤ Cterm * h * ‖v‖ := by linarith [h1, h2, hcoef]
    · have hwi := hw_inactive i hi
      have hDa0 := hDa_z_bound i v
      have hsp : |T i| = |wgt D s h i * fderiv ℝ (D.a i) (zstar D s h) v| := by
        dsimp [T, Jterm]; simp [hi]
      have hcoef : (2 * D.c / D.η) * (D.A1 + D.A2 * D.Y0) ≤ Cterm := by
        dsimp [Cterm]
        have hAY : 0 ≤ D.A1 + D.A2 * D.Y0 := add_nonneg D.hA1 (mul_nonneg D.hA2 D.hY0)
        have h3 : 0 ≤ Cw * (D.A1 + D.A2 * D.Y0) := mul_nonneg hCwnn hAY
        have h4 : 0 ≤ D.lmax * D.A2 * D.Y0 :=
          mul_nonneg (mul_nonneg D.hlmax.le D.hA2) D.hY0
        nlinarith
      have hvn : 0 ≤ ‖v‖ := norm_nonneg v
      calc |T i| = |wgt D s h i * fderiv ℝ (D.a i) (zstar D s h) v| := hsp
        _ = wgt D s h i * |fderiv ℝ (D.a i) (zstar D s h) v| := by
            rw [abs_mul]
            have hwnn : 0 ≤ wgt D s h i := by
              unfold wgt; exact mul_nonneg D.hc.le (Real.exp_pos _).le
            rw [abs_of_nonneg hwnn]
        _ ≤ ((2 * D.c / D.η) * h) * ((D.A1 + D.A2 * D.Y0) * ‖v‖) := by
            exact mul_le_mul hwi hDa0 (abs_nonneg _)
              (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) D.hc.le) D.hη.le) hhpos.le)
        _ ≤ Cterm * h * ‖v‖ := by
            have hAY : 0 ≤ D.A1 + D.A2 * D.Y0 := add_nonneg D.hA1 (mul_nonneg D.hA2 D.hY0)
            have e1 : ((2 * D.c / D.η) * h) * ((D.A1 + D.A2 * D.Y0) * ‖v‖) =
                ((2 * D.c / D.η) * (D.A1 + D.A2 * D.Y0)) * (h * ‖v‖) := by ring
            rw [e1]
            calc ((2 * D.c / D.η) * (D.A1 + D.A2 * D.Y0)) * (h * ‖v‖)
                ≤ Cterm * (h * ‖v‖) :=
                  mul_le_mul_of_nonneg_right hcoef (mul_nonneg hhpos.le hvn)
              _ = Cterm * h * ‖v‖ := by ring
  have hderiv := fderiv_Lh_apply D hs (h := h) (x := zstar D s h) hzmem v
  rw [hderiv]
  have hsumT : (∑ i : Fin k, T i) =
      (∑ i : Fin k, wgt D s h i * fderiv ℝ (D.a i) (zstar D s h) v) -
        (∑ i : Fin k, Jterm i) := by
    dsimp [T]
    rw [Finset.sum_sub_distrib]
  have hsq : fderiv ℝ (D.g s) (zstar D s h) v +
        ∑ i : Fin k, wgt D s h i * fderiv ℝ (D.a i) (zstar D s h) v =
      (fderiv ℝ (D.g s) (zstar D s h) v - fderiv ℝ (D.g s) 0 v) +
        ∑ i : Fin k, T i := by
    rw [hsumT]
    have hz0 : fderiv ℝ (D.g s) 0 v = - ∑ i : Fin k, Jterm i := by
      linarith [hzero]
    rw [hz0]
    ring
  rw [hsq]
  have hgdiff := grad_g_diff_bound D hs hzmem
  have hg_bound : |(fderiv ℝ (D.g s) (zstar D s h) - fderiv ℝ (D.g s) 0) v| ≤
      (D.G2 * D.Y0) * h * ‖v‖ := by
    have h1 : |(fderiv ℝ (D.g s) (zstar D s h) - fderiv ℝ (D.g s) 0) v| ≤
        ‖fderiv ℝ (D.g s) (zstar D s h) - fderiv ℝ (D.g s) 0‖ * ‖v‖ := by
      simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm
        (fderiv ℝ (D.g s) (zstar D s h) - fderiv ℝ (D.g s) 0) v
    have h2 := mul_le_mul_of_nonneg_right hgdiff (norm_nonneg v)
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzY D.hG2) (norm_nonneg v)
    have h4 : D.G2 * (h * D.Y0) * ‖v‖ = (D.G2 * D.Y0) * h * ‖v‖ := by ring
    linarith
  have hsum_bound : |∑ i : Fin k, T i| ≤ k * Cterm * h * ‖v‖ := by
    calc |∑ i : Fin k, T i| ≤ ∑ i : Fin k, |T i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin k, Cterm * h * ‖v‖ := Finset.sum_le_sum fun i _ => hT_bound i
      _ = k * (Cterm * h * ‖v‖) := by simp
      _ = k * Cterm * h * ‖v‖ := by ring
  have htri := abs_add_le ((fderiv ℝ (D.g s) (zstar D s h) v - fderiv ℝ (D.g s) 0 v)) (∑ i, T i)
  have hvn : 0 ≤ ‖v‖ := norm_nonneg v
  have hcomb : (D.G2 * D.Y0) * h * ‖v‖ + k * Cterm * h * ‖v‖ ≤ Cg * h * ‖v‖ := by
    dsimp [Cg]
    have hpos : 0 ≤ h * ‖v‖ := mul_nonneg hhpos.le hvn
    nlinarith [hpos]
  exact le_trans htri (le_trans (add_le_add hg_bound hsum_bound) hcomb)

lemma inactive_weight_bound (D : LocalData d k) :
    ∃ h2 > 0, ∀ s ∈ D.K, ∀ h ∈ Set.Ioo (0 : ℝ) h2, ∀ i ∉ D.I,
      D.a i (zstar D s h) ≤ -D.η / 2 ∧
      wgt D s h i ≤ (2 * D.c / D.η) * h := by
  let h2 : ℝ := min (D.r0 / (2 * (D.Y0 + 1))) (D.η / (4 * (D.A1 * D.Y0 + 1)))
  have hh2pos : 0 < h2 := by
    rw [show h2 = _ from rfl]
    refine lt_min (div_pos D.hr0 (by linarith [D.hY0])) (div_pos D.hη ?_)
    have hAY : 0 ≤ D.A1 * D.Y0 := mul_nonneg D.hA1 D.hY0
    exact mul_pos (by norm_num) (by linarith [hAY])
  refine ⟨h2, hh2pos, ?_⟩
  intro s hs h hh i hi
  obtain ⟨hhpos, hhh2⟩ := hh
  have hlt := hhh2
  rw [show h2 = min (D.r0 / (2 * (D.Y0 + 1))) (D.η / (4 * (D.A1 * D.Y0 + 1))) from rfl] at hlt
  simp only [lt_min_iff] at hlt
  obtain ⟨hhr0, hheta⟩ := hlt
  have hzmem := zstar_mem_closedBall D hs hhpos hhr0.le
  have h0mem : (0 : Vec d) ∈ Metric.closedBall (0 : Vec d) D.r0 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_zero]; exact D.hr0.le
  have hzY : ‖zstar D s h‖ ≤ h * D.Y0 := by
    rw [zstar, norm_smul, Real.norm_eq_abs, abs_of_pos hhpos]
    exact mul_le_mul_of_nonneg_left (D.hy s hs) hhpos.le
  have hlip := a_lipschitz D i hzmem h0mem
  have hle := (abs_le.mp hlip).2
  simp only [sub_zero] at hle
  have hA1z : D.A1 * ‖zstar D s h‖ ≤ D.A1 * (h * D.Y0) :=
    mul_le_mul_of_nonneg_left hzY D.hA1
  have hsmall : D.A1 * (h * D.Y0) ≤ D.η / 2 := by
    have hden : 0 < 4 * (D.A1 * D.Y0 + 1) := by
      have hAY : 0 ≤ D.A1 * D.Y0 := mul_nonneg D.hA1 D.hY0
      positivity
    have h1 := (lt_div_iff₀ hden).mp hheta
    have hAY : 0 ≤ D.A1 * D.Y0 := mul_nonneg D.hA1 D.hY0
    nlinarith [hhpos, hAY]
  refine ⟨?_, ?_⟩
  · have h0 := D.ha_neg i hi
    linarith
  · unfold wgt
    exact mul_exp_le_inactive D.hc D.hη hhpos (by
      have h0 := D.ha_neg i hi
      linarith)

lemma hessAt_add_sum_finset {j : ℕ} (G : Vec d → ℝ) (s : Finset (Fin j))
    (cc : Fin j → ℝ) (aa : Fin j → Vec d → ℝ) {z : Vec d}
    (hG : ContDiffAt ℝ 2 G z) (haa : ∀ i, ContDiffAt ℝ 2 (aa i) z) (v : Vec d) :
    hessAt (fun y => G y + ∑ i ∈ s, cc i * aa i y) z v =
      hessAt G z v + ∑ i ∈ s, cc i * hessAt (aa i) z v := by
  let c' : Fin j → ℝ := fun i => if i ∈ s then cc i else 0
  have hfun : (fun y => G y + ∑ i ∈ s, cc i * aa i y) =
      fun y => G y + ∑ i : Fin j, c' i * aa i y := by
    funext y
    congr 1
    rw [← sum_ite_mem_eq s (fun i => cc i * aa i y)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s <;> simp [c', hi]
  rw [hfun, hessAt_add_sum_fin G c' aa hG haa v]
  congr 1
  rw [← sum_ite_mem_eq s (fun i => cc i * hessAt (aa i) z v)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s <;> simp [c', hi]

/-- Uniform Hessian lower bound for the frozen-weight Lagrangian on a small ball. -/
lemma Lh_hessian_lower (D : LocalData d k) :
    ∃ rcur > 0, rcur ≤ D.r0 ∧ ∃ hcur > 0, ∀ s ∈ D.K, ∀ h ∈ Set.Ioo (0 : ℝ) hcur,
      ∀ ξ ∈ Metric.closedBall (0 : Vec d) rcur, ∀ v : Vec d,
        (7 * D.c1 / 32) * ‖v‖ ^ 2 -
            2 * D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 v) ^ 2) ≤
          hessAt (Lh D s h) ξ v := by
  obtain ⟨h1, hh1pos, hw⟩ := weight_estimates D
  obtain ⟨h2, hh2pos, hinact⟩ := inactive_weight_bound D
  let Cw : ℝ := 4 * D.lmax * (D.A2 * D.Y0 ^ 2)
  have hCwnn : 0 ≤ Cw := by
    rw [show Cw = _ from rfl]
    exact mul_nonneg (mul_nonneg (by norm_num) D.hlmax.le)
      (mul_nonneg D.hA2 (sq_nonneg D.Y0))
  let C1 : ℝ := D.LG + k * D.lmax * D.LA
  have hC1nn : 0 ≤ C1 := by
    rw [show C1 = _ from rfl]
    have h2' : 0 ≤ (k : ℝ) * D.lmax * D.LA :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg k) D.hlmax.le) D.hLA
    linarith [D.hLG]
  let C2 : ℝ := k * (Cw * D.A2) + k * ((2 * D.c / D.η) * D.A2)
  have hC2nn : 0 ≤ C2 := by
    rw [show C2 = _ from rfl]
    have h1' : 0 ≤ (k : ℝ) * (Cw * D.A2) :=
      mul_nonneg (Nat.cast_nonneg k) (mul_nonneg hCwnn D.hA2)
    have h2' : 0 ≤ (k : ℝ) * ((2 * D.c / D.η) * D.A2) :=
      mul_nonneg (Nat.cast_nonneg k)
        (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) D.hc.le) D.hη.le) D.hA2)
    linarith
  let rcur : ℝ := min (D.r0 / 8) (min 1 (D.c1 / (64 * (C1 + 1))))
  have hrcurpos : 0 < rcur := by
    rw [show rcur = _ from rfl]
    refine lt_min (div_pos D.hr0 (by norm_num)) (lt_min (by norm_num) ?_)
    exact div_pos D.hc1 (by linarith [hC1nn])
  have hr_le_r0 : rcur ≤ D.r0 := by
    have : rcur ≤ D.r0 / 8 := by rw [show rcur = _ from rfl]; exact min_le_left _ _
    linarith [D.hr0]
  let hcur : ℝ := min h1 (min h2 (min 1 (D.c1 / (64 * (C2 + 1)))))
  have hcurpos : 0 < hcur := by
    rw [show hcur = _ from rfl]
    refine lt_min hh1pos (lt_min hh2pos (lt_min (by norm_num) ?_))
    exact div_pos D.hc1 (by linarith [hC2nn])
  refine ⟨rcur, hrcurpos, hr_le_r0, hcur, hcurpos, ?_⟩
  intro s hs h hh ξ hξ v
  obtain ⟨hhpos, hhhcur⟩ := hh
  have hlt := hhhcur
  rw [show hcur = min h1 (min h2 (min 1 (D.c1 / (64 * (C2 + 1))))) from rfl] at hlt
  simp only [lt_min_iff] at hlt
  obtain ⟨hh1, hh2, hh1le, hhH⟩ := hlt
  have hhr1 : h ≤ 1 := le_of_lt hh1le
  have hhrC2 : h ≤ D.c1 / (64 * (C2 + 1)) := le_of_lt hhH
  have hr_le_r0 : rcur ≤ D.r0 := by
    have : rcur ≤ D.r0 / 8 := by rw [show rcur = _ from rfl]; exact min_le_left _ _
    linarith [D.hr0]
  have hr_le1 : rcur ≤ 1 := by
    have : rcur ≤ 1 := by
      rw [show rcur = _ from rfl]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    exact this
  have hrC1 : rcur ≤ D.c1 / (64 * (C1 + 1)) := by
    have : rcur ≤ D.c1 / (64 * (C1 + 1)) := by
      rw [show rcur = _ from rfl]
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    exact this
  have hξr : ‖ξ‖ ≤ rcur := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
  have hξr0 : ξ ∈ Metric.closedBall (0 : Vec d) D.r0 := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hξr.trans hr_le_r0
  have h0r0 : (0 : Vec d) ∈ Metric.closedBall (0 : Vec d) D.r0 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_zero]; exact D.hr0.le
  have hhessLh : hessAt (Lh D s h) ξ v =
      hessAt (D.g s) ξ v + ∑ i : Fin k, wgt D s h i * hessAt (D.a i) ξ v := by
    unfold Lh
    exact hessAt_add_sum_fin (D.g s) (fun i => wgt D s h i) D.a
      (D.hgC2 s hs ξ hξr0) (fun i => D.haC2 i ξ hξr0) v
  have hhessLs : hessAt (fun y => D.g s y + ∑ i ∈ D.I, lam D s i * D.a i y) 0 v =
      hessAt (D.g s) 0 v + ∑ i ∈ D.I, lam D s i * hessAt (D.a i) 0 v :=
    hessAt_add_sum_finset (D.g s) D.I (lam D s) D.a
      (D.hgC2 s hs 0 h0r0) (fun i => D.haC2 i 0 h0r0) v
  have hg_bound : |hessAt (D.g s) ξ v - hessAt (D.g s) 0 v| ≤ D.LG * rcur * ‖v‖ ^ 2 := by
    have hL := D.hgLip s hs ξ hξr0 0 h0r0
    have h := abs_hessAt_sub_le (G := D.g s) (x := ξ) (y := 0) (v := v) (L := D.LG) hL
    have hnorm : ‖ξ - 0‖ = ‖ξ‖ := by simp
    rw [hnorm] at h
    refine le_trans h ?_
    have h1 : D.LG * ‖ξ‖ ≤ D.LG * rcur := mul_le_mul_of_nonneg_left hξr D.hLG
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v‖)
    linarith
  let Tend : Fin k → ℝ := fun i =>
    wgt D s h i * hessAt (D.a i) ξ v - if i ∈ D.I then lam D s i * hessAt (D.a i) 0 v else 0
  have hdiff_eq : hessAt (Lh D s h) ξ v -
      hessAt (fun y => D.g s y + ∑ i ∈ D.I, lam D s i * D.a i y) 0 v =
      (hessAt (D.g s) ξ v - hessAt (D.g s) 0 v) + ∑ i : Fin k, Tend i := by
    rw [hhessLh, hhessLs]
    have hsumT : (∑ i : Fin k, Tend i) =
        (∑ i : Fin k, wgt D s h i * hessAt (D.a i) ξ v) -
          (∑ i : Fin k, if i ∈ D.I then lam D s i * hessAt (D.a i) 0 v else 0) := by
      dsimp [Tend]
      rw [Finset.sum_sub_distrib]
    have hsumJ : (∑ i : Fin k, if i ∈ D.I then lam D s i * hessAt (D.a i) 0 v else 0) =
        ∑ i ∈ D.I, lam D s i * hessAt (D.a i) 0 v :=
      sum_ite_mem_eq D.I (fun i => lam D s i * hessAt (D.a i) 0 v)
    rw [hsumT, hsumJ]
    ring
  let Cterm : ℝ := Cw * D.A2 * h + D.lmax * D.LA * rcur + (2 * D.c / D.η) * D.A2 * h
  have hT_bound (i : Fin k) : |Tend i| ≤ Cterm * ‖v‖ ^ 2 := by
    have hvn2 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg ‖v‖
    by_cases hi : i ∈ D.I
    · have hwb := hw s hs h ⟨hhpos, hh1⟩ i hi
      obtain ⟨hwlo, hwhi, hwdiff⟩ := hwb
      have hHx : |hessAt (D.a i) ξ v| ≤ D.A2 * ‖v‖ ^ 2 :=
        abs_hessAt_le (G := D.a i) (x := ξ) (v := v) (D.ha2 i ξ hξr0)
      have hHdiff : |hessAt (D.a i) ξ v - hessAt (D.a i) 0 v| ≤
          D.LA * rcur * ‖v‖ ^ 2 := by
        have hL := D.haLip i ξ hξr0 0 h0r0
        have h := abs_hessAt_sub_le (G := D.a i) (x := ξ) (y := 0) (v := v) (L := D.LA) hL
        have hnorm : ‖ξ - 0‖ = ‖ξ‖ := by simp
        rw [hnorm] at h
        refine le_trans h ?_
        have h1 : D.LA * ‖ξ‖ ≤ D.LA * rcur := mul_le_mul_of_nonneg_left hξr D.hLA
        have := mul_le_mul_of_nonneg_right h1 hvn2
        linarith
      have hsp : |Tend i| = |wgt D s h i * hessAt (D.a i) ξ v -
          lam D s i * hessAt (D.a i) 0 v| := by
        dsimp [Tend]; simp [hi]
      have hterm : |wgt D s h i * hessAt (D.a i) ξ v -
          lam D s i * hessAt (D.a i) 0 v| ≤
          |wgt D s h i - lam D s i| * |hessAt (D.a i) ξ v| +
            lam D s i * |hessAt (D.a i) ξ v - hessAt (D.a i) 0 v| := by
        have e : wgt D s h i * hessAt (D.a i) ξ v -
            lam D s i * hessAt (D.a i) 0 v =
            (wgt D s h i - lam D s i) * hessAt (D.a i) ξ v +
              lam D s i * (hessAt (D.a i) ξ v - hessAt (D.a i) 0 v) := by ring
        rw [e]
        calc |(wgt D s h i - lam D s i) * hessAt (D.a i) ξ v +
              lam D s i * (hessAt (D.a i) ξ v - hessAt (D.a i) 0 v)|
            ≤ |(wgt D s h i - lam D s i) * hessAt (D.a i) ξ v| +
                |lam D s i * (hessAt (D.a i) ξ v - hessAt (D.a i) 0 v)| := abs_add_le _ _
          _ = |wgt D s h i - lam D s i| * |hessAt (D.a i) ξ v| +
                |lam D s i| * |hessAt (D.a i) ξ v - hessAt (D.a i) 0 v| := by
              rw [abs_mul, abs_mul]
          _ = |wgt D s h i - lam D s i| * |hessAt (D.a i) ξ v| +
                lam D s i * |hessAt (D.a i) ξ v - hessAt (D.a i) 0 v| := by
              have hpos : 0 ≤ lam D s i := le_trans D.hlmin.le (D.hlam s hs i hi).1
              rw [abs_of_nonneg hpos]
      have hlam_le : lam D s i ≤ D.lmax := (D.hlam s hs i hi).2
      have h1'' : |wgt D s h i - lam D s i| * |hessAt (D.a i) ξ v| ≤
          (Cw * h) * (D.A2 * ‖v‖ ^ 2) :=
        mul_le_mul hwdiff hHx (abs_nonneg _) (mul_nonneg hCwnn hhpos.le)
      have h2'' : lam D s i * |hessAt (D.a i) ξ v - hessAt (D.a i) 0 v| ≤
          D.lmax * (D.LA * rcur * ‖v‖ ^ 2) :=
        mul_le_mul hlam_le hHdiff (abs_nonneg _) D.hlmax.le
      have hcoef : (Cw * h) * (D.A2 * ‖v‖ ^ 2) +
            D.lmax * (D.LA * rcur * ‖v‖ ^ 2) ≤ Cterm * ‖v‖ ^ 2 := by
        dsimp [Cterm]
        have h1c : (Cw * h) * (D.A2 * ‖v‖ ^ 2) = (Cw * D.A2 * h) * ‖v‖ ^ 2 := by ring
        have h2c : D.lmax * (D.LA * rcur * ‖v‖ ^ 2) =
            (D.lmax * D.LA * rcur) * ‖v‖ ^ 2 := by ring
        have h3c : 0 ≤ (2 * D.c / D.η) * D.A2 * h * ‖v‖ ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg
            (div_nonneg (mul_nonneg (by norm_num) D.hc.le) D.hη.le) D.hA2) hhpos.le) hvn2
        rw [h1c, h2c]
        nlinarith [hvn2, h3c]
      calc |Tend i| = _ := hsp
        _ ≤ (Cw * h) * (D.A2 * ‖v‖ ^ 2) +
              D.lmax * (D.LA * rcur * ‖v‖ ^ 2) := by linarith [hterm, h1'', h2'']
        _ ≤ Cterm * ‖v‖ ^ 2 := hcoef
    · have hin := hinact s hs h ⟨hhpos, hh2⟩ i hi
      obtain ⟨haz, hwi⟩ := hin
      have hHx : |hessAt (D.a i) ξ v| ≤ D.A2 * ‖v‖ ^ 2 :=
        abs_hessAt_le (G := D.a i) (x := ξ) (v := v) (D.ha2 i ξ hξr0)
      have hwnn : 0 ≤ wgt D s h i := by
        unfold wgt; exact mul_nonneg D.hc.le (Real.exp_pos _).le
      have hsp : |Tend i| = |wgt D s h i * hessAt (D.a i) ξ v| := by
        dsimp [Tend]; simp [hi]
      have h1'' : |Tend i| ≤ ((2 * D.c / D.η) * h) * (D.A2 * ‖v‖ ^ 2) := by
        rw [hsp, abs_mul, abs_of_nonneg hwnn]
        exact mul_le_mul hwi hHx (abs_nonneg _)
          (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) D.hc.le) D.hη.le) hhpos.le)
      have hcoef : ((2 * D.c / D.η) * h) * (D.A2 * ‖v‖ ^ 2) ≤ Cterm * ‖v‖ ^ 2 := by
        dsimp [Cterm]
        have hcnn : 0 ≤ 2 * D.c / D.η :=
          div_nonneg (mul_nonneg (by norm_num) D.hc.le) D.hη.le
        have h3c : 0 ≤ (Cw * D.A2 * h + D.lmax * D.LA * rcur) * ‖v‖ ^ 2 :=
          mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg hCwnn D.hA2) hhpos.le)
            (mul_nonneg (mul_nonneg D.hlmax.le D.hLA) hrcurpos.le)) hvn2
        have e1 : ((2 * D.c / D.η) * h) * (D.A2 * ‖v‖ ^ 2) =
            ((2 * D.c / D.η) * D.A2 * h) * ‖v‖ ^ 2 := by ring
        rw [e1]
        nlinarith [hvn2, h3c, hcnn, D.hA2, hhpos]
      exact le_trans h1'' hcoef
  have hsumT_bound : |∑ i : Fin k, Tend i| ≤ k * Cterm * ‖v‖ ^ 2 := by
    calc |∑ i : Fin k, Tend i| ≤ ∑ i : Fin k, |Tend i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin k, Cterm * ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => hT_bound i
      _ = k * Cterm * ‖v‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hCterm_k : k * Cterm = (C1 - D.LG) * rcur + C2 * h := by
    dsimp [C1, C2, Cterm]; ring
  have hdiff_abs : |hessAt (Lh D s h) ξ v -
      hessAt (fun y => D.g s y + ∑ i ∈ D.I, lam D s i * D.a i y) 0 v| ≤
      (C1 * rcur + C2 * h) * ‖v‖ ^ 2 := by
    rw [hdiff_eq]
    calc |(hessAt (D.g s) ξ v - hessAt (D.g s) 0 v) + ∑ i : Fin k, Tend i|
        ≤ |hessAt (D.g s) ξ v - hessAt (D.g s) 0 v| + |∑ i : Fin k, Tend i| := abs_add_le _ _
      _ ≤ D.LG * rcur * ‖v‖ ^ 2 + k * Cterm * ‖v‖ ^ 2 := add_le_add hg_bound hsumT_bound
      _ = (C1 * rcur + C2 * h) * ‖v‖ ^ 2 := by
          rw [hCterm_k]; ring
  have hC1r : C1 * rcur ≤ D.c1 / 64 := by
    have h1 := mul_le_mul_of_nonneg_left hrC1 hC1nn
    have h2 : C1 * (D.c1 / (64 * (C1 + 1))) ≤ D.c1 / 64 := by
      have hC1p : 0 < C1 + 1 := by linarith
      have hle : C1 / (C1 + 1) ≤ 1 := by
        rw [div_le_one hC1p]; linarith
      have he : C1 * (D.c1 / (64 * (C1 + 1))) = (C1 / (C1 + 1)) * (D.c1 / 64) := by
        field_simp [hC1p.ne']
      rw [he]
      calc (C1 / (C1 + 1)) * (D.c1 / 64) ≤ 1 * (D.c1 / 64) :=
            mul_le_mul_of_nonneg_right hle (div_nonneg D.hc1.le (by norm_num))
        _ = D.c1 / 64 := one_mul _
    linarith
  have hC2h : C2 * h ≤ D.c1 / 64 := by
    have h1 := mul_le_mul_of_nonneg_left hhrC2 hC2nn
    have h2 : C2 * (D.c1 / (64 * (C2 + 1))) ≤ D.c1 / 64 := by
      have hC2p : 0 < C2 + 1 := by linarith
      have hle : C2 / (C2 + 1) ≤ 1 := by
        rw [div_le_one hC2p]; linarith
      have he : C2 * (D.c1 / (64 * (C2 + 1))) = (C2 / (C2 + 1)) * (D.c1 / 64) := by
        field_simp [hC2p.ne']
      rw [he]
      calc (C2 / (C2 + 1)) * (D.c1 / 64) ≤ 1 * (D.c1 / 64) :=
            mul_le_mul_of_nonneg_right hle (div_nonneg D.hc1.le (by norm_num))
        _ = D.c1 / 64 := one_mul _
    linarith
  have hdiff_le : |hessAt (Lh D s h) ξ v -
      hessAt (fun y => D.g s y + ∑ i ∈ D.I, lam D s i * D.a i y) 0 v| ≤
      (D.c1 / 32) * ‖v‖ ^ 2 := by
    refine le_trans hdiff_abs ?_
    have : C1 * rcur + C2 * h ≤ D.c1 / 32 := by linarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg ‖v‖)
  have hH := (abs_le.mp hdiff_le).1
  have hH' : hessAt (fun y => D.g s y + ∑ i ∈ D.I, lam D s i * D.a i y) 0 v -
      (D.c1 / 32) * ‖v‖ ^ 2 ≤ hessAt (Lh D s h) ξ v := by linarith
  have hA' : (D.c1 / 4) * ‖v‖ ^ 2 -
      2 * D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 v) ^ 2) ≤
      hessAt (fun y => D.g s y + ∑ i ∈ D.I, lam D s i * D.a i y) 0 v := by
    have hA := D.hcoerc s hs v
    have hA2 : D.c1 / 8 * ‖v‖ ^ 2 ≤
        1 / 2 * hessAt (fun y => D.g s y + ∑ i ∈ D.I, lam D s i * D.a i y) 0 v +
          D.Kcoer * ∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 v) ^ 2 := by
      simpa [lam] using hA
    linarith
  linarith

lemma Lh_contDiffAt2 (D : LocalData d k) {s : ℝ} (hs : s ∈ D.K) {h : ℝ}
    {x : Vec d} (hx : x ∈ Metric.closedBall (0 : Vec d) D.r0) :
    ContDiffAt ℝ 2 (Lh D s h) x := by
  unfold Lh
  refine (D.hgC2 s hs x hx).add ?_
  refine contDiffAt_sum_fin fun i => ?_
  exact contDiffAt_const.mul (D.haC2 i x hx)

lemma highPenalty_contDiffAt2 (D : LocalData d k) {s : ℝ} (hs : s ∈ D.K) {h : ℝ}
    {x : Vec d} (hx : x ∈ Metric.closedBall (0 : Vec d) D.r0) :
    ContDiffAt ℝ 2 (highPenalty (D.g s) D.a D.c (1 / h)) x := by
  have hg := D.hgC2 s hs x hx
  have hsum : ContDiffAt ℝ 2 (fun y => ∑ i : Fin k, Real.exp ((1 / h) * D.a i y)) x := by
    refine contDiffAt_sum_fin fun i => ?_
    have hmul : ContDiffAt ℝ 2 (fun y => (1 / h) * D.a i y) x :=
      contDiffAt_const.mul (D.haC2 i x hx)
    exact Real.contDiff_exp.contDiffAt.comp x hmul
  have hfun : highPenalty (D.g s) D.a D.c (1 / h) =
      fun y => D.g s y + (D.c / (1 / h)) * ∑ i : Fin k, Real.exp ((1 / h) * D.a i y) := by
    funext y; rfl
  rw [hfun]
  exact hg.add (contDiffAt_const.mul hsum)

lemma taylor_remainder_lip (D : LocalData d k) (i : Fin k) {R : ℝ} (hRr : R ≤ D.r0)
    {x y : Vec d}
    (hx : x ∈ Metric.closedBall (0 : Vec d) R)
    (hy : y ∈ Metric.closedBall (0 : Vec d) R) :
    |(D.a i x - D.a i 0 - fderiv ℝ (D.a i) 0 x) -
        (D.a i y - D.a i 0 - fderiv ℝ (D.a i) 0 y)| ≤
      D.A2 * R * ‖x - y‖ := by
  let Rfun : Vec d → ℝ := fun z => D.a i z - D.a i 0 - fderiv ℝ (D.a i) 0 z
  have hsub : Metric.closedBall (0 : Vec d) R ⊆ Metric.closedBall (0 : Vec d) D.r0 :=
    Metric.closedBall_subset_closedBall hRr
  have hdiff : ∀ z ∈ Metric.closedBall (0 : Vec d) R, DifferentiableAt ℝ Rfun z := by
    intro z hz
    have hz0 := hsub hz
    have ha : DifferentiableAt ℝ (D.a i) z :=
      (D.haC2 i z hz0).differentiableAt (by norm_num)
    have hlin : DifferentiableAt ℝ (fun w => fderiv ℝ (D.a i) 0 w) z :=
      (fderiv ℝ (D.a i) 0).differentiableAt
    exact (ha.sub_const _).sub hlin
  have hfd : ∀ z ∈ Metric.closedBall (0 : Vec d) R, ‖fderiv ℝ Rfun z‖ ≤ D.A2 * R := by
    intro z hz
    have hz0 := hsub hz
    have ha : DifferentiableAt ℝ (D.a i) z :=
      (D.haC2 i z hz0).differentiableAt (by norm_num)
    have hlin : DifferentiableAt ℝ (fun w => fderiv ℝ (D.a i) 0 w) z :=
      (fderiv ℝ (D.a i) 0).differentiableAt
    have hder : fderiv ℝ Rfun z = fderiv ℝ (D.a i) z - fderiv ℝ (D.a i) 0 := by
      have h1 : fderiv ℝ (fun w => D.a i w - D.a i 0) z = fderiv ℝ (D.a i) z :=
        fderiv_sub_const (D.a i 0)
      have h2 : fderiv ℝ (fun w => D.a i w - D.a i 0 - fderiv ℝ (D.a i) 0 w) z =
          fderiv ℝ (fun w => D.a i w - D.a i 0) z - fderiv ℝ (fun w => fderiv ℝ (D.a i) 0 w) z :=
        fderiv_fun_sub ((ha.sub_const _)) hlin
      rw [h2, h1]
      have hlin2 : fderiv ℝ (fun w => fderiv ℝ (D.a i) 0 w) z = fderiv ℝ (D.a i) 0 :=
        (fderiv ℝ (D.a i) 0).fderiv
      rw [hlin2]
    rw [hder]
    have hzb : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hgrad := grad_a_diff_bound D i hz0
    exact hgrad.trans (mul_le_mul_of_nonneg_left hzb D.hA2)
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := Rfun) (s := Metric.closedBall (0 : Vec d) R) (C := D.A2 * R)
    hdiff hfd (convex_closedBall 0 R) hx hy
  rw [Real.norm_eq_abs] at hmv
  simpa [Rfun, abs_sub_comm, norm_sub_rev] using hmv

end Sphere.Proofs.M528Work.D3
