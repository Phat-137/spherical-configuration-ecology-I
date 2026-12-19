import SphereWork.M528.M1Compact.ApplyBranch
import SphereWork.M528.M1Compact.ExplicitHessian
import SphereWork.M528.M5CP.CenterPackage

/-!
# The centre-branch shape-annulus gap `hgap_c`

This file instantiates `hgap_shape_of_localData_family` on the centre branch
using the uniform controlled package `M5CP.center_controlled_package`.
The explicit constants of that package make the radius inequalities needed
by `highPenalty_annulus_gap_of_hess` hold on a linear annulus `R = κ1 δ`,
uniformly in `δ` and in the exponent parameter `s`.
-/

set_option maxHeartbeats 8000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M1Compact

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P
open Sphere.Proofs.M528Work.M4
open Sphere.Proofs.M528Work.D3
open Sphere.Proofs.M528Work.M5
open Sphere.Proofs.M528Work.M5CP

/-- The centre-branch annulus energy gap, derived from the uniform controlled
package on the critical window. -/
theorem hgap_c_center
    (hM521 : M521) (hM523 : M523) (hM524 : M524) {c : ℝ} (hc : 0 < c) :
    ∃ κg > 0, ∃ δ3 > 0, ∀ δ, 0 < δ → δ < δ3 → ∀ r0 > 0, r0 ≤ κg * δ →
      ∃ H0 : ℝ, ∀ H ≥ H0,
        ∀ s ∈ Set.Icc (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)
          (sevenThreshold + (sevenRho0 hM523 hM524 + 1) * δ),
        ∀ Y : Points 7, Configuration Y →
        r0 ≤ dist (shape Y) (shape (Sphere.Proofs.M526Work.center (codeM + δ))) →
        dist (shape Y) (shape (Sphere.Proofs.M526Work.center (codeM + δ))) ≤ κg * δ →
        EH (softExp s) (codeM + δ) c H (Sphere.Proofs.M526Work.center (codeM + δ)) <
          EH (softExp s) (codeM + δ) c H Y := by
  classical
  obtain ⟨C, Lf, hLf⟩ := M5CP.center_controlled_package hM521 hM523 hM524 hc
  let Cstar : ℝ := C.CLG + 49 * C.Clmax * C.CLA
  have hCstar_nn : 0 ≤ Cstar := by
    dsimp [Cstar]
    have h1 : 0 ≤ 49 * C.Clmax * C.CLA :=
      mul_nonneg (mul_nonneg (by norm_num) C.hClmax.le) C.hCLA
    linarith [C.hCLG]
  have hCKpos : 0 < C.CKcoef + 1 := by linarith [C.hCKcoef]
  have hCA2pos : 0 < C.CA2 + 1 := by linarith [C.hCA2]
  have hCA1pos : 0 < C.CA1 + 1 := by linarith [C.hCA1]
  have hCstarp : 0 < Cstar + 1 := by linarith
  let κrec : ℝ := Real.sqrt (C.Cc1 / (256 * 49 * (C.CKcoef + 1) * (C.CA2 + 1) ^ 2))
  have hκrec_pos : 0 < κrec := by
    dsimp [κrec]
    refine Real.sqrt_pos.mpr ?_
    exact div_pos C.hCc1 (by positivity)
  let κlip : ℝ := C.Clmin / (16 * (C.CA1 + 1) * (C.CKcoef + 1))
  have hκlip_pos : 0 < κlip := by
    dsimp [κlip]
    exact div_pos C.hClmin (by positivity)
  let κ1 : ℝ := min (min (C.Cr0 / 2) (C.Cc1 / (16 * (Cstar + 1))))
    (min κrec κlip)
  have hκ1_pos : 0 < κ1 := by
    dsimp [κ1]
    refine lt_min (lt_min (div_pos C.hCr0 (by norm_num)) ?_) (lt_min hκrec_pos hκlip_pos)
    exact div_pos C.hCc1 (by positivity)
  have hκ1_r0 : κ1 ≤ C.Cr0 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hκ1_c1 : κ1 ≤ C.Cc1 / (16 * (Cstar + 1)) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hκ1_rec : κ1 ≤ κrec := (min_le_right _ _).trans (min_le_left _ _)
  have hκ1_lip : κ1 ≤ κlip := (min_le_right _ _).trans (min_le_right _ _)
  have hδMpos : 0 < (1 / 4 - codeM : ℝ) := by
    linarith [Sphere.Proofs.M526Work.codeM_quarter]
  let δc : ℝ := min C.δ0 (1 / 4 - codeM)
  have hδc_pos : 0 < δc := lt_min C.hδ0 hδMpos
  let δg : ℝ := min δc 1
  have hδg_pos : 0 < δg := lt_min hδc_pos zero_lt_one
  refine hgap_shape_of_localData_family
    (Z := fun δ => M5CP.Zc δ)
    (M := fun δ => M5CP.MM δ) (Lf := Lf) (c := c) hc
    (s1 := fun δ => sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)
    (s2 := fun δ => sevenThreshold + (sevenRho0 hM523 hM524 + 1) * δ)
    (ρ := C.ρdec) (C := C.Cdec) (CL := C.CL)
    C.hρdec C.hCdec C.hCL hδc_pos ?_ ?_ ?_ hκ1_pos hδg_pos ?_
  · -- unit norms
    intro δ hδ hδlt i
    have hδM : codeM + δ < 1 / 4 := by
      have hδg' : δ < 1 / 4 - codeM :=
        lt_of_lt_of_le hδlt (min_le_right _ _)
      linarith
    exact Sphere.Proofs.M526Work.center_units
      (by linarith [Sphere.Proofs.M526Work.codeM_pos]) hδM i
  · -- `‖Lf δ x‖ ≤ CL ‖x‖`
    intro δ hδ hδlt x
    have hδ1 : δ < C.δ0 := lt_of_lt_of_le hδlt (min_le_left _ _)
    exact (hLf δ hδ hδ1).2.2.2.1 x
  · -- chart decode
    intro δ hδ hδlt Y hYc hdist
    have hδ1 : δ < C.δ0 := lt_of_lt_of_le hδlt (min_le_left _ _)
    exact (hLf δ hδ hδ1).2.2.2.2.1 Y hYc hdist
  · -- the `LocalData` family and its explicit radius inequalities
    intro δ hδ hδlt
    have hδg1 : δ < δc := lt_of_lt_of_le hδlt (min_le_left _ _)
    have hδC : δ < C.δ0 := lt_of_lt_of_le hδg1 (min_le_left _ _)
    have hδle1 : δ ≤ 1 := le_of_lt (lt_of_lt_of_le hδlt (min_le_right _ _))
    obtain ⟨hLinj, hLrange, hLlow, hLup, hLdec, D, hDK, hDg, hDa, hDc,
      hDr0, hDG2, hDLG, hDA1, hDA2, hDLA, hDlmin, hDlmax, hDc1, hDKcoer⟩ :=
      hLf δ hδ hδC
    refine ⟨D, hDK, hDg, hDa, hDc, ?_,
      ?_, ?_, ?_⟩
    · -- `κ1 δ ≤ D.r0`
      have h1 : κ1 * δ ≤ (C.Cr0 / 2) * 1 := by
        have := mul_le_mul hκ1_r0 hδle1 (by linarith) (by linarith [C.hCr0])
        simpa [mul_one] using this
      have h2 : κ1 * δ ≤ C.Cr0 := by nlinarith [C.hCr0]
      exact h2.trans hDr0
    · -- Hessian lower bound at radius `κ1 δ`
      obtain ⟨hRhpos, hRhle, hHlow⟩ := hessAt_Lfun_lower_explicit D D.hr0.le
      have hC1le : D.LG + (49 : ℝ) * D.lmax * D.LA ≤ Cstar := by
        dsimp [Cstar]
        have h1 : 49 * D.lmax * D.LA ≤ 49 * C.Clmax * C.CLA := by
          have hA : D.lmax * D.LA ≤ C.Clmax * C.CLA :=
            mul_le_mul hDlmax hDLA D.hLA C.hClmax.le
          calc 49 * D.lmax * D.LA = 49 * (D.lmax * D.LA) := by ring
            _ ≤ 49 * (C.Clmax * C.CLA) := mul_le_mul_of_nonneg_left hA (by norm_num)
            _ = 49 * C.Clmax * C.CLA := by ring
        linarith
      have hRle_hexp : κ1 * δ ≤
          min D.r0 (D.c1 / (8 * (D.LG + (49 : ℝ) * D.lmax * D.LA + 1))) := by
        refine le_min ?_ ?_
        · have h1 : κ1 * δ ≤ (C.Cr0 / 2) * 1 := by
            have := mul_le_mul hκ1_r0 hδle1 (by linarith) (by linarith [C.hCr0])
            simpa [mul_one] using this
          have h2 : κ1 * δ ≤ C.Cr0 := by nlinarith [C.hCr0]
          exact h2.trans hDr0
        · have hden : 0 < 8 * (D.LG + (49 : ℝ) * D.lmax * D.LA + 1) := by
            have hLG := D.hLG
            have hlmax := D.hlmax
            have hLA := D.hLA
            positivity
          have hden2 : 0 < 16 * (Cstar + 1) := by positivity
          have hc1δ : C.Cc1 * δ ≤ D.c1 := hDc1
          have hC1pos : 0 < D.LG + (49 : ℝ) * D.lmax * D.LA + 1 := by
            have := D.hLG; have := D.hlmax; have := D.hLA; nlinarith
          have hratio : C.Cc1 / (16 * (Cstar + 1)) ≤
              C.Cc1 / (8 * (D.LG + (49 : ℝ) * D.lmax * D.LA + 1)) := by
            rw [div_le_div_iff₀ hden2 hden]
            have hdenle : 8 * (D.LG + (49 : ℝ) * D.lmax * D.LA + 1) ≤
                16 * (Cstar + 1) := by linarith
            exact mul_le_mul_of_nonneg_left hdenle C.hCc1.le
          have h1 : κ1 * δ ≤ (C.Cc1 / (16 * (Cstar + 1))) * δ :=
            mul_le_mul_of_nonneg_right hκ1_c1 hδ.le
          have h2 : (C.Cc1 / (16 * (Cstar + 1))) * δ ≤
              C.Cc1 / (8 * (D.LG + (49 : ℝ) * D.lmax * D.LA + 1)) * δ :=
            mul_le_mul_of_nonneg_right hratio hδ.le
          have h3 : C.Cc1 / (8 * (D.LG + (49 : ℝ) * D.lmax * D.LA + 1)) * δ ≤
              D.c1 / (8 * (D.LG + (49 : ℝ) * D.lmax * D.LA + 1)) := by
            rw [div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right hc1δ (by positivity)
          linarith
      intro s hs ξ hξ v
      exact hHlow s hs ξ (Metric.closedBall_subset_closedBall hRle_hexp hξ) v
    · -- quartic absorption
      have hKδ : D.Kcoer * δ ≤ C.CKcoef := by
        have h := hDKcoer
        rw [le_div_iff₀ hδ] at h
        nlinarith [h]
      have hκ1sq : κ1 ^ 2 ≤ κrec ^ 2 := pow_le_pow_left₀ hκ1_pos.le hκ1_rec 2
      have hκrecsq : κrec ^ 2 = C.Cc1 / (256 * 49 * (C.CKcoef + 1) * (C.CA2 + 1) ^ 2) := by
        dsimp [κrec]
        rw [Real.sq_sqrt (div_nonneg C.hCc1.le (by positivity))]
      have hcoef_bound : 2 * C.CKcoef * 49 * C.CA2 ^ 2 * κ1 ^ 2 ≤ C.Cc1 / 64 := by
        have hden : 0 < 256 * 49 * (C.CKcoef + 1) * (C.CA2 + 1) ^ 2 := by
          have := C.hCKcoef; have := C.hCA2; positivity
        have hκsq : κ1 ^ 2 ≤ C.Cc1 / (256 * 49 * (C.CKcoef + 1) * (C.CA2 + 1) ^ 2) := by
          rwa [hκrecsq] at hκ1sq
        have hcoefnn : 0 ≤ 2 * C.CKcoef * 49 * C.CA2 ^ 2 := by
          have := C.hCKcoef; have := C.hCA2; positivity
        have hstep1 : 2 * C.CKcoef * 49 * C.CA2 ^ 2 * κ1 ^ 2 ≤
            (2 * C.CKcoef * 49 * C.CA2 ^ 2) *
              (C.Cc1 / (256 * 49 * (C.CKcoef + 1) * (C.CA2 + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hκsq hcoefnn
        have hstep2 : (2 * C.CKcoef * 49 * C.CA2 ^ 2) *
              (C.Cc1 / (256 * 49 * (C.CKcoef + 1) * (C.CA2 + 1) ^ 2)) ≤ C.Cc1 / 64 := by
          have hprod : C.CKcoef * C.CA2 ^ 2 ≤ (C.CKcoef + 1) * (C.CA2 + 1) ^ 2 := by
            have h1 : C.CKcoef ≤ C.CKcoef + 1 := by linarith
            have h2 : C.CA2 ^ 2 ≤ (C.CA2 + 1) ^ 2 := by nlinarith [C.hCA2]
            exact mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
          rw [← mul_div_assoc, div_le_iff₀ hden]
          have hmul := mul_le_mul_of_nonneg_left hprod C.hCc1.le
          have hrew : C.Cc1 * (C.CKcoef * C.CA2 ^ 2) =
              C.Cc1 * C.CKcoef * C.CA2 ^ 2 := by ring
          nlinarith [hmul, C.hCc1]
        exact hstep1.trans hstep2
      have hDc1δ : C.Cc1 * δ ≤ D.c1 := hDc1
      have h1 : 2 * D.Kcoer * (49 : ℝ) * (D.A2 * (κ1 * δ)) ^ 2 ≤
          2 * (C.CKcoef / δ) * 49 * (C.CA2 * (κ1 * δ)) ^ 2 := by
        have hK : D.Kcoer ≤ C.CKcoef / δ := hDKcoer
        have hA : D.A2 ≤ C.CA2 := hDA2
        have hA0 : 0 ≤ D.A2 := D.hA2
        have hnorm : ‖κ1 * δ‖ = κ1 * δ := by rw [Real.norm_eq_abs, abs_of_nonneg (mul_pos hκ1_pos hδ).le]
        have hsq : (D.A2 * (κ1 * δ)) ^ 2 ≤ (C.CA2 * (κ1 * δ)) ^ 2 := by
          apply pow_le_pow_left₀
          · exact mul_nonneg hA0 (mul_pos hκ1_pos hδ).le
          · exact mul_le_mul_of_nonneg_right hA (mul_pos hκ1_pos hδ).le
        have hsq0 : 0 ≤ (D.A2 * (κ1 * δ)) ^ 2 := sq_nonneg _
        have hCKnn : 0 ≤ C.CKcoef / δ := div_nonneg C.hCKcoef.le hδ.le
        have hprod := mul_le_mul hK hsq hsq0 hCKnn
        nlinarith [hprod]
      have h2 : 2 * (C.CKcoef / δ) * 49 * (C.CA2 * (κ1 * δ)) ^ 2 =
          (2 * C.CKcoef * 49 * C.CA2 ^ 2 * κ1 ^ 2) * δ := by
        field_simp [hδ.ne']
      have h3 : (2 * C.CKcoef * 49 * C.CA2 ^ 2 * κ1 ^ 2) * δ ≤ (C.Cc1 / 64) * δ :=
        mul_le_mul_of_nonneg_right hcoef_bound hδ.le
      have h4 : (C.Cc1 / 64) * δ ≤ D.c1 / 32 := by
        have hle64 : (C.Cc1 / 64) * δ = (C.Cc1 * δ) / 64 := by ring
        rw [hle64]
        have ha := div_le_div_of_nonneg_right hDc1δ (by norm_num : (0 : ℝ) ≤ 32)
        have hb : (C.Cc1 * δ) / 64 ≤ (C.Cc1 * δ) / 32 := by
          rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
          nlinarith [mul_nonneg C.hCc1.le hδ.le]
        exact hb.trans ha
      calc 2 * D.Kcoer * (49 : ℝ) * (D.A2 * (κ1 * δ)) ^ 2
          ≤ 2 * (C.CKcoef / δ) * 49 * (C.CA2 * (κ1 * δ)) ^ 2 := h1
        _ = (2 * C.CKcoef * 49 * C.CA2 ^ 2 * κ1 ^ 2) * δ := h2
        _ ≤ (C.Cc1 / 64) * δ := h3
        _ ≤ D.c1 / 32 := h4
    · -- linear multiplier/coercivity absorption
      have hKδ : D.Kcoer * δ ≤ C.CKcoef := by
        have h := hDKcoer
        rw [le_div_iff₀ hδ] at h
        nlinarith [h]
      have hKplus : D.Kcoer + 1 ≤ (C.CKcoef + 1) / δ := by
        have h1 : (D.Kcoer + 1) * δ ≤ C.CKcoef + 1 := by
          have := mul_le_mul_of_nonneg_right (show D.Kcoer ≤ C.CKcoef/δ from hDKcoer) hδ.le
          rw [div_mul_cancel₀ _ hδ.ne'] at this
          nlinarith [this, hδ]
        rw [le_div_iff₀ hδ]
        nlinarith [h1]
      have h1 : D.A1 * (κ1 * δ) ≤ C.CA1 * (κ1 * δ) := by
        have hA := hDA1
        have hnn : 0 ≤ κ1 * δ := (mul_pos hκ1_pos hδ).le
        exact mul_le_mul_of_nonneg_right hA hnn
      have h2 : C.CA1 * (κ1 * δ) ≤ C.CA1 * (κlip * δ) := by
        apply mul_le_mul_of_nonneg_left _ C.hCA1
        exact mul_le_mul_of_nonneg_right hκ1_lip hδ.le
      have h3 : C.CA1 * (κlip * δ) = (C.CA1 * C.Clmin / (16 * (C.CA1 + 1) * (C.CKcoef + 1))) * δ := by
        dsimp [κlip]
        field_simp
      have h4 : (C.CA1 * C.Clmin / (16 * (C.CA1 + 1) * (C.CKcoef + 1))) * δ ≤
          C.Clmin * δ / (8 * (C.CKcoef + 1)) := by
        have hfrac : C.CA1 * C.Clmin / (16 * (C.CA1 + 1) * (C.CKcoef + 1)) ≤
            C.Clmin / (8 * (C.CKcoef + 1)) := by
          have hden : 0 < 8 * (C.CKcoef + 1) := by positivity
          have hden2 : 0 < 16 * (C.CA1 + 1) * (C.CKcoef + 1) := by positivity
          rw [div_le_div_iff₀ hden2 hden]
          have hA1 := C.hCA1
          have hCl := C.hClmin
          have hCK := C.hCKcoef
          nlinarith [mul_nonneg hCl.le (by positivity : (0 : ℝ) ≤ C.CA1 + 1),
            mul_nonneg hCl.le (by positivity : (0 : ℝ) ≤ C.CKcoef + 1)]
        calc (C.CA1 * C.Clmin / (16 * (C.CA1 + 1) * (C.CKcoef + 1))) * δ
            ≤ (C.Clmin / (8 * (C.CKcoef + 1))) * δ :=
              mul_le_mul_of_nonneg_right hfrac hδ.le
          _ = C.Clmin * δ / (8 * (C.CKcoef + 1)) := by ring
      have h5 : C.Clmin * δ / (8 * (C.CKcoef + 1)) ≤ D.lmin / (8 * (D.Kcoer + 1)) := by
        have hKδ : (D.Kcoer + 1) * δ ≤ C.CKcoef + 1 := by
          have h1 : D.Kcoer * δ ≤ C.CKcoef := by
            have h := hDKcoer
            have hm := mul_le_mul_of_nonneg_right h hδ.le
            rwa [div_mul_cancel₀ _ hδ.ne'] at hm
          nlinarith [h1, hδ.le]
        have hratio : C.Clmin * δ / (C.CKcoef + 1) ≤ D.lmin / (D.Kcoer + 1) := by
          have hdenK : 0 < D.Kcoer + 1 := by linarith [D.hKcoer]
          have hdenCK : 0 < C.CKcoef + 1 := by linarith [C.hCKcoef]
          have hstep1 : C.Clmin * δ / (C.CKcoef + 1) ≤ C.Clmin / (D.Kcoer + 1) := by
            rw [div_le_div_iff₀ hdenCK hdenK]
            have := mul_le_mul_of_nonneg_left hKδ C.hClmin.le
            nlinarith [this, C.hClmin]
          have hstep2 : C.Clmin / (D.Kcoer + 1) ≤ D.lmin / (D.Kcoer + 1) :=
            div_le_div_of_nonneg_right hDlmin hdenK.le
          exact hstep1.trans hstep2
        calc C.Clmin * δ / (8 * (C.CKcoef + 1))
            = (C.Clmin * δ / (C.CKcoef + 1)) / 8 := by
              field_simp [show (C.CKcoef + 1) ≠ 0 by linarith [C.hCKcoef]]
          _ ≤ (D.lmin / (D.Kcoer + 1)) / 8 :=
              div_le_div_of_nonneg_right hratio (by norm_num)
          _ = D.lmin / (8 * (D.Kcoer + 1)) := by
              field_simp [show (D.Kcoer + 1) ≠ 0 by linarith [D.hKcoer]]
      linarith

end Sphere.Proofs.M528Work.M1Compact
