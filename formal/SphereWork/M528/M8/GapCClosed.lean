import SphereWork.M528.M1Compact.ApplyBranch
import SphereWork.M528.M5CP.CenterPackage
import SphereWork.M528.M8.HessBound
import SphereWork.M528.M8.FinalConditional

/-!
# The centre-branch annulus energy gap `GapC`

This closes `GapC` by combining

* `M5CP.center_controlled_package`: uniform chart `Lf` with decode and a
  controlled `D3.LocalData` family on the critical window, with explicit
  constants (`C.c1 ≥ Cc1 * δ`, `C.Kcoer ≤ CKcoef / δ`, ...);
* `M8.hessAt_LfunD_lower_ball`: the Hessian lower bound on the chart ball
  `closedBall 0 (κ1 * δ)` derived from `D.hcoerc`, `D.hgLip`, `D.haLip`;
* `M1Compact.hgap_shape_of_localData_family`: chart-ball data to the
  shape-space annulus gap.

The constant `κ1` is chosen from the uniform constants only.
-/

set_option maxHeartbeats 6000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M8

open Sphere Sphere.Tasks
open Sphere.Proofs.M528Work
open Sphere.Proofs.M528Work.M3P
open Sphere.Proofs.M528Work.D3
open Sphere.Proofs.M528Work.M5

/-- The centre-branch annulus energy gap, proved. -/
theorem gapC_proved (hM521 : M521) (hM523 : M523) (hM524 : M524)
    (c : ℝ) (hc : 0 < c) : GapC c hM523 hM524 := by
  classical
  obtain ⟨C, Lf, hpack⟩ :=
    Sphere.Proofs.M528Work.M5CP.center_controlled_package hM521 hM523 hM524 hc
  obtain ⟨δgeom, hδgeom, hgeom⟩ := M3Win.center_window_geometry
  -- the admissible chart radius
  let A1c : ℝ := C.CLG + 49 * C.Clmax * C.CLA + 1
  let Bc : ℝ := 98 * C.CKcoef * C.CA2 ^ 2 + 1
  let A2c : ℝ := 8 * (C.CKcoef + 1) * (C.CA1 + 1)
  let κ1 : ℝ := min 1 (min C.Cr0 (min (C.Cc1 / (8 * A1c))
    (min (C.Cc1 / (32 * Bc)) (C.Clmin / A2c))))
  have hκ1pos : 0 < κ1 := by
    dsimp [κ1]
    have hA1c : 0 < A1c := by
      dsimp [A1c]
      have := C.hCLG; have := C.hClmax; have := C.hCLA
      positivity
    have hBc : 0 < Bc := by
      dsimp [Bc]
      have := C.hCKcoef; have := C.hCA2
      positivity
    have hA2c : 0 < A2c := by
      dsimp [A2c]
      have := C.hCKcoef; have := C.hCA1
      positivity
    exact lt_min zero_lt_one (lt_min C.hCr0 (lt_min (div_pos C.hCc1 (by linarith))
      (lt_min (div_pos C.hCc1 (by linarith)) (div_pos C.hClmin hA2c))))
  have hκ1_le_1 : κ1 ≤ 1 := min_le_left _ _
  have hκ1_le_r0 : κ1 ≤ C.Cr0 := (min_le_right _ _).trans (min_le_left _ _)
  have hκ1_le_c1 : κ1 ≤ C.Cc1 / (8 * A1c) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ1_le_rec : κ1 ≤ C.Cc1 / (32 * Bc) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hκ1_le_lip : κ1 ≤ C.Clmin / A2c :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  -- window and chart data
  let Z : ℝ → Points 7 := fun δ => Sphere.Proofs.M526Work.center (codeM + δ)
  let M : ℝ → ℝ := fun δ => codeM + δ
  let s1 : ℝ → ℝ := fun δ => sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ
  let s2 : ℝ → ℝ := fun δ => sevenThreshold + (sevenRho0 hM523 hM524 + 1) * δ
  let δc : ℝ := min (min C.δ0 δgeom) 1
  have hδcpos : 0 < δc := by
    dsimp [δc]
    exact lt_min (lt_min C.hδ0 hδgeom) zero_lt_one
  have hZunit : ∀ δ, 0 < δ → δ < δc → ∀ i, ‖Z δ i‖ = 1 := by
    intro δ hδ hδlt i
    have hδg : δ < δgeom := lt_of_lt_of_le hδlt ((min_le_left _ _).trans (min_le_right _ _))
    exact (hgeom δ hδ hδg).1.2 i
  have hLup : ∀ δ, 0 < δ → δ < δc → ∀ x : Vec 11, ‖Lf δ x‖ ≤ C.CL * ‖x‖ := by
    intro δ hδ hδlt x
    have hδ0 : δ < C.δ0 := lt_of_lt_of_le hδlt ((min_le_left _ _).trans (min_le_left _ _))
    exact (hpack δ hδ hδ0).2.2.2.1 x
  have hchart : ∀ δ, 0 < δ → δ < δc → ∀ Y : Points 7, Configuration Y →
      dist (shape Y) (shape (Z δ)) < C.ρdec →
      ∃ x : Vec 11, ‖x‖ ≤ C.Cdec * dist (shape Y) (shape (Z δ)) ∧
        shape Y = shape (chartMap (Z δ) (Lf δ) x) := by
    intro δ hδ hδlt Y hY hdist
    have hδ0 : δ < C.δ0 := lt_of_lt_of_le hδlt ((min_le_left _ _).trans (min_le_left _ _))
    exact (hpack δ hδ hδ0).2.2.2.2.1 Y hY hdist
  have hdata : ∀ δ, 0 < δ → δ < δc →
      ∃ D : LocalData 11 49,
        D.K = Set.Icc (s1 δ) (s2 δ) ∧
        D.g = M4.gFam (Z δ) (Lf δ) ∧
        D.a = M4.aFam (Z δ) (Lf δ) (M δ) ∧
        D.c = c ∧
        κ1 * δ ≤ D.r0 ∧
        (∀ s ∈ D.K, ∀ ξ ∈ Metric.closedBall (0 : Vec 11) (κ1 * δ), ∀ v : Vec 11,
          (D.c1 / 8) * ‖v‖ ^ 2 -
              2 * D.Kcoer * (∑ i ∈ D.I, (fderiv ℝ (D.a i) 0 v) ^ 2) ≤
            hessAt (Sphere.Proofs.M528Work.M5.LfunD D s) ξ v) ∧
        2 * D.Kcoer * (49 : ℝ) * (D.A2 * (κ1 * δ)) ^ 2 ≤ D.c1 / 32 ∧
        D.A1 * (κ1 * δ) ≤ D.lmin / (8 * (D.Kcoer + 1)) := by
    intro δ hδ hδlt
    have hδ0 : δ < C.δ0 := lt_of_lt_of_le hδlt ((min_le_left _ _).trans (min_le_left _ _))
    have hδ1 : δ ≤ 1 := le_of_lt (lt_of_lt_of_le hδlt (min_le_right _ _))
    obtain ⟨hLinj, hLrng, hLlow, hLupδ, hdecδ, D, hDK, hDg, hDa, hDc,
      hDr0, hDG2, hDLG, hDA1, hDA2, hDLA, hDlmin, hDlmax, hDc1, hDKcoef⟩ :=
      hpack δ hδ hδ0
    have hRle : κ1 * δ ≤ D.r0 := by
      have h1 : κ1 * δ ≤ C.Cr0 * δ :=
        mul_le_mul_of_nonneg_right hκ1_le_r0 hδ.le
      have h2 : C.Cr0 * δ ≤ C.Cr0 := by
        calc C.Cr0 * δ ≤ C.Cr0 * 1 := mul_le_mul_of_nonneg_left hδ1 C.hCr0.le
          _ = C.Cr0 := mul_one _
      linarith [hDr0]
    have hRpos : 0 ≤ κ1 * δ := mul_nonneg hκ1pos.le hδ.le
    -- the three radius inequalities
    have hRlip : (D.LG + (49 : ℝ) * D.lmax * D.LA) * (κ1 * δ) ≤ D.c1 / 8 := by
      have hcoef : D.LG + (49 : ℝ) * D.lmax * D.LA ≤
          C.CLG + 49 * C.Clmax * C.CLA := by
        have h1 : (49 : ℝ) * D.lmax * D.LA ≤ 49 * C.Clmax * C.CLA := by
          have hprod : D.lmax * D.LA ≤ C.Clmax * C.CLA :=
            mul_le_mul hDlmax hDLA D.hLA C.hClmax.le
          have h2 := mul_le_mul_of_nonneg_left hprod
            (by norm_num : (0 : ℝ) ≤ 49)
          linarith
        linarith [hDLG]
      have hcoefnn : 0 ≤ D.LG + (49 : ℝ) * D.lmax * D.LA := by
        have := D.hLG; have := D.hlmax; have := D.hLA
        positivity
      have h1 : (D.LG + (49 : ℝ) * D.lmax * D.LA) * (κ1 * δ) ≤
          (C.CLG + 49 * C.Clmax * C.CLA) * (κ1 * δ) :=
        mul_le_mul_of_nonneg_right hcoef hRpos
      have h2 : (C.CLG + 49 * C.Clmax * C.CLA) * (κ1 * δ) ≤
          A1c * (κ1 * δ) := by
        have hle : C.CLG + 49 * C.Clmax * C.CLA ≤ A1c := by dsimp [A1c]; linarith
        exact mul_le_mul_of_nonneg_right hle hRpos
      have h3 : A1c * (κ1 * δ) ≤ A1c * ((C.Cc1 / (8 * A1c)) * δ) := by
        have hA1c : 0 ≤ A1c := by
          dsimp [A1c]; have := C.hCLG; have := C.hClmax; have := C.hCLA; positivity
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ1_le_c1 hδ.le) hA1c
      have hA1cne : A1c ≠ 0 := by
        have := C.hCLG; have := C.hClmax; have := C.hCLA
        have : 0 < A1c := by dsimp [A1c]; positivity
        exact this.ne'
      have h4 : A1c * ((C.Cc1 / (8 * A1c)) * δ) = (C.Cc1 / 8) * δ := by
        field_simp [hA1cne]
      have h5 : (C.Cc1 / 8) * δ ≤ D.c1 / 8 := by linarith [hDc1]
      linarith
    have hKδ : D.Kcoer * δ ≤ C.CKcoef := by
      have h := hDKcoef
      rw [le_div_iff₀ hδ] at h
      exact h
    have hRrec : 2 * D.Kcoer * (49 : ℝ) * (D.A2 * (κ1 * δ)) ^ 2 ≤ D.c1 / 32 := by
      have hA2sq : D.A2 ^ 2 ≤ C.CA2 ^ 2 := by
        have h0 := D.hA2
        have h1 := hDA2
        have h2 := C.hCA2
        nlinarith [sq_nonneg D.A2, sq_nonneg C.CA2]
      have hκsq : κ1 ^ 2 ≤ κ1 := by
        have h0 := hκ1pos
        nlinarith [hκ1_le_1]
      have hexp : 2 * D.Kcoer * (49 : ℝ) * (D.A2 * (κ1 * δ)) ^ 2 =
          98 * (D.Kcoer * δ) * D.A2 ^ 2 * κ1 ^ 2 * δ := by ring
      rw [hexp]
      have hκsqnn : 0 ≤ κ1 ^ 2 := sq_nonneg _
      have hstep : 98 * (D.Kcoer * δ) * D.A2 ^ 2 ≤ 98 * C.CKcoef * C.CA2 ^ 2 := by
        have h1 : (D.Kcoer * δ) * D.A2 ^ 2 ≤ C.CKcoef * C.CA2 ^ 2 :=
          mul_le_mul hKδ hA2sq (sq_nonneg _) C.hCKcoef.le
        linarith
      have h1 : 98 * (D.Kcoer * δ) * D.A2 ^ 2 * κ1 ^ 2 * δ ≤
          98 * C.CKcoef * C.CA2 ^ 2 * κ1 ^ 2 * δ := by
        have hnn : 0 ≤ κ1 ^ 2 * δ := mul_nonneg hκsqnn hδ.le
        nlinarith [hstep, hnn]
      have h2 : 98 * C.CKcoef * C.CA2 ^ 2 * κ1 ^ 2 * δ ≤
          98 * C.CKcoef * C.CA2 ^ 2 * κ1 * δ := by
        have hnn : 0 ≤ 98 * C.CKcoef * C.CA2 ^ 2 * δ := by
          have := C.hCKcoef; have := C.hCA2
          positivity
        nlinarith [mul_le_mul_of_nonneg_left hκsq hnn]
      have hBcpos : 0 < Bc := by
        dsimp [Bc]; have := C.hCKcoef; have := C.hCA2; positivity
      have h3 : 98 * C.CKcoef * C.CA2 ^ 2 * κ1 * δ ≤ Bc * κ1 * δ := by
        have hle : 98 * C.CKcoef * C.CA2 ^ 2 ≤ Bc := by dsimp [Bc]; linarith
        have := mul_le_mul_of_nonneg_right hle (mul_nonneg hκ1pos.le hδ.le)
        nlinarith [this]
      have h4 : Bc * κ1 * δ ≤ (C.Cc1 / 32) * δ := by
        have h := mul_le_mul_of_nonneg_right hκ1_le_rec hδ.le
        have h5 : Bc * (C.Cc1 / (32 * Bc) * δ) = (C.Cc1 / 32) * δ := by
          field_simp [hBcpos.ne']
        nlinarith [h, h5]
      have h5 : (C.Cc1 / 32) * δ ≤ D.c1 / 32 := by
        have hc1δ : C.Cc1 * δ ≤ D.c1 := by linarith [hDc1]
        nlinarith
      linarith
    have hRlip2 : D.A1 * (κ1 * δ) ≤ D.lmin / (8 * (D.Kcoer + 1)) := by
      have hKpos : 0 < D.Kcoer := D.hKcoer
      have hstep1 : D.A1 * (κ1 * δ) ≤ C.CA1 * (C.Clmin / A2c) * δ := by
        have h1 : D.A1 * (κ1 * δ) ≤ C.CA1 * (κ1 * δ) :=
          mul_le_mul_of_nonneg_right hDA1 hRpos
        have h2 : C.CA1 * (κ1 * δ) ≤ C.CA1 * ((C.Clmin / A2c) * δ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ1_le_lip hδ.le) C.hCA1
        have h3 : C.CA1 * ((C.Clmin / A2c) * δ) = C.CA1 * (C.Clmin / A2c) * δ := by ring
        linarith
      have h2 : C.CA1 * (C.Clmin / A2c) * δ ≤ (C.Clmin / (8 * (C.CKcoef + 1))) * δ := by
        dsimp [A2c]
        have hCA1 : 0 ≤ C.CA1 := C.hCA1
        have hK1 : (0 : ℝ) < C.CKcoef + 1 := by linarith [C.hCKcoef]
        have hA1ne : C.CA1 + 1 ≠ 0 := by linarith
        have hfrac : C.CA1 / (C.CA1 + 1) ≤ 1 := by
          rw [div_le_one (by linarith)]
          linarith
        have hnonneg : 0 ≤ C.Clmin / (8 * (C.CKcoef + 1)) * δ := by
          have := C.hClmin; positivity
        have heq : C.CA1 * (C.Clmin / (8 * (C.CKcoef + 1) * (C.CA1 + 1))) * δ =
            (C.CA1 / (C.CA1 + 1)) * (C.Clmin / (8 * (C.CKcoef + 1)) * δ) := by
          field_simp [hK1.ne', hA1ne]
        rw [heq]
        calc (C.CA1 / (C.CA1 + 1)) * (C.Clmin / (8 * (C.CKcoef + 1)) * δ)
            ≤ 1 * (C.Clmin / (8 * (C.CKcoef + 1)) * δ) :=
              mul_le_mul_of_nonneg_right hfrac hnonneg
          _ = (C.Clmin / (8 * (C.CKcoef + 1))) * δ := by ring
      have hnum : C.Clmin * δ ≤ D.lmin := by
        have h1 : C.Clmin * δ ≤ C.Clmin * 1 := mul_le_mul_of_nonneg_left hδ1 C.hClmin.le
        rw [mul_one] at h1
        linarith [hDlmin]
      have key : C.Clmin * δ * (D.Kcoer + 1) ≤ D.lmin * (C.CKcoef + 1) := by
        have h1 : C.Clmin * δ * (D.Kcoer + 1) =
            C.Clmin * (D.Kcoer * δ) + C.Clmin * δ := by ring
        have h2 : C.Clmin * (D.Kcoer * δ) ≤ C.Clmin * C.CKcoef :=
          mul_le_mul_of_nonneg_left hKδ C.hClmin.le
        have h4 : C.Clmin * C.CKcoef + D.lmin ≤ D.lmin * (C.CKcoef + 1) := by
          have h5 : C.Clmin * C.CKcoef ≤ D.lmin * C.CKcoef :=
            mul_le_mul_of_nonneg_right hDlmin C.hCKcoef.le
          nlinarith
        linarith
      have h3 : (C.Clmin / (8 * (C.CKcoef + 1))) * δ ≤ D.lmin / (8 * (D.Kcoer + 1)) := by
        have hdk : (0 : ℝ) < 8 * (C.CKcoef + 1) := by linarith [C.hCKcoef]
        have hdk2 : (0 : ℝ) < 8 * (D.Kcoer + 1) := by have := D.hKcoer; positivity
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hdk hdk2]
        nlinarith [key]
      linarith
    refine ⟨D, hDK, hDg, hDa, hDc, hRle, ?_, hRrec, hRlip2⟩
    · intro s hs ξ hξ v
      exact hessAt_LfunD_lower_ball D hRpos hRle hRlip s hs ξ hξ v
  have hmain := Sphere.Proofs.M528Work.M1Compact.hgap_shape_of_localData_family
    (Z := Z) (M := M) (Lf := Lf) (c := c) hc (s1 := s1) (s2 := s2)
    (ρ := C.ρdec) (C := C.Cdec) (CL := C.CL) C.hρdec C.hCdec C.hCL
    (δc := δc) hδcpos hZunit hLup hchart (κ1 := κ1) hκ1pos (δg := δc) hδcpos hdata
  exact hmain

end Sphere.Proofs.M528Work.M8
