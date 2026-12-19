-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/PhaseBranchGeom.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.PhaseBodySound
import SphereWork.M341.Core.InterfaceD1
import SphereWork.M341.Core.PhaseGeomPhase
import SphereWork.M341.Core.PhaseGeomExchange
import SphereWork.M341.Core.PhaseGeomCoords

/-!
# Geometric construction of a `PhaseBranch`

From a feasible two-layer configuration `(X,h,Y,Z)` we construct the real
adapted-basis data required by `Phase.phaseF_sound`.
-/

noncomputable section
set_option maxHeartbeats 1000000
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Work.M341.Far.Phase
open Sphere Sphere.Tasks
open Sphere.Work.M341.Far.Interval
open Sphere.Proofs.M341FarInterface
open Sphere.Work.M341.Far.PhaseGeom

/-- Real checker-layer data of a four-point layer `Y` at height `h`. -/
def layR_of_Y (h : ℝ) (Y : Points 4) : PhaseLayR :=
  { U := lU Y
    b := lb Y
    c := lc Y
    a := la Y
    R00 := R00 h Y
    R01 := R01 h Y
    R02 := R02 h Y
    R11 := R11 h Y
    R12 := R12 h Y
    Aiso := Aisoval h Y
    p0 := pval0 h Y
    rv0 := lb Y
    rv1 := lc Y
    rv2 := la Y
    A0 := lU Y
    A1 := lV Y
    A2 := lW Y }

@[simp] lemma layR_of_Y_U (h : ℝ) (Y : Points 4) : (layR_of_Y h Y).U = lU Y := rfl
@[simp] lemma layR_of_Y_b (h : ℝ) (Y : Points 4) : (layR_of_Y h Y).b = lb Y := rfl
@[simp] lemma layR_of_Y_c (h : ℝ) (Y : Points 4) : (layR_of_Y h Y).c = lc Y := rfl
@[simp] lemma layR_of_Y_a (h : ℝ) (Y : Points 4) : (layR_of_Y h Y).a = la Y := rfl
@[simp] lemma layR_of_Y_R00 (h : ℝ) (Y : Points 4) : (layR_of_Y h Y).R00 = R00 h Y := rfl
@[simp] lemma layR_of_Y_R01 (h : ℝ) (Y : Points 4) : (layR_of_Y h Y).R01 = R01 h Y := rfl
@[simp] lemma layR_of_Y_R02 (h : ℝ) (Y : Points 4) : (layR_of_Y h Y).R02 = R02 h Y := rfl
@[simp] lemma layR_of_Y_R11 (h : ℝ) (Y : Points 4) : (layR_of_Y h Y).R11 = R11 h Y := rfl
@[simp] lemma layR_of_Y_R12 (h : ℝ) (Y : Points 4) : (layR_of_Y h Y).R12 = R12 h Y := rfl
@[simp] lemma layR_of_Y_Aiso (h : ℝ) (Y : Points 4) : (layR_of_Y h Y).Aiso = Aisoval h Y := rfl
@[simp] lemma layR_of_Y_p0 (h : ℝ) (Y : Points 4) : (layR_of_Y h Y).p0 = pval0 h Y := rfl
@[simp] lemma layR_of_Y_rv0 (h : ℝ) (Y : Points 4) : (layR_of_Y h Y).rv0 = lb Y := rfl
@[simp] lemma layR_of_Y_rv1 (h : ℝ) (Y : Points 4) : (layR_of_Y h Y).rv1 = lc Y := rfl
@[simp] lemma layR_of_Y_rv2 (h : ℝ) (Y : Points 4) : (layR_of_Y h Y).rv2 = la Y := rfl
@[simp] lemma layR_of_Y_A0 (h : ℝ) (Y : Points 4) : (layR_of_Y h Y).A0 = lU Y := rfl
@[simp] lemma layR_of_Y_A1 (h : ℝ) (Y : Points 4) : (layR_of_Y h Y).A1 = lV Y := rfl
@[simp] lemma layR_of_Y_A2 (h : ℝ) (Y : Points 4) : (layR_of_Y h Y).A2 = lW Y := rfl

@[simp] lemma layAr_layR_of_Y_zero (h : ℝ) (Y : Points 4) :
    layAr (layR_of_Y h Y) 0 = aLen Y 0 := rfl
@[simp] lemma layAr_layR_of_Y_one (h : ℝ) (Y : Points 4) :
    layAr (layR_of_Y h Y) 1 = aLen Y 1 := rfl
@[simp] lemma layAr_layR_of_Y_succ_succ (h : ℝ) (Y : Points 4) (i : ℕ) :
    layAr (layR_of_Y h Y) (i + 2) = aLen Y 2 := rfl
@[simp] lemma layRvr_layR_of_Y_zero (h : ℝ) (Y : Points 4) :
    layRvr (layR_of_Y h Y) 0 = beta4 Y 0 := rfl
@[simp] lemma layRvr_layR_of_Y_one (h : ℝ) (Y : Points 4) :
    layRvr (layR_of_Y h Y) 1 = beta4 Y 1 := rfl
@[simp] lemma layRvr_layR_of_Y_succ_succ (h : ℝ) (Y : Points 4) (i : ℕ) :
    layRvr (layR_of_Y h Y) (i + 2) = beta4 Y 2 := rfl

/-- Real adapted basis data. -/
def basisR_of_coords (X0 X1 X2 Y1 Y2 mx my px py : ℝ) : BasisR :=
  { X0 := X0, X1 := X1, X2 := X2, Y0 := 0, Y1 := Y1, Y2 := Y2,
    mx := mx, my := my, px := px, py := py }

@[simp] lemma basisR_of_coords_X0 (X0 X1 X2 Y1 Y2 mx my px py : ℝ) :
    (basisR_of_coords X0 X1 X2 Y1 Y2 mx my px py).X0 = X0 := rfl
@[simp] lemma basisR_of_coords_X1 (X0 X1 X2 Y1 Y2 mx my px py : ℝ) :
    (basisR_of_coords X0 X1 X2 Y1 Y2 mx my px py).X1 = X1 := rfl
@[simp] lemma basisR_of_coords_X2 (X0 X1 X2 Y1 Y2 mx my px py : ℝ) :
    (basisR_of_coords X0 X1 X2 Y1 Y2 mx my px py).X2 = X2 := rfl
@[simp] lemma basisR_of_coords_Y0 (X0 X1 X2 Y1 Y2 mx my px py : ℝ) :
    (basisR_of_coords X0 X1 X2 Y1 Y2 mx my px py).Y0 = 0 := rfl
@[simp] lemma basisR_of_coords_Y1 (X0 X1 X2 Y1 Y2 mx my px py : ℝ) :
    (basisR_of_coords X0 X1 X2 Y1 Y2 mx my px py).Y1 = Y1 := rfl
@[simp] lemma basisR_of_coords_Y2 (X0 X1 X2 Y1 Y2 mx my px py : ℝ) :
    (basisR_of_coords X0 X1 X2 Y1 Y2 mx my px py).Y2 = Y2 := rfl
@[simp] lemma basisR_of_coords_mx (X0 X1 X2 Y1 Y2 mx my px py : ℝ) :
    (basisR_of_coords X0 X1 X2 Y1 Y2 mx my px py).mx = mx := rfl
@[simp] lemma basisR_of_coords_my (X0 X1 X2 Y1 Y2 mx my px py : ℝ) :
    (basisR_of_coords X0 X1 X2 Y1 Y2 mx my px py).my = my := rfl
@[simp] lemma basisR_of_coords_px (X0 X1 X2 Y1 Y2 mx my px py : ℝ) :
    (basisR_of_coords X0 X1 X2 Y1 Y2 mx my px py).px = px := rfl
@[simp] lemma basisR_of_coords_py (X0 X1 X2 Y1 Y2 mx my px py : ℝ) :
    (basisR_of_coords X0 X1 X2 Y1 Y2 mx my px py).py = py := rfl

/-- The real adapted basis of one layer, in the coordinates of `basisInitF`. -/
def geomBasis (h : ℝ) (Y : Points 4) (e1 e2 : E) : BasisR :=
  basisR_of_coords
    ⟪flat4 Y 0, e1⟫ ⟪flat4 Y 1, e1⟫ ⟪flat4 Y 2, e1⟫
    ⟪flat4 Y 1, e2⟫ ⟪flat4 Y 2, e2⟫
    (Aisoval h Y / R00 h Y)
    (2 * (⟪flat4 Y 1, e1⟫ * ⟪flat4 Y 1, e2⟫ + ⟪flat4 Y 2, e1⟫ * ⟪flat4 Y 2, e2⟫))
    (pval0 h Y / Real.sqrt (R00 h Y))
    (⟪flat4 Y 1, e2⟫ * lc Y + ⟪flat4 Y 2, e2⟫ * la Y)

end Sphere.Work.M341.Far.Phase

namespace Sphere.Work.M341.Far.Phase
open Sphere Sphere.Tasks
open Sphere.Work.M341.Far.Interval
open Sphere.Proofs.M341FarInterface
open Sphere.Work.M341.Far.PhaseGeom

/-! ## Positivity of the `basisInitF` guards -/

lemma basisInit_guards {xI : PhaseLayI} {BI : BasisI}
    (ha : basisInitF xI = some BI) :
    Interval.D0 / 128 ≤ (bX0 xI).l ∧ Interval.D0 / 128 ≤ (bY1 xI).l := by
  unfold basisInitF at ha
  by_cases h1 : (bX0 xI).l < Interval.D0 / 128
  · rw [if_pos h1] at ha; simp at ha
  rw [if_neg h1] at ha
  by_cases h2 : (bY1 xI).l < Interval.D0 / 128
  · rw [if_pos h2] at ha; simp at ha
  rw [if_neg h2] at ha
  simp at ha
  exact ⟨le_of_not_gt h1, le_of_not_gt h2⟩

lemma sqrt_pos_of_bound {v : ℝ} {l : ℤ} (hl : Interval.D0 / 128 ≤ l)
    (hmem : (l : ℝ) ≤ D0R * Real.sqrt v) : 0 < Real.sqrt v := by
  have hD : (0 : ℤ) < Interval.D0 / 128 := by norm_num [Interval.D0]
  have hlZ : (0 : ℤ) < l := lt_of_lt_of_le hD hl
  have hl' : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hlZ
  have h2 : (0 : ℝ) < Real.sqrt v * D0R := by
    rw [mul_comm]; exact lt_of_lt_of_le hl' hmem
  exact pos_of_mul_pos_left h2 D0_posR.le

lemma sqrt_arg_pos {v : ℝ} {l : ℤ} (hl : Interval.D0 / 128 ≤ l)
    (hmem : (l : ℝ) ≤ D0R * Real.sqrt v) : 0 < v := by
  have hpos := sqrt_pos_of_bound hl hmem
  by_contra h
  push Not at h
  rw [Real.sqrt_eq_zero_of_nonpos h] at hpos
  exact lt_irrefl 0 hpos

/-- `X0 = sqrt R00` is positive and `R00 > 0` under the `basisInitF` guard. -/
lemma R00_pos_of_basisInit {xI : PhaseLayI} {LR : PhaseLayR} {BI : BasisI}
    (ha : basisInitF xI = some BI) (hL : PhaseLayMem xI LR) :
    0 < LR.R00 ∧ 0 < (bX0 xI).l := by
  have hg := basisInit_guards ha
  have hmem := Interval.rt_mem_any (A := xI.R00) hL.R00
  have hle : ((bX0 xI).l : ℝ) ≤ D0R * Real.sqrt LR.R00 := by
    simpa [bX0, Interval.Mem, Interval.D0R] using hmem.1
  exact ⟨sqrt_arg_pos hg.1 hle, lt_of_lt_of_le (by norm_num [Interval.D0] : (0:ℤ) < Interval.D0/128) hg.1⟩

/-- `R11 - R01^2/R00 > 0` under the `basisInitF` guard. -/
lemma R11_sub_pos_of_basisInit {xI : PhaseLayI} {LR : PhaseLayR} {BI : BasisI}
    (ha : basisInitF xI = some BI) (hL : PhaseLayMem xI LR) :
    0 < LR.R11 - LR.R01 ^ 2 / LR.R00 := by
  have hg := basisInit_guards ha
  have hX0pos : 0 < (bX0 xI).l := (R00_pos_of_basisInit ha hL).2
  have hX0mem : Mem (bX0 xI) (Real.sqrt LR.R00) := Interval.rt_mem_any hL.R00
  have hX1mem : Mem (bX1 xI) (LR.R01 / Real.sqrt LR.R00) :=
    Interval.div_mem hL.R01 hX0mem hX0pos
  have hsub : Mem (sub xI.R11 (sq (bX1 xI)))
      (LR.R11 - (LR.R01 / Real.sqrt LR.R00) ^ 2) := by
    have h := Interval.sub_mem hL.R11 (Interval.sq_mem hX1mem)
    simpa [pow_two] using h
  have hY1mem := Interval.rt_mem_any (A := sub xI.R11 (sq (bX1 xI))) hsub
  have hle : ((bY1 xI).l : ℝ) ≤
      D0R * Real.sqrt (LR.R11 - (LR.R01 / Real.sqrt LR.R00) ^ 2) := by
    simpa [bY1, Interval.Mem, Interval.D0R] using hY1mem.1
  have hpos := sqrt_arg_pos hg.2 hle
  have hR00 : 0 < LR.R00 := (R00_pos_of_basisInit ha hL).1
  have heq : LR.R11 - (LR.R01 / Real.sqrt LR.R00) ^ 2 = LR.R11 - LR.R01 ^ 2 / LR.R00 := by
    rw [div_pow, Real.sq_sqrt hR00.le]
  rwa [heq] at hpos

/-- The real adapted-basis coordinates of a layer lie in the intervals computed
by `basisInitF`. -/
theorem geomBasis_mem {xI : PhaseLayI} {h : ℝ} {Y : Points 4} {BI : BasisI} {e1 e2 : E}
    (ha : basisInitF xI = some BI)
    (hL : PhaseLayMem xI (layR_of_Y h Y))
    (hh : ‖center4 Y‖ ^ 2 = h) (hpos : 0 < h) (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3)
    (he1 : ‖e1‖ = 1) (he2 : ‖e2‖ = 1) (he12 : ⟪e1, e2⟫ = 0)
    (hc1 : ⟪center4 Y, e1⟫ = 0) (hc2 : ⟪center4 Y, e2⟫ = 0)
    (hexp : ∀ w : E, ⟪center4 Y, w⟫ = 0 → w = ⟪w, e1⟫ • e1 + ⟪w, e2⟫ • e2)
    (hX0 : ⟪flat4 Y 0, e1⟫ = Real.sqrt (‖flat4 Y 0‖ ^ 2))
    (hY0 : ⟪flat4 Y 0, e2⟫ = 0)
    (hX1 : ⟪flat4 Y 1, e1⟫ = ⟪flat4 Y 0, flat4 Y 1⟫ / Real.sqrt (‖flat4 Y 0‖ ^ 2))
    (hY1 : ⟪flat4 Y 1, e2⟫ = Real.sqrt (‖flat4 Y 1‖ ^ 2 - ⟪flat4 Y 0, flat4 Y 1⟫ ^ 2 / ‖flat4 Y 0‖ ^ 2))
    (hX2 : ⟪flat4 Y 2, e1⟫ = ⟪flat4 Y 0, flat4 Y 2⟫ / Real.sqrt (‖flat4 Y 0‖ ^ 2))
    (hY2 : ⟪flat4 Y 2, e2⟫ = (⟪flat4 Y 1, flat4 Y 2⟫ - ⟪flat4 Y 1, e1⟫ * ⟪flat4 Y 2, e1⟫) / ⟪flat4 Y 1, e2⟫)
    (hY1ne : ⟪flat4 Y 1, e2⟫ ≠ 0) :
    BasisMem BI (geomBasis h Y e1 e2) := by
  have hR00pos : 0 < R00 h Y := by
    have h := (R00_pos_of_basisInit ha hL).1
    simpa [layR_of_Y_R00] using h
  have hRsub : 0 < R11 h Y - R01 h Y ^ 2 / R00 h Y := by
    have h := R11_sub_pos_of_basisInit ha hL
    simpa [layR_of_Y_R11, layR_of_Y_R01, layR_of_Y_R00] using h
  have hw00 : ‖flat4 Y 0‖ ^ 2 = R00 h Y := by
    rw [← real_inner_self_eq_norm_sq]; exact flat4_inner_diag0 Y h hh hpos
  have hw11 : ‖flat4 Y 1‖ ^ 2 = R11 h Y := by
    rw [← real_inner_self_eq_norm_sq]; exact flat4_inner_diag1 Y h hh hpos
  have hw01 : ⟪flat4 Y 0, flat4 Y 1⟫ = R01 h Y := flat4_inner_01 Y h hh hpos hn
  have hw02 : ⟪flat4 Y 0, flat4 Y 2⟫ = R02 h Y := flat4_inner_02 Y h hh hpos hn
  have hw12 : ⟪flat4 Y 1, flat4 Y 2⟫ = R12 h Y := flat4_inner_12 Y h hh hpos hn
  have hX0e : ⟪flat4 Y 0, e1⟫ = Real.sqrt (R00 h Y) := by rw [hX0, hw00]
  have hX1e : ⟪flat4 Y 1, e1⟫ = R01 h Y / Real.sqrt (R00 h Y) := by
    rw [hX1, hw00, hw01]
  have hX2e : ⟪flat4 Y 2, e1⟫ = R02 h Y / Real.sqrt (R00 h Y) := by
    rw [hX2, hw00, hw02]
  have hY1e : ⟪flat4 Y 1, e2⟫ = Real.sqrt (R11 h Y - R01 h Y ^ 2 / R00 h Y) := by
    rw [hY1, hw11, hw01, hw00]
  have hY2e : ⟪flat4 Y 2, e2⟫ =
      (R12 h Y - ⟪flat4 Y 1, e1⟫ * ⟪flat4 Y 2, e1⟫) / ⟪flat4 Y 1, e2⟫ := by
    rw [hY2, hw12]
  have hs : 0 < Real.sqrt (R00 h Y) := Real.sqrt_pos.mpr hR00pos
  have hX0sq : (geomBasis h Y e1 e2).X0 ^ 2 = (layR_of_Y h Y).R00 := by
    simp only [geomBasis, basisR_of_coords_X0, layR_of_Y_R00, hX0e]
    exact Real.sq_sqrt hR00pos.le
  have hX0pos : 0 < (geomBasis h Y e1 e2).X0 := by
    simp only [geomBasis, basisR_of_coords_X0, hX0e]; exact hs
  have hY0eq : (geomBasis h Y e1 e2).Y0 = 0 := rfl
  have hR01 : (layR_of_Y h Y).R01 = (geomBasis h Y e1 e2).X0 * (geomBasis h Y e1 e2).X1 := by
    simp only [geomBasis, basisR_of_coords_X0, basisR_of_coords_X1, layR_of_Y_R01, hX0e, hX1e]
    field_simp [ne_of_gt hs]
  have hR02 : (layR_of_Y h Y).R02 = (geomBasis h Y e1 e2).X0 * (geomBasis h Y e1 e2).X2 := by
    simp only [geomBasis, basisR_of_coords_X0, basisR_of_coords_X2, layR_of_Y_R02, hX0e, hX2e]
    field_simp [ne_of_gt hs]
  have hR11 : (layR_of_Y h Y).R11 =
      (geomBasis h Y e1 e2).X1 ^ 2 + (geomBasis h Y e1 e2).Y1 ^ 2 := by
    simp only [geomBasis, basisR_of_coords_X1, basisR_of_coords_Y1, layR_of_Y_R11, hX1e, hY1e]
    rw [div_pow, Real.sq_sqrt hRsub.le, Real.sq_sqrt hR00pos.le]
    ring
  have hY1nonneg : 0 ≤ (geomBasis h Y e1 e2).Y1 := by
    simp only [geomBasis, basisR_of_coords_Y1, hY1e]; exact Real.sqrt_nonneg _
  have hR12 : (layR_of_Y h Y).R12 =
      (geomBasis h Y e1 e2).X1 * (geomBasis h Y e1 e2).X2 +
        (geomBasis h Y e1 e2).Y1 * (geomBasis h Y e1 e2).Y2 := by
    simp only [geomBasis, basisR_of_coords_X1, basisR_of_coords_X2,
      basisR_of_coords_Y1, basisR_of_coords_Y2, layR_of_Y_R12]
    have hmul : ⟪flat4 Y 1, e2⟫ * ⟪flat4 Y 2, e2⟫ =
        R12 h Y - ⟪flat4 Y 1, e1⟫ * ⟪flat4 Y 2, e1⟫ := by
      rw [hY2, hw12]
      field_simp
    linarith
  have hAiso : (layR_of_Y h Y).Aiso = (layR_of_Y h Y).R00 * (geomBasis h Y e1 e2).mx := by
    simp only [geomBasis, basisR_of_coords_mx, layR_of_Y_Aiso, layR_of_Y_R00]
    field_simp [ne_of_gt hR00pos]
  have hmy : (geomBasis h Y e1 e2).my =
      2 * ((geomBasis h Y e1 e2).X1 * (geomBasis h Y e1 e2).Y1 +
        (geomBasis h Y e1 e2).X2 * (geomBasis h Y e1 e2).Y2) := rfl
  have hp0 : (layR_of_Y h Y).p0 = (geomBasis h Y e1 e2).X0 * (geomBasis h Y e1 e2).px := by
    simp only [geomBasis, basisR_of_coords_X0, basisR_of_coords_px, layR_of_Y_p0, hX0e]
    field_simp [ne_of_gt hs]
  have hpy : (geomBasis h Y e1 e2).py =
      (geomBasis h Y e1 e2).Y1 * (layR_of_Y h Y).c +
        (geomBasis h Y e1 e2).Y2 * (layR_of_Y h Y).a := rfl
  exact basisInitF_sound ha hL hX0sq hX0pos hY0eq hR01 hR02 hR11 hY1nonneg hR12 hAiso hmy hp0 hpy

end Sphere.Work.M341.Far.Phase

namespace Sphere.Work.M341.Far.Phase
open Sphere Sphere.Tasks
open Sphere.Work.M341.Far.Interval
open Sphere.Proofs.M341FarInterface
open Sphere.Work.M341.Far.PhaseGeom

lemma deltaval_eq_R00_sub_R11 (h : ℝ) (Y : Points 4) :
    deltaval h Y = R00 h Y - R11 h Y := by
  simp only [deltaval, R00, R11, lG, lF, lU, lV, lb, lc]
  ring

lemma Aisoval_eq_coord (h : ℝ) (Y : Points 4) :
    Aisoval h Y = R00 h Y * (R00 h Y - R11 h Y - R22 h Y) + 2 * (R01 h Y ^ 2 + R02 h Y ^ 2) := by
  simp only [Aisoval, deltaval_eq_R00_sub_R11]

lemma geomBasis_mx_eq {h : ℝ} {Y : Points 4} {e1 e2 : E}
    (hh : ‖center4 Y‖ ^ 2 = h) (hpos : 0 < h) (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3)
    (he1 : ‖e1‖ = 1) (he2 : ‖e2‖ = 1) (he12 : ⟪e1, e2⟫ = 0)
    (hexp : ∀ w : E, ⟪center4 Y, w⟫ = 0 → w = ⟪w, e1⟫ • e1 + ⟪w, e2⟫ • e2)
    (hY0 : ⟪flat4 Y 0, e2⟫ = 0)
    (hR00pos : 0 < R00 h Y) :
    (geomBasis h Y e1 e2).mx =
      (∑ i : Fin 3, ⟪flat4 Y i, e1⟫ ^ 2) - (∑ i : Fin 3, ⟪flat4 Y i, e2⟫ ^ 2) := by
  have hc := coord_identities (w := flat4 Y) he1 he2 he12
    (fun i => hexp _ (m1_flat4_perp_center Y i hh hpos.ne'))
    hY0
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hc
  have hR00 : ⟪flat4 Y 0, flat4 Y 0⟫ = R00 h Y := flat4_inner_diag0 Y h hh hpos
  have hR11 : ⟪flat4 Y 1, flat4 Y 1⟫ = R11 h Y := flat4_inner_diag1 Y h hh hpos
  have hR22 : ⟪flat4 Y 2, flat4 Y 2⟫ = R22 h Y := flat4_inner_diag2 Y h hh hpos
  have hR01 : ⟪flat4 Y 0, flat4 Y 1⟫ = R01 h Y := flat4_inner_01 Y h hh hpos hn
  have hR02 : ⟪flat4 Y 0, flat4 Y 2⟫ = R02 h Y := flat4_inner_02 Y h hh hpos hn
  simp only [geomBasis, basisR_of_coords_mx, Aisoval_eq_coord]
  have h7 := c7
  simp only [hR00, hR11, hR22, hR01, hR02, Fin.sum_univ_three] at h7
  have e : R00 h Y * (R00 h Y - R11 h Y - R22 h Y) + 2 * (R01 h Y ^ 2 + R02 h Y ^ 2) =
      R00 h Y * ((⟪flat4 Y 0, e1⟫ ^ 2 + ⟪flat4 Y 1, e1⟫ ^ 2 + ⟪flat4 Y 2, e1⟫ ^ 2) -
        (⟪flat4 Y 0, e2⟫ ^ 2 + ⟪flat4 Y 1, e2⟫ ^ 2 + ⟪flat4 Y 2, e2⟫ ^ 2)) := by
    simpa using h7
  rw [e, mul_div_cancel_left₀ _ (ne_of_gt hR00pos)]
  simp only [Fin.sum_univ_three]

lemma geomBasis_my_eq {h : ℝ} {Y : Points 4} {e1 e2 : E}
    (hY0 : ⟪flat4 Y 0, e2⟫ = 0) :
    (geomBasis h Y e1 e2).my =
      2 * (∑ i : Fin 3, ⟪flat4 Y i, e1⟫ * ⟪flat4 Y i, e2⟫) := by
  simp only [geomBasis, basisR_of_coords_my, Fin.sum_univ_three, hY0]
  ring

end Sphere.Work.M341.Far.Phase

namespace Sphere.Work.M341.Far.Phase
open Sphere Sphere.Tasks
open Sphere.Work.M341.Far.Interval
open Sphere.Proofs.M341FarInterface
open Sphere.Work.M341.Far.PhaseGeom

/-- Adapted horizontal coordinates of one layer, as produced by
`adapted_coords_exists`. -/
structure LayerAdapted (Y : Points 4) (e1 e2 : E) : Prop where
  he1 : ‖e1‖ = 1
  he2 : ‖e2‖ = 1
  he12 : ⟪e1, e2⟫ = 0
  hc1 : ⟪center4 Y, e1⟫ = 0
  hc2 : ⟪center4 Y, e2⟫ = 0
  hexp : ∀ w : E, ⟪center4 Y, w⟫ = 0 → w = ⟪w, e1⟫ • e1 + ⟪w, e2⟫ • e2
  hX0 : ⟪flat4 Y 0, e1⟫ = Real.sqrt (‖flat4 Y 0‖ ^ 2)
  hY0 : ⟪flat4 Y 0, e2⟫ = 0
  hX1 : ⟪flat4 Y 1, e1⟫ = ⟪flat4 Y 0, flat4 Y 1⟫ / Real.sqrt (‖flat4 Y 0‖ ^ 2)
  hY1 : ⟪flat4 Y 1, e2⟫ = Real.sqrt (‖flat4 Y 1‖ ^ 2 - ⟪flat4 Y 0, flat4 Y 1⟫ ^ 2 / ‖flat4 Y 0‖ ^ 2)
  hX2 : ⟪flat4 Y 2, e1⟫ = ⟪flat4 Y 0, flat4 Y 2⟫ / Real.sqrt (‖flat4 Y 0‖ ^ 2)
  hY2 : ⟪flat4 Y 2, e2⟫ = (⟪flat4 Y 1, flat4 Y 2⟫ - ⟪flat4 Y 1, e1⟫ * ⟪flat4 Y 2, e1⟫) / ⟪flat4 Y 1, e2⟫
  hY1ne : ⟪flat4 Y 1, e2⟫ ≠ 0

lemma exists_layerAdapted {h : ℝ} {Y : Points 4}
    (hh : ‖center4 Y‖ ^ 2 = h) (hpos : 0 < h)
    (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3)
    (hR00 : 0 < R00 h Y) (hsub : 0 < R11 h Y - R01 h Y ^ 2 / R00 h Y) :
    ∃ e1 e2 : E, LayerAdapted Y e1 e2 := by
  have hc : ‖center4 Y‖ ^ 2 ≠ 0 := by rw [hh]; exact hpos.ne'
  have hw0 : ⟪center4 Y, flat4 Y 0⟫ = 0 := m1_flat4_perp_center Y 0 hh hpos.ne'
  have hw1 : ⟪center4 Y, flat4 Y 1⟫ = 0 := m1_flat4_perp_center Y 1 hh hpos.ne'
  have hw2 : ⟪center4 Y, flat4 Y 2⟫ = 0 := m1_flat4_perp_center Y 2 hh hpos.ne'
  have hx : 0 < ‖flat4 Y 0‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]; rw [flat4_inner_diag0 Y h hh hpos]; exact hR00
  have hy : 0 < ‖flat4 Y 1‖ ^ 2 - ⟪flat4 Y 0, flat4 Y 1⟫ ^ 2 / ‖flat4 Y 0‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (x := flat4 Y 1), flat4_inner_diag1 Y h hh hpos,
      flat4_inner_01 Y h hh hpos hn, ← real_inner_self_eq_norm_sq (x := flat4 Y 0),
      flat4_inner_diag0 Y h hh hpos]
    exact hsub
  obtain ⟨e1, e2, he1, he2, he12, hc1, hc2, hexp, hX0, hY0, hX1, hY1, hX2, hY1ne, hY2⟩ :=
    adapted_coords_exists (center4 Y) (flat4 Y 0) (flat4 Y 1) (flat4 Y 2)
      hc hw0 hw1 hw2 hx hy
  exact ⟨e1, e2, ⟨he1, he2, he12, hc1, hc2, hexp, hX0, hY0, hX1, hY1, hX2, hY2, hY1ne⟩⟩

lemma signs4_surj (σ τ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    ∃ i : Fin 4, signs4 i 0 = σ ∧ signs4 i 1 = τ ∧ signs4 i 2 = σ * τ := by
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
  · exact ⟨0, by norm_num [signs4], by norm_num [signs4], by norm_num [signs4]⟩
  · exact ⟨1, by norm_num [signs4], by norm_num [signs4], by norm_num [signs4]⟩
  · exact ⟨2, by norm_num [signs4], by norm_num [signs4], by norm_num [signs4]⟩
  · exact ⟨3, by norm_num [signs4], by norm_num [signs4], by norm_num [signs4]⟩

/-- Polarization of the horizontal quadratic identity (M340.2). -/
lemma quad_to_bilinear {c : E} {wY wZ : Fin 3 → E}
    (hQ : ∀ v : E, ⟪c, v⟫ = 0 →
      (∑ i, ⟪wY i, v⟫ ^ 2) + (∑ j, ⟪wZ j, v⟫ ^ 2) = 2 * ‖v‖ ^ 2)
    {u v : E} (hu : ⟪c, u⟫ = 0) (hv : ⟪c, v⟫ = 0) :
    (∑ i, ⟪wY i, u⟫ * ⟪wY i, v⟫) + (∑ j, ⟪wZ j, u⟫ * ⟪wZ j, v⟫) = 2 * ⟪u, v⟫ := by
  have huv : ⟪c, u + v⟫ = 0 := by rw [inner_add_right, hu, hv, add_zero]
  have huv' : ⟪c, u - v⟫ = 0 := by rw [inner_sub_right, hu, hv, sub_zero]
  have h1 := hQ (u + v) huv
  have h2 := hQ (u - v) huv'
  have hsumY : (∑ i, ⟪wY i, u + v⟫ ^ 2) - (∑ i, ⟪wY i, u - v⟫ ^ 2)
      = 4 * (∑ i, ⟪wY i, u⟫ * ⟪wY i, v⟫) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_add_right, inner_sub_right]; ring
  have hsumZ : (∑ j, ⟪wZ j, u + v⟫ ^ 2) - (∑ j, ⟪wZ j, u - v⟫ ^ 2)
      = 4 * (∑ j, ⟪wZ j, u⟫ * ⟪wZ j, v⟫) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_add_right, inner_sub_right]; ring
  have hnorm : (2 * ‖u + v‖ ^ 2) - (2 * ‖u - v‖ ^ 2) = 8 * ⟪u, v⟫ := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  linarith


lemma geomBasis_X0_sq {h : ℝ} {Y : Points 4} {e1 e2 : E}
    (hh : ‖center4 Y‖ ^ 2 = h) (hpos : 0 < h)
    (hX0 : ⟪flat4 Y 0, e1⟫ = Real.sqrt (‖flat4 Y 0‖ ^ 2)) :
    (geomBasis h Y e1 e2).X0 ^ 2 = R00 h Y := by
  have hw00 : ‖flat4 Y 0‖ ^ 2 = R00 h Y := by
    rw [← real_inner_self_eq_norm_sq]; exact flat4_inner_diag0 Y h hh hpos
  have hR : 0 ≤ R00 h Y := by rw [← hw00]; exact sq_nonneg _
  simp only [geomBasis, basisR_of_coords_X0, hX0, hw00]
  exact Real.sq_sqrt hR

lemma geomBasis_R01 {h : ℝ} {Y : Points 4} {e1 e2 : E}
    (hh : ‖center4 Y‖ ^ 2 = h) (hpos : 0 < h) (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3)
    (hX0 : ⟪flat4 Y 0, e1⟫ = Real.sqrt (‖flat4 Y 0‖ ^ 2))
    (hX1 : ⟪flat4 Y 1, e1⟫ = ⟪flat4 Y 0, flat4 Y 1⟫ / Real.sqrt (‖flat4 Y 0‖ ^ 2))
    (hR00pos : 0 < R00 h Y) :
    R01 h Y = (geomBasis h Y e1 e2).X0 * (geomBasis h Y e1 e2).X1 := by
  have hw00 : ‖flat4 Y 0‖ ^ 2 = R00 h Y := by
    rw [← real_inner_self_eq_norm_sq]; exact flat4_inner_diag0 Y h hh hpos
  have hw01 : ⟪flat4 Y 0, flat4 Y 1⟫ = R01 h Y := flat4_inner_01 Y h hh hpos hn
  simp only [geomBasis, basisR_of_coords_X0, basisR_of_coords_X1, hX0, hX1, hw00, hw01]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hR00pos)]

lemma geomBasis_R02 {h : ℝ} {Y : Points 4} {e1 e2 : E}
    (hh : ‖center4 Y‖ ^ 2 = h) (hpos : 0 < h) (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3)
    (hX0 : ⟪flat4 Y 0, e1⟫ = Real.sqrt (‖flat4 Y 0‖ ^ 2))
    (hX2 : ⟪flat4 Y 2, e1⟫ = ⟪flat4 Y 0, flat4 Y 2⟫ / Real.sqrt (‖flat4 Y 0‖ ^ 2))
    (hR00pos : 0 < R00 h Y) :
    R02 h Y = (geomBasis h Y e1 e2).X0 * (geomBasis h Y e1 e2).X2 := by
  have hw00 : ‖flat4 Y 0‖ ^ 2 = R00 h Y := by
    rw [← real_inner_self_eq_norm_sq]; exact flat4_inner_diag0 Y h hh hpos
  have hw02 : ⟪flat4 Y 0, flat4 Y 2⟫ = R02 h Y := flat4_inner_02 Y h hh hpos hn
  simp only [geomBasis, basisR_of_coords_X0, basisR_of_coords_X2, hX0, hX2, hw00, hw02]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hR00pos)]

lemma geomBasis_px_eq {h : ℝ} {Y : Points 4} {e1 e2 : E}
    (hh : ‖center4 Y‖ ^ 2 = h) (hpos : 0 < h) (hn : ∀ i : Fin 4, ‖Y i‖ ^ 2 = 3)
    (hX0 : ⟪flat4 Y 0, e1⟫ = Real.sqrt (‖flat4 Y 0‖ ^ 2))
    (hX1 : ⟪flat4 Y 1, e1⟫ = ⟪flat4 Y 0, flat4 Y 1⟫ / Real.sqrt (‖flat4 Y 0‖ ^ 2))
    (hX2 : ⟪flat4 Y 2, e1⟫ = ⟪flat4 Y 0, flat4 Y 2⟫ / Real.sqrt (‖flat4 Y 0‖ ^ 2))
    (hR00pos : 0 < R00 h Y) :
    (geomBasis h Y e1 e2).px = ⟪mixed4 Y, e1⟫ := by
  set BR := geomBasis h Y e1 e2
  have hsq : BR.X0 ^ 2 = R00 h Y := geomBasis_X0_sq hh hpos hX0
  have h01 : R01 h Y = BR.X0 * BR.X1 := geomBasis_R01 hh hpos hn hX0 hX1 hR00pos
  have h02 : R02 h Y = BR.X0 * BR.X2 := geomBasis_R02 hh hpos hn hX0 hX2 hR00pos
  have hw00 : ‖flat4 Y 0‖ ^ 2 = R00 h Y := by
    rw [← real_inner_self_eq_norm_sq]; exact flat4_inner_diag0 Y h hh hpos
  have hBR0 : BR.X0 = Real.sqrt (R00 h Y) := by
    show ⟪flat4 Y 0, e1⟫ = Real.sqrt (R00 h Y)
    rw [hX0, hw00]
  have hBR1 : BR.X1 = ⟪flat4 Y 1, e1⟫ := rfl
  have hBR2 : BR.X2 = ⟪flat4 Y 2, e1⟫ := rfl
  have hX0ne : BR.X0 ≠ 0 := by
    rw [hBR0]; exact ne_of_gt (Real.sqrt_pos.mpr hR00pos)
  have hpc := p0_coord (X0 := BR.X0) (X1 := BR.X1) (X2 := BR.X2)
    (b := lb Y) (c := lc Y) (a := la Y) (U := lU Y) (L := lL Y) (h := h)
    (R00 := R00 h Y) (R01 := R01 h Y) (R02 := R02 h Y)
    hpos.ne' hX0ne (by simp [lL, lb, lc, la, betaSum, Fin.sum_univ_three]) rfl (by simp [R01]) (by simp [R02]; ring) hsq.symm h01 h02
  have hmix : ⟪mixed4 Y, e1⟫ = lb Y * BR.X0 + lc Y * BR.X1 + la Y * BR.X2 := by
    unfold mixed4
    rw [sum_inner]
    simp only [Fin.sum_univ_three, inner_smul_left, conj_trivial, hBR1, hBR2]
    rw [show ⟪flat4 Y 0, e1⟫ = BR.X0 from rfl]
    simp [lb, lc, la]
  rw [hmix]
  have hpx : BR.px = pval0 h Y / Real.sqrt (R00 h Y) := rfl
  rw [hpx]
  have hpc' : pval0 h Y = BR.X0 * (lb Y * BR.X0 + lc Y * BR.X1 + la Y * BR.X2) := hpc
  rw [hpc', hBR0, hBR1, hBR2]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hR00pos)]

lemma geomBasis_py_eq {h : ℝ} {Y : Points 4} {e1 e2 : E}
    (hY0 : ⟪flat4 Y 0, e2⟫ = 0) :
    (geomBasis h Y e1 e2).py = ⟪mixed4 Y, e2⟫ := by
  have hY1e : (geomBasis h Y e1 e2).Y1 = ⟪flat4 Y 1, e2⟫ := rfl
  have hY2e : (geomBasis h Y e1 e2).Y2 = ⟪flat4 Y 2, e2⟫ := rfl
  have hY0e : (geomBasis h Y e1 e2).Y0 = 0 := rfl
  have hmix : ⟪mixed4 Y, e2⟫ = lb Y * (geomBasis h Y e1 e2).Y0 +
      lc Y * (geomBasis h Y e1 e2).Y1 + la Y * (geomBasis h Y e1 e2).Y2 := by
    unfold mixed4
    rw [sum_inner]
    simp only [Fin.sum_univ_three, inner_smul_left, conj_trivial, hY0e, hY1e, hY2e]
    simp [lb, lc, la, beta4, hY0]
  rw [hmix]
  have hpy : (geomBasis h Y e1 e2).py =
      (geomBasis h Y e1 e2).Y1 * lc Y + (geomBasis h Y e1 e2).Y2 * la Y := rfl
  rw [hpy]
  simp [hY0e]
  ring

end Sphere.Work.M341.Far.Phase
