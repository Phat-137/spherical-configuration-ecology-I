-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/PhaseOuterSound.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.PhaseOuter

set_option maxHeartbeats 10000000

namespace Sphere.Work.M341.Far.Phase
open Sphere.Work.M341.Far.Interval

/-! ## Projections from the anonymous membership conjunctions -/

lemma PhaseLayMem.U {LI : PhaseLayI} {LR : PhaseLayR} (h : PhaseLayMem LI LR) : Mem LI.U LR.U := h.1
lemma PhaseLayMem.b {LI : PhaseLayI} {LR : PhaseLayR} (h : PhaseLayMem LI LR) : Mem LI.b LR.b := h.2.1
lemma PhaseLayMem.c {LI : PhaseLayI} {LR : PhaseLayR} (h : PhaseLayMem LI LR) : Mem LI.c LR.c := h.2.2.1
lemma PhaseLayMem.a {LI : PhaseLayI} {LR : PhaseLayR} (h : PhaseLayMem LI LR) : Mem LI.a LR.a := h.2.2.2.1
lemma PhaseLayMem.R00 {LI : PhaseLayI} {LR : PhaseLayR} (h : PhaseLayMem LI LR) : Mem LI.R00 LR.R00 := h.2.2.2.2.1
lemma PhaseLayMem.R01 {LI : PhaseLayI} {LR : PhaseLayR} (h : PhaseLayMem LI LR) : Mem LI.R01 LR.R01 := h.2.2.2.2.2.1
lemma PhaseLayMem.R02 {LI : PhaseLayI} {LR : PhaseLayR} (h : PhaseLayMem LI LR) : Mem LI.R02 LR.R02 := h.2.2.2.2.2.2.1
lemma PhaseLayMem.R11 {LI : PhaseLayI} {LR : PhaseLayR} (h : PhaseLayMem LI LR) : Mem LI.R11 LR.R11 := h.2.2.2.2.2.2.2.1
lemma PhaseLayMem.R12 {LI : PhaseLayI} {LR : PhaseLayR} (h : PhaseLayMem LI LR) : Mem LI.R12 LR.R12 := h.2.2.2.2.2.2.2.2.1
lemma PhaseLayMem.Aiso {LI : PhaseLayI} {LR : PhaseLayR} (h : PhaseLayMem LI LR) : Mem LI.Aiso LR.Aiso := h.2.2.2.2.2.2.2.2.2.1
lemma PhaseLayMem.p0 {LI : PhaseLayI} {LR : PhaseLayR} (h : PhaseLayMem LI LR) : Mem LI.p0 LR.p0 := h.2.2.2.2.2.2.2.2.2.2.1
lemma PhaseLayMem.rv0 {LI : PhaseLayI} {LR : PhaseLayR} (h : PhaseLayMem LI LR) : Mem LI.rv0 LR.rv0 := h.2.2.2.2.2.2.2.2.2.2.2.1
lemma PhaseLayMem.rv1 {LI : PhaseLayI} {LR : PhaseLayR} (h : PhaseLayMem LI LR) : Mem LI.rv1 LR.rv1 := h.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma PhaseLayMem.rv2 {LI : PhaseLayI} {LR : PhaseLayR} (h : PhaseLayMem LI LR) : Mem LI.rv2 LR.rv2 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma PhaseLayMem.A0 {LI : PhaseLayI} {LR : PhaseLayR} (h : PhaseLayMem LI LR) : Mem LI.A0 LR.A0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma PhaseLayMem.A1 {LI : PhaseLayI} {LR : PhaseLayR} (h : PhaseLayMem LI LR) : Mem LI.A1 LR.A1 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma PhaseLayMem.A2 {LI : PhaseLayI} {LR : PhaseLayR} (h : PhaseLayMem LI LR) : Mem LI.A2 LR.A2 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

lemma BasisMem.X0 {BI : BasisI} {BR : BasisR} (h : BasisMem BI BR) : Mem BI.X0 BR.X0 := h.1
lemma BasisMem.X1 {BI : BasisI} {BR : BasisR} (h : BasisMem BI BR) : Mem BI.X1 BR.X1 := h.2.1
lemma BasisMem.X2 {BI : BasisI} {BR : BasisR} (h : BasisMem BI BR) : Mem BI.X2 BR.X2 := h.2.2.1
lemma BasisMem.Y0 {BI : BasisI} {BR : BasisR} (h : BasisMem BI BR) : Mem BI.Y0 BR.Y0 := h.2.2.2.1
lemma BasisMem.Y1 {BI : BasisI} {BR : BasisR} (h : BasisMem BI BR) : Mem BI.Y1 BR.Y1 := h.2.2.2.2.1
lemma BasisMem.Y2 {BI : BasisI} {BR : BasisR} (h : BasisMem BI BR) : Mem BI.Y2 BR.Y2 := h.2.2.2.2.2.1
lemma BasisMem.mx {BI : BasisI} {BR : BasisR} (h : BasisMem BI BR) : Mem BI.mx BR.mx := h.2.2.2.2.2.2.1
lemma BasisMem.my {BI : BasisI} {BR : BasisR} (h : BasisMem BI BR) : Mem BI.my BR.my := h.2.2.2.2.2.2.2.1
lemma BasisMem.px {BI : BasisI} {BR : BasisR} (h : BasisMem BI BR) : Mem BI.px BR.px := h.2.2.2.2.2.2.2.2.1
lemma BasisMem.py {BI : BasisI} {BR : BasisR} (h : BasisMem BI BR) : Mem BI.py BR.py := h.2.2.2.2.2.2.2.2.2

@[simp] lemma layAr_zero (p : PhaseLayR) : layAr p 0 = p.A0 := rfl
@[simp] lemma layAr_one (p : PhaseLayR) : layAr p 1 = p.A1 := rfl
@[simp] lemma layAr_two (p : PhaseLayR) : layAr p 2 = p.A2 := rfl
@[simp] lemma layRvr_zero (p : PhaseLayR) : layRvr p 0 = p.rv0 := rfl
@[simp] lemma layRvr_one (p : PhaseLayR) : layRvr p 1 = p.rv1 := rfl
@[simp] lemma layRvr_two (p : PhaseLayR) : layRvr p 2 = p.rv2 := rfl
@[simp] lemma basisXr_zero (a : BasisR) : basisXr a 0 = a.X0 := rfl
@[simp] lemma basisXr_one (a : BasisR) : basisXr a 1 = a.X1 := rfl
@[simp] lemma basisXr_two (a : BasisR) : basisXr a 2 = a.X2 := rfl
@[simp] lemma basisYr_zero (a : BasisR) : basisYr a 0 = a.Y0 := rfl
@[simp] lemma basisYr_one (a : BasisR) : basisYr a 1 = a.Y1 := rfl
@[simp] lemma basisYr_two (a : BasisR) : basisYr a 2 = a.Y2 := rfl


lemma layA_mem {x : PhaseLayI} {xR : PhaseLayR} (hx : PhaseLayMem x xR) (i : ℕ) :
    Mem (layA x i) (layAr xR i) := by
  match i with
  | 0 => exact hx.A0
  | 1 => exact hx.A1
  | _ + 2 => exact hx.A2

lemma layRv_mem {x : PhaseLayI} {xR : PhaseLayR} (hx : PhaseLayMem x xR) (i : ℕ) :
    Mem (layRv x i) (layRvr xR i) := by
  match i with
  | 0 => exact hx.rv0
  | 1 => exact hx.rv1
  | _ + 2 => exact hx.rv2

noncomputable def ABr (BRx BRy : BasisR) (e : ℤ) (i j : ℕ) : ℝ × ℝ :=
  let A := basisXr BRx i * basisXr BRy j + (e : ℝ) * (basisYr BRx i * basisYr BRy j)
  let B := basisYr BRx i * basisXr BRy j - (e : ℝ) * (basisXr BRx i * basisYr BRy j)
  (A, B)

noncomputable def zval (xR yR : PhaseLayR) (H : ℝ) (i j : ℕ) : ℝ :=
  2 * H - (layAr xR i + layAr yR j) / 2 +
    |(layRvr xR i * layRvr yR j) / H|

noncomputable def zint (x y : PhaseLayI) (H : I) (i j : ℕ) : ℤ :=
  ab (div (mul (layRv x i) (layRv y j)) H)

lemma phaseZ_mem (x y : PhaseLayI) (H : I) (xR yR : PhaseLayR) (Hr : ℝ)
    (hH : Mem H Hr) (hHl : 0 < H.l)
    (hx : PhaseLayMem x xR) (hy : PhaseLayMem y yR) (i j : ℕ) :
    Mem (phaseZ x y H i j) (2 * Hr - (layAr xR i + layAr yR j) / 2 +
      (zint x y H i j : ℝ) / 67108864) := by
  unfold phaseZ zint
  have h2 : Mem (point 2) (2 : ℝ) := by simpa using point_mem 2
  have h2H : Mem (mul (point 2) H) (2 * Hr) := Interval.mul_mem h2 hH
  have hAi : Mem (layA x i) (layAr xR i) := layA_mem hx i
  have hAj : Mem (layA y j) (layAr yR j) := layA_mem hy j
  have hhalf : Mem (mul halfI (add (layA x i) (layA y j)))
      ((1 / 2) * (layAr xR i + layAr yR j)) := by
    have h := Interval.mul_mem halfI_mem (Interval.add_mem hAi hAj)
    convert h using 2 <;> ring
  have hsub : Mem (sub (mul (point 2) H) (mul halfI (add (layA x i) (layA y j))))
      (2 * Hr - (1 / 2) * (layAr xR i + layAr yR j)) := by
    have h := Interval.sub_mem h2H hhalf
    convert h using 2 <;> ring
  have hrv_i : Mem (layRv x i) (layRvr xR i) := layRv_mem hx i
  have hrv_j : Mem (layRv y j) (layRvr yR j) := layRv_mem hy j
  have hprod : Mem (mul (layRv x i) (layRv y j)) (layRvr xR i * layRvr yR j) :=
    Interval.mul_mem hrv_i hrv_j
  have hdiv : Mem (div (mul (layRv x i) (layRv y j)) H)
      ((layRvr xR i * layRvr yR j) / Hr) :=
    Interval.div_mem hprod hH hHl
  have hpt : Mem (pt (ab (div (mul (layRv x i) (layRv y j)) H)))
      ((ab (div (mul (layRv x i) (layRv y j)) H) : ℝ) / 67108864) := by
    apply pt_mem
    field_simp
  have h := Interval.add_mem hsub hpt
  convert h using 2 <;> ring


/-! ## Real branch data and projection-pass soundness -/

structure PhaseBranch (xI yI : PhaseLayI) (HI : I) (BRx BRy : BasisR)
    (xR yR : PhaseLayR) where
  H : ℝ
  hH : Interval.Mem HI H
  hHpos : 0 < H
  hHl : 0 < HI.l
  hx : PhaseLayMem xI xR
  hy : PhaseLayMem yI yR
  e : ℤ
  he : e = 1 ∨ e = -1
  sgn : ℤ
  hsgn : sgn = 1 ∨ sgn = -1
  k : ℤ
  hk : k = 1 ∨ k = -1
  C0 : ℝ
  S0 : ℝ
  C : ℝ
  S : ℝ
  hC0def : C0 = (sgn : ℝ) * (k : ℝ) * C
  hS0def : S0 = (k : ℝ) * S
  hC : 0 ≤ C
  hS : 0 ≤ S
  hCS : C ^ 2 + S ^ 2 = 1
  hX0pos : 0 < BRx.X0
  hX0pos' : 0 < BRy.X0
  hBx : ∀ BI, basisInitF xI = some BI → BasisMem BI BRx
  hBy : ∀ BJ, basisInitF yI = some BJ → BasisMem BJ BRy
  hcr : 0 ≤ 2 * H - (xR.U + yR.U) / 2
  hcm : |C0| ≤ (2 * H - (xR.U + yR.U) / 2 + |xR.b * yR.b / H|) /
      (BRx.X0 * BRy.X0)
  hproj0 : (sgn : ℝ) * (BRx.mx + BRy.mx) * C +
      (BRx.my - (e : ℝ) * BRy.my) * S = 0
  hproj1 : (sgn : ℝ) * (BRx.my + (e : ℝ) * BRy.my) * C +
      (BRy.mx - BRx.mx) * S = 0
  hprojPass : ∀ i j : ℕ, (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) → (i ≠ 0 ∨ j ≠ 0) →
      |(sgn : ℝ) * (ABr BRx BRy e i j).1 * C + (ABr BRx BRy e i j).2 * S| ≤
        2 * H - (layAr xR i + layAr yR j) / 2 +
          |(layRvr xR i * layRvr yR j) / H|
  hrho1 : BRx.px - C0 * BRy.px + (e : ℝ) * S0 * BRy.py = 0
  hrho2 : BRx.py - S0 * BRy.px - (e : ℝ) * C0 * BRy.py = 0
  hmatrix : ∀ i j : ℕ, (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) →
      |(ABr BRx BRy e i j).1 * C0 + (ABr BRx BRy e i j).2 * S0 -
          (layRvr xR i * layRvr yR j) / H| ≤
        2 * H - (layAr xR i + layAr yR j) / 2
  hcross : ∀ ii jj rr tt : ℤ,
      (ii = -1 ∨ ii = 1) → (jj = -1 ∨ jj = 1) →
      (rr = -1 ∨ rr = 1) → (tt = -1 ∨ tt = 1) →
      3 - 4 * ((H + (ii : ℝ) * xR.b + (jj : ℝ) * xR.c + (ii * jj : ℝ) * xR.a) +
          (H + (rr : ℝ) * yR.b + (tt : ℝ) * yR.c + (rr * tt : ℝ) * yR.a)) +
        ((H + (ii : ℝ) * xR.b + (jj : ℝ) * xR.c + (ii * jj : ℝ) * xR.a) *
          (H + (rr : ℝ) * yR.b + (tt : ℝ) * yR.c + (rr * tt : ℝ) * yR.a)) / H ≤
        (((ii : ℝ) * BRx.X0 + (jj : ℝ) * BRx.X1 + (ii * jj : ℝ) * BRx.X2) *
          ((rr : ℝ) * BRy.X0 + (tt : ℝ) * BRy.X1 + (rr * tt : ℝ) * BRy.X2) +
            (e : ℝ) * (((jj : ℝ) * BRx.Y1 + (ii * jj : ℝ) * BRx.Y2) *
              ((tt : ℝ) * BRy.Y1 + (rr * tt : ℝ) * BRy.Y2))) * C0 +
          (((jj : ℝ) * BRx.Y1 + (ii * jj : ℝ) * BRx.Y2) *
            ((rr : ℝ) * BRy.X0 + (tt : ℝ) * BRy.X1 + (rr * tt : ℝ) * BRy.X2) -
            (e : ℝ) * (((ii : ℝ) * BRx.X0 + (jj : ℝ) * BRx.X1 + (ii * jj : ℝ) * BRx.X2) *
              ((tt : ℝ) * BRy.Y1 + (rr * tt : ℝ) * BRy.Y2))) * S0 ∧
        (((ii : ℝ) * BRx.X0 + (jj : ℝ) * BRx.X1 + (ii * jj : ℝ) * BRx.X2) *
          ((rr : ℝ) * BRy.X0 + (tt : ℝ) * BRy.X1 + (rr * tt : ℝ) * BRy.X2) +
            (e : ℝ) * (((jj : ℝ) * BRx.Y1 + (ii * jj : ℝ) * BRx.Y2) *
              ((tt : ℝ) * BRy.Y1 + (rr * tt : ℝ) * BRy.Y2))) * C0 +
          (((jj : ℝ) * BRx.Y1 + (ii * jj : ℝ) * BRx.Y2) *
            ((rr : ℝ) * BRy.X0 + (tt : ℝ) * BRy.X1 + (rr * tt : ℝ) * BRy.X2) -
            (e : ℝ) * (((ii : ℝ) * BRx.X0 + (jj : ℝ) * BRx.X1 + (ii * jj : ℝ) * BRx.X2) *
              ((tt : ℝ) * BRy.Y1 + (rr * tt : ℝ) * BRy.Y2))) * S0 ≤
        1 + ((H + (ii : ℝ) * xR.b + (jj : ℝ) * xR.c + (ii * jj : ℝ) * xR.a) *
          (H + (rr : ℝ) * yR.b + (tt : ℝ) * yR.c + (rr * tt : ℝ) * yR.a)) / H

lemma ab_div_bound {A B H : I} {a b h : ℝ} (ha : Interval.Mem A a) (hb : Interval.Mem B b)
    (hH : Interval.Mem H h) (hHl : 0 < H.l) :
    |a * b / h| ≤ (ab (div (mul A B) H) : ℝ) / 67108864 := by
  have hd := Interval.div_mem (Interval.mul_mem ha hb) hH hHl
  have habs := Interval.abs_le_ab hd
  have hD0 : (0 : ℝ) < 67108864 := by norm_num
  have h1 : |67108864 * (a * b / h)| ≤ (ab (div (mul A B) H) : ℝ) := by
    simpa [Interval.D0R] using habs
  have h2 : |67108864 * (a * b / h)| = 67108864 * |a * b / h| := by
    rw [abs_mul, abs_of_pos hD0]
  rw [h2] at h1
  exact (le_div_iff₀ hD0).mpr (by simpa [mul_comm] using h1)

lemma phaseAB_mem {a b : BasisI} {BRx BRy : BasisR}
    (ha : BasisMem a BRx) (hb : BasisMem b BRy) (e : ℤ) (i j : ℕ) :
    Interval.Mem (phaseAB a b e i j).1 (ABr BRx BRy e i j).1 ∧
    Interval.Mem (phaseAB a b e i j).2 (ABr BRx BRy e i j).2 := by
  unfold phaseAB ABr
  dsimp only
  have hXai : Interval.Mem (basisX a i) (basisXr BRx i) := by
    match i with
    | 0 => exact ha.X0
    | 1 => exact ha.X1
    | _ + 2 => exact ha.X2
  have hXbj : Interval.Mem (basisX b j) (basisXr BRy j) := by
    match j with
    | 0 => exact hb.X0
    | 1 => exact hb.X1
    | _ + 2 => exact hb.X2
  have hYai : Interval.Mem (basisY a i) (basisYr BRx i) := by
    match i with
    | 0 => exact ha.Y0
    | 1 => exact ha.Y1
    | _ + 2 => exact ha.Y2
  have hYbj : Interval.Mem (basisY b j) (basisYr BRy j) := by
    match j with
    | 0 => exact hb.Y0
    | 1 => exact hb.Y1
    | _ + 2 => exact hb.Y2
  have he : Interval.Mem (point e) (e : ℝ) := point_mem e
  have hA : Interval.Mem
      (add (mul (basisX a i) (basisX b j))
        (mul (point e) (mul (basisY a i) (basisY b j))))
      (basisXr BRx i * basisXr BRy j + (e : ℝ) * (basisYr BRx i * basisYr BRy j)) :=
    Interval.add_mem (Interval.mul_mem hXai hXbj)
      (Interval.mul_mem he (Interval.mul_mem hYai hYbj))
  have hB : Interval.Mem
      (sub (mul (basisY a i) (basisX b j))
        (mul (point e) (mul (basisX a i) (basisY b j))))
      (basisYr BRx i * basisXr BRy j - (e : ℝ) * (basisXr BRx i * basisYr BRy j)) :=
    Interval.sub_mem (Interval.mul_mem hYai hXbj)
      (Interval.mul_mem he (Interval.mul_mem hXai hYbj))
  exact ⟨hA, hB⟩

lemma projPair_sound (br : PhaseBranch x y H BRx BRy xR yR)
    (ha : BasisMem BIa BRx) (hb : BasisMem BIb BRy)
    {ij : ℕ × ℕ} (hi : ij.1 = 0 ∨ ij.1 = 1) (hj : ij.2 = 0 ∨ ij.2 = 1)
    (hij : ij.1 ≠ 0 ∨ ij.2 ≠ 0)
    {c s : I} (hc : Interval.Mem c br.C) (hs : Interval.Mem s br.S) :
    ∃ c' s', projPair x y H BIa BIb br.e br.sgn ij c s = some (c', s') ∧
      Interval.Mem c' br.C ∧ Interval.Mem s' br.S := by
  -- unpack br fields
  set C := br.C
  set S := br.S
  have hH := br.hH
  have hHl := br.hHl
  have hHpos := br.hHpos
  -- AB membership
  have hAB := phaseAB_mem ha hb br.e ij.1 ij.2
  -- z membership and bound
  have hZmem := phaseZ_mem x y H xR yR br.H hH hHl br.hx br.hy ij.1 ij.2
  have hZint_eq : zint x y H ij.1 ij.2 = ab (div (mul (layRv x ij.1) (layRv y ij.2)) H) := rfl
  have hrvmem : Interval.Mem (layRv x ij.1) (layRvr xR ij.1) := layRv_mem br.hx ij.1
  have hrvmem' : Interval.Mem (layRv y ij.2) (layRvr yR ij.2) := layRv_mem br.hy ij.2
  have habs := ab_div_bound hrvmem hrvmem' hH hHl
  -- bound on sgn*A*C+B*S
  have hbound := br.hprojPass ij.1 ij.2 hi hj hij
  have hbound' : |(br.sgn : ℝ) * (ABr BRx BRy br.e ij.1 ij.2).1 * C +
      (ABr BRx BRy br.e ij.1 ij.2).2 * S| ≤
      2 * br.H - (layAr xR ij.1 + layAr yR ij.2) / 2 +
        (ab (div (mul (layRv x ij.1) (layRv y ij.2)) H) : ℝ) / 67108864 := by
    have h1 := br.hprojPass ij.1 ij.2 hi hj hij
    have h2 : 2 * br.H - (layAr xR ij.1 + layAr yR ij.2) / 2 +
        |(layRvr xR ij.1 * layRvr yR ij.2) / br.H| ≤
        2 * br.H - (layAr xR ij.1 + layAr yR ij.2) / 2 +
          (ab (div (mul (layRv x ij.1) (layRv y ij.2)) H) : ℝ) / 67108864 := by
      linarith [habs]
    have h := le_trans h1 h2
    simpa [zint, C, S] using h
  have hZreal_nonneg : 0 ≤ 2 * br.H - (layAr xR ij.1 + layAr yR ij.2) / 2 +
      (ab (div (mul (layRv x ij.1) (layRv y ij.2)) H) : ℝ) / 67108864 := by
    have h0 : 0 ≤ |(br.sgn : ℝ) * (ABr BRx BRy br.e ij.1 ij.2).1 * C +
        (ABr BRx BRy br.e ij.1 ij.2).2 * S| := abs_nonneg _
    exact le_trans h0 (by simpa [zint, C, S] using hbound')
  have hzr : (0 : ℤ) ≤ (phaseZ x y H ij.1 ij.2).r := by
    have hmem := hZmem
    -- from Mem zI zreal, D0*zreal ≤ zI.r
    have hup : 67108864 * (2 * br.H - (layAr xR ij.1 + layAr yR ij.2) / 2 +
        (zint x y H ij.1 ij.2 : ℝ) / 67108864) ≤
        ((phaseZ x y H ij.1 ij.2).r : ℝ) := by
      simpa [Interval.Mem, Interval.D0R] using hZmem.2
    have hz0 : 67108864 * (2 * br.H - (layAr xR ij.1 + layAr yR ij.2) / 2 +
        (zint x y H ij.1 ij.2 : ℝ) / 67108864) ≥ 0 := by
      have := mul_nonneg (by norm_num : (0 : ℝ) ≤ 67108864) hZreal_nonneg
      convert this using 2
      rw [hZint_eq]
    have : (0 : ℝ) ≤ ((phaseZ x y H ij.1 ij.2).r : ℝ) := le_trans hz0 hup
    exact_mod_cast this
  have hMemLI : Interval.Mem ⟨-(phaseZ x y H ij.1 ij.2).r,
        (phaseZ x y H ij.1 ij.2).r⟩
      ((br.sgn : ℝ) * (ABr BRx BRy br.e ij.1 ij.2).1 * C +
        (ABr BRx BRy br.e ij.1 ij.2).2 * S) := by
    unfold Interval.Mem
    dsimp only
    have hzmem := hZmem
    have hup : 67108864 * (2 * br.H - (layAr xR ij.1 + layAr yR ij.2) / 2 +
        (zint x y H ij.1 ij.2 : ℝ) / 67108864) ≤
        ((phaseZ x y H ij.1 ij.2).r : ℝ) := by
      simpa [Interval.Mem, Interval.D0R] using hzmem.2
    have hD0pos : (0 : ℝ) < 67108864 := by norm_num
    have hreal_le : |(br.sgn : ℝ) * (ABr BRx BRy br.e ij.1 ij.2).1 * C +
        (ABr BRx BRy br.e ij.1 ij.2).2 * S| ≤
        2 * br.H - (layAr xR ij.1 + layAr yR ij.2) / 2 +
          (zint x y H ij.1 ij.2 : ℝ) / 67108864 := by
      rw [hZint_eq]; exact hbound'
    have habs2 := abs_le.mp hreal_le
    constructor
    · have := mul_le_mul_of_nonneg_left habs2.1 hD0pos.le
      have h1 : 67108864 * (-((br.sgn : ℝ) * (ABr BRx BRy br.e ij.1 ij.2).1 * C +
          (ABr BRx BRy br.e ij.1 ij.2).2 * S)) ≤
          67108864 * (2 * br.H - (layAr xR ij.1 + layAr yR ij.2) / 2 +
            (zint x y H ij.1 ij.2 : ℝ) / 67108864) := by
        nlinarith
      have h2 : 67108864 * (2 * br.H - (layAr xR ij.1 + layAr yR ij.2) / 2 +
            (zint x y H ij.1 ij.2 : ℝ) / 67108864) ≤
          ((phaseZ x y H ij.1 ij.2).r : ℝ) := hup
      have h3 : (67108864 * ((br.sgn : ℝ) * (ABr BRx BRy br.e ij.1 ij.2).1 * C +
          (ABr BRx BRy br.e ij.1 ij.2).2 * S)) ≥
          -((phaseZ x y H ij.1 ij.2).r : ℝ) := by linarith
      simpa [Int.cast_neg] using h3
    · have := mul_le_mul_of_nonneg_left habs2.2 hD0pos.le
      linarith
  -- unfold projPair
  unfold projPair
  dsimp only
  have hznot : ¬ ((phaseZ x y H ij.1 ij.2).r < 0) := by omega
  rw [if_neg hznot]
  have hsgn := br.hsgn
  obtain ⟨c', s', hproj, hc', hs'⟩ :=
    projF_sound (sgn := br.sgn) (AI := (phaseAB BIa BIb br.e ij.1 ij.2).1)
      (BI := (phaseAB BIa BIb br.e ij.1 ij.2).2)
      (LI := ⟨-(phaseZ x y H ij.1 ij.2).r, (phaseZ x y H ij.1 ij.2).r⟩)
      (cI := c) (sI := s)
      (A := (ABr BRx BRy br.e ij.1 ij.2).1)
      (B := (ABr BRx BRy br.e ij.1 ij.2).2)
      (c := C) (s := S) hsgn hAB.1 hAB.2 hMemLI hc hs br.hC br.hS br.hCS
  exact ⟨c', s', hproj, hc', hs'⟩

lemma projPass_sound_list (br : PhaseBranch x y H BRx BRy xR yR)
    (ha : BasisMem BIa BRx) (hb : BasisMem BIb BRy) :
    ∀ (l : List (ℕ × ℕ)) (c s : I),
      Interval.Mem c br.C → Interval.Mem s br.S →
      (∀ i j, (i, j) ∈ l → (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) ∧ (i ≠ 0 ∨ j ≠ 0)) →
      (∀ i j, (i, j) ∈ l → (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) →
        (i ≠ 0 ∨ j ≠ 0) →
        |(br.sgn : ℝ) * (ABr BRx BRy br.e i j).1 * br.C +
          (ABr BRx BRy br.e i j).2 * br.S| ≤
          2 * br.H - (layAr xR i + layAr yR j) / 2 +
            |(layRvr xR i * layRvr yR j) / br.H|) →
      ∃ c' s', projPass x y H BIa BIb br.e br.sgn l c s = some (c', s') ∧
        Interval.Mem c' br.C ∧ Interval.Mem s' br.S := by
  intro l
  induction l with
  | nil =>
      intro c s hc hs _ _
      exact ⟨c, s, rfl, hc, hs⟩
  | cons ij rest ih =>
      intro c s hc hs hallowed hbound
      obtain ⟨hi, hj, hij⟩ := hallowed ij.1 ij.2 (by simp)
      obtain ⟨c1, s1, hpair, hc1, hs1⟩ :=
        projPair_sound br ha hb hi hj hij hc hs
      obtain ⟨c2, s2, hrest, hc2, hs2⟩ :=
        ih c1 s1 hc1 hs1
          (fun i j hmem => hallowed i j (by simp [hmem]))
          (fun i j hmem hi hj hij => hbound i j (by simp [hmem]) hi hj hij)
      refine ⟨c2, s2, ?_, hc2, hs2⟩
      simp only [projPass, hpair]
      exact hrest


/-! ## matrixPass (K-bound) soundness -/

lemma matrixPair_sound (br : PhaseBranch x y H BRx BRy xR yR)
    (ha : BasisMem BIa BRx) (hb : BasisMem BIb BRy)
    {ij : ℕ × ℕ} (hi : ij.1 = 0 ∨ ij.1 = 1) (hj : ij.2 = 0 ∨ ij.2 = 1)
    {cp sp : I} (hcp : Interval.Mem cp br.C0) (hsp : Interval.Mem sp br.S0) :
    matrixPair x y H BIa BIb br.e cp sp ij = true := by
  unfold matrixPair
  dsimp only
  have hAB := phaseAB_mem ha hb br.e ij.1 ij.2
  have hrvmem : Interval.Mem (layRv x ij.1) (layRvr xR ij.1) := layRv_mem br.hx ij.1
  have hrvmem' : Interval.Mem (layRv y ij.2) (layRvr yR ij.2) := layRv_mem br.hy ij.2
  have hKmem : Interval.Mem
      (sub (add (mul (phaseAB BIa BIb br.e ij.1 ij.2).1 cp)
        (mul (phaseAB BIa BIb br.e ij.1 ij.2).2 sp))
        (div (mul (layRv x ij.1) (layRv y ij.2)) H))
      ((ABr BRx BRy br.e ij.1 ij.2).1 * br.C0 +
        (ABr BRx BRy br.e ij.1 ij.2).2 * br.S0 -
        (layRvr xR ij.1 * layRvr yR ij.2) / br.H) :=
    Interval.sub_mem
      (Interval.add_mem (Interval.mul_mem hAB.1 hcp) (Interval.mul_mem hAB.2 hsp))
      (Interval.div_mem (Interval.mul_mem hrvmem hrvmem') br.hH br.hHl)
  have hboundmem : Interval.Mem
      (sub (mul (point 2) H) (mul halfI (add (layA x ij.1) (layA y ij.2))))
      (2 * br.H - (layAr xR ij.1 + layAr yR ij.2) / 2) := by
    have h2 : Interval.Mem (point 2) (2 : ℝ) := by simpa using point_mem 2
    have h := Interval.sub_mem (Interval.mul_mem h2 br.hH)
      (Interval.mul_mem halfI_mem (Interval.add_mem (layA_mem br.hx ij.1) (layA_mem br.hy ij.2)))
    convert h using 2 <;> ring
  have hma := Interval.ma_le_abs hKmem
  have hmat := br.hmatrix ij.1 ij.2 hi hj
  have hD0pos : (0 : ℝ) < 67108864 := by norm_num
  have h1 : (ma (sub (add (mul (phaseAB BIa BIb br.e ij.1 ij.2).1 cp)
        (mul (phaseAB BIa BIb br.e ij.1 ij.2).2 sp))
        (div (mul (layRv x ij.1) (layRv y ij.2)) H)) : ℝ) ≤
      67108864 * |(ABr BRx BRy br.e ij.1 ij.2).1 * br.C0 +
        (ABr BRx BRy br.e ij.1 ij.2).2 * br.S0 -
        (layRvr xR ij.1 * layRvr yR ij.2) / br.H| := by
    have h2 : |67108864 * ((ABr BRx BRy br.e ij.1 ij.2).1 * br.C0 +
        (ABr BRx BRy br.e ij.1 ij.2).2 * br.S0 -
        (layRvr xR ij.1 * layRvr yR ij.2) / br.H)| =
        67108864 * |(ABr BRx BRy br.e ij.1 ij.2).1 * br.C0 +
        (ABr BRx BRy br.e ij.1 ij.2).2 * br.S0 -
        (layRvr xR ij.1 * layRvr yR ij.2) / br.H| := by
      rw [abs_mul, abs_of_pos hD0pos]
    have h3 := hma
    simpa [Interval.D0R, h2] using h3
  have h2 : 67108864 * |(ABr BRx BRy br.e ij.1 ij.2).1 * br.C0 +
        (ABr BRx BRy br.e ij.1 ij.2).2 * br.S0 -
        (layRvr xR ij.1 * layRvr yR ij.2) / br.H| ≤
      67108864 * (2 * br.H - (layAr xR ij.1 + layAr yR ij.2) / 2) := by
    exact mul_le_mul_of_nonneg_left hmat hD0pos.le
  have h3 : 67108864 * (2 * br.H - (layAr xR ij.1 + layAr yR ij.2) / 2) ≤
      ((sub (mul (point 2) H) (mul halfI (add (layA x ij.1) (layA y ij.2)))).r : ℝ) := by
    simpa [Interval.Mem, Interval.D0R] using hboundmem.2
  have hmainR : ((ma (sub (add (mul (phaseAB BIa BIb br.e ij.1 ij.2).1 cp)
        (mul (phaseAB BIa BIb br.e ij.1 ij.2).2 sp))
        (div (mul (layRv x ij.1) (layRv y ij.2)) H)) : ℤ) : ℝ) ≤
      ((sub (mul (point 2) H) (mul halfI (add (layA x ij.1) (layA y ij.2)))).r : ℝ) := by
    linarith
  have hmain : ma (sub (add (mul (phaseAB BIa BIb br.e ij.1 ij.2).1 cp)
        (mul (phaseAB BIa BIb br.e ij.1 ij.2).2 sp))
        (div (mul (layRv x ij.1) (layRv y ij.2)) H)) ≤
      (sub (mul (point 2) H) (mul halfI (add (layA x ij.1) (layA y ij.2)))).r := by
    exact_mod_cast hmainR
  rw [decide_eq_true_eq]
  omega

lemma matrixPass_sound_list (br : PhaseBranch x y H BRx BRy xR yR)
    (ha : BasisMem BIa BRx) (hb : BasisMem BIb BRy) :
    ∀ (l : List (ℕ × ℕ)) (cp sp : I),
      Interval.Mem cp br.C0 → Interval.Mem sp br.S0 →
      (∀ ij ∈ l, (ij.1 = 0 ∨ ij.1 = 1) ∧ (ij.2 = 0 ∨ ij.2 = 1)) →
      matrixPass x y H BIa BIb br.e cp sp l = true := by
  intro l
  induction l with
  | nil => intro cp sp _ _ _; rfl
  | cons ij rest ih =>
      intro cp sp hcp hsp hall
      obtain ⟨hi, hj⟩ := hall ij (by simp)
      have h1 := matrixPair_sound br ha hb hi hj hcp hsp
      have h2 := ih cp sp hcp hsp (fun ij' hmem => hall ij' (by simp [hmem]))
      simp only [matrixPass, h1]
      exact h2

/-! ## rhoZero checks -/

lemma cpI_mem (br : PhaseBranch x y H BRx BRy xR yR)
    {c : I} (hc : Interval.Mem c br.C) :
    Interval.Mem (cpI br.sgn br.k c) br.C0 := by
  unfold cpI
  have hsgn : Interval.Mem (point br.sgn) (br.sgn : ℝ) := point_mem br.sgn
  have hkI : Interval.Mem (point br.k) (br.k : ℝ) := point_mem br.k
  have h := Interval.mul_mem (Interval.mul_mem hsgn hc) hkI
  convert h using 2
  rw [br.hC0def]
  push_cast
  ring

lemma spI_mem (br : PhaseBranch x y H BRx BRy xR yR)
    {s : I} (hs : Interval.Mem s br.S) :
    Interval.Mem (spI br.k s) br.S0 := by
  unfold spI
  have hkI : Interval.Mem (point br.k) (br.k : ℝ) := point_mem br.k
  have h := Interval.mul_mem hkI hs
  convert h using 2
  rw [br.hS0def]

lemma rhoZero1_mem_zero (br : PhaseBranch x y H BRx BRy xR yR)
    (ha : BasisMem BIa BRx) (hb : BasisMem BIb BRy)
    {c s : I} (hc : Interval.Mem c br.C) (hs : Interval.Mem s br.S) :
    Interval.Mem (rhoZero1 BIa BIb br.e br.sgn br.k c s) 0 := by
  unfold rhoZero1
  have hcp := cpI_mem br hc
  have hsp := spI_mem br hs
  have he : Interval.Mem (point br.e) (br.e : ℝ) := point_mem br.e
  have h := Interval.add_mem
    (Interval.sub_mem ha.px (Interval.mul_mem hcp hb.px))
    (Interval.mul_mem (Interval.mul_mem he hsp) hb.py)
  convert h using 2
  simpa [mul_comm, mul_left_comm, mul_assoc] using br.hrho1.symm

lemma rhoZero2_mem_zero (br : PhaseBranch x y H BRx BRy xR yR)
    (ha : BasisMem BIa BRx) (hb : BasisMem BIb BRy)
    {c s : I} (hc : Interval.Mem c br.C) (hs : Interval.Mem s br.S) :
    Interval.Mem (rhoZero2 BIa BIb br.e br.sgn br.k c s) 0 := by
  unfold rhoZero2
  have hcp := cpI_mem br hc
  have hsp := spI_mem br hs
  have he : Interval.Mem (point br.e) (br.e : ℝ) := point_mem br.e
  have h := Interval.sub_mem
    (Interval.sub_mem ha.py (Interval.mul_mem hsp hb.px))
    (Interval.mul_mem (Interval.mul_mem he hcp) hb.py)
  convert h using 2
  simpa [mul_comm, mul_left_comm, mul_assoc] using br.hrho2.symm



/-! ## Cross-vertex helpers and soundness -/

noncomputable def xxr (BR : BasisR) (ii jj : ℤ) : ℝ :=
  (ii : ℝ) * BR.X0 + (jj : ℝ) * BR.X1 + ((ii * jj : ℤ) : ℝ) * BR.X2
noncomputable def yyr (BR : BasisR) (ii jj : ℤ) : ℝ :=
  (jj : ℝ) * BR.Y1 + ((ii * jj : ℤ) : ℝ) * BR.Y2
noncomputable def zr (xR : PhaseLayR) (H : ℝ) (ii jj : ℤ) : ℝ :=
  H + (ii : ℝ) * xR.b + (jj : ℝ) * xR.c + ((ii * jj : ℤ) : ℝ) * xR.a
noncomputable def crossAr (BRx BRy : BasisR) (e : ℤ) (ii jj rr tt : ℤ) : ℝ :=
  xxr BRx ii jj * xxr BRy rr tt + (e : ℝ) * (yyr BRx ii jj * yyr BRy rr tt)
noncomputable def crossBr (BRx BRy : BasisR) (e : ℤ) (ii jj rr tt : ℤ) : ℝ :=
  yyr BRx ii jj * xxr BRy rr tt - (e : ℝ) * (xxr BRx ii jj * yyr BRy rr tt)
noncomputable def crossU1r (xR yR : PhaseLayR) (H : ℝ) (ii jj rr tt : ℤ) : ℝ :=
  1 + (zr xR H ii jj * zr yR H rr tt) / H
noncomputable def crossU2r (xR yR : PhaseLayR) (H : ℝ) (ii jj rr tt : ℤ) : ℝ :=
  4 * (zr xR H ii jj + zr yR H rr tt) - 3 -
    (zr xR H ii jj * zr yR H rr tt) / H

lemma crossXX_mem {a : BasisI} {BR : BasisR} (ha : BasisMem a BR) (ii jj : ℤ) :
    Interval.Mem (crossXX a ii jj) (xxr BR ii jj) := by
  unfold crossXX xxr
  have h1 : Interval.Mem (point ii) (ii : ℝ) := point_mem ii
  have h2 : Interval.Mem (point jj) (jj : ℝ) := point_mem jj
  have h3 : Interval.Mem (point (ii * jj)) ((ii * jj : ℤ) : ℝ) := point_mem (ii * jj)
  have h := Interval.add_mem
    (Interval.add_mem (Interval.mul_mem h1 ha.X0) (Interval.mul_mem h2 ha.X1))
    (Interval.mul_mem h3 ha.X2)
  simpa using h

lemma crossYY_mem {a : BasisI} {BR : BasisR} (ha : BasisMem a BR) (ii jj : ℤ) :
    Interval.Mem (crossYY a ii jj) (yyr BR ii jj) := by
  unfold crossYY yyr
  have h2 : Interval.Mem (point jj) (jj : ℝ) := point_mem jj
  have h3 : Interval.Mem (point (ii * jj)) ((ii * jj : ℤ) : ℝ) := point_mem (ii * jj)
  have h := Interval.add_mem (Interval.mul_mem h2 ha.Y1) (Interval.mul_mem h3 ha.Y2)
  simpa using h

lemma crossZ_mem {x : PhaseLayI} {xR : PhaseLayR} (hx : PhaseLayMem x xR)
    (H : I) (Hr : ℝ) (hH : Interval.Mem H Hr) (ii jj : ℤ) :
    Interval.Mem (crossZ x H ii jj) (zr xR Hr ii jj) := by
  unfold crossZ zr
  have h1 : Interval.Mem (point ii) (ii : ℝ) := point_mem ii
  have h2 : Interval.Mem (point jj) (jj : ℝ) := point_mem jj
  have h3 : Interval.Mem (point (ii * jj)) ((ii * jj : ℤ) : ℝ) := point_mem (ii * jj)
  have h := Interval.add_mem
    (Interval.add_mem (Interval.add_mem hH (Interval.mul_mem h1 hx.b))
      (Interval.mul_mem h2 hx.c))
    (Interval.mul_mem h3 hx.a)
  simpa using h

lemma crossA_mem {x y : PhaseLayI} {xR yR : PhaseLayR}
    {a b : BasisI} {BRx BRy : BasisR}
    (hx : PhaseLayMem x xR) (hy : PhaseLayMem y yR)
    (ha : BasisMem a BRx) (hb : BasisMem b BRy)
    (H : I) (Hr : ℝ) (hH : Interval.Mem H Hr) (e : ℤ) (ii jj rr tt : ℤ) :
    Interval.Mem (crossA x y H a b e ii jj rr tt)
      (crossAr BRx BRy e ii jj rr tt) := by
  unfold crossA crossAr
  have h := Interval.add_mem
    (Interval.mul_mem (crossXX_mem ha ii jj) (crossXX_mem hb rr tt))
    (Interval.mul_mem (point_mem e)
      (Interval.mul_mem (crossYY_mem ha ii jj) (crossYY_mem hb rr tt)))
  simpa using h

lemma crossB_mem {x y : PhaseLayI} {xR yR : PhaseLayR}
    {a b : BasisI} {BRx BRy : BasisR}
    (hx : PhaseLayMem x xR) (hy : PhaseLayMem y yR)
    (ha : BasisMem a BRx) (hb : BasisMem b BRy)
    (H : I) (Hr : ℝ) (hH : Interval.Mem H Hr) (e : ℤ) (ii jj rr tt : ℤ) :
    Interval.Mem (crossB x y H a b e ii jj rr tt)
      (crossBr BRx BRy e ii jj rr tt) := by
  unfold crossB crossBr
  have h := Interval.sub_mem
    (Interval.mul_mem (crossYY_mem ha ii jj) (crossXX_mem hb rr tt))
    (Interval.mul_mem (point_mem e)
      (Interval.mul_mem (crossXX_mem ha ii jj) (crossYY_mem hb rr tt)))
  simpa using h

lemma crossU1_mem {x y : PhaseLayI} {xR yR : PhaseLayR}
    (hx : PhaseLayMem x xR) (hy : PhaseLayMem y yR)
    (H : I) (Hr : ℝ) (hH : Interval.Mem H Hr) (hHl : 0 < H.l) (ii jj rr tt : ℤ) :
    Interval.Mem (crossU1 x y H ii jj rr tt) (crossU1r xR yR Hr ii jj rr tt) := by
  unfold crossU1 crossU1r
  have hz := Interval.mul_mem (crossZ_mem hx H Hr hH ii jj) (crossZ_mem hy H Hr hH rr tt)
  have hd := Interval.div_mem hz hH hHl
  have h1 : Interval.Mem (point 1) (1 : ℝ) := by simpa using point_mem 1
  have h := Interval.add_mem h1 hd
  simpa using h

lemma crossU2_mem {x y : PhaseLayI} {xR yR : PhaseLayR}
    (hx : PhaseLayMem x xR) (hy : PhaseLayMem y yR)
    (H : I) (Hr : ℝ) (hH : Interval.Mem H Hr) (hHl : 0 < H.l) (ii jj rr tt : ℤ) :
    Interval.Mem (crossU2 x y H ii jj rr tt) (crossU2r xR yR Hr ii jj rr tt) := by
  unfold crossU2 crossU2r
  have hz := Interval.mul_mem (crossZ_mem hx H Hr hH ii jj) (crossZ_mem hy H Hr hH rr tt)
  have hd := Interval.div_mem hz hH hHl
  have h4 : Interval.Mem (point 4) (4 : ℝ) := by simpa using point_mem 4
  have h3 : Interval.Mem (point 3) (3 : ℝ) := by simpa using point_mem 3
  have hsum := Interval.add_mem (crossZ_mem hx H Hr hH ii jj) (crossZ_mem hy H Hr hH rr tt)
  have h := Interval.sub_mem (Interval.sub_mem (Interval.mul_mem h4 hsum) h3) hd
  convert h using 2 <;> ring

set_option maxHeartbeats 4000000 in
lemma crossOne_sound (br : PhaseBranch x y H BRx BRy xR yR)
    (ha : BasisMem BIa BRx) (hb : BasisMem BIb BRy)
    {task : ℤ × ℤ × ℤ × ℤ}
    (hii : task.1 = -1 ∨ task.1 = 1) (hjj : task.2.1 = -1 ∨ task.2.1 = 1)
    (hrr : task.2.2.1 = -1 ∨ task.2.2.1 = 1) (htt : task.2.2.2 = -1 ∨ task.2.2.2 = 1)
    {C S : I} (hc : Interval.Mem C br.C) (hs : Interval.Mem S br.S) :
    ∃ C' S', crossOne x y H BIa BIb br.e br.sgn br.k C S task = some (C', S') ∧
      Interval.Mem C' br.C ∧ Interval.Mem S' br.S := by
  rcases task with ⟨ii, jj, rr, tt⟩
  simp only at hii hjj hrr htt
  have hAmem := crossA_mem br.hx br.hy ha hb H br.H br.hH br.e ii jj rr tt
  have hBmem := crossB_mem br.hx br.hy ha hb H br.H br.hH br.e ii jj rr tt
  have hu1mem := crossU1_mem br.hx br.hy H br.H br.hH br.hHl ii jj rr tt
  have hu2mem := crossU2_mem br.hx br.hy H br.H br.hH br.hHl ii jj rr tt
  have hcross := br.hcross ii jj rr tt hii hjj hrr htt
  have hupper : crossAr BRx BRy br.e ii jj rr tt * br.C0 +
      crossBr BRx BRy br.e ii jj rr tt * br.S0 ≤ 1 + zr xR br.H ii jj * zr yR br.H rr tt / br.H := by
    have h := hcross.2
    simpa [crossAr, crossBr, xxr, yyr, zr] using h
  have hlower : 3 - 4 * (zr xR br.H ii jj + zr yR br.H rr tt) +
      zr xR br.H ii jj * zr yR br.H rr tt / br.H ≤
      crossAr BRx BRy br.e ii jj rr tt * br.C0 + crossBr BRx BRy br.e ii jj rr tt * br.S0 := by
    have h := hcross.1
    simpa [crossAr, crossBr, xxr, yyr, zr] using h
  have hineq1 : (((br.sgn * br.k : ℤ) : ℝ) * crossAr BRx BRy br.e ii jj rr tt) * br.C +
      ((br.k : ℤ) : ℝ) * crossBr BRx BRy br.e ii jj rr tt * br.S ≤
      crossU1r xR yR br.H ii jj rr tt := by
    have hu := hupper
    rw [br.hC0def, br.hS0def] at hu
    push_cast at hu ⊢
    unfold crossU1r
    nlinarith [hu]
  obtain ⟨C1, S1, h1eq, hC1, hS1⟩ :=
    applyF_sound (sgn := br.sgn) (k := br.k)
      (AI := crossA x y H BIa BIb br.e ii jj rr tt)
      (BI := crossB x y H BIa BIb br.e ii jj rr tt)
      (UI := crossU1 x y H ii jj rr tt)
      (CI := C) (SI := S)
      (A := crossAr BRx BRy br.e ii jj rr tt)
      (B := crossBr BRx BRy br.e ii jj rr tt)
      (U := crossU1r xR yR br.H ii jj rr tt)
      br.hsgn br.hk hAmem hBmem hu1mem hc hs br.hC br.hS br.hCS hineq1
  have hineq2 : (((br.sgn * br.k : ℤ) : ℝ) * (-crossAr BRx BRy br.e ii jj rr tt)) * br.C +
      ((br.k : ℤ) : ℝ) * (-crossBr BRx BRy br.e ii jj rr tt) * br.S ≤
      crossU2r xR yR br.H ii jj rr tt := by
    have hl := hlower
    rw [br.hC0def, br.hS0def] at hl
    push_cast at hl ⊢
    unfold crossU2r
    nlinarith [hl]
  obtain ⟨C2, S2, h2eq, hC2, hS2⟩ :=
    applyF_sound (sgn := br.sgn) (k := br.k)
      (AI := neg (crossA x y H BIa BIb br.e ii jj rr tt))
      (BI := neg (crossB x y H BIa BIb br.e ii jj rr tt))
      (UI := crossU2 x y H ii jj rr tt)
      (CI := C1) (SI := S1)
      (A := -crossAr BRx BRy br.e ii jj rr tt)
      (B := -crossBr BRx BRy br.e ii jj rr tt)
      (U := crossU2r xR yR br.H ii jj rr tt)
      br.hsgn br.hk (Interval.neg_mem hAmem) (Interval.neg_mem hBmem) hu2mem hC1 hS1
      br.hC br.hS br.hCS hineq2
  refine ⟨C2, S2, ?_, hC2, hS2⟩
  unfold crossOne
  dsimp only
  rw [h1eq]
  dsimp only
  rw [h2eq]

set_option maxHeartbeats 20000000 in
lemma crossPass_sound_list (br : PhaseBranch x y H BRx BRy xR yR)
    (ha : BasisMem BIa BRx) (hb : BasisMem BIb BRy) :
    ∀ (l : List (ℤ × ℤ × ℤ × ℤ)) (C S : I),
      (∀ t ∈ l, (t.1 = -1 ∨ t.1 = 1) ∧ (t.2.1 = -1 ∨ t.2.1 = 1) ∧
        (t.2.2.1 = -1 ∨ t.2.2.1 = 1) ∧ (t.2.2.2 = -1 ∨ t.2.2.2 = 1)) →
      Interval.Mem C br.C → Interval.Mem S br.S →
      ∃ C' S', crossPass x y H BIa BIb br.e br.sgn br.k l C S = some (C', S') ∧
        Interval.Mem C' br.C ∧ Interval.Mem S' br.S := by
  intro l
  induction l with
  | nil => intro C S _ hc hs; exact ⟨C, S, rfl, hc, hs⟩
  | cons task rest ih =>
      intro C S hall hc hs
      obtain ⟨hii, hjj, hrr, htt⟩ := hall task (by simp)
      obtain ⟨C1, S1, h1, hC1, hS1⟩ := crossOne_sound br ha hb hii hjj hrr htt hc hs
      obtain ⟨C2, S2, h2, hC2, hS2⟩ := ih C1 S1 (fun t ht => hall t (by simp [ht])) hC1 hS1
      refine ⟨C2, S2, ?_, hC2, hS2⟩
      change (match crossOne x y H BIa BIb br.e br.sgn br.k C S task with
        | none => none
        | some (C', S') => crossPass x y H BIa BIb br.e br.sgn br.k rest C' S') = some (C2, S2)
      rw [h1]
      exact h2


/-! ## phaseK / branch-list soundness -/

lemma pair4_allowed : ∀ ij ∈ pair4,
    (ij.1 = 0 ∨ ij.1 = 1) ∧ (ij.2 = 0 ∨ ij.2 = 1) := by
  intro ij hmem
  simp [pair4] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> simp

lemma crossTasks_signs : ∀ t ∈ crossTasks,
    (t.1 = -1 ∨ t.1 = 1) ∧ (t.2.1 = -1 ∨ t.2.1 = 1) ∧
      (t.2.2.1 = -1 ∨ t.2.2.1 = 1) ∧ (t.2.2.2 = -1 ∨ t.2.2.2 = 1) := by
  intro t ht
  simp only [crossTasks, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨p, hp, q, hq, rfl⟩ := ht
  simp only [pairSigns, List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;>
  rcases hq with rfl | rfl | rfl | rfl <;> simp

set_option maxHeartbeats 4000000 in
lemma phaseK_sound (br : PhaseBranch x y H BRx BRy xR yR)
    (ha : BasisMem BIa BRx) (hb : BasisMem BIb BRy)
    {c s : I} (hc : Interval.Mem c br.C) (hs : Interval.Mem s br.S) :
    phaseK x y H BIa BIb br.e br.sgn br.k c s = true := by
  have hz1 : (rhoZero1 BIa BIb br.e br.sgn br.k c s).zero = true := by
    have h := zero_mem_containsZero (rhoZero1_mem_zero br ha hb hc hs)
    simpa [Interval.I.zero] using h
  have hz2 : (rhoZero2 BIa BIb br.e br.sgn br.k c s).zero = true := by
    have h := zero_mem_containsZero (rhoZero2_mem_zero br ha hb hc hs)
    simpa [Interval.I.zero] using h
  have hcp := cpI_mem br hc
  have hsp := spI_mem br hs
  have hmat := matrixPass_sound_list br ha hb pair4 (cpI br.sgn br.k c) (spI br.k s)
    hcp hsp pair4_allowed
  obtain ⟨C', S', hcrossEq, _⟩ :=
    crossPass_sound_list br ha hb crossTasks c s crossTasks_signs hc hs
  unfold phaseK
  dsimp only
  simp only [hz1, hz2, Bool.and_self, if_true]
  rw [if_pos hmat]
  simp [hcrossEq]

set_option maxHeartbeats 2000000 in
lemma phaseKs_sound (br : PhaseBranch x y H BRx BRy xR yR)
    (ha : BasisMem BIa BRx) (hb : BasisMem BIb BRy)
    {c s : I} (hc : Interval.Mem c br.C) (hs : Interval.Mem s br.S) :
    phaseKs x y H BIa BIb br.e br.sgn c s signKs = true := by
  have hK := phaseK_sound br ha hb hc hs
  rcases br.hk with hk | hk
  · have hK1 : phaseK x y H BIa BIb br.e br.sgn 1 c s = true := by
      simpa [hk] using hK
    simp [phaseKs, signKs, hK1]
  · have hK1 : phaseK x y H BIa BIb br.e br.sgn (-1) c s = true := by
      simpa [hk] using hK
    simp [phaseKs, signKs, hK1]

set_option maxHeartbeats 8000000 in
lemma phaseSign_sound (br : PhaseBranch x y H BRx BRy xR yR)
    (ha : BasisMem BIa BRx) (hb : BasisMem BIb BRy)
    (cmr : ℤ) (hCcmr : Interval.D0R * br.C ≤ (cmr : ℝ)) :
    phaseSign x y H BIa BIb br.e br.sgn cmr = true := by
  -- c0, s0 membership
  have hc0 : Interval.Mem (raw 0 cmr) br.C := by
    unfold Interval.Mem raw
    dsimp only
    constructor
    · simpa using mul_nonneg Interval.D0_posR.le br.hC
    · exact hCcmr
  have hs0 : Interval.Mem (rt (sub (point 1) (sq (raw 0 cmr)))) br.S :=
    mem_rt_one_sub_sq (cI := raw 0 cmr) hc0 br.hS br.hCS
  -- first projF
  have hA1 : Interval.Mem (add BIa.mx BIb.mx) (BRx.mx + BRy.mx) :=
    Interval.add_mem ha.mx hb.mx
  have hB1 : Interval.Mem (sub BIa.my (mul (point br.e) BIb.my))
      (BRx.my - (br.e : ℝ) * BRy.my) := by
    have h := Interval.sub_mem ha.my (Interval.mul_mem (point_mem br.e) hb.my)
    simpa using h
  have hL1 : Interval.Mem (point 0)
      ((br.sgn : ℝ) * (BRx.mx + BRy.mx) * br.C +
        (BRx.my - (br.e : ℝ) * BRy.my) * br.S) := by
    have h0 : Interval.Mem (point 0) (0 : ℝ) := by simpa using point_mem 0
    have := br.hproj0
    convert h0 using 2
  obtain ⟨c1, s1, hproj1, hc1, hs1⟩ :=
    projF_sound (sgn := br.sgn) (AI := add BIa.mx BIb.mx)
      (BI := sub BIa.my (mul (point br.e) BIb.my)) (LI := point 0)
      (cI := raw 0 cmr) (sI := rt (sub (point 1) (sq (raw 0 cmr))))
      (A := BRx.mx + BRy.mx) (B := BRx.my - (br.e : ℝ) * BRy.my)
      (c := br.C) (s := br.S) br.hsgn hA1 hB1 hL1 hc0 hs0 br.hC br.hS br.hCS
  -- second projF
  have hA2 : Interval.Mem (add BIa.my (mul (point br.e) BIb.my))
      (BRx.my + (br.e : ℝ) * BRy.my) := by
    have h := Interval.add_mem ha.my (Interval.mul_mem (point_mem br.e) hb.my)
    simpa using h
  have hB2 : Interval.Mem (sub BIb.mx BIa.mx) (BRy.mx - BRx.mx) :=
    Interval.sub_mem hb.mx ha.mx
  have hL2 : Interval.Mem (point 0)
      ((br.sgn : ℝ) * (BRx.my + (br.e : ℝ) * BRy.my) * br.C +
        (BRy.mx - BRx.mx) * br.S) := by
    have h0 : Interval.Mem (point 0) (0 : ℝ) := by simpa using point_mem 0
    have := br.hproj1
    convert h0 using 2
  obtain ⟨c2, s2, hproj2, hc2, hs2⟩ :=
    projF_sound (sgn := br.sgn) (AI := add BIa.my (mul (point br.e) BIb.my))
      (BI := sub BIb.mx BIa.mx) (LI := point 0) (cI := c1) (sI := s1)
      (A := BRx.my + (br.e : ℝ) * BRy.my) (B := BRy.mx - BRx.mx)
      (c := br.C) (s := br.S) br.hsgn hA2 hB2 hL2 hc1 hs1 br.hC br.hS br.hCS
  -- projPass on pair3
  have hpair3_allowed : ∀ i j, (i, j) ∈ pair3 →
      (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) ∧ (i ≠ 0 ∨ j ≠ 0) := by
    intro i j hmem
    simp [pair3] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hpair3_bound : ∀ i j, (i, j) ∈ pair3 → (i = 0 ∨ i = 1) →
      (j = 0 ∨ j = 1) → (i ≠ 0 ∨ j ≠ 0) →
      |(br.sgn : ℝ) * (ABr BRx BRy br.e i j).1 * br.C +
          (ABr BRx BRy br.e i j).2 * br.S| ≤
        2 * br.H - (layAr xR i + layAr yR j) / 2 +
          |(layRvr xR i * layRvr yR j) / br.H| := by
    intro i j _ hi hj hij
    exact br.hprojPass i j hi hj hij
  obtain ⟨c3, s3, hpass, hc3, hs3⟩ :=
    projPass_sound_list br ha hb pair3 c2 s2 hc2 hs2 hpair3_allowed hpair3_bound
  have hKs := phaseKs_sound br ha hb hc3 hs3
  unfold phaseSign
  dsimp only
  rw [hproj1]
  dsimp only
  rw [hproj2]
  dsimp only
  rw [hpass]
  exact hKs

lemma phaseSigns_sound (br : PhaseBranch x y H BRx BRy xR yR)
    (ha : BasisMem BIa BRx) (hb : BasisMem BIb BRy)
    (cmr : ℤ) (hCcmr : Interval.D0R * br.C ≤ (cmr : ℝ)) :
    phaseSigns x y H BIa BIb br.e cmr signSs = true := by
  rcases br.hsgn with hs | hs
  · have hpos : phaseSign x y H BIa BIb br.e 1 cmr = true := by
      simpa [hs] using phaseSign_sound br ha hb cmr hCcmr
    by_cases hneg : phaseSign x y H BIa BIb br.e (-1) cmr
    · simp [phaseSigns, signSs, hneg]
    · simp [phaseSigns, signSs, hneg, hpos]
  · have hneg : phaseSign x y H BIa BIb br.e (-1) cmr = true := by
      simpa [hs] using phaseSign_sound br ha hb cmr hCcmr
    simp [phaseSigns, signSs, hneg]

lemma phaseEs_sound (br : PhaseBranch x y H BRx BRy xR yR)
    (ha : BasisMem BIa BRx) (hb : BasisMem BIb BRy)
    (cmr : ℤ) (hCcmr : Interval.D0R * br.C ≤ (cmr : ℝ)) :
    phaseEs x y H BIa BIb cmr signEs = true := by
  have hsigns := phaseSigns_sound br ha hb cmr hCcmr
  rcases br.he with he | he
  · have h1 : phaseSigns x y H BIa BIb 1 cmr signSs = true := by
      simpa [he] using hsigns
    simp [phaseEs, signEs, h1]
  · have h1 : phaseSigns x y H BIa BIb (-1) cmr signSs = true := by
      simpa [he] using hsigns
    by_cases hp : phaseSigns x y H BIa BIb 1 cmr signSs
    · simp [phaseEs, signEs, hp]
    · simp [phaseEs, signEs, hp, h1]

end Sphere.Work.M341.Far.Phase
