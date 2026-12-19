-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/InitGeometry.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.InterfaceBridge
import SphereWork.M341.Core.InitBaseSound
import SphereWork.M341.Core.Compose

/-!
# M341: geometric initialization of the checker layer invariants

Proves that a feasible 13-vector `z = mkY Y Z h` lying in a box `B` (with
`BoxFarGood`/deficit range) satisfies the minimal initial layer-membership
invariants `LayInitMem0` after `chkOpt` resets the two `L` intervals.
-/

noncomputable section
open Classical
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Work.M341.Far.Init

open Sphere.Tasks
open Sphere.Work.M341.Far.Cert
open Sphere.Work.M341.Far.Cover
open Sphere.Work.M341.Far.Assembly
open Sphere.Work.M341.Far.ChkSound

/-- The real semantic layer attached to the first four-point layer `Y`. -/
def LRx (Y : Points 4) (h : ℝ) : LayR :=
  mkLayR (1 - h) h (aLen Y 0) (aLen Y 1) (aLen Y 2)
    (beta4 Y 0) (beta4 Y 1) (beta4 Y 2)

/-- The real semantic layer attached to the second four-point layer `Z`. -/
def LRy (Z : Points 4) (h : ℝ) : LayR :=
  mkLayR (1 - h) h (aLen Z 0) (aLen Z 1) (aLen Z 2)
    (beta4 Z 0) (beta4 Z 1) (beta4 Z 2)

lemma memC_certCoord_of_realInside {B : Box} {z : Fin 13 → ℝ} {i : Fin 13}
    (h : CertRealInside B z) : MemC (certCoord B i) (z i) := by
  rw [memC_iff]
  have hh := h i
  simpa [Cert.D0] using hh

lemma mkY_apply1_eq (Y Z : Points 4) (h : ℝ) : mkY Y Z h 1 = (LRx Y h).g := by
  simp [mkY, LRx, mkLayR]; ring

lemma mkY_apply2_eq (Y Z : Points 4) (h : ℝ) : mkY Y Z h 2 = (LRx Y h).f := by
  simp [mkY, LRx, mkLayR]; ring

lemma mkY_apply3_eq (Y Z : Points 4) (h : ℝ) : mkY Y Z h 3 = (LRx Y h).W := by
  simp [mkY, LRx, mkLayR]

lemma mkY_apply4_eq (Y Z : Points 4) (h : ℝ) : mkY Y Z h 4 = (LRx Y h).b := by
  simp [mkY, LRx, mkLayR]

lemma mkY_apply5_eq (Y Z : Points 4) (h : ℝ) : mkY Y Z h 5 = (LRx Y h).c := by
  simp [mkY, LRx, mkLayR]

lemma mkY_apply6_eq (Y Z : Points 4) (h : ℝ) : mkY Y Z h 6 = (LRx Y h).a := by
  simp [mkY, LRx, mkLayR]

lemma mkY_apply7_eq (Y Z : Points 4) (h : ℝ) : mkY Y Z h 7 = (LRy Z h).g := by
  simp [mkY, LRy, mkLayR]; ring

lemma mkY_apply8_eq (Y Z : Points 4) (h : ℝ) : mkY Y Z h 8 = (LRy Z h).f := by
  simp [mkY, LRy, mkLayR]; ring

lemma mkY_apply9_eq (Y Z : Points 4) (h : ℝ) : mkY Y Z h 9 = (LRy Z h).W := by
  simp [mkY, LRy, mkLayR]

lemma mkY_apply10_eq (Y Z : Points 4) (h : ℝ) : mkY Y Z h 10 = (LRy Z h).b := by
  simp [mkY, LRy, mkLayR]

lemma mkY_apply11_eq (Y Z : Points 4) (h : ℝ) : mkY Y Z h 11 = (LRy Z h).c := by
  simp [mkY, LRy, mkLayR]

lemma mkY_apply12_eq (Y Z : Points 4) (h : ℝ) : mkY Y Z h 12 = (LRy Z h).a := by
  simp [mkY, LRy, mkLayR]

lemma LRx_L_eq_betaSum (Y : Points 4) (h : ℝ) : (LRx Y h).L = betaSum Y := by
  simp [LRx, mkLayR, betaSum, Fin.sum_univ_three]; ring

lemma LRy_L_eq_betaSum (Z : Points 4) (h : ℝ) : (LRy Z h).L = betaSum Z := by
  simp [LRy, mkLayR, betaSum, Fin.sum_univ_three]; ring

/-- Initial `L`-reset interval membership from the two-layer moment bounds. -/
lemma initL_x_L_memC (hM337 : M337) (hM338 : M338)
    {X : Points 8} {h : ℝ} {Y Z : Points 4}
    (hbest : bestLayers X Y Z h) (hle : betaSum Y ≤ betaSum Z)
    (hd1 : 1 / 20 ≤ 1 - h) (hd2 : 1 - h ≤ 1 / 4)
    {B : Box} {z : Fin 13 → ℝ} (hz : z = mkY Y Z h)
    (hins : CertRealInside B z) :
    MemC ((initL B).x.L) (LRx Y h).L := by
  have hdmem : MemC B.d (1 - h) := by
    have h := memC_certCoord_of_realInside (B := B) (z := z) (i := 0) hins
    rw [hz] at h
    simpa [CertRealInside, certCoord, mkY] using h
  have hHmem : MemC (isub (cI 1) B.d) h := by
    have h1 : MemC (cI 1) (1 : ℝ) := point_memC 1
    have h := isub_memC h1 hdmem
    simpa using h
  have h2d : MemC (imul (cI 2) B.d) (2 * (1 - h)) := by
    have h2 : MemC (cI 2) (2 : ℝ) := point_memC 2
    simpa [mul_comm] using imul_memC h2 hdmem
  set L2 : Cert.I := imul (imul (cI 2) B.d) (isub (cI 1) B.d)
  have hL2 : MemC L2 (2 * (1 - h) * h) := by
    simpa [L2, mul_assoc] using imul_memC h2d hHmem
  have hhalf : MemC (imul half L2) ((1 / 2 : ℝ) * (2 * (1 - h) * h)) := by
    have hh : MemC half (1 / 2 : ℝ) := half_memC
    exact imul_memC hh hL2
  have hhalf' : MemC (imul half L2) ((1 - h) * h) := by
    have heq : (1 / 2 : ℝ) * (2 * (1 - h) * h) = (1 - h) * h := by ring
    rwa [heq] at hhalf
  have hb := Sphere.Proofs.M341FarInterface.two_layer_bounds hM337 hM338 (X := X) (Y := Y) (Z := Z) (h := h)
    hbest hle hd1 hd2
  obtain ⟨hsum, hLYle, hLZge, hLY0, hLZ0⟩ := hb
  have hmem := (memC_iff (imul half L2) ((1 - h) * h)).mp hhalf'
  have hD0 : (0 : ℝ) < 67108864 := by norm_num
  have hxL : (initL B).x.L = ⟨0, (imul half L2).r⟩ := by
    simp [initL, L2]
  rw [hxL, LRx_L_eq_betaSum, memC_iff]
  dsimp only
  constructor
  · norm_num
    nlinarith [hLY0]
  · have hcast := mul_le_mul_of_nonneg_left hLYle hD0.le
    norm_num at hcast ⊢
    linarith [hcast, hmem.2]

/-- Initial `L`-reset interval membership for the second layer. -/
lemma initL_y_L_memC (hM337 : M337) (hM338 : M338)
    {X : Points 8} {h : ℝ} {Y Z : Points 4}
    (hbest : bestLayers X Y Z h) (hle : betaSum Y ≤ betaSum Z)
    (hd1 : 1 / 20 ≤ 1 - h) (hd2 : 1 - h ≤ 1 / 4)
    {B : Box} {z : Fin 13 → ℝ} (hz : z = mkY Y Z h)
    (hins : CertRealInside B z) :
    MemC ((initL B).y.L) (LRy Z h).L := by
  have hdmem : MemC B.d (1 - h) := by
    have h := memC_certCoord_of_realInside (B := B) (z := z) (i := 0) hins
    rw [hz] at h
    simpa [CertRealInside, certCoord, mkY] using h
  have hHmem : MemC (isub (cI 1) B.d) h := by
    have h1 : MemC (cI 1) (1 : ℝ) := point_memC 1
    have h := isub_memC h1 hdmem
    simpa using h
  have h2d : MemC (imul (cI 2) B.d) (2 * (1 - h)) := by
    have h2 : MemC (cI 2) (2 : ℝ) := point_memC 2
    simpa [mul_comm] using imul_memC h2 hdmem
  set L2 : Cert.I := imul (imul (cI 2) B.d) (isub (cI 1) B.d)
  have hL2 : MemC L2 (2 * (1 - h) * h) := by
    simpa [L2, mul_assoc] using imul_memC h2d hHmem
  have hhalf : MemC (imul half L2) ((1 - h) * h) := by
    have hh : MemC half (1 / 2 : ℝ) := half_memC
    have hraw := imul_memC hh hL2
    have heq : (1 / 2 : ℝ) * (2 * (1 - h) * h) = (1 - h) * h := by ring
    rwa [heq] at hraw
  have hb := Sphere.Proofs.M341FarInterface.two_layer_bounds hM337 hM338 (X := X) (Y := Y) (Z := Z) (h := h)
    hbest hle hd1 hd2
  obtain ⟨hsum, hLYle, hLZge, hLY0, hLZ0⟩ := hb
  have hLZup : betaSum Z ≤ 2 * ((1 - h) * h) := by linarith
  have hmemHalf := (memC_iff (imul half L2) ((1 - h) * h)).mp hhalf
  have hmemL2 := (memC_iff L2 (2 * (1 - h) * h)).mp hL2
  have hD0 : (0 : ℝ) < 67108864 := by norm_num
  have hyL : (initL B).y.L = ⟨(imul half L2).l, L2.r⟩ := by
    simp [initL, L2]
  rw [hyL, LRy_L_eq_betaSum, memC_iff]
  dsimp only
  constructor
  · norm_num
    have hc := mul_le_mul_of_nonneg_left hLZge hD0.le
    norm_num at hc ⊢
    linarith [hc, hmemHalf.1]
  · have hc := mul_le_mul_of_nonneg_left hLZup hD0.le
    norm_num at hc ⊢
    linarith [hc, hmemL2.2]



lemma certRealInside_initL (B : Box) (z : Fin 13 → ℝ)
    (h : CertRealInside B z) : CertRealInside (initL B) z := by
  intro i
  exact h i

lemma memC_initL_x_g {B : Box} {z : Fin 13 → ℝ} {Y Z : Points 4} {h : ℝ}
    (hz : z = mkY Y Z h) (hins : CertRealInside B z) :
    MemC (initL B).x.g (LRx Y h).g := by
  have hh := memC_certCoord_of_realInside (B := B) (z := z) (i := 1) hins
  rw [hz, mkY_apply1_eq] at hh
  simpa [certCoord, initL] using hh

lemma memC_initL_x_f {B : Box} {z : Fin 13 → ℝ} {Y Z : Points 4} {h : ℝ}
    (hz : z = mkY Y Z h) (hins : CertRealInside B z) :
    MemC (initL B).x.f (LRx Y h).f := by
  have hh := memC_certCoord_of_realInside (B := B) (z := z) (i := 2) hins
  rw [hz, mkY_apply2_eq] at hh
  simpa [certCoord, initL] using hh

lemma memC_initL_x_W {B : Box} {z : Fin 13 → ℝ} {Y Z : Points 4} {h : ℝ}
    (hz : z = mkY Y Z h) (hins : CertRealInside B z) :
    MemC (initL B).x.W (LRx Y h).W := by
  have hh := memC_certCoord_of_realInside (B := B) (z := z) (i := 3) hins
  rw [hz, mkY_apply3_eq] at hh
  simpa [certCoord, initL] using hh

lemma memC_initL_x_b {B : Box} {z : Fin 13 → ℝ} {Y Z : Points 4} {h : ℝ}
    (hz : z = mkY Y Z h) (hins : CertRealInside B z) :
    MemC (initL B).x.b (LRx Y h).b := by
  have hh := memC_certCoord_of_realInside (B := B) (z := z) (i := 4) hins
  rw [hz, mkY_apply4_eq] at hh
  simpa [certCoord, initL] using hh

lemma memC_initL_x_c {B : Box} {z : Fin 13 → ℝ} {Y Z : Points 4} {h : ℝ}
    (hz : z = mkY Y Z h) (hins : CertRealInside B z) :
    MemC (initL B).x.c (LRx Y h).c := by
  have hh := memC_certCoord_of_realInside (B := B) (z := z) (i := 5) hins
  rw [hz, mkY_apply5_eq] at hh
  simpa [certCoord, initL] using hh

lemma memC_initL_x_a {B : Box} {z : Fin 13 → ℝ} {Y Z : Points 4} {h : ℝ}
    (hz : z = mkY Y Z h) (hins : CertRealInside B z) :
    MemC (initL B).x.a (LRx Y h).a := by
  have hh := memC_certCoord_of_realInside (B := B) (z := z) (i := 6) hins
  rw [hz, mkY_apply6_eq] at hh
  simpa [certCoord, initL] using hh

lemma memC_initL_y_g {B : Box} {z : Fin 13 → ℝ} {Y Z : Points 4} {h : ℝ}
    (hz : z = mkY Y Z h) (hins : CertRealInside B z) :
    MemC (initL B).y.g (LRy Z h).g := by
  have hh := memC_certCoord_of_realInside (B := B) (z := z) (i := 7) hins
  rw [hz, mkY_apply7_eq] at hh
  simpa [certCoord, initL] using hh

lemma memC_initL_y_f {B : Box} {z : Fin 13 → ℝ} {Y Z : Points 4} {h : ℝ}
    (hz : z = mkY Y Z h) (hins : CertRealInside B z) :
    MemC (initL B).y.f (LRy Z h).f := by
  have hh := memC_certCoord_of_realInside (B := B) (z := z) (i := 8) hins
  rw [hz, mkY_apply8_eq] at hh
  simpa [certCoord, initL] using hh

lemma memC_initL_y_W {B : Box} {z : Fin 13 → ℝ} {Y Z : Points 4} {h : ℝ}
    (hz : z = mkY Y Z h) (hins : CertRealInside B z) :
    MemC (initL B).y.W (LRy Z h).W := by
  have hh := memC_certCoord_of_realInside (B := B) (z := z) (i := 9) hins
  rw [hz, mkY_apply9_eq] at hh
  simpa [certCoord, initL] using hh

lemma memC_initL_y_b {B : Box} {z : Fin 13 → ℝ} {Y Z : Points 4} {h : ℝ}
    (hz : z = mkY Y Z h) (hins : CertRealInside B z) :
    MemC (initL B).y.b (LRy Z h).b := by
  have hh := memC_certCoord_of_realInside (B := B) (z := z) (i := 10) hins
  rw [hz, mkY_apply10_eq] at hh
  simpa [certCoord, initL] using hh

lemma memC_initL_y_c {B : Box} {z : Fin 13 → ℝ} {Y Z : Points 4} {h : ℝ}
    (hz : z = mkY Y Z h) (hins : CertRealInside B z) :
    MemC (initL B).y.c (LRy Z h).c := by
  have hh := memC_certCoord_of_realInside (B := B) (z := z) (i := 11) hins
  rw [hz, mkY_apply11_eq] at hh
  simpa [certCoord, initL] using hh

lemma memC_initL_y_a {B : Box} {z : Fin 13 → ℝ} {Y Z : Points 4} {h : ℝ}
    (hz : z = mkY Y Z h) (hins : CertRealInside B z) :
    MemC (initL B).y.a (LRy Z h).a := by
  have hh := memC_certCoord_of_realInside (B := B) (z := z) (i := 12) hins
  rw [hz, mkY_apply12_eq] at hh
  simpa [certCoord, initL] using hh

/-- Minimal initial layer membership for the first layer after the `L` reset. -/
theorem initL_x_mem0 (hM337 : M337) (hM338 : M338)
    {X : Points 8} {h : ℝ} {Y Z : Points 4}
    (hbest : bestLayers X Y Z h) (hle : betaSum Y ≤ betaSum Z)
    (hd1 : 1 / 20 ≤ 1 - h) (hd2 : 1 - h ≤ 1 / 4)
    {B : Box} {z : Fin 13 → ℝ} (hz : z = mkY Y Z h)
    (hins : CertRealInside B z) :
    LayInitMem0 (initL B).x (LRx Y h) :=
  { g := memC_initL_x_g hz hins
    f := memC_initL_x_f hz hins
    b := memC_initL_x_b hz hins
    c := memC_initL_x_c hz hins
    a := memC_initL_x_a hz hins
    W := memC_initL_x_W hz hins
    L := initL_x_L_memC hM337 hM338 hbest hle hd1 hd2 hz hins }

/-- Minimal initial layer membership for the second layer after the `L` reset. -/
theorem initL_y_mem0 (hM337 : M337) (hM338 : M338)
    {X : Points 8} {h : ℝ} {Y Z : Points 4}
    (hbest : bestLayers X Y Z h) (hle : betaSum Y ≤ betaSum Z)
    (hd1 : 1 / 20 ≤ 1 - h) (hd2 : 1 - h ≤ 1 / 4)
    {B : Box} {z : Fin 13 → ℝ} (hz : z = mkY Y Z h)
    (hins : CertRealInside B z) :
    LayInitMem0 (initL B).y (LRy Z h) :=
  { g := memC_initL_y_g hz hins
    f := memC_initL_y_f hz hins
    b := memC_initL_y_b hz hins
    c := memC_initL_y_c hz hins
    a := memC_initL_y_a hz hins
    W := memC_initL_y_W hz hins
    L := initL_y_L_memC hM337 hM338 hbest hle hd1 hd2 hz hins }

end Sphere.Work.M341.Far.Init
