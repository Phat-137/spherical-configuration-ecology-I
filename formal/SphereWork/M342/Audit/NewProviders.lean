import SphereWork.M342.Canon.InitRel
import SphereWork.M342.Canon.InterfaceBridge
import SphereWork.M342.Audit.Defs
import SphereWork.M342.Audit.InterfaceNear
import SphereWork.M342.Audit.GeomInvNear

/-!
# M342 near geometry providers

Discharges `PairGeomInvNear` and `InitRelNear` by reusing the canonical
M337/M338/M340 geometry lemmas with the lower bound weakened from `1/20` to
`1/100` (upper bound `d ≤ 1/4` unchanged), plus the near crude-bounds provider
needed for the four-root coverage assembly.
-/

noncomputable section
open Classical
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Work.M342.Audit

open Sphere.Tasks
open Sphere.Work.M341
open Sphere.Work.M341.Cert
open Sphere.Work.M341.Cover
open Sphere.Work.M341.Assembly
open Sphere.Work.M341.ChkSound
open Sphere.Work.M341.Init

/-- `Assembly.mkY = NearInterface.mkY` (both use the same 13-coordinate order). -/
lemma mkY_eq_interface_near (Y Z : Points 4) (h : ℝ) :
    Sphere.Work.M341.Assembly.mkY Y Z h = NearInterface.mkY Y Z h := by
  funext i
  fin_cases i <;>
    simp [Sphere.Work.M341.Assembly.mkY, NearInterface.mkY,
      NearInterface.lG, NearInterface.lF, NearInterface.lU, NearInterface.lV,
      NearInterface.lW, NearInterface.lb, NearInterface.lc, NearInterface.la] <;>
    try ring

lemma certD0_eq_interface_near : Cert.D0 = NearInterface.D0 := by
  norm_num [Sphere.Work.M341.Cert.D0, NearInterface.D0]

lemma crudeBounds_eq_interface_near (y : Fin 13 → ℝ) :
    Sphere.Work.M341.Cover.CrudeBounds y ↔ NearInterface.CrudeBounds y := by
  unfold Sphere.Work.M341.Cover.CrudeBounds NearInterface.CrudeBounds
  constructor <;> intro h i hi
  · have hh := h i hi
    fin_cases i <;>
      simpa [Sphere.Work.M341.Cover.crudeI, NearInterface.crudeCoord,
        Sphere.Work.M341.Cert.D0, NearInterface.D0] using hh
  · have hh := h i hi
    fin_cases i <;>
      simpa [Sphere.Work.M341.Cover.crudeI, NearInterface.crudeCoord,
        Sphere.Work.M341.Cert.D0, NearInterface.D0] using hh

/-- Near crude bounds (`d ∈ [1/100,1/20]`) for the canonical `mkY` vector. -/
theorem crude_bounds_near (hM337 : M337)
    {X : Points 8} {h : ℝ} {Y Z : Points 4}
    (hbest : bestLayers X Y Z h)
    (hd1 : 1 / 100 ≤ 1 - h) (hd2 : 1 - h ≤ 1 / 20) :
    Sphere.Work.M341.Cover.CrudeBounds (Sphere.Work.M341.Assembly.mkY Y Z h) := by
  have hd2' : 1 - h ≤ 1 / 4 := by linarith
  have hboxes := NearInterface.scaledBox_of_layerInit
    (X := X) (Y := Y) (Z := Z) (h := h) hM337 hbest hd1 hd2'
  have hcr := NearInterface.crudeBounds_mkY hboxes.1 hboxes.2
  have hcr' : NearInterface.CrudeBounds (Sphere.Work.M341.Assembly.mkY Y Z h) := by
    rwa [mkY_eq_interface_near]
  exact (crudeBounds_eq_interface_near _).mpr hcr'

/-- Near-domain pair geometry provider (canonical `PairGeomInv`). -/
theorem pairGeomInv_near (hM337 : M337) (hM338 : M338) (hM340 : M340) :
    PairGeomInvNear hM337 hM338 hM340 := by
  intro X h Y Z hbest hle hd1 hd2
  have hd2le : 1 - h ≤ 1 / 4 := by linarith
  have h := NearGeom.pairGeomInv_of_bestLayers hM337 hM338 hM340 hbest hle hd1 hd2le
  simpa [NearInterface.lU, NearInterface.lV, NearInterface.lW,
    NearInterface.lb, NearInterface.lc, NearInterface.la] using h

/-! ## Near initialization (`initL` relation) -/

lemma initL_x_L_memC_near (hM337 : M337) (hM338 : M338)
    {X : Points 8} {h : ℝ} {Y Z : Points 4}
    (hbest : bestLayers X Y Z h) (hle : betaSum Y ≤ betaSum Z)
    (hd1 : 1 / 100 ≤ 1 - h) (hd2 : 1 - h ≤ 1 / 4)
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
  have hb := NearInterface.two_layer_bounds hM337 hM338 (X := X) (Y := Y) (Z := Z) (h := h)
    hbest hle hd1 hd2
  obtain ⟨hsum, hLYle, hLZge, hLY0, hLZ0⟩ := hb
  have hmem := (memC_iff (imul half L2) ((1 - h) * h)).mp hhalf'
  have hD0 : (0 : ℝ) < 67108864 := by norm_num
  have hxL : (initL B).x.L = ⟨0, (imul half L2).r⟩ := by
    simp [initL, L2]
  rw [hxL, LRx_L_eq_betaSum, memC_iff]
  dsimp only
  constructor
  · exact mul_nonneg (by norm_num) hLY0
  · have hcast : (67108864 : ℝ) * betaSum Y ≤ 67108864 * ((1 - h) * h) :=
      mul_le_mul_of_nonneg_left hLYle (by norm_num)
    exact le_trans hcast hmem.2

lemma initL_y_L_memC_near (hM337 : M337) (hM338 : M338)
    {X : Points 8} {h : ℝ} {Y Z : Points 4}
    (hbest : bestLayers X Y Z h) (hle : betaSum Y ≤ betaSum Z)
    (hd1 : 1 / 100 ≤ 1 - h) (hd2 : 1 - h ≤ 1 / 4)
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
  have hb := NearInterface.two_layer_bounds hM337 hM338 (X := X) (Y := Y) (Z := Z) (h := h)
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
  · exact le_trans hmemHalf.1 (mul_le_mul_of_nonneg_left hLZge (by norm_num))
  · have hc : (67108864 : ℝ) * betaSum Z ≤ 67108864 * (2 * ((1 - h) * h)) :=
      mul_le_mul_of_nonneg_left hLZup (by norm_num)
    refine le_trans hc ?_
    simpa [mul_assoc] using hmemL2.2

theorem initL_x_mem0_near (hM337 : M337) (hM338 : M338)
    {X : Points 8} {h : ℝ} {Y Z : Points 4}
    (hbest : bestLayers X Y Z h) (hle : betaSum Y ≤ betaSum Z)
    (hd1 : 1 / 100 ≤ 1 - h) (hd2 : 1 - h ≤ 1 / 4)
    {B : Box} {z : Fin 13 → ℝ} (hz : z = mkY Y Z h)
    (hins : CertRealInside B z) :
    LayInitMem0 (initL B).x (LRx Y h) :=
  { g := memC_initL_x_g hz hins
    f := memC_initL_x_f hz hins
    b := memC_initL_x_b hz hins
    c := memC_initL_x_c hz hins
    a := memC_initL_x_a hz hins
    W := memC_initL_x_W hz hins
    L := initL_x_L_memC_near hM337 hM338 hbest hle hd1 hd2 hz hins }

theorem initL_y_mem0_near (hM337 : M337) (hM338 : M338)
    {X : Points 8} {h : ℝ} {Y Z : Points 4}
    (hbest : bestLayers X Y Z h) (hle : betaSum Y ≤ betaSum Z)
    (hd1 : 1 / 100 ≤ 1 - h) (hd2 : 1 - h ≤ 1 / 4)
    {B : Box} {z : Fin 13 → ℝ} (hz : z = mkY Y Z h)
    (hins : CertRealInside B z) :
    LayInitMem0 (initL B).y (LRy Z h) :=
  { g := memC_initL_y_g hz hins
    f := memC_initL_y_f hz hins
    b := memC_initL_y_b hz hins
    c := memC_initL_y_c hz hins
    a := memC_initL_y_a hz hins
    W := memC_initL_y_W hz hins
    L := initL_y_L_memC_near hM337 hM338 hbest hle hd1 hd2 hz hins }

theorem initRel_near (hM337 : M337) (hM338 : M338) :
    InitRelNear hM337 hM338 := by
  intro v z hgood hfeas hins
  obtain ⟨⟨X, h, Y, Z, hcap, hbh, hbest, hle, hz⟩, hd0, hd1⟩ := hfeas
  have hz0 : z 0 = 1 - h := by rw [hz]; rfl
  have hd1' : 1 / 100 ≤ 1 - h := by rw [← hz0]; exact hd0
  have hd2' : 1 - h ≤ 1 / 20 := by rw [← hz0]; exact hd1
  have hd2le : 1 - h ≤ 1 / 4 := by linarith
  have hdmem : MemC (initL v).d (1 - h) := by
    have hh := memC_certCoord_of_realInside (B := v) (z := z) (i := 0) hins
    rw [hz] at hh
    simpa [certCoord, initL, mkY] using hh
  refine ⟨X, h, Y, Z, hcap, hbh, hbest, hle, hz, hdmem, ?_, ?_⟩
  · exact initL_x_mem0_near hM337 hM338 hbest hle hd1' hd2le hz hins
  · exact initL_y_mem0_near hM337 hM338 hbest hle hd1' hd2le hz hins

end Sphere.Work.M342.Audit
