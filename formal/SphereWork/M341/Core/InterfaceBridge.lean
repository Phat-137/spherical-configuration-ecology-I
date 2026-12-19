-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/InterfaceBridge.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.Assembly
import SphereWork.M341.Core.InterfaceD1

/-!
# M341: root-box initial-value bridge

Uses the M341 root-box interface (`Sphere.Proofs.M341FarInterface`, direction d1)
to discharge the `CrudeInit` hypothesis of `Assembly.lean`.
-/

noncomputable section
open Classical
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Work.M341.Far.Assembly

open Sphere.Tasks
open Sphere.Work.M341.Far.Cover

lemma mkY_eq_interface (Y Z : Points 4) (h : ℝ) :
    Sphere.Work.M341.Far.Assembly.mkY Y Z h =
      Sphere.Proofs.M341FarInterface.mkY Y Z h := by
  funext i
  fin_cases i <;>
    simp [Sphere.Work.M341.Far.Assembly.mkY, Sphere.Proofs.M341FarInterface.mkY,
      Sphere.Proofs.M341FarInterface.lG, Sphere.Proofs.M341FarInterface.lF,
      Sphere.Proofs.M341FarInterface.lU, Sphere.Proofs.M341FarInterface.lV,
      Sphere.Proofs.M341FarInterface.lW, Sphere.Proofs.M341FarInterface.lb,
      Sphere.Proofs.M341FarInterface.lc, Sphere.Proofs.M341FarInterface.la] <;>
    try ring

lemma certD0_eq_interface : Cert.D0 = Sphere.Proofs.M341FarInterface.D0 := by
  norm_num [Sphere.Work.M341.Far.Cert.D0, Sphere.Proofs.M341FarInterface.D0]

lemma crudeBounds_eq_interface (y : Fin 13 → ℝ) :
    Sphere.Work.M341.Far.Cover.CrudeBounds y ↔
      Sphere.Proofs.M341FarInterface.CrudeBounds y := by
  unfold Sphere.Work.M341.Far.Cover.CrudeBounds Sphere.Proofs.M341FarInterface.CrudeBounds
  constructor <;> intro h i hi
  · have hh := h i hi
    fin_cases i <;>
      simpa [Sphere.Work.M341.Far.Cover.crudeI, Sphere.Proofs.M341FarInterface.crudeCoord,
        Sphere.Work.M341.Far.Cert.D0, Sphere.Proofs.M341FarInterface.D0] using hh
  · have hh := h i hi
    fin_cases i <;>
      simpa [Sphere.Work.M341.Far.Cover.crudeI, Sphere.Proofs.M341FarInterface.crudeCoord,
        Sphere.Work.M341.Far.Cert.D0, Sphere.Proofs.M341FarInterface.D0] using hh

/-- The `CrudeInit` contract of `Assembly.lean` follows from M337 and the
root-box interface lemmas of direction d1. -/
theorem crudeInit_of_M337 (hM337 : M337) : CrudeInit := by
  intro X h Y Z hcap hbh hbest hle hd0 hd1
  have hboxes := Sphere.Proofs.M341FarInterface.scaledBox_of_layerInit
    (X := X) (Y := Y) (Z := Z) (h := h) hM337 hbest hd0 hd1
  have hcr := Sphere.Proofs.M341FarInterface.crudeBounds_mkY hboxes.1 hboxes.2
  rw [crudeBounds_eq_interface, mkY_eq_interface]
  exact hcr

/-- Conditional `M341` with the initial-value interface discharged from M337. -/
theorem verifiedM341_of_chkSound_and_cert'
    (hM336 : M336) (hM337 : M337) (hM338 : M338)
    (hM339 : M339) (hM340 : M340)
    (hchk : ChkSound FeasibleY)
    (certs : Fin 20 → Sphere.Work.M341.Far.Cert.CTree) (hcert : CertOK certs) :
    M341 :=
  verifiedM341_of_contract hM336 hM337 hM338 hM339 hM340
    (crudeInit_of_M337 hM337) hchk certs hcert

end Sphere.Work.M341.Far.Assembly
