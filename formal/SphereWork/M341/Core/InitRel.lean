-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/InitRel.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.InitGeometry
import SphereWork.M341.Core.GuardedAssembly

/-!
# M341: concrete initial checker relation

Defines the canonical semantic relation `BoxRel B z` between the executable
box `B` and a feasible 13-vector `z`, and proves the `hinit` obligation of
`GuardedAssembly.verifiedM341_of_stages_guarded`.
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

/-- Concrete semantic relation between a checker box and a feasible real
13-vector: `z = mkY Y Z h`, the deficit membership, and the minimal initial
layer memberships for both layers (with `LRx`, `LRy` determined by `Y,Z,h`). -/
def BoxRel (B : Box) (z : Fin 13 → ℝ) : Prop :=
  ∃ (X : Points 8) (h : ℝ) (Y Z : Points 4),
    capped8 X ∧ bestHeight X h ∧ bestLayers X Y Z h ∧ betaSum Y ≤ betaSum Z ∧
      z = mkY Y Z h ∧
      MemC B.d (1 - h) ∧
      LayInitMem0 B.x (LRx Y h) ∧
      LayInitMem0 B.y (LRy Z h)

/-- Initialization obligation: any feasible ranged vector inside `v` satisfies
`BoxRel` after `chkOpt`'s `L` reset. -/
theorem boxRel_initL (hM337 : M337) (hM338 : M338)
    (v : Box) (z : Fin 13 → ℝ) (hgood : BoxFarGood v)
    (hfeas : FeasibleYR z) (hins : CertRealInside v z) :
    BoxRel (initL v) z := by
  obtain ⟨⟨X, h, Y, Z, hcap, hbh, hbest, hle, hz⟩, hd0, hd1⟩ := hfeas
  have hz0 : z 0 = 1 - h := by rw [hz]; rfl
  have hd1' : 1 / 20 ≤ 1 - h := by rw [← hz0]; exact hd0
  have hd2' : 1 - h ≤ 1 / 4 := by rw [← hz0]; exact hd1
  have hdmem : MemC (initL v).d (1 - h) := by
    have hh := memC_certCoord_of_realInside (B := v) (z := z) (i := 0) hins
    rw [hz] at hh
    simpa [certCoord, initL, mkY] using hh
  refine ⟨X, h, Y, Z, hcap, hbh, hbest, hle, hz, hdmem, ?_, ?_⟩
  · exact initL_x_mem0 hM337 hM338 hbest hle hd1' hd2' hz hins
  · exact initL_y_mem0 hM337 hM338 hbest hle hd1' hd2' hz hins



/-- Final guarded composition with the concrete `BoxRel` initial relation
already discharged from M337/M338. -/
theorem verifiedM341_of_BoxRel_stages
    (hM336 : M336) (hM337 : M337) (hM338 : M338)
    (hM339 : M339) (hM340 : M340)
    (hstepNone : ∀ (d H L2 : I) (b : Box) (z : Fin 13 → ℝ),
      d = b.d → H = isub (cI 1) d → L2 = imul (imul (cI 2) d) H →
      BoxFarGood b → FeasibleYR z → BoxRel b z → chkRound d H L2 b = none → False)
    (hstepSome : ∀ (d H L2 : I) (b b' : Box) (z : Fin 13 → ℝ),
      d = b.d → H = isub (cI 1) d → L2 = imul (imul (cI 2) d) H →
      BoxFarGood b → FeasibleYR z → BoxRel b z → chkRound d H L2 b = some b' →
        BoxFarGood b' ∧ BoxRel b' z)
    (hfinalNone : ∀ (d H : I) (b : Box) (z : Fin 13 → ℝ),
      d = b.d → H = isub (cI 1) d →
      BoxFarGood b → FeasibleYR z → BoxRel b z → chkFinal d H b = none → False)
    (certs : Fin 20 → CTree) (hcert : CertOKAt certs) :
    M341 :=
  verifiedM341_of_stages_guarded hM336 hM337 hM338 hM339 hM340 BoxRel
    (boxRel_initL hM337 hM338) hstepNone hstepSome hfinalNone certs hcert

end Sphere.Work.M341.Far.Init
