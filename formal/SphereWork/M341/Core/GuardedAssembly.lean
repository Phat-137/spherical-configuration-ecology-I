-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/GuardedAssembly.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.InterfaceBridge
import SphereWork.M341.Core.SoundBridge

/-!
# M341: guarded top-level composition

The checker stage soundness is required only on boxes whose deficit interval
lies inside the far root hull (`BoxFarGood`), which is the invariant supplied
by the root-box certificate trees.  This avoids requiring `0 < H.l` or the
checker denominator guards on arbitrary unrelated boxes.
-/

noncomputable section
open Classical
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Work.M341.Far.Assembly

open Sphere.Tasks
open Sphere.Work.M341.Far.Cert
open Sphere.Work.M341.Far.Cover

lemma boxFarGood_initL (B : Box) (h : BoxFarGood B) : BoxFarGood (initL B) := by
  unfold BoxFarGood at h ⊢
  simpa [initL] using h

/-- Feasible real 13-vector together with the far deficit range
`1/20 ≤ z 0 ≤ 1/4`. -/
def FeasibleYR (z : Fin 13 → ℝ) : Prop :=
  FeasibleY z ∧ 1 / 20 ≤ z 0 ∧ z 0 ≤ 1 / 4

/-- Twenty-root interior-valid certificate contract. -/
def CertOKAt (certs : Fin 20 → CTree) : Prop :=
  (∀ i : Fin 20, CTreeValidAt (rootBox (5 + (i.val : Int))) (certs i)) ∧
    ∀ i : Fin 20, Cert.checkTree (rootBox (5 + (i.val : Int))) (certs i) = true

/-- Guarded composition from guarded checker soundness and an interior-valid
twenty-root certificate. -/
theorem verifiedM341_of_contract_guarded
    (hM336 : M336) (hM337 : M337) (hM338 : M338)
    (hM339 : M339) (hM340 : M340)
    (hchk : ChkSoundOn BoxFarGood FeasibleYR)
    (certs : Fin 20 → CTree) (hcert : CertOKAt certs) :
    M341 := by
  intro X h hcap hbh hd
  obtain ⟨Y, Z, hbest, hle⟩ := hM336 X h hcap hbh
  let z : Fin 13 → ℝ := mkY Y Z h
  have hfeas0 : FeasibleY z := ⟨X, h, Y, Z, hcap, hbh, hbest, hle, rfl⟩
  have hd0 : 1 / 20 ≤ z 0 := by simpa [z] using hd.1
  have hd1 : z 0 ≤ 1 / 4 := by simpa [z] using hd.2
  have hfeas : FeasibleYR z := ⟨hfeas0, hd0, hd1⟩
  have hcr : CrudeBounds z :=
    (crudeInit_of_M337 hM337) X h Y Z hcap hbh hbest hle hd.1 hd.2
  exact rootExclusion_of_cert_on BoxFarGood FeasibleYR
    (fun B t y hPB hnone hfy hins => hchk B t y hPB hnone hfy hins)
    (fun B k m hk hm1 hm2 hPB =>
      boxFarGood_setCoordL hk ⟨hm1, hm2⟩ hPB)
    (fun B k m hk hm1 hm2 hPB =>
      boxFarGood_setCoordR hk ⟨hm1, hm2⟩ hPB)
    (fun i => boxFarGood_rootBox (by omega) (by omega))
    certs hcert.1 hcert.2 z hfeas hd0 hd1 hcr

/-- Guarded composition taking the stage lemmas directly. -/
theorem verifiedM341_of_stages_guarded
    (hM336 : M336) (hM337 : M337) (hM338 : M338)
    (hM339 : M339) (hM340 : M340)
    (Rel : Box → (Fin 13 → ℝ) → Prop)
    (hinit : ∀ (v : Box) (z : Fin 13 → ℝ),
      BoxFarGood v → FeasibleYR z → CertRealInside v z → Rel (initL v) z)
    (hstepNone : ∀ (d H L2 : I) (b : Box) (z : Fin 13 → ℝ),
      d = b.d → H = isub (cI 1) d → L2 = imul (imul (cI 2) d) H →
      BoxFarGood b → FeasibleYR z → Rel b z → chkRound d H L2 b = none → False)
    (hstepSome : ∀ (d H L2 : I) (b b' : Box) (z : Fin 13 → ℝ),
      d = b.d → H = isub (cI 1) d → L2 = imul (imul (cI 2) d) H →
      BoxFarGood b → FeasibleYR z → Rel b z → chkRound d H L2 b = some b' →
        BoxFarGood b' ∧ Rel b' z)
    (hfinalNone : ∀ (d H : I) (b : Box) (z : Fin 13 → ℝ),
      d = b.d → H = isub (cI 1) d →
      BoxFarGood b → FeasibleYR z → Rel b z → chkFinal d H b = none → False)
    (certs : Fin 20 → CTree) (hcert : CertOKAt certs) :
    M341 := by
  have hchk : ChkSoundOn BoxFarGood FeasibleYR :=
    chkSoundOn_of_stage BoxFarGood FeasibleYR Rel boxFarGood_initL
      hinit hstepNone hstepSome hfinalNone
  exact verifiedM341_of_contract_guarded hM336 hM337 hM338 hM339 hM340 hchk certs hcert

end Sphere.Work.M341.Far.Assembly
