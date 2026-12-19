-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/StageTop.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.StageAll
import SphereWork.M341.Core.InterfaceBridge

/-!
# M341 top-level theorem conditional on phaseCheck soundness and the
#twenty-root certificate
-/

noncomputable section
open Classical
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Work.M341.Far.Top

open Sphere.Tasks
open Sphere.Work.M341.Far.Cert
open Sphere.Work.M341.Far.Cover
open Sphere.Work.M341.Far.Assembly
open Sphere.Work.M341.Far.ChkSound
open Sphere.Work.M341.Far.Init
open Sphere.Work.M341.Far.Stage

/-- Checker soundness for positive rounds from the stage lemmas. -/
theorem chkOpt_sound_pos
    (hM337 : M337) (hM338 : M338) (hM339 : M339) (hM340 : M340)
    (hphase : PhaseSound)
    (B : Box) (t : Nat) (z : Fin 13 → ℝ) (ht : 1 ≤ t)
    (hPB : BoxFarGood B) (hnone : (chkOpt B t false).isNone = true)
    (hfeas : FeasibleYR z) (hins : CertRealInside B z) : False := by
  cases t with
  | zero => omega
  | succ m =>
      have hnone' : chkRounds B.d (isub (cI 1) B.d)
          (imul (imul (cI 2) B.d) (isub (cI 1) B.d)) (m + 1) (initL B) false = none := by
        rw [← chkOpt_eq]
        simpa using hnone
      rw [chkRounds.eq_2] at hnone'
      simp only [bind, Option.bind] at hnone'
      cases hstep : chkRound B.d (isub (cI 1) B.d)
          (imul (imul (cI 2) B.d) (isub (cI 1) B.d)) (initL B) with
      | none =>
          exact chkRound_BoxRel_none hM337 hM338 hM340
            (d := B.d) (H := isub (cI 1) B.d)
            (L2 := imul (imul (cI 2) B.d) (isub (cI 1) B.d))
            (by rfl) (by rfl) (by rfl)
            (boxFarGood_initL B hPB) hfeas
            (boxRel_initL hM337 hM338 B z hPB hfeas hins)
            hstep
      | some B1 =>
          rw [hstep] at hnone'
          simp only at hnone'
          have hP1 := chkRound_BoxRel_full_some hM337 hM338 hM340
            (d := B.d) (H := isub (cI 1) B.d)
            (L2 := imul (imul (cI 2) B.d) (isub (cI 1) B.d))
            (b := initL B) (b' := B1) (z := z)
            (by rfl) (by rfl) (by rfl)
            (boxFarGood_initL B hPB) hfeas
            (boxRel_initL hM337 hM338 B z hPB hfeas hins) hstep
          have hd1 : B.d = B1.d := (chkRound_d hstep).symm
          exact chkRounds_sound_on (P := BoxFarGood) (feasible := FeasibleYR)
            (Rel := BoxFullRel)
            (hstepNone := fun d H L2 b z hd hH hL2 hPb hf hr hs =>
              chkRound_BoxFull_none hM337 hM338 hM340 hd hH hL2 hPb hf hr hs)
            (hstepSome := fun d H L2 b b' z hd hH hL2 hPb hf hr hs =>
              chkRound_BoxFull_some hM337 hM338 hM340 hd hH hL2 hPb hf hr hs)
            (hfinalNone := fun d H b z hd hH hPb hf hr hs =>
              chkFinal_BoxFull_none hM337 hM338 hM339 hM340 hphase hPb hf hr
                (by simpa [hd, hH] using hs))
            B.d (isub (cI 1) B.d) (imul (imul (cI 2) B.d) (isub (cI 1) B.d))
            m B1 z hP1.1 hd1 rfl rfl hfeas hP1.2 hnone'

/-- End-to-end conditional theorem: geometric initial interface + phaseCheck
soundness + twenty-root positive certificates imply `M341`. -/
theorem verifiedM341_of_phase_cert
    (hM336 : M336) (hM337 : M337) (hM338 : M338)
    (hM339 : M339) (hM340 : M340)
    (hphase : PhaseSound)
    (certs : Fin 20 → CTree)
    (hval : ∀ i : Fin 20, CTreeValidAtPos (rootBox (5 + (i.val : Int))) (certs i))
    (hcert : ∀ i : Fin 20,
      Cert.checkTree (rootBox (5 + (i.val : Int))) (certs i) = true) :
    M341 := by
  intro X h hcap hbh hd
  obtain ⟨Y, Z, hbest, hle⟩ := hM336 X h hcap hbh
  let z : Fin 13 → ℝ := mkY Y Z h
  have hz0 : z 0 = 1 - h := by simp [z, mkY]
  have hd0 : 1 / 20 ≤ z 0 := by rw [hz0]; exact hd.1
  have hd1 : z 0 ≤ 1 / 4 := by rw [hz0]; exact hd.2
  have hfeasR : FeasibleYR z :=
    ⟨⟨X, h, Y, Z, hcap, hbh, hbest, hle, rfl⟩, hd0, hd1⟩
  have hcrude : CrudeBounds z :=
    crudeInit_of_M337 hM337 X h Y Z hcap hbh hbest hle hd.1 hd.2
  exact rootExclusion_of_cert_on_pos BoxFarGood FeasibleYR
    (fun B t y ht hPB hnone hfy hins =>
      chkOpt_sound_pos hM337 hM338 hM339 hM340 hphase B t y ht hPB hnone hfy hins)
    (fun B k m hk hm1 hm2 hPB => boxFarGood_setCoordL hk ⟨hm1, hm2⟩ hPB)
    (fun B k m hk hm1 hm2 hPB => boxFarGood_setCoordR hk ⟨hm1, hm2⟩ hPB)
    (fun i => boxFarGood_rootBox (by omega) (by omega))
    certs hval hcert z hfeasR hd0 hd1 hcrude

end Sphere.Work.M341.Far.Top
