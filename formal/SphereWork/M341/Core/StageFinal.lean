-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/StageFinal.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.FinalBridge
import SphereWork.M341.Core.InitRel
import SphereWork.M341.Core.StageRound

/-!
# M341: `chkFinal` stage lemmas on the full `BoxFullRel`

Uses the final-stage checker development (`FinalRules`/`FinalGeometry`) under
the single remaining phase-check soundness hypothesis.
-/

noncomputable section
open Classical
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Work.M341.Far.Stage

open Sphere.Tasks
open Sphere.Work.M341.Far.Cert
open Sphere.Work.M341.Far.Cover
open Sphere.Work.M341.Far.Assembly
open Sphere.Work.M341.Far.ChkSound
open Sphere.Work.M341.Far.Init

/-- Full semantic relation: the geometric data plus the complete 33-field
checker membership of both layers. -/
def BoxFullRel (B : Box) (z : Fin 13 → ℝ) : Prop :=
  ∃ (X : Points 8) (h : ℝ) (Y Z : Points 4),
    capped8 X ∧ bestHeight X h ∧ bestLayers X Y Z h ∧ betaSum Y ≤ betaSum Z ∧
      z = mkY Y Z h ∧
      ChkSound.BoxMem B (1 - h)
        (mkLayR (1 - h) h (aLen Y 0) (aLen Y 1) (aLen Y 2)
          (beta4 Y 0) (beta4 Y 1) (beta4 Y 2))
        (mkLayR (1 - h) h (aLen Z 0) (aLen Z 1) (aLen Z 2)
          (beta4 Z 0) (beta4 Z 1) (beta4 Z 2))

lemma boxFullRel_to_boxRel {B : Box} {z : Fin 13 → ℝ}
    (h : BoxFullRel B z) : BoxRel B z := by
  obtain ⟨X, h', Y, Z, hcap, hbh, hbest, hle, hz, hm⟩ := h
  refine ⟨X, h', Y, Z, hcap, hbh, hbest, hle, hz, hm.d, ?_, ?_⟩
  · exact ⟨hm.x.base.g, hm.x.base.f, hm.x.base.b, hm.x.base.c,
      hm.x.base.a, hm.x.base.W, hm.x.base.L⟩
  · exact ⟨hm.y.base.g, hm.y.base.f, hm.y.base.b, hm.y.base.c,
      hm.y.base.a, hm.y.base.W, hm.y.base.L⟩

lemma boxMem_to_final {B : Box} {h : ℝ} {Y Z : Points 4}
    (hm : ChkSound.BoxMem B (1 - h)
      (mkLayR (1 - h) h (aLen Y 0) (aLen Y 1) (aLen Y 2)
        (beta4 Y 0) (beta4 Y 1) (beta4 Y 2))
      (mkLayR (1 - h) h (aLen Z 0) (aLen Z 1) (aLen Z 2)
        (beta4 Z 0) (beta4 Z 1) (beta4 Z 2))) :
    Sphere.Work.M341.Far.FinalSound.BoxMem B (1 - h)
      (Sphere.Work.M341.Far.FinalSound.mkLayY h Y)
      (Sphere.Work.M341.Far.FinalSound.mkLayY h Z) := by
  have hx : Sphere.Work.M341.Far.FinalBridge.toFinalLR
      (mkLayR (1 - h) h (aLen Y 0) (aLen Y 1) (aLen Y 2)
        (beta4 Y 0) (beta4 Y 1) (beta4 Y 2)) =
      Sphere.Work.M341.Far.FinalSound.mkLayY h Y := by
    unfold Sphere.Work.M341.Far.FinalSound.mkLayY
    exact Sphere.Work.M341.Far.FinalBridge.toFinalLR_mkLayR _ _ _ _ _ _ _ _
  have hy : Sphere.Work.M341.Far.FinalBridge.toFinalLR
      (mkLayR (1 - h) h (aLen Z 0) (aLen Z 1) (aLen Z 2)
        (beta4 Z 0) (beta4 Z 1) (beta4 Z 2)) =
      Sphere.Work.M341.Far.FinalSound.mkLayY h Z := by
    unfold Sphere.Work.M341.Far.FinalSound.mkLayY
    exact Sphere.Work.M341.Far.FinalBridge.toFinalLR_mkLayR _ _ _ _ _ _ _ _
  have hc := Sphere.Work.M341.Far.FinalBridge.toFinalBoxMem hm
  simpa [hx, hy] using hc

/-- Acceptance form of `chkFinal` on a full-membership box. -/
theorem chkFinal_BoxMem_some
    (hM337 : M337) (hM338 : M338) (hM339 : M339) (hM340 : M340)
    {B : Box} {h : ℝ} {Y Z : Points 4}
    (hbest : bestLayers X Y Z h) (hle : betaSum Y ≤ betaSum Z)
    (hd1 : 1 / 20 ≤ 1 - h) (hd2 : 1 - h ≤ 1 / 4)
    (hB : BoxFarGood B)
    (hm : ChkSound.BoxMem B (1 - h)
      (mkLayR (1 - h) h (aLen Y 0) (aLen Y 1) (aLen Y 2)
        (beta4 Y 0) (beta4 Y 1) (beta4 Y 2))
      (mkLayR (1 - h) h (aLen Z 0) (aLen Z 1) (aLen Z 2)
        (beta4 Z 0) (beta4 Z 1) (beta4 Z 2)))
    (hphase : Cert.phaseCheck B.x B.y (isub (cI 1) B.d) = true) :
    Cert.chkFinal B.d (isub (cI 1) B.d) B = some B := by
  have hHl : 0 < (isub (cI 1) B.d).l := boxFarGood_Hpos hB
  have hH : MemC (isub (cI 1) B.d) h :=
    memC_H_of_d (h := h) hB hm.d
  have hfinal : Sphere.Work.M341.Far.FinalSound.BoxMem B (1 - h)
      (Sphere.Work.M341.Far.FinalSound.mkLayY h Y)
      (Sphere.Work.M341.Far.FinalSound.mkLayY h Z) :=
    boxMem_to_final (Y := Y) (Z := Z) hm
  have hcmom := Sphere.Work.M341.Far.FinalSound.cmomAux_of_M339 hM337 hM339 hbest B hfinal
  have hblock := Sphere.Work.M341.Far.FinalSound.blockAux_of_M338 hM337 hM338 hbest B
    (isub (cI 1) B.d) hH hfinal
  have hguard := Sphere.Work.M341.Far.FinalSound.finalGuard_of_M338 hM338 hbest B.d
    (isub (cI 1) B.d) B hH hfinal
  exact Sphere.Work.M341.Far.FinalSound.chkFinal_of_checks B.d (isub (cI 1) B.d) B
    hguard hcmom hblock hphase

/-- Rejection form: a failed `chkFinal` contradicts full membership, provided
the phase check soundness hypothesis holds on the box. -/
theorem chkFinal_BoxMem_none
    (hM337 : M337) (hM338 : M338) (hM339 : M339) (hM340 : M340)
    {B : Box} {h : ℝ} {Y Z : Points 4}
    (hbest : bestLayers X Y Z h) (hle : betaSum Y ≤ betaSum Z)
    (hd1 : 1 / 20 ≤ 1 - h) (hd2 : 1 - h ≤ 1 / 4)
    (hB : BoxFarGood B)
    (hm : ChkSound.BoxMem B (1 - h)
      (mkLayR (1 - h) h (aLen Y 0) (aLen Y 1) (aLen Y 2)
        (beta4 Y 0) (beta4 Y 1) (beta4 Y 2))
      (mkLayR (1 - h) h (aLen Z 0) (aLen Z 1) (aLen Z 2)
        (beta4 Z 0) (beta4 Z 1) (beta4 Z 2)))
    (hphase : Cert.phaseCheck B.x B.y (isub (cI 1) B.d) = true)
    (hnone : Cert.chkFinal B.d (isub (cI 1) B.d) B = none) : False := by
  have hsome := chkFinal_BoxMem_some hM337 hM338 hM339 hM340 hbest hle hd1 hd2 hB hm hphase
  rw [hsome] at hnone
  cases hnone

end Sphere.Work.M341.Far.Stage
