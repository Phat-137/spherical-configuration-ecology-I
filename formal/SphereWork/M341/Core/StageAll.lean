-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/StageAll.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.StageFinal
import SphereWork.M341.Core.StepSound

/-!
# M341: complete checker stage assembly on `BoxRel` / `BoxFullRel`

Combines the initial weak state `BoxRel`, the full state `BoxFullRel`, the
`chkRound` transition, and the `chkFinal` stage lemmas (conditional on the
phaseCheck soundness hypothesis).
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

/-- Strong transition: a successful `chkRound` from an initial weak relation
produces the full 33-field membership relation. -/
theorem chkRound_BoxRel_full_some
    (hM337 : M337) (hM338 : M338) (hM340 : M340)
    {d H L2 : I} {b b' : Box} {z : Fin 13 → ℝ}
    (hd_eq : d = b.d) (hH_eq : H = isub (cI 1) d)
    (hL2_eq : L2 = imul (imul (cI 2) d) H)
    (hb : BoxFarGood b) (hz : FeasibleYR z) (hrel : BoxRel b z)
    (hsome : chkRound d H L2 b = some b') :
    BoxFarGood b' ∧ BoxFullRel b' z := by
  subst hd_eq
  obtain ⟨X, h1, Y, Z, hcap, hbh, hbest, hle, hz1, hdm, hx1, hy1⟩ := hrel
  have hz01 : z 0 = 1 - h1 := by rw [hz1]; rfl
  have hd1 : 1 / 20 ≤ 1 - h1 := by rw [← hz01]; exact hz.2.1
  have hd2 : 1 - h1 ≤ 1 / 4 := by rw [← hz01]; exact hz.2.2
  have hpair := Sphere.Work.M341.Far.ChkSound.pairGeomInv_of_bestLayers
    (hM337 := hM337) (hM338 := hM338) (hM340 := hM340)
    hbest hle hd1 hd2
  have hpair' : Sphere.Work.M341.Far.ChkSound.PairGeomInv (1 - h1) h1
      (aLen Y 0) (aLen Y 1) (aLen Y 2) (beta4 Y 0) (beta4 Y 1) (beta4 Y 2)
      (aLen Z 0) (aLen Z 1) (aLen Z 2) (beta4 Z 0) (beta4 Z 1) (beta4 Z 2) := hpair
  have hHl : 0 < (isub (cI 1) b.d).l := boxFarGood_Hpos hb
  have hHmem : MemC (isub (cI 1) b.d) h1 := memC_H_of_d hb hdm
  have hL2mem : MemC (imul (imul (cI 2) b.d) (isub (cI 1) b.d))
      (2 * (1 - h1) * h1) := memC_L2_of_dH hdm hHmem
  have hinit : Sphere.Work.M341.Far.ChkSound.BoxInitMem b (1 - h1)
      (mkLayR (1 - h1) h1 (aLen Y 0) (aLen Y 1) (aLen Y 2)
        (beta4 Y 0) (beta4 Y 1) (beta4 Y 2))
      (mkLayR (1 - h1) h1 (aLen Z 0) (aLen Z 1) (aLen Z 2)
        (beta4 Z 0) (beta4 Z 1) (beta4 Z 2)) := ⟨hdm, hx1, hy1⟩
  obtain ⟨B'', hsome0, hmem⟩ :=
    Sphere.Work.M341.Far.ChkSound.chkRound_sound_weak0
      b.d (isub (cI 1) b.d)
      (imul (imul (cI 2) b.d) (isub (cI 1) b.d)) b
      (1 - h1) h1 (aLen Y 0) (aLen Y 1) (aLen Y 2)
      (beta4 Y 0) (beta4 Y 1) (beta4 Y 2)
      (aLen Z 0) (aLen Z 1) (aLen Z 2)
      (beta4 Z 0) (beta4 Z 1) (beta4 Z 2)
      hdm hHmem hHl hL2mem hpair' hinit
  rw [← hH_eq, ← hL2_eq] at hsome0
  rw [hsome] at hsome0
  injection hsome0 with hBeq
  subst hBeq
  refine ⟨chkRound_farGood hsome hb, ?_⟩
  exact ⟨X, h1, Y, Z, hcap, hbh, hbest, hle, hz1, hmem⟩

theorem chkRound_BoxFull_none
    (hM337 : M337) (hM338 : M338) (hM340 : M340)
    {d H L2 : I} {b : Box} {z : Fin 13 → ℝ}
    (hd_eq : d = b.d) (hH_eq : H = isub (cI 1) d)
    (hL2_eq : L2 = imul (imul (cI 2) d) H)
    (hb : BoxFarGood b) (hz : FeasibleYR z) (hrel : BoxFullRel b z)
    (hnone : chkRound d H L2 b = none) : False :=
  chkRound_BoxRel_none hM337 hM338 hM340 hd_eq hH_eq hL2_eq hb hz
    (boxFullRel_to_boxRel hrel) hnone

theorem chkRound_BoxFull_some
    (hM337 : M337) (hM338 : M338) (hM340 : M340)
    {d H L2 : I} {b b' : Box} {z : Fin 13 → ℝ}
    (hd_eq : d = b.d) (hH_eq : H = isub (cI 1) d)
    (hL2_eq : L2 = imul (imul (cI 2) d) H)
    (hb : BoxFarGood b) (hz : FeasibleYR z) (hrel : BoxFullRel b z)
    (hsome : chkRound d H L2 b = some b') :
    BoxFarGood b' ∧ BoxFullRel b' z :=
  chkRound_BoxRel_full_some hM337 hM338 hM340 hd_eq hH_eq hL2_eq hb hz
    (boxFullRel_to_boxRel hrel) hsome

/-- Final-stage phase soundness hypothesis. -/
def PhaseSound : Prop :=
  ∀ (B : Box) (z : Fin 13 → ℝ),
    BoxFarGood B → FeasibleYR z → BoxFullRel B z →
      Cert.phaseCheck B.x B.y (isub (cI 1) B.d) = true

theorem chkFinal_BoxFull_some
    (hM337 : M337) (hM338 : M338) (hM339 : M339) (hM340 : M340)
    (hphase : PhaseSound)
    {B : Box} {z : Fin 13 → ℝ}
    (hb : BoxFarGood B) (hz : FeasibleYR z) (hrel : BoxFullRel B z) :
    BoxFarGood B ∧ BoxFullRel B z := by
  obtain ⟨X, h', Y, Z, hcap, hbh, hbest, hle, hz', hm⟩ := hrel
  have hz0 : z 0 = 1 - h' := by rw [hz']; rfl
  have hd1 : 1 / 20 ≤ 1 - h' := by rw [← hz0]; exact hz.2.1
  have hd2 : 1 - h' ≤ 1 / 4 := by rw [← hz0]; exact hz.2.2
  have hph := hphase B z hb hz ⟨X, h', Y, Z, hcap, hbh, hbest, hle, hz', hm⟩
  have hsome := chkFinal_BoxMem_some hM337 hM338 hM339 hM340 hbest hle hd1 hd2 hb hm hph
  -- chkFinal returns the same box
  refine ⟨hb, ?_⟩
  exact ⟨X, h', Y, Z, hcap, hbh, hbest, hle, hz', hm⟩

theorem chkFinal_BoxFull_none
    (hM337 : M337) (hM338 : M338) (hM339 : M339) (hM340 : M340)
    (hphase : PhaseSound)
    {B : Box} {z : Fin 13 → ℝ}
    (hb : BoxFarGood B) (hz : FeasibleYR z) (hrel : BoxFullRel B z)
    (hnone : Cert.chkFinal B.d (isub (cI 1) B.d) B = none) : False := by
  obtain ⟨X, h', Y, Z, hcap, hbh, hbest, hle, hz', hm⟩ := hrel
  have hz0 : z 0 = 1 - h' := by rw [hz']; rfl
  have hd1 : 1 / 20 ≤ 1 - h' := by rw [← hz0]; exact hz.2.1
  have hd2 : 1 - h' ≤ 1 / 4 := by rw [← hz0]; exact hz.2.2
  have hph := hphase B z hb hz ⟨X, h', Y, Z, hcap, hbh, hbest, hle, hz', hm⟩
  exact chkFinal_BoxMem_none hM337 hM338 hM339 hM340 hbest hle hd1 hd2 hb hm hph hnone

end Sphere.Work.M341.Far.Stage
