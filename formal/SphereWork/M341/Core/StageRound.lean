-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/StageRound.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.InitRel
import SphereWork.M341.Core.GeomInv
import SphereWork.M341.Core.ChkRoundWeak

/-!
# M341: `chkRound` stage lemmas on the concrete `BoxRel`

Derives the canonical-parameter rejection and preservation lemmas for
`chkRound` from `ChkRoundWeak.chkRound_sound_weak0` and the geometric
invariants `GeomInv.pairGeomInv_of_bestLayers`.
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

lemma boxFarGood_Hpos {B : Box} (hB : BoxFarGood B) :
    0 < (isub (cI 1) B.d).l := by
  unfold BoxFarGood at hB
  have hsub : (isub (cI 1) B.d).l = D0 - B.d.r := by
    simp [isub, cI]
  rw [hsub]
  have hDr : B.d.r ≤ (D0 * 25 + 99) / 100 := hB.2
  have hD : D0 = 67108864 := by norm_num [D0]
  rw [hD] at hDr ⊢
  norm_num at hDr ⊢
  linarith [hDr]

lemma chkRound_farGood {d H L2 : I} {b b' : Box}
    (h : chkRound d H L2 b = some b') (hb : BoxFarGood b) : BoxFarGood b' := by
  have hd : b'.d = b.d := chkRound_d h
  unfold BoxFarGood at hb ⊢
  rw [hd]
  exact hb

lemma memC_H_of_d {B : Box} (hB : BoxFarGood B) (hd : MemC B.d (1 - h)) :
    MemC (isub (cI 1) B.d) h := by
  have h1 : MemC (cI 1) (1 : ℝ) := point_memC 1
  have hm := isub_memC h1 hd
  have heq : (1 : ℝ) - (1 - h) = h := by ring
  rwa [heq] at hm

lemma memC_L2_of_dH {B : Box} {h : ℝ}
    (hd : MemC B.d (1 - h)) (hH : MemC (isub (cI 1) B.d) h) :
    MemC (imul (imul (cI 2) B.d) (isub (cI 1) B.d)) (2 * (1 - h) * h) := by
  have h2 : MemC (cI 2) (2 : ℝ) := point_memC 2
  have hm := imul_memC (imul_memC h2 hd) hH
  convert hm using 2 <;> ring

lemma BoxRel.toBoxInitMem {B : Box} {z : Fin 13 → ℝ} (h : BoxRel B z) :
    ∃ (X : Points 8) (h' : ℝ) (Y Z : Points 4),
      z = mkY Y Z h' ∧ bestLayers X Y Z h' ∧ betaSum Y ≤ betaSum Z ∧
      Sphere.Work.M341.Far.ChkSound.BoxInitMem B (1 - h')
        (mkLayR (1 - h') h' (aLen Y 0) (aLen Y 1) (aLen Y 2) (beta4 Y 0) (beta4 Y 1) (beta4 Y 2))
        (mkLayR (1 - h') h' (aLen Z 0) (aLen Z 1) (aLen Z 2) (beta4 Z 0) (beta4 Z 1) (beta4 Z 2)) := by
  obtain ⟨X, h', Y, Z, hcap, hbh, hbest, hle, hz, hdmem, hx, hy⟩ := h
  refine ⟨X, h', Y, Z, hz, hbest, hle, ?_⟩
  refine ⟨hdmem, ?_, ?_⟩
  · exact hx
  · exact hy

/-- `chkRound` can never return `none` from a box satisfying `BoxFarGood` and
`BoxRel`. -/
theorem chkRound_BoxRel_none
    (hM337 : M337) (hM338 : M338) (hM340 : M340)
    {d H L2 : I} {b : Box} {z : Fin 13 → ℝ}
    (hd_eq : d = b.d) (hH_eq : H = isub (cI 1) d)
    (hL2_eq : L2 = imul (imul (cI 2) d) H)
    (hb : BoxFarGood b) (hz : FeasibleYR z) (hrel : BoxRel b z)
    (hnone : chkRound d H L2 b = none) : False := by
  subst hd_eq
  obtain ⟨X, h', Y, Z, hz', hbest, hle, hinit⟩ := BoxRel.toBoxInitMem (B := b) hrel
  have hrange := hz
  -- extract the far range from FeasibleYR
  have hbest' := hbest
  have hd1 : 1 / 20 ≤ 1 - h' := by
    obtain ⟨X0, h0, Y0, Z0, hcap0, hbh0, hbest0, hle0, hz0⟩ := (show FeasibleY z from hrange.1)
    -- z = mkY Y Z h' and z = mkY Y0 Z0 h0; use z 0 values
    have h1 : z 0 = 1 - h' := by rw [hz']; rfl
    have h2 : z 0 = 1 - h0 := by rw [hz0]; rfl
    have := hrange.2.1
    rw [h1] at this
    exact this
  have hd2 : 1 - h' ≤ 1 / 4 := by
    obtain ⟨X0, h0, Y0, Z0, hcap0, hbh0, hbest0, hle0, hz0⟩ := (show FeasibleY z from hrange.1)
    have h1 : z 0 = 1 - h' := by rw [hz']; rfl
    have h2 : z 0 = 1 - h0 := by rw [hz0]; rfl
    have := hrange.2.2
    rw [h1] at this
    exact this
  have hpair := Sphere.Work.M341.Far.ChkSound.pairGeomInv_of_bestLayers
    (hM337 := hM337) (hM338 := hM338) (hM340 := hM340)
    hbest' hle hd1 hd2
  -- Note: defs lU/lV/... are exactly aLen/beta4
  have hpair' : Sphere.Work.M341.Far.ChkSound.PairGeomInv (1 - h') h'
      (aLen Y 0) (aLen Y 1) (aLen Y 2) (beta4 Y 0) (beta4 Y 1) (beta4 Y 2)
      (aLen Z 0) (aLen Z 1) (aLen Z 2) (beta4 Z 0) (beta4 Z 1) (beta4 Z 2) := hpair
  have hHl : 0 < (isub (cI 1) b.d).l := boxFarGood_Hpos hb
  have hdmem : MemC b.d (1 - h') := hinit.d
  have hHmem : MemC (isub (cI 1) b.d) h' := memC_H_of_d hb hdmem
  have hL2mem : MemC (imul (imul (cI 2) b.d) (isub (cI 1) b.d))
      (2 * (1 - h') * h') := memC_L2_of_dH hdmem hHmem
  have hbin : Sphere.Work.M341.Far.ChkSound.BoxInitMem b (1 - h')
      (mkLayR (1 - h') h' (aLen Y 0) (aLen Y 1) (aLen Y 2)
        (beta4 Y 0) (beta4 Y 1) (beta4 Y 2))
      (mkLayR (1 - h') h' (aLen Z 0) (aLen Z 1) (aLen Z 2)
        (beta4 Z 0) (beta4 Z 1) (beta4 Z 2)) := hinit
  obtain ⟨B', hsome, -⟩ :=
    Sphere.Work.M341.Far.ChkSound.chkRound_sound_weak0
      b.d (isub (cI 1) b.d)
      (imul (imul (cI 2) b.d) (isub (cI 1) b.d)) b
      (1 - h') h' (aLen Y 0) (aLen Y 1) (aLen Y 2) (beta4 Y 0) (beta4 Y 1) (beta4 Y 2)
      (aLen Z 0) (aLen Z 1) (aLen Z 2) (beta4 Z 0) (beta4 Z 1) (beta4 Z 2)
      hdmem hHmem hHl hL2mem hpair' hbin
  rw [← hH_eq, ← hL2_eq] at hsome
  rw [hnone] at hsome
  cases hsome

/-- Preservation form of `chkRound` on `BoxRel`. -/
theorem chkRound_BoxRel_some
    (hM337 : M337) (hM338 : M338) (hM340 : M340)
    {d H L2 : I} {b b' : Box} {z : Fin 13 → ℝ}
    (hd_eq : d = b.d) (hH_eq : H = isub (cI 1) d)
    (hL2_eq : L2 = imul (imul (cI 2) d) H)
    (hb : BoxFarGood b) (hz : FeasibleYR z) (hrel : BoxRel b z)
    (hsome : chkRound d H L2 b = some b') :
    BoxFarGood b' ∧ BoxRel b' z := by
  subst hd_eq
  obtain ⟨X, h', Y, Z, hz', hbest, hle, hinit⟩ := BoxRel.toBoxInitMem (B := b) hrel
  have hd1 : 1 / 20 ≤ 1 - h' := by
    obtain ⟨X0, h0, Y0, Z0, hcap0, hbh0, hbest0, hle0, hz0⟩ := (show FeasibleY z from hz.1)
    have h1 : z 0 = 1 - h' := by rw [hz']; rfl
    have := hz.2.1
    rw [h1] at this
    exact this
  have hd2 : 1 - h' ≤ 1 / 4 := by
    obtain ⟨X0, h0, Y0, Z0, hcap0, hbh0, hbest0, hle0, hz0⟩ := (show FeasibleY z from hz.1)
    have h1 : z 0 = 1 - h' := by rw [hz']; rfl
    have := hz.2.2
    rw [h1] at this
    exact this
  have hpair := Sphere.Work.M341.Far.ChkSound.pairGeomInv_of_bestLayers
    (hM337 := hM337) (hM338 := hM338) (hM340 := hM340)
    hbest hle hd1 hd2
  have hpair' : Sphere.Work.M341.Far.ChkSound.PairGeomInv (1 - h') h'
      (aLen Y 0) (aLen Y 1) (aLen Y 2) (beta4 Y 0) (beta4 Y 1) (beta4 Y 2)
      (aLen Z 0) (aLen Z 1) (aLen Z 2) (beta4 Z 0) (beta4 Z 1) (beta4 Z 2) := hpair
  have hHl : 0 < (isub (cI 1) b.d).l := boxFarGood_Hpos hb
  have hHmem : MemC (isub (cI 1) b.d) h' := memC_H_of_d hb hinit.d
  have hL2mem : MemC (imul (imul (cI 2) b.d) (isub (cI 1) b.d))
      (2 * (1 - h') * h') := memC_L2_of_dH hinit.d hHmem
  have hbin : Sphere.Work.M341.Far.ChkSound.BoxInitMem b (1 - h')
      (mkLayR (1 - h') h' (aLen Y 0) (aLen Y 1) (aLen Y 2)
        (beta4 Y 0) (beta4 Y 1) (beta4 Y 2))
      (mkLayR (1 - h') h' (aLen Z 0) (aLen Z 1) (aLen Z 2)
        (beta4 Z 0) (beta4 Z 1) (beta4 Z 2)) := hinit
  obtain ⟨B'', hsome0, hmem⟩ :=
    Sphere.Work.M341.Far.ChkSound.chkRound_sound_weak0
      b.d (isub (cI 1) b.d)
      (imul (imul (cI 2) b.d) (isub (cI 1) b.d)) b
      (1 - h') h' (aLen Y 0) (aLen Y 1) (aLen Y 2) (beta4 Y 0) (beta4 Y 1) (beta4 Y 2)
      (aLen Z 0) (aLen Z 1) (aLen Z 2) (beta4 Z 0) (beta4 Z 1) (beta4 Z 2)
      hinit.d hHmem hHl hL2mem hpair' hbin
  rw [← hH_eq, ← hL2_eq] at hsome0
  rw [hsome] at hsome0
  injection hsome0 with hB'eq
  subst hB'eq
  refine ⟨chkRound_farGood hsome hb, ?_⟩
  -- extract BoxMem and build BoxRel
  have hfar' := chkRound_farGood hsome hb
  refine ⟨X, h', Y, Z, hbest.1, hbest.2.1, hbest, hle, hz',
    hmem.d, ?_, ?_⟩
  · -- x LayInitMem0 from LayMem
    have hxg := hmem.x.base.g
    have hxf := hmem.x.base.f
    have hxb := hmem.x.base.b
    have hxc := hmem.x.base.c
    have hxa := hmem.x.base.a
    have hxW := hmem.x.base.W
    have hxL := hmem.x.base.L
    exact ⟨hxg, hxf, hxb, hxc, hxa, hxW, hxL⟩
  · exact ⟨hmem.y.base.g, hmem.y.base.f, hmem.y.base.b,
      hmem.y.base.c, hmem.y.base.a, hmem.y.base.W, hmem.y.base.L⟩

end Sphere.Work.M341.Far.Stage
