import SphereWork.M342.Canon.StageTop
import SphereWork.M342.Audit.Defs
import SphereWork.M342.Audit.PhaseSoundNear

/-!
# M342 near-domain Stage chain over the canonical M341 checker

Mechanical restatement of the canonical `StageRound`/`StageFinal`/`StageAll`/
`StageTop` lemmas with `BoxFarGood`/`FeasibleYR` replaced by `BoxHiGood`/
`FeasibleNear` (near deficit `[1/100,1/20]`, only the `d ≤ 1/4` upper bound is
kept).  The only geometric inputs are exposed as explicit hypotheses
`PairGeomInvNear` and `InitRelNear`; all checker semantics comes from the
canonical compiled `ChkSound`/`FinalSound` lemmas and `phaseSound_near`.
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
open Sphere.Work.M341.Stage

/-! ## StageRound near versions -/

lemma boxHiGood_Hpos {B : Box} (hB : BoxHiGood B) :
    0 < (isub (cI 1) B.d).l := by
  unfold BoxHiGood at hB
  have hsub : (isub (cI 1) B.d).l = D0 - B.d.r := by
    simp [isub, cI]
  rw [hsub]
  have hDr : B.d.r ≤ (D0 * 25 + 99) / 100 := hB
  have hD : D0 = 67108864 := by norm_num [D0]
  rw [hD] at hDr ⊢
  norm_num at hDr ⊢
  linarith [hDr]

lemma chkRound_hiGood {d H L2 : I} {b b' : Box}
    (h : chkRound d H L2 b = some b') (hb : BoxHiGood b) : BoxHiGood b' := by
  have hd : b'.d = b.d := chkRound_d h
  unfold BoxHiGood at hb ⊢
  rw [hd]
  exact hb

lemma memC_H_of_d_near {B : Box} (hB : BoxHiGood B) (hd : MemC B.d (1 - h)) :
    MemC (isub (cI 1) B.d) h := by
  have h1 : MemC (cI 1) (1 : ℝ) := point_memC 1
  have hm := isub_memC h1 hd
  have heq : (1 : ℝ) - (1 - h) = h := by ring
  rwa [heq] at hm

theorem chkRound_BoxRel_none_near
    (hM337 : M337) (hM338 : M338) (hM340 : M340)
    (hpairNear : PairGeomInvNear hM337 hM338 hM340)
    {d H L2 : I} {b : Box} {z : Fin 13 → ℝ}
    (hd_eq : d = b.d) (hH_eq : H = isub (cI 1) d)
    (hL2_eq : L2 = imul (imul (cI 2) d) H)
    (hb : BoxHiGood b) (hz : FeasibleNear z) (hrel : BoxRel b z)
    (hnone : chkRound d H L2 b = none) : False := by
  subst hd_eq
  obtain ⟨X, h', Y, Z, hz', hbest, hle, hinit⟩ := BoxRel.toBoxInitMem (B := b) hrel
  have hrange := hz
  have hbest' := hbest
  have hd1 : 1 / 100 ≤ 1 - h' := by
    obtain ⟨X0, h0, Y0, Z0, hcap0, hbh0, hbest0, hle0, hz0⟩ := (show FeasibleY z from hrange.1)
    have h1 : z 0 = 1 - h' := by rw [hz']; rfl
    have := hrange.2.1
    rw [h1] at this
    exact this
  have hd2 : 1 - h' ≤ 1 / 20 := by
    obtain ⟨X0, h0, Y0, Z0, hcap0, hbh0, hbest0, hle0, hz0⟩ := (show FeasibleY z from hrange.1)
    have h1 : z 0 = 1 - h' := by rw [hz']; rfl
    have := hrange.2.2
    rw [h1] at this
    exact this
  have hpair : Sphere.Work.M341.ChkSound.PairGeomInv (1 - h') h'
      (aLen Y 0) (aLen Y 1) (aLen Y 2) (beta4 Y 0) (beta4 Y 1) (beta4 Y 2)
      (aLen Z 0) (aLen Z 1) (aLen Z 2) (beta4 Z 0) (beta4 Z 1) (beta4 Z 2) :=
    hpairNear X h' Y Z hbest' hle hd1 hd2
  have hHl : 0 < (isub (cI 1) b.d).l := boxHiGood_Hpos hb
  have hdmem : MemC b.d (1 - h') := hinit.d
  have hHmem : MemC (isub (cI 1) b.d) h' := memC_H_of_d_near hb hdmem
  have hL2mem : MemC (imul (imul (cI 2) b.d) (isub (cI 1) b.d))
      (2 * (1 - h') * h') := memC_L2_of_dH hdmem hHmem
  have hbin : Sphere.Work.M341.ChkSound.BoxInitMem b (1 - h')
      (mkLayR (1 - h') h' (aLen Y 0) (aLen Y 1) (aLen Y 2)
        (beta4 Y 0) (beta4 Y 1) (beta4 Y 2))
      (mkLayR (1 - h') h' (aLen Z 0) (aLen Z 1) (aLen Z 2)
        (beta4 Z 0) (beta4 Z 1) (beta4 Z 2)) := hinit
  obtain ⟨B', hsome, -⟩ :=
    Sphere.Work.M341.ChkSound.chkRound_sound_weak0
      b.d (isub (cI 1) b.d)
      (imul (imul (cI 2) b.d) (isub (cI 1) b.d)) b
      (1 - h') h' (aLen Y 0) (aLen Y 1) (aLen Y 2) (beta4 Y 0) (beta4 Y 1) (beta4 Y 2)
      (aLen Z 0) (aLen Z 1) (aLen Z 2) (beta4 Z 0) (beta4 Z 1) (beta4 Z 2)
      hdmem hHmem hHl hL2mem hpair hbin
  rw [← hH_eq, ← hL2_eq] at hsome
  rw [hnone] at hsome
  cases hsome

theorem chkRound_BoxRel_some_near
    (hM337 : M337) (hM338 : M338) (hM340 : M340)
    (hpairNear : PairGeomInvNear hM337 hM338 hM340)
    {d H L2 : I} {b b' : Box} {z : Fin 13 → ℝ}
    (hd_eq : d = b.d) (hH_eq : H = isub (cI 1) d)
    (hL2_eq : L2 = imul (imul (cI 2) d) H)
    (hb : BoxHiGood b) (hz : FeasibleNear z) (hrel : BoxRel b z)
    (hsome : chkRound d H L2 b = some b') :
    BoxHiGood b' ∧ BoxRel b' z := by
  subst hd_eq
  obtain ⟨X, h', Y, Z, hz', hbest, hle, hinit⟩ := BoxRel.toBoxInitMem (B := b) hrel
  have hd1 : 1 / 100 ≤ 1 - h' := by
    obtain ⟨X0, h0, Y0, Z0, hcap0, hbh0, hbest0, hle0, hz0⟩ := (show FeasibleY z from hz.1)
    have h1 : z 0 = 1 - h' := by rw [hz']; rfl
    have := hz.2.1
    rw [h1] at this
    exact this
  have hd2 : 1 - h' ≤ 1 / 20 := by
    obtain ⟨X0, h0, Y0, Z0, hcap0, hbh0, hbest0, hle0, hz0⟩ := (show FeasibleY z from hz.1)
    have h1 : z 0 = 1 - h' := by rw [hz']; rfl
    have := hz.2.2
    rw [h1] at this
    exact this
  have hpair : Sphere.Work.M341.ChkSound.PairGeomInv (1 - h') h'
      (aLen Y 0) (aLen Y 1) (aLen Y 2) (beta4 Y 0) (beta4 Y 1) (beta4 Y 2)
      (aLen Z 0) (aLen Z 1) (aLen Z 2) (beta4 Z 0) (beta4 Z 1) (beta4 Z 2) :=
    hpairNear X h' Y Z hbest hle hd1 hd2
  have hHl : 0 < (isub (cI 1) b.d).l := boxHiGood_Hpos hb
  have hHmem : MemC (isub (cI 1) b.d) h' := memC_H_of_d_near hb hinit.d
  have hL2mem : MemC (imul (imul (cI 2) b.d) (isub (cI 1) b.d))
      (2 * (1 - h') * h') := memC_L2_of_dH hinit.d hHmem
  have hbin : Sphere.Work.M341.ChkSound.BoxInitMem b (1 - h')
      (mkLayR (1 - h') h' (aLen Y 0) (aLen Y 1) (aLen Y 2)
        (beta4 Y 0) (beta4 Y 1) (beta4 Y 2))
      (mkLayR (1 - h') h' (aLen Z 0) (aLen Z 1) (aLen Z 2)
        (beta4 Z 0) (beta4 Z 1) (beta4 Z 2)) := hinit
  obtain ⟨B'', hsome0, hmem⟩ :=
    Sphere.Work.M341.ChkSound.chkRound_sound_weak0
      b.d (isub (cI 1) b.d)
      (imul (imul (cI 2) b.d) (isub (cI 1) b.d)) b
      (1 - h') h' (aLen Y 0) (aLen Y 1) (aLen Y 2) (beta4 Y 0) (beta4 Y 1) (beta4 Y 2)
      (aLen Z 0) (aLen Z 1) (aLen Z 2) (beta4 Z 0) (beta4 Z 1) (beta4 Z 2)
      hinit.d hHmem hHl hL2mem hpair hbin
  rw [← hH_eq, ← hL2_eq] at hsome0
  rw [hsome] at hsome0
  injection hsome0 with hB'eq
  subst hB'eq
  refine ⟨chkRound_hiGood hsome hb, ?_⟩
  refine ⟨X, h', Y, Z, hbest.1, hbest.2.1, hbest, hle, hz',
    hmem.d, ?_, ?_⟩
  · exact ⟨hmem.x.base.g, hmem.x.base.f, hmem.x.base.b,
      hmem.x.base.c, hmem.x.base.a, hmem.x.base.W, hmem.x.base.L⟩
  · exact ⟨hmem.y.base.g, hmem.y.base.f, hmem.y.base.b,
      hmem.y.base.c, hmem.y.base.a, hmem.y.base.W, hmem.y.base.L⟩

/-! ## StageFinal near versions -/

theorem chkFinal_BoxMem_some_near
    (hM337 : M337) (hM338 : M338) (hM339 : M339) (hM340 : M340)
    {B : Box} {h : ℝ} {Y Z : Points 4}
    (hbest : bestLayers X Y Z h) (hle : betaSum Y ≤ betaSum Z)
    (hB : BoxHiGood B)
    (hm : ChkSound.BoxMem B (1 - h)
      (mkLayR (1 - h) h (aLen Y 0) (aLen Y 1) (aLen Y 2)
        (beta4 Y 0) (beta4 Y 1) (beta4 Y 2))
      (mkLayR (1 - h) h (aLen Z 0) (aLen Z 1) (aLen Z 2)
        (beta4 Z 0) (beta4 Z 1) (beta4 Z 2)))
    (hphase : Cert.phaseCheck B.x B.y (isub (cI 1) B.d) = true) :
    Cert.chkFinal B.d (isub (cI 1) B.d) B = some B := by
  have hHl : 0 < (isub (cI 1) B.d).l := boxHiGood_Hpos hB
  have hH : MemC (isub (cI 1) B.d) h :=
    memC_H_of_d_near (h := h) hB hm.d
  have hfinal : Sphere.Work.M341.FinalSound.BoxMem B (1 - h)
      (Sphere.Work.M341.FinalSound.mkLayY h Y)
      (Sphere.Work.M341.FinalSound.mkLayY h Z) :=
    boxMem_to_final (Y := Y) (Z := Z) hm
  have hcmom := Sphere.Work.M341.FinalSound.cmomAux_of_M339 hM337 hM339 hbest B hfinal
  have hblock := Sphere.Work.M341.FinalSound.blockAux_of_M338 hM337 hM338 hbest B
    (isub (cI 1) B.d) hH hfinal
  have hguard := Sphere.Work.M341.FinalSound.finalGuard_of_M338 hM338 hbest B.d
    (isub (cI 1) B.d) B hH hfinal
  exact Sphere.Work.M341.FinalSound.chkFinal_of_checks B.d (isub (cI 1) B.d) B
    hguard hcmom hblock hphase

theorem chkFinal_BoxMem_none_near
    (hM337 : M337) (hM338 : M338) (hM339 : M339) (hM340 : M340)
    {B : Box} {h : ℝ} {Y Z : Points 4}
    (hbest : bestLayers X Y Z h) (hle : betaSum Y ≤ betaSum Z)
    (hB : BoxHiGood B)
    (hm : ChkSound.BoxMem B (1 - h)
      (mkLayR (1 - h) h (aLen Y 0) (aLen Y 1) (aLen Y 2)
        (beta4 Y 0) (beta4 Y 1) (beta4 Y 2))
      (mkLayR (1 - h) h (aLen Z 0) (aLen Z 1) (aLen Z 2)
        (beta4 Z 0) (beta4 Z 1) (beta4 Z 2)))
    (hphase : Cert.phaseCheck B.x B.y (isub (cI 1) B.d) = true)
    (hnone : Cert.chkFinal B.d (isub (cI 1) B.d) B = none) : False := by
  have hsome := chkFinal_BoxMem_some_near hM337 hM338 hM339 hM340 hbest hle hB hm hphase
  rw [hsome] at hnone
  cases hnone

/-! ## StageAll near versions -/

theorem chkRound_BoxRel_full_some_near
    (hM337 : M337) (hM338 : M338) (hM340 : M340)
    (hpairNear : PairGeomInvNear hM337 hM338 hM340)
    {d H L2 : I} {b b' : Box} {z : Fin 13 → ℝ}
    (hd_eq : d = b.d) (hH_eq : H = isub (cI 1) d)
    (hL2_eq : L2 = imul (imul (cI 2) d) H)
    (hb : BoxHiGood b) (hz : FeasibleNear z) (hrel : BoxRel b z)
    (hsome : chkRound d H L2 b = some b') :
    BoxHiGood b' ∧ BoxFullRel b' z := by
  subst hd_eq
  obtain ⟨X, h1, Y, Z, hcap, hbh, hbest, hle, hz1, hdm, hx1, hy1⟩ := hrel
  have hz01 : z 0 = 1 - h1 := by rw [hz1]; rfl
  have hd1 : 1 / 100 ≤ 1 - h1 := by rw [← hz01]; exact hz.2.1
  have hd2 : 1 - h1 ≤ 1 / 20 := by rw [← hz01]; exact hz.2.2
  have hpair : Sphere.Work.M341.ChkSound.PairGeomInv (1 - h1) h1
      (aLen Y 0) (aLen Y 1) (aLen Y 2) (beta4 Y 0) (beta4 Y 1) (beta4 Y 2)
      (aLen Z 0) (aLen Z 1) (aLen Z 2) (beta4 Z 0) (beta4 Z 1) (beta4 Z 2) :=
    hpairNear X h1 Y Z hbest hle hd1 hd2
  have hHl : 0 < (isub (cI 1) b.d).l := boxHiGood_Hpos hb
  have hHmem : MemC (isub (cI 1) b.d) h1 := memC_H_of_d_near hb hdm
  have hL2mem : MemC (imul (imul (cI 2) b.d) (isub (cI 1) b.d))
      (2 * (1 - h1) * h1) := memC_L2_of_dH hdm hHmem
  have hinit : Sphere.Work.M341.ChkSound.BoxInitMem b (1 - h1)
      (mkLayR (1 - h1) h1 (aLen Y 0) (aLen Y 1) (aLen Y 2)
        (beta4 Y 0) (beta4 Y 1) (beta4 Y 2))
      (mkLayR (1 - h1) h1 (aLen Z 0) (aLen Z 1) (aLen Z 2)
        (beta4 Z 0) (beta4 Z 1) (beta4 Z 2)) := ⟨hdm, hx1, hy1⟩
  obtain ⟨B'', hsome0, hmem⟩ :=
    Sphere.Work.M341.ChkSound.chkRound_sound_weak0
      b.d (isub (cI 1) b.d)
      (imul (imul (cI 2) b.d) (isub (cI 1) b.d)) b
      (1 - h1) h1 (aLen Y 0) (aLen Y 1) (aLen Y 2)
      (beta4 Y 0) (beta4 Y 1) (beta4 Y 2)
      (aLen Z 0) (aLen Z 1) (aLen Z 2)
      (beta4 Z 0) (beta4 Z 1) (beta4 Z 2)
      hdm hHmem hHl hL2mem hpair hinit
  rw [← hH_eq, ← hL2_eq] at hsome0
  rw [hsome] at hsome0
  injection hsome0 with hBeq
  subst hBeq
  refine ⟨chkRound_hiGood hsome hb, ?_⟩
  exact ⟨X, h1, Y, Z, hcap, hbh, hbest, hle, hz1, hmem⟩

theorem chkRound_BoxFull_none_near
    (hM337 : M337) (hM338 : M338) (hM340 : M340)
    (hpairNear : PairGeomInvNear hM337 hM338 hM340)
    {d H L2 : I} {b : Box} {z : Fin 13 → ℝ}
    (hd_eq : d = b.d) (hH_eq : H = isub (cI 1) d)
    (hL2_eq : L2 = imul (imul (cI 2) d) H)
    (hb : BoxHiGood b) (hz : FeasibleNear z) (hrel : BoxFullRel b z)
    (hnone : chkRound d H L2 b = none) : False :=
  chkRound_BoxRel_none_near hM337 hM338 hM340 hpairNear hd_eq hH_eq hL2_eq hb hz
    (boxFullRel_to_boxRel hrel) hnone

theorem chkRound_BoxFull_some_near
    (hM337 : M337) (hM338 : M338) (hM340 : M340)
    (hpairNear : PairGeomInvNear hM337 hM338 hM340)
    {d H L2 : I} {b b' : Box} {z : Fin 13 → ℝ}
    (hd_eq : d = b.d) (hH_eq : H = isub (cI 1) d)
    (hL2_eq : L2 = imul (imul (cI 2) d) H)
    (hb : BoxHiGood b) (hz : FeasibleNear z) (hrel : BoxFullRel b z)
    (hsome : chkRound d H L2 b = some b') :
    BoxHiGood b' ∧ BoxFullRel b' z :=
  chkRound_BoxRel_full_some_near hM337 hM338 hM340 hpairNear hd_eq hH_eq hL2_eq hb hz
    (boxFullRel_to_boxRel hrel) hsome

theorem chkFinal_BoxFull_some_near
    (hM337 : M337) (hM338 : M338) (hM339 : M339) (hM340 : M340)
    {B : Box} {z : Fin 13 → ℝ}
    (hb : BoxHiGood B) (hz : FeasibleNear z) (hrel : BoxFullRel B z) :
    BoxHiGood B ∧ BoxFullRel B z := by
  obtain ⟨X, h', Y, Z, hcap, hbh, hbest, hle, hz', hm⟩ := hrel
  have hph := phaseSound_near hM338 hM340 B z hb hz ⟨X, h', Y, Z, hcap, hbh, hbest, hle, hz', hm⟩
  have hsome := chkFinal_BoxMem_some_near hM337 hM338 hM339 hM340 hbest hle hb hm hph
  refine ⟨hb, ?_⟩
  exact ⟨X, h', Y, Z, hcap, hbh, hbest, hle, hz', hm⟩

theorem chkFinal_BoxFull_none_near
    (hM337 : M337) (hM338 : M338) (hM339 : M339) (hM340 : M340)
    {B : Box} {z : Fin 13 → ℝ}
    (hb : BoxHiGood B) (hz : FeasibleNear z) (hrel : BoxFullRel B z)
    (hnone : Cert.chkFinal B.d (isub (cI 1) B.d) B = none) : False := by
  obtain ⟨X, h', Y, Z, hcap, hbh, hbest, hle, hz', hm⟩ := hrel
  have hph := phaseSound_near hM338 hM340 B z hb hz ⟨X, h', Y, Z, hcap, hbh, hbest, hle, hz', hm⟩
  exact chkFinal_BoxMem_none_near hM337 hM338 hM339 hM340 hbest hle hb hm hph hnone

/-! ## StageTop near version -/

lemma boxHiGood_initL (B : Box) (h : BoxHiGood B) : BoxHiGood (initL B) := by
  unfold BoxHiGood at h ⊢
  simpa [initL] using h

/-- Near-domain checker soundness for positive rounds, from the canonical
compiled checker lemmas and the two near geometry providers. -/
theorem chkOpt_sound_pos_near
    (hM337 : M337) (hM338 : M338) (hM339 : M339) (hM340 : M340)
    (hpairNear : PairGeomInvNear hM337 hM338 hM340)
    (hinitNear : InitRelNear hM337 hM338)
    (B : Box) (t : Nat) (z : Fin 13 → ℝ) (ht : 1 ≤ t)
    (hPB : BoxHiGood B) (hnone : (chkOpt B t false).isNone = true)
    (hfeas : FeasibleNear z) (hins : CertRealInside B z) : False := by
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
          exact chkRound_BoxRel_none_near hM337 hM338 hM340 hpairNear
            (d := B.d) (H := isub (cI 1) B.d)
            (L2 := imul (imul (cI 2) B.d) (isub (cI 1) B.d))
            (by rfl) (by rfl) (by rfl)
            (boxHiGood_initL B hPB) hfeas
            (hinitNear B z hPB hfeas hins)
            hstep
      | some B1 =>
          rw [hstep] at hnone'
          simp only at hnone'
          have hP1 := chkRound_BoxRel_full_some_near hM337 hM338 hM340 hpairNear
            (d := B.d) (H := isub (cI 1) B.d)
            (L2 := imul (imul (cI 2) B.d) (isub (cI 1) B.d))
            (b := initL B) (b' := B1) (z := z)
            (by rfl) (by rfl) (by rfl)
            (boxHiGood_initL B hPB) hfeas
            (hinitNear B z hPB hfeas hins) hstep
          have hd1 : B.d = B1.d := (chkRound_d hstep).symm
          exact chkRounds_sound_on (P := BoxHiGood) (feasible := FeasibleNear)
            (Rel := BoxFullRel)
            (hstepNone := fun d H L2 b z hd hH hL2 hPb hf hr hs =>
              chkRound_BoxFull_none_near hM337 hM338 hM340 hpairNear hd hH hL2 hPb hf hr hs)
            (hstepSome := fun d H L2 b b' z hd hH hL2 hPb hf hr hs =>
              chkRound_BoxFull_some_near hM337 hM338 hM340 hpairNear hd hH hL2 hPb hf hr hs)
            (hfinalNone := fun d H b z hd hH hPb hf hr hs =>
              chkFinal_BoxFull_none_near hM337 hM338 hM339 hM340 hPb hf hr
                (by simpa [hd, hH] using hs))
            B.d (isub (cI 1) B.d) (imul (imul (cI 2) B.d) (isub (cI 1) B.d))
            m B1 z hP1.1 hd1 rfl rfl hfeas hP1.2 hnone'

end Sphere.Work.M342.Audit
