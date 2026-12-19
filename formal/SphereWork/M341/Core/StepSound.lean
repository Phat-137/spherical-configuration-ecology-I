-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/StepSound.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.InitRel
import SphereWork.M341.Core.ChkRoundWeak
import SphereWork.M341.Core.GeomInv

set_option maxHeartbeats 8000000

noncomputable section
open Classical
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Work.M341.Far.ChkSound

open Sphere.Tasks
open Sphere.Work.M341.Far
open Sphere.Work.M341.Far.Cert
open Sphere.Work.M341.Far.Cover
open Sphere.Work.M341.Far.Assembly
open Sphere.Work.M341.Far.Init
open Sphere.Proofs.M341FarInterface (lU lV lW lb lc la lL lG lF)

/-- For a fixed feasible decomposition, `BoxRel` is exactly `BoxInitMem`. -/
lemma boxRel_iff_boxInitMem {b : Box} {z : Fin 13 → ℝ}
    {X : Points 8} {h : ℝ} {Y Z : Points 4}
    (hbest : bestLayers X Y Z h) (hle : betaSum Y ≤ betaSum Z)
    (hz : z = mkY Y Z h) :
    BoxRel b z ↔ BoxInitMem b (1 - h) (LRx Y h) (LRy Z h) := by
  constructor
  · rintro ⟨X', h', Y', Z', hcap', hbh', hbest', hle', hz', hdm, hxm, hym⟩
    have hzfun : mkY Y' Z' h' = mkY Y Z h := by rw [← hz', hz]
    have e0 := congrFun hzfun 0
    change 1 - h' = 1 - h at e0
    have hh' : h' = h := by linarith
    have e1 := congrFun hzfun 1
    change 2 - h' - aLen Y' 0 = 2 - h - aLen Y 0 at e1
    have haY0 : aLen Y' 0 = aLen Y 0 := by linarith
    have e2 := congrFun hzfun 2
    change 2 - h' - aLen Y' 1 = 2 - h - aLen Y 1 at e2
    have haY1 : aLen Y' 1 = aLen Y 1 := by linarith
    have e3 := congrFun hzfun 3
    change aLen Y' 2 = aLen Y 2 at e3
    have e4 := congrFun hzfun 4
    change beta4 Y' 0 = beta4 Y 0 at e4
    have e5 := congrFun hzfun 5
    change beta4 Y' 1 = beta4 Y 1 at e5
    have e6 := congrFun hzfun 6
    change beta4 Y' 2 = beta4 Y 2 at e6
    have e7 := congrFun hzfun 7
    change 2 - h' - aLen Z' 0 = 2 - h - aLen Z 0 at e7
    have haZ0 : aLen Z' 0 = aLen Z 0 := by linarith
    have e8 := congrFun hzfun 8
    change 2 - h' - aLen Z' 1 = 2 - h - aLen Z 1 at e8
    have haZ1 : aLen Z' 1 = aLen Z 1 := by linarith
    have e9 := congrFun hzfun 9
    change aLen Z' 2 = aLen Z 2 at e9
    have e10 := congrFun hzfun 10
    change beta4 Z' 0 = beta4 Z 0 at e10
    have e11 := congrFun hzfun 11
    change beta4 Z' 1 = beta4 Z 1 at e11
    have e12 := congrFun hzfun 12
    change beta4 Z' 2 = beta4 Z 2 at e12
    have hLRx : LRx Y' h' = LRx Y h := by
      simp only [LRx, hh', haY0, haY1, e3, e4, e5, e6]
    have hLRy : LRy Z' h' = LRy Z h := by
      simp only [LRy, hh', haZ0, haZ1, e9, e10, e11, e12]
    rw [hLRx] at hxm
    rw [hLRy] at hym
    rw [hh'] at hdm
    exact ⟨hdm, hxm, hym⟩
  · rintro ⟨hdm, hxm, hym⟩
    exact ⟨X, h, Y, Z, hbest.1, hbest.2.1, hbest, hle, hz, hdm, hxm, hym⟩

/-- The preserved invariant after a successful `chkRound`. -/
theorem boxRel_chkRound_some
    (hM337 : M337) (hM338 : M338) (hM340 : M340)
    {d H L2 : I} {b b' : Box} {z : Fin 13 → ℝ}
    (hd : d = b.d) (hH : H = isub (cI 1) d)
    (hL2 : L2 = imul (imul (cI 2) d) H)
    (hPB : BoxFarGood b) (hfeas : FeasibleYR z)
    (hrel : BoxRel b z)
    (hstep : Cert.chkRound d H L2 b = some b') :
    BoxFarGood b' ∧ BoxRel b' z := by
  obtain ⟨⟨X, h, Y, Z, hcap, hbh, hbest, hle, hz⟩, hz0lo, hz0hi⟩ := hfeas
  have hz0 : z 0 = 1 - h := by rw [hz]; rfl
  have hd1 : 1 / 20 ≤ 1 - h := by rw [← hz0]; exact hz0lo
  have hd2 : 1 - h ≤ 1 / 4 := by rw [← hz0]; exact hz0hi
  have hpos : 0 < h := by linarith
  have hinit := (boxRel_iff_boxInitMem hbest hle hz).1 hrel
  -- float the pair invariant from geometry
  have hpair : PairGeomInv (1 - h) h (lU Y) (lV Y) (lW Y) (lb Y) (lc Y) (la Y)
      (lU Z) (lV Z) (lW Z) (lb Z) (lc Z) (la Z) :=
    pairGeomInv_of_bestLayers hM337 hM338 hM340 hbest hle hd1 hd2
  -- interval memberships of d, H, L2
  have hdmem : MemC d (1 - h) := by
    rw [hd]
    exact hinit.d
  have hHmem : MemC H h := by
    rw [hH]
    have h1 : MemC (cI (1 : ℤ)) (1 : ℝ) := point_memC 1
    have h := isub_memC h1 hdmem
    simpa using h
  have hHl : 0 < H.l := by
    have hPB' := hPB
    unfold BoxFarGood at hPB'
    rw [hH, hd]
    simp only [isub, cI, Cert.D0] at hPB' ⊢
    norm_num at hPB' ⊢
    linarith [hPB'.2]
  have hL2mem : MemC L2 (2 * (1 - h) * h) := by
    rw [hL2]
    have h2 : MemC (cI (2 : ℤ)) (2 : ℝ) := point_memC 2
    have h := imul_memC (imul_memC h2 hdmem) hHmem
    simpa [mul_assoc] using h
  obtain ⟨B'', heq, hmem⟩ :=
    chkRound_sound_weak0 d H L2 b (1 - h) h (lU Y) (lV Y) (lW Y) (lb Y) (lc Y) (la Y)
      (lU Z) (lV Z) (lW Z) (lb Z) (lc Z) (la Z)
      hdmem hHmem hHl hL2mem hpair hinit
  have hEq : b' = B'' := by
    rw [hstep] at heq
    exact Option.some.inj heq
  subst hEq
  refine ⟨?_, ?_⟩
  · unfold BoxFarGood at hPB ⊢
    rw [chkRound_d hstep]
    exact hPB
  · rw [boxRel_iff_boxInitMem hbest hle hz]
    exact ⟨hmem.d,
      { g := hmem.x.base.g, f := hmem.x.base.f, b := hmem.x.base.b,
        c := hmem.x.base.c, a := hmem.x.base.a, W := hmem.x.base.W,
        L := hmem.x.base.L },
      { g := hmem.y.base.g, f := hmem.y.base.f, b := hmem.y.base.b,
        c := hmem.y.base.c, a := hmem.y.base.a, W := hmem.y.base.W,
        L := hmem.y.base.L }⟩

/-- A failed `chkRound` has no feasible point. -/
theorem boxRel_chkRound_none
    (hM337 : M337) (hM338 : M338) (hM340 : M340)
    {d H L2 : I} {b : Box} {z : Fin 13 → ℝ}
    (hd : d = b.d) (hH : H = isub (cI 1) d)
    (hL2 : L2 = imul (imul (cI 2) d) H)
    (hPB : BoxFarGood b) (hfeas : FeasibleYR z)
    (hrel : BoxRel b z)
    (hnone : Cert.chkRound d H L2 b = none) :
    False := by
  obtain ⟨⟨X, h, Y, Z, hcap, hbh, hbest, hle, hz⟩, hz0lo, hz0hi⟩ := hfeas
  have hz0 : z 0 = 1 - h := by rw [hz]; rfl
  have hd1 : 1 / 20 ≤ 1 - h := by rw [← hz0]; exact hz0lo
  have hd2 : 1 - h ≤ 1 / 4 := by rw [← hz0]; exact hz0hi
  have hpos : 0 < h := by linarith
  have hinit := (boxRel_iff_boxInitMem hbest hle hz).1 hrel
  have hpair : PairGeomInv (1 - h) h (lU Y) (lV Y) (lW Y) (lb Y) (lc Y) (la Y)
      (lU Z) (lV Z) (lW Z) (lb Z) (lc Z) (la Z) :=
    pairGeomInv_of_bestLayers hM337 hM338 hM340 hbest hle hd1 hd2
  have hdmem : MemC d (1 - h) := by
    rw [hd]; exact hinit.d
  have hHmem : MemC H h := by
    rw [hH]
    have h1 : MemC (cI (1 : ℤ)) (1 : ℝ) := point_memC 1
    have h := isub_memC h1 hdmem
    simpa using h
  have hHl : 0 < H.l := by
    have hPB' := hPB
    unfold BoxFarGood at hPB'
    rw [hH, hd]
    simp only [isub, cI, Cert.D0] at hPB' ⊢
    norm_num at hPB' ⊢
    linarith [hPB'.2]
  have hL2mem : MemC L2 (2 * (1 - h) * h) := by
    rw [hL2]
    have h2 : MemC (cI (2 : ℤ)) (2 : ℝ) := point_memC 2
    have h := imul_memC (imul_memC h2 hdmem) hHmem
    simpa [mul_assoc] using h
  obtain ⟨B'', heq, -⟩ :=
    chkRound_sound_weak0 d H L2 b (1 - h) h (lU Y) (lV Y) (lW Y) (lb Y) (lc Y) (la Y)
      (lU Z) (lV Z) (lW Z) (lb Z) (lc Z) (la Z)
      hdmem hHmem hHl hL2mem hpair hinit
  rw [hnone] at heq
  cases heq
