-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/InitBaseSound.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.LayPassSound

/-!
# M341: initial U/V independence of `layPass`

At the root box, `chkOpt` only initializes the six visible layer intervals
`g,f,W,b,c,a` (and later `L`); the derived fields `U,V` are zero in
`Cert.zeroLay`.  `layPass` overwrites `U,V` before ever reading them, so its
executable result is definitionally independent of the input `U,V` fields.
This file proves the corresponding weak-initial-membership versions of
`layPass_sound` / `layPass_reject_sound`, which is what the root-box
integration needs.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Work.M341.Far.ChkSound
open Sphere.Work.M341.Far

/-- Initial layer membership excluding the two derived fields `U,V` that
`layPass` overwrites before reading. -/
structure LayInitMem (LI : Cert.Lay) (LR : LayR) : Prop where
  g : MemC LI.g LR.g
  f : MemC LI.f LR.f
  b : MemC LI.b LR.b
  c : MemC LI.c LR.c
  a : MemC LI.a LR.a
  W : MemC LI.W LR.W
  L : MemC LI.L LR.L
  Qz : MemC LI.Qz LR.Qz

/-- Any two input layers differing only in `U,V` give the same `layPass`
result: `U,V` are overwritten before use. -/
theorem layPass_uv_irrel (dI HI lI : Cert.I) (LI0 : Cert.Lay) (u v : Cert.I) :
    Cert.layPass dI HI lI { LI0 with U := u, V := v } =
      Cert.layPass dI HI lI LI0 := rfl

/-- A wide integer interval containing every real `U` in `[0,2]` at scale
`D0 = 2^26`. -/
def wideI : Cert.I := ⟨0, 2 * Cert.D0⟩

lemma layInv_U_bounds {d H U V W b c a : ℝ} (hinv : LayInv d H U V W b c a) :
    0 ≤ U ∧ U ≤ 2 ∧ 0 ≤ V ∧ V ≤ 2 := by
  have hd_lt_one : d < 1 := by linarith [hinv.hH, hinv.hHpos]
  have hU0 : 0 ≤ U := le_trans hinv.hW0 (le_trans hinv.hWV hinv.hVU)
  have hV0 : 0 ≤ V := le_trans hinv.hW0 hinv.hWV
  have hU2 : U ≤ 2 := by linarith [hinv.h2b, hinv.hb0, hd_lt_one]
  have hV2 : V ≤ 2 := by
    have hcabs : 0 ≤ |c| := abs_nonneg c
    linarith [hinv.h2c, hcabs, hd_lt_one]
  exact ⟨hU0, hU2, hV0, hV2⟩

lemma memC_wideI {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    MemC wideI x := by
  rw [memC_mk]
  unfold wideI Cert.D0
  constructor <;> push_cast <;> nlinarith

/-- Weak-initial-state `layPass` preservation: only `g,f,b,c,a,W,L,Qz`
memberships are required initially; `U,V` are supplied by `LayInv`. -/
theorem layPass_sound_weak
    (dI HI lI : Cert.I) (LI0 : Cert.Lay)
    (d H U V W b c a : ℝ) (hd : MemC dI d) (hH : MemC HI H) (hHl : 0 < HI.l)
    (hinv : LayInv d H U V W b c a)
    (hL : MemC lI (mkLayR d H U V W b c a).L)
    (hbase : LayInitMem LI0 (mkLayR d H U V W b c a)) :
    ∃ LI1, Cert.layPass dI HI lI LI0 = some LI1 ∧
      LayBaseMem LI1 (mkLayR d H U V W b c a) := by
  have hLU := layInv_U_bounds hinv
  have hmU : MemC wideI U := memC_wideI hLU.1 hLU.2.1
  have hmV : MemC wideI V := memC_wideI hLU.2.2.1 hLU.2.2.2
  have hfull : LayBaseMem { LI0 with U := wideI, V := wideI }
      (mkLayR d H U V W b c a) :=
    { g := hbase.g, f := hbase.f, b := hbase.b, c := hbase.c, a := hbase.a,
      U := hmU, V := hmV, W := hbase.W, L := hbase.L, Qz := hbase.Qz }
  obtain ⟨LI1, hsome, hmem⟩ :=
    layPass_sound dI HI lI { LI0 with U := wideI, V := wideI }
      d H U V W b c a hd hH hHl hinv hL hfull
  rw [layPass_uv_irrel dI HI lI LI0 wideI wideI] at hsome
  exact ⟨LI1, hsome, hmem⟩

/-- Rejection form of `layPass_sound_weak`. -/
theorem layPass_reject_sound_weak
    (dI HI lI : Cert.I) (LI0 : Cert.Lay)
    (hnone : Cert.layPass dI HI lI LI0 = none) :
    ¬ ∃ (d H U V W b c a : ℝ),
      MemC dI d ∧ MemC HI H ∧ 0 < HI.l ∧ LayInv d H U V W b c a ∧
      MemC lI (mkLayR d H U V W b c a).L ∧
      LayInitMem LI0 (mkLayR d H U V W b c a) := by
  rintro ⟨d, H, U, V, W, b, c, a, hd, hH, hHl, hinv, hL, hbase⟩
  obtain ⟨LI1, hsome, -⟩ :=
    layPass_sound_weak dI HI lI LI0 d H U V W b c a hd hH hHl hinv hL hbase
  rw [hnone] at hsome
  cases hsome

/-- `Qz = H*W - a^2` lies in the reset interval `[0,D0]` for any
`LayInv`. -/
lemma memC_qzReset {d H U V W b c a : ℝ} (hinv : LayInv d H U V W b c a) :
    MemC (⟨0, Cert.D0⟩ : Cert.I) (H * W - a ^ 2) := by
  have hHle1 : H ≤ 1 := by rw [hinv.hH]; linarith [hinv.hd0]
  have hHW1 : H * W ≤ 1 := by nlinarith [hinv.hHpos, hHle1, hinv.hW0, hinv.hW34]
  have hlo : 0 ≤ H * W - a ^ 2 := by linarith [hinv.ha2]
  have hhi : H * W - a ^ 2 ≤ 1 := by nlinarith [hHW1, sq_nonneg a]
  rw [memC_mk]
  unfold Cert.D0
  constructor <;> push_cast <;> nlinarith [hlo, hhi]

/-- Weak-initial-state version of the two consecutive `layPass` calls at the
start of `layCheck` (with `Qz` reset to `[0,D0]`). -/
theorem layCheck_passes_sound_weak
    (dI HI lI : Cert.I) (LI0 : Cert.Lay)
    (d H U V W b c a : ℝ) (hd : MemC dI d) (hH : MemC HI H) (hHl : 0 < HI.l)
    (hinv : LayInv d H U V W b c a)
    (hL : MemC lI (mkLayR d H U V W b c a).L)
    (hbase : LayInitMem LI0 (mkLayR d H U V W b c a)) :
    ∃ L2, (do
      let L1 ← Cert.layPass dI HI lI { LI0 with Qz := (⟨0, Cert.D0⟩ : Cert.I) }
      Cert.layPass dI HI lI L1) = some L2 ∧
      LayBaseMem L2 (mkLayR d H U V W b c a) := by
  have hbaseQz : LayInitMem { LI0 with Qz := (⟨0, Cert.D0⟩ : Cert.I) }
      (mkLayR d H U V W b c a) :=
    { g := hbase.g, f := hbase.f, b := hbase.b, c := hbase.c, a := hbase.a,
      W := hbase.W, L := hbase.L, Qz := memC_qzReset hinv }
  obtain ⟨L1, h1, hb1⟩ :=
    layPass_sound_weak dI HI lI { LI0 with Qz := (⟨0, Cert.D0⟩ : Cert.I) }
      d H U V W b c a hd hH hHl hinv hL hbaseQz
  obtain ⟨L2, h2, hb2⟩ :=
    layPass_sound dI HI lI L1 d H U V W b c a hd hH hHl hinv hL hb1
  refine ⟨L2, ?_, hb2⟩
  simp only [h1]
  exact h2



/-- Minimal initial layer membership: only the six visible interval fields
`g,f,b,c,a,W` and the initial `L` interval are needed at the root; both
`Qz` and `U,V` are initialized/reset inside `layCheck`. -/
structure LayInitMem0 (LI : Cert.Lay) (LR : LayR) : Prop where
  g : MemC LI.g LR.g
  f : MemC LI.f LR.f
  b : MemC LI.b LR.b
  c : MemC LI.c LR.c
  a : MemC LI.a LR.a
  W : MemC LI.W LR.W
  L : MemC LI.L LR.L

lemma layInitMem_of_mem0 {LI : Cert.Lay} {LR : LayR}
    (h : LayInitMem0 LI LR) (hQz : MemC LI.Qz LR.Qz) : LayInitMem LI LR :=
  { g := h.g, f := h.f, b := h.b, c := h.c, a := h.a,
    W := h.W, L := h.L, Qz := hQz }

/-- Minimal-initial-state version of the two `layPass` calls of `layCheck`
(including the `Qz` reset to `[0,D0]` and the overwriting of `U,V`). -/
theorem layCheck_passes_sound_weak0
    (dI HI lI : Cert.I) (LI0 : Cert.Lay)
    (d H U V W b c a : ℝ) (hd : MemC dI d) (hH : MemC HI H) (hHl : 0 < HI.l)
    (hinv : LayInv d H U V W b c a)
    (hL : MemC lI (mkLayR d H U V W b c a).L)
    (hbase : LayInitMem0 LI0 (mkLayR d H U V W b c a)) :
    ∃ L2, (do
      let L1 ← Cert.layPass dI HI lI { LI0 with Qz := (⟨0, Cert.D0⟩ : Cert.I) }
      Cert.layPass dI HI lI L1) = some L2 ∧
      LayBaseMem L2 (mkLayR d H U V W b c a) := by
  have h0 : LayInitMem { LI0 with Qz := (⟨0, Cert.D0⟩ : Cert.I) }
      (mkLayR d H U V W b c a) :=
    { g := hbase.g, f := hbase.f, b := hbase.b, c := hbase.c, a := hbase.a,
      W := hbase.W, L := hbase.L, Qz := memC_qzReset hinv }
  obtain ⟨L1, h1, hb1⟩ :=
    layPass_sound_weak dI HI lI { LI0 with Qz := (⟨0, Cert.D0⟩ : Cert.I) }
      d H U V W b c a hd hH hHl hinv hL h0
  obtain ⟨L2, h2, hb2⟩ :=
    layPass_sound dI HI lI L1 d H U V W b c a hd hH hHl hinv hL hb1
  refine ⟨L2, ?_, hb2⟩
  simp only [h1]
  exact h2

end Sphere.Work.M341.Far.ChkSound
