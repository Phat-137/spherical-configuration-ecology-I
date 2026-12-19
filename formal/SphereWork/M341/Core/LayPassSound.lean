-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/LayPassSound.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.ChkSound
import SphereWork.M341.Core.CertSingle

set_option maxHeartbeats 4000000

namespace Sphere.Work.M341.Far.ChkSound
open Sphere.Work.M341.Far

/-- The single-layer invariant actually used by the `layPass` cut chase.
Compared with `BasicInv` (used by the near-segment M342 files) we drop the
unused `d ≤ 1/20` bound, so the same lemma applies to the far segment
`1/20 ≤ 1 - h ≤ 1/4` of M341. -/
structure LayInv (d H U V W b c a : ℝ) : Prop where
  hH : H = 1 - d
  hHpos : 0 < H
  hd0 : 0 < d
  sum : U + V + W = 2 + d
  hVU : V ≤ U
  hWV : W ≤ V
  hW0 : 0 ≤ W
  hW34 : W ≤ 3 / 4
  hb0 : 0 ≤ b
  ha0 : 0 ≤ a
  h2b : 2 * b ≤ 1 + d - U
  h2c : 2 * |c| ≤ 1 + d - V
  h2a : 2 * a ≤ 1 + d - W
  ha2 : a ^ 2 ≤ W * H
  hdet : (U * V - a ^ 2) * (H * W - a ^ 2) =
    (H * U + V * W + 2 * a ^ 2) * b ^ 2 +
    (H * V + U * W + 2 * a ^ 2) * c ^ 2 +
    6 * a * b * c - (b ^ 2 - c ^ 2) ^ 2

lemma BasicInv.toLayInv {d H U V W b c a : ℝ}
    (h : BasicInv d H U V W b c a) : LayInv d H U V W b c a :=
  { hH := h.hH, hHpos := h.hHpos, hd0 := h.hd0, sum := h.sum, hVU := h.hVU,
    hWV := h.hWV, hW0 := h.hW0, hW34 := h.hW34, hb0 := h.hb0, ha0 := h.ha0,
    h2b := h.h2b, h2c := h.h2c, h2a := h.h2a, ha2 := h.ha2, hdet := h.hdet }

lemma int_max_cast_le {a b : ℤ} {x : ℝ} (ha : (a : ℝ) ≤ x) (hb : (b : ℝ) ≤ x) :
    ((max a b : ℤ) : ℝ) ≤ x := by
  rw [Int.cast_max]; exact max_le ha hb

lemma int_min_cast_le {a b : ℤ} {x : ℝ} (ha : x ≤ (a : ℝ)) (hb : x ≤ (b : ℝ)) :
    x ≤ ((min a b : ℤ) : ℝ) := by
  rw [Int.cast_min]; exact le_min ha hb

lemma exists_bind {α β : Type} {o : Option α} {f : α → Option β} {P : β → Prop}
    (h : ∃ a, o = some a ∧ ∃ b, f a = some b ∧ P b) :
    ∃ b, o.bind f = some b ∧ P b := by
  obtain ⟨a, rfl, b, hb, hP⟩ := h
  exact ⟨b, hb, hP⟩

/-- Tail of `layPass` after the two determinant cuts `N = S*Q` and
`M0 = S*Q0`: the two `S.l > D0/128` conditional blocks and the final `f`
cut.  Every cut is proved to preserve the real base membership. -/
lemma layPass_tail
    (dI HI S Q N Q0 M0 a2 : Cert.I) (Lx : Cert.Lay)
    (d H U V W b c a : ℝ) (hd : MemC dI d) (hH : MemC HI H) (hHl : 0 < HI.l)
    (hinv : LayInv d H U V W b c a)
    (hbase : LayBaseMem Lx (mkLayR d H U V W b c a))
    (hSm : MemC S (U * V - a ^ 2))
    (hQm : MemC Q (H * W - a ^ 2))
    (hNm : MemC N ((U * V - a ^ 2) * (H * W - a ^ 2)))
    (hQ0m : MemC Q0 (H * W - (a ^ 2 + b ^ 2 + c ^ 2)))
    (hM0m : MemC M0 ((U * V - a ^ 2) * (H * W - (a ^ 2 + b ^ 2 + c ^ 2))))
    (ha2m : MemC a2 (a * a)) :
    ∃ L', (do
      let L := Lx
      let L ← if S.l > Cert.D0 / 128 then do
        let Q0v ← Q0.cut (Cert.idiv M0 S)
        let Wv ← L.W.cut (Cert.idiv (Cert.iadd Q0v L.L) HI)
        let Lv ← L.L.cut (Cert.isub (Cert.imul HI Wv) Q0v)
        pure { L with W := Wv, L := Lv }
      else pure L
      let L ← if S.l > Cert.D0 / 128 then do
        let Q1 ← Q.cut (Cert.idiv N S)
        let Qz1 ← L.Qz.cut Q1
        let W1 ← L.W.cut (Cert.idiv (Cert.iadd Q1 a2) HI)
        let a1 ← L.a.cut (Cert.irt (Cert.isub (Cert.imul HI W1) Q1))
        let L := { L with Qz := Qz1, W := W1, a := a1 }
        let g1 ← L.g.cut (Cert.iadd dI (Cert.isub L.W L.f))
        let L := { L with g := g1 }
        let f1 ← L.f.cut (Cert.iadd dI (Cert.isub L.W L.g))
        pure { L with f := f1 }
      else pure L
      pure L) = some L' ∧
      LayBaseMem L' (mkLayR d H U V W b c a) := by
  have hHne : H ≠ 0 := ne_of_gt hinv.hHpos
  have ha0 : 0 ≤ a := hinv.ha0
  have hbaseW : MemC Lx.W W := hbase.W
  have hbaseL : MemC Lx.L (a ^ 2 + b ^ 2 + c ^ 2) := hbase.L
  have hbaseF : MemC Lx.f (1 + d - V) := hbase.f
  have hbaseG : MemC Lx.g (1 + d - U) := hbase.g
  have hbaseQz : MemC Lx.Qz (H * W - a ^ 2) := hbase.Qz
  have hbaseA : MemC Lx.a a := hbase.a
  by_cases hS : S.l > Cert.D0 / 128
  · rw [if_pos hS]
    have hSpos : (0 : ℤ) < S.l := by
      have h0 : Cert.D0 / 128 = (524288 : ℤ) := by decide
      have hS' : (524288 : ℤ) < S.l := by rwa [h0] at hS
      omega
    have hSval_pos : 0 < U * V - a ^ 2 := by
      have h1 := (memC_iff S (U * V - a ^ 2)).1 hSm
      have h2 : (0 : ℝ) < (S.l : ℝ) := by exact_mod_cast hSpos
      have h3 : (0 : ℝ) < 67108864 * (U * V - a ^ 2) := lt_of_lt_of_le h2 h1.1
      nlinarith
    -- 21. Q0 cut against M0 / S
    apply exists_bind
    have hQ0div : MemC (Cert.idiv M0 S) (H * W - (a ^ 2 + b ^ 2 + c ^ 2)) := by
      have h := idiv_memC hM0m hSm hSpos
      convert h using 2
      rw [eq_div_iff (ne_of_gt hSval_pos)]
      ring
    refine Exists.elim (cert_cut_isSome hQ0m hQ0div) ?_
    intro Q01 hQ01
    refine ⟨Q01, hQ01.1, ?_⟩
    -- 22. W cut against (Q0 + L) / H
    apply exists_bind
    have hWdiv : MemC (Cert.idiv (Cert.iadd Q01 Lx.L) HI) W := by
      have h := idiv_memC (iadd_memC hQ01.2 hbaseL) hH hHl
      convert h using 2
      rw [eq_div_iff hHne]
      ring
    refine Exists.elim (cert_cut_isSome hbaseW hWdiv) ?_
    intro W1 hW1
    refine ⟨W1, hW1.1, ?_⟩
    -- 23. L cut against H*W - Q0
    apply exists_bind
    have hLcut : MemC (Cert.isub (Cert.imul HI W1) Q01) (a ^ 2 + b ^ 2 + c ^ 2) := by
      have h := isub_memC (imul_memC hH hW1.2) hQ01.2
      convert h using 2
      ring
    have hLcutL : MemC (Cert.isub (Cert.imul HI W1) Q01) (mkLayR d H U V W b c a).L := hLcut
    refine Exists.elim (cert_cut_isSome hbase.L hLcutL) ?_
    intro Lv1 hLv1
    refine ⟨Lv1, hLv1.1, ?_⟩
    let L1 : Cert.Lay := { Lx with W := W1, L := Lv1 }
    have hW1m : MemC W1 W := hW1.2
    have hLv1m : MemC Lv1 (a ^ 2 + b ^ 2 + c ^ 2) := hLv1.2
    have hb1 : LayBaseMem L1 (mkLayR d H U V W b c a) := { hbase with W := hW1m, L := hLv1m }
    -- 24. Q cut against N / S: first peel the pure bind of the first block
    apply exists_bind
    refine ⟨L1, rfl, ?_⟩
    dsimp only
    rw [if_pos hS]
    apply exists_bind
    have hQdiv : MemC (Cert.idiv N S) (H * W - a ^ 2) := by
      have h := idiv_memC hNm hSm hSpos
      convert h using 2
      rw [eq_div_iff (ne_of_gt hSval_pos)]
      ring
    refine Exists.elim (cert_cut_isSome hQm hQdiv) ?_
    intro Q1 hQ1
    refine ⟨Q1, hQ1.1, ?_⟩
    -- 25. Qz cut against Q
    apply exists_bind
    have hQzb : MemC L1.Qz (H * W - a ^ 2) := hb1.Qz
    refine Exists.elim (cert_cut_isSome hQzb hQ1.2) ?_
    intro Qz1 hQz1
    refine ⟨Qz1, hQz1.1, ?_⟩
    -- 26. W cut against (Q + a^2) / H
    apply exists_bind
    have hWdiv2 : MemC (Cert.idiv (Cert.iadd Q1 a2) HI) W := by
      have h := idiv_memC (iadd_memC hQ1.2 ha2m) hH hHl
      convert h using 2
      rw [eq_div_iff hHne]
      ring
    refine Exists.elim (cert_cut_isSome hb1.W hWdiv2) ?_
    intro W2 hW2
    refine ⟨W2, hW2.1, ?_⟩
    -- 27. a cut against sqrt(H*W - Q)
    apply exists_bind
    have haB : MemC (Cert.irt (Cert.isub (Cert.imul HI W2) Q1)) a := by
      have hW2r : MemC W2 W := hW2.2
      have hsub : MemC (Cert.isub (Cert.imul HI W2) Q1) (a * a) := by
        have h := isub_memC (imul_memC hH hW2r) hQ1.2
        convert h using 2
        ring
      have h := irt_memC hsub
      have hsqrt : Real.sqrt (a * a) = a := Real.sqrt_mul_self ha0
      rwa [hsqrt] at h
    refine Exists.elim (cert_cut_isSome hb1.a haB) ?_
    intro a1 ha1
    refine ⟨a1, ha1.1, ?_⟩
    let L2 : Cert.Lay := { L1 with Qz := Qz1, W := W2, a := a1 }
    have hQz1m : MemC Qz1 (H * W - a ^ 2) := hQz1.2
    have hW2m : MemC W2 W := hW2.2
    have ha1m : MemC a1 a := ha1.2
    have hb2 : LayBaseMem L2 (mkLayR d H U V W b c a) :=
      { hb1 with Qz := hQz1m, W := hW2m, a := ha1m }
    -- 28. g cut against d + W - f
    apply exists_bind
    have hLRW : (mkLayR d H U V W b c a).W = W := rfl
    have hLRf : (mkLayR d H U V W b c a).f = 1 + d - V := rfl
    have hLRg : (mkLayR d H U V W b c a).g = 1 + d - U := rfl
    have hb2Wr : MemC L2.W W := hb2.W
    have hb2fr : MemC L2.f (1 + d - V) := hb2.f
    have hgB : MemC (Cert.iadd dI (Cert.isub L2.W L2.f)) (1 + d - U) := by
      have h := iadd_memC hd (isub_memC hb2Wr hb2fr)
      convert h using 2
      linarith [hinv.sum]
    have hgB' : MemC (Cert.iadd dI (Cert.isub L2.W L2.f)) (mkLayR d H U V W b c a).g := hgB
    refine Exists.elim (cert_cut_isSome hb2.g hgB') ?_
    intro g1 hg1
    refine ⟨g1, hg1.1, ?_⟩
    let L3 : Cert.Lay := { L2 with g := g1 }
    have hg1m : MemC g1 (1 + d - U) := hg1.2
    have hb3 : LayBaseMem L3 (mkLayR d H U V W b c a) := { hb2 with g := hg1m }
    -- 29. final f cut inside the second S.l branch
    have hb3Wr : MemC L3.W W := hb3.W
    have hb3gr : MemC L3.g (1 + d - U) := hb3.g
    have hfB : MemC (Cert.iadd dI (Cert.isub L3.W L3.g)) (1 + d - V) := by
      have h := iadd_memC hd (isub_memC hb3Wr hb3gr)
      convert h using 2
      linarith [hinv.sum]
    have hfB' : MemC (Cert.iadd dI (Cert.isub L3.W L3.g)) (mkLayR d H U V W b c a).f := hfB
    refine Exists.elim (cert_cut_isSome hb3.f hfB') ?_
    intro f1 hf1
    exact ⟨{ L3 with f := f1 }, by simp [L3, L2, hf1.1], { hb3 with f := hf1.2 }⟩
  · rw [if_neg hS]
    refine ⟨Lx, ?_, hbase⟩
    simp [if_neg hS]

/-- `layPass` preserves the real base membership of a layer.

If the real data `(d,H,U,V,W,b,c,a)` satisfy `LayInv` and lie in the
interval box, and the interval `lI` contains `L = a^2+b^2+c^2`, then the
whole `Lay::check` pass returns `some LI1` with `LayBaseMem LI1 LR`.
This includes both `S.l > D0/128` determinant branches. -/
theorem layPass_sound
    (dI HI lI : Cert.I) (LI0 : Cert.Lay)
    (d H U V W b c a : ℝ) (hd : MemC dI d) (hH : MemC HI H) (hHl : 0 < HI.l)
    (hinv : LayInv d H U V W b c a)
    (hL : MemC lI (mkLayR d H U V W b c a).L)
    (hbase : LayBaseMem LI0 (mkLayR d H U V W b c a)) :
    ∃ LI1, Cert.layPass dI HI lI LI0 = some LI1 ∧
      LayBaseMem LI1 (mkLayR d H U V W b c a) := by
  let LR := mkLayR d H U V W b c a
  have hf0 : MemC LI0.f LR.f := hbase.f
  have hg0 : MemC LI0.g LR.g := hbase.g
  have hW0 : MemC LI0.W LR.W := hbase.W
  have hc0 : MemC LI0.c LR.c := hbase.c
  have hb0 : MemC LI0.b LR.b := hbase.b
  have hgdef : LR.g = 1 + d - U := rfl
  have hfdef : LR.f = 1 + d - V := rfl
  have hWdef : LR.W = W := rfl
  have hbdef : LR.b = b := rfl
  have hcdef : LR.c = c := rfl
  have hadef : LR.a = a := rfl
  have h2a : 2 * LR.a ≤ 1 + d - LR.W := by
    rw [hadef, hWdef]; exact hinv.h2a
  have hLdef : LR.L = a ^ 2 + b ^ 2 + c ^ 2 := rfl
  have hW0r : 0 ≤ LR.W := by rw [hWdef]; exact hinv.hW0
  have ha0r : 0 ≤ LR.a := by rw [hadef]; exact hinv.ha0
  have hUdef : LR.U = U := rfl
  have hVdef : LR.V = V := rfl
  have hHpos : 0 < H := hinv.hHpos
  have ha2H : LR.a ^ 2 ≤ LR.W * H := by
    rw [hadef, hWdef]; exact hinv.ha2
  have hWV : LR.W ≤ LR.V := by
    rw [hWdef, hVdef]; exact hinv.hWV
  have hgf : LR.g + LR.f = d + LR.W := by
    rw [hgdef, hfdef, hWdef]; linarith [hinv.sum]
  have hVU : LR.g ≤ LR.f := by
    rw [hgdef, hfdef]; linarith [hinv.hVU]
  have h2b : 2 * LR.b ≤ LR.g := by rw [hbdef, hgdef]; exact hinv.h2b
  have h2c : 2 * |LR.c| ≤ LR.f := by rw [hcdef, hfdef]; exact hinv.h2c
  have h2f : 2 * LR.f ≤ 1 + 2 * d - LR.g := by
    rw [hfdef, hgdef]
    linarith [hinv.sum, hinv.hWV]
  unfold Cert.layPass
  apply exists_bind
  -- cut 1: f
  have hB1 : MemC (Cert.iadd dI (Cert.isub LI0.W LI0.g)) LR.f := by
    have hB : MemC (Cert.iadd dI (Cert.isub LI0.W LI0.g)) (d + (LR.W - LR.g)) :=
      iadd_memC hd (isub_memC hW0 hg0)
    have heq : d + (LR.W - LR.g) = LR.f := by
      rw [hgdef, hfdef, hWdef]; linarith [hinv.sum]
    rwa [heq] at hB
  refine Exists.elim (cert_cut_isSome hf0 hB1) ?_
  intro f1 hf1
  have hf1' : LI0.f.cut (Cert.iadd dI (Cert.isub LI0.W LI0.g)) = some f1 := hf1.1
  refine ⟨f1, hf1', ?_⟩
  let L1 : Cert.Lay := { LI0 with f := f1 }
  have hb1 : LayBaseMem L1 LR := { hbase with f := hf1.2 }
  apply exists_bind
  -- cut 2: g
  have hB2 : MemC (Cert.iadd dI (Cert.isub L1.W L1.f)) LR.g := by
    have hB : MemC (Cert.iadd dI (Cert.isub L1.W L1.f)) (d + (LR.W - LR.f)) :=
      iadd_memC hd (isub_memC hb1.W hb1.f)
    have heq : d + (LR.W - LR.f) = LR.g := by
      rw [hgdef, hfdef, hWdef]; linarith [hinv.sum]
    rwa [heq] at hB
  refine Exists.elim (cert_cut_isSome hb1.g hB2) ?_
  intro g1 hg1
  refine ⟨g1, hg1.1, ?_⟩
  let L2 : Cert.Lay := { L1 with g := g1 }
  have hb2 : LayBaseMem L2 LR := { hb1 with g := hg1.2 }
  apply exists_bind
  -- cut 3: W
  have hB3 : MemC (Cert.isub (Cert.iadd L2.f L2.g) dI) LR.W := by
    have hB : MemC (Cert.isub (Cert.iadd L2.f L2.g) dI) (LR.f + LR.g - d) :=
      isub_memC (iadd_memC hb2.f hb2.g) hd
    have heq : LR.f + LR.g - d = LR.W := by
      rw [hgdef, hfdef, hWdef]; linarith [hinv.sum]
    rwa [heq] at hB
  refine Exists.elim (cert_cut_isSome hb2.W hB3) ?_
  intro W1 hW1
  refine ⟨W1, hW1.1, ?_⟩
  let L3 : Cert.Lay := { L2 with W := W1 }
  have hb3 : LayBaseMem L3 LR := { hb2 with W := hW1.2 }
  apply exists_bind
  -- cut 4: g.restrictTo
  have hlow4 : ((2 * L3.b.l : ℤ) : ℝ) ≤ 67108864 * LR.g := by
    have hbnd : (L3.b.l : ℝ) ≤ 67108864 * LR.b := hb3.b.1
    have h2b' : (2 : ℝ) * LR.b ≤ LR.g := by linarith [h2b]
    have hmul := mul_le_mul_of_nonneg_left h2b' (by norm_num : (0:ℝ) ≤ 67108864)
    push_cast
    linarith
  have hup4 : (67108864 : ℝ) * LR.g ≤ (L3.f.r : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hVU (by norm_num : (0:ℝ) ≤ 67108864)
    exact le_trans h hb3.f.2
  refine Exists.elim (cert_restrict_isSome hb3.g hlow4 hup4) ?_
  intro g2 hg2
  refine ⟨g2, hg2.1, ?_⟩
  let L4 : Cert.Lay := { L3 with g := g2 }
  have hb4 : LayBaseMem L4 LR := { hb3 with g := hg2.2 }
  apply exists_bind
  -- cut 5: f.restrictTo
  have hlow5 : ((max L4.g.l (2 * L4.c.ma) : ℤ) : ℝ) ≤ 67108864 * LR.f := by
    have h1 : (L4.g.l : ℝ) ≤ 67108864 * LR.g := hb4.g.1
    have h2 : (67108864 : ℝ) * LR.g ≤ 67108864 * LR.f :=
      mul_le_mul_of_nonneg_left hVU (by norm_num)
    have hlow1 : (L4.g.l : ℝ) ≤ 67108864 * LR.f := le_trans h1 h2
    have hma := ma_le_abs_memC hb4.c
    have habs : |67108864 * LR.c| = 67108864 * |LR.c| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 67108864)]
    have h2c' : (2:ℝ) * |LR.c| ≤ LR.f := h2c
    have hmul := mul_le_mul_of_nonneg_left h2c' (by norm_num : (0:ℝ) ≤ 67108864)
    have hlow2 : ((2 * L4.c.ma : ℤ) : ℝ) ≤ 67108864 * LR.f := by
      push_cast
      have h3 : (67108864 : ℝ) * (2 * |LR.c|) = 2 * (67108864 * |LR.c|) := by ring
      nlinarith [hma, habs]
    exact int_max_cast_le hlow1 hlow2
  have hup5 : (67108864 : ℝ) * LR.f ≤
      ((Cert.imul (Cert.isub (Cert.iadd (Cert.cI 1) (Cert.iadd dI dI)) L4.g) Cert.half).r : ℝ) := by
    have h1 := point_memC 1
    have h23 : MemC (Cert.iadd (Cert.cI 1) (Cert.iadd dI dI)) (1 + (d + d)) :=
      iadd_memC h1 (iadd_memC hd hd)
    have h4 : MemC (Cert.isub (Cert.iadd (Cert.cI 1) (Cert.iadd dI dI)) L4.g) (1 + (d + d) - LR.g) :=
      isub_memC h23 hb4.g
    have hE := imul_memC h4 half_memC
    have hE' : MemC (Cert.imul (Cert.isub (Cert.iadd (Cert.cI 1) (Cert.iadd dI dI)) L4.g) Cert.half)
        ((1 + 2 * d - LR.g) * (1 / 2)) := by
      convert hE using 2 <;> ring
    have hmath : LR.f ≤ (1 + 2 * d - LR.g) / 2 := by linarith [h2f]
    have hmul := mul_le_mul_of_nonneg_left hmath (by norm_num : (0:ℝ) ≤ 67108864)
    have h2 : (67108864 : ℝ) * ((1 + 2 * d - LR.g) / 2) =
        (67108864 : ℝ) * ((1 + 2 * d - LR.g) * (1 / 2)) := by ring
    rw [h2] at hmul
    exact le_trans hmul hE'.2
  refine Exists.elim (cert_restrict_isSome hb4.f hlow5 hup5) ?_
  intro f2 hf2
  refine ⟨f2, hf2.1, ?_⟩
  let L5 : Cert.Lay := { L4 with f := f2 }
  have hb5 : LayBaseMem L5 LR := { hb4 with f := hf2.2 }
  -- 6. V cut (U,V are pure lets)
  apply exists_bind
  have hU6 : MemC (Cert.isub (Cert.iadd (Cert.cI 1) dI) L5.g) LR.U := by
    have h1 := point_memC 1
    have h := isub_memC (iadd_memC h1 hd) hb5.g
    convert h using 2 <;> rw [hUdef, hgdef]; ring
  have hV6 : MemC (Cert.isub (Cert.iadd (Cert.cI 1) dI) L5.f) LR.V := by
    have h1 := point_memC 1
    have h := isub_memC (iadd_memC h1 hd) hb5.f
    convert h using 2 <;> rw [hVdef, hfdef]; ring
  have hB6 : MemC (Cert.iadd (Cert.isub (Cert.cI 1) L5.W) L5.g) LR.V := by
    have h1 := point_memC 1
    have h := iadd_memC (isub_memC h1 hb5.W) hb5.g
    convert h using 2
    norm_num
    rw [hVdef, hgdef, hWdef]
    linarith [hinv.sum]
  refine Exists.elim (cert_cut_isSome hV6 hB6) ?_
  intro V1 hV1
  refine ⟨V1, hV1.1, ?_⟩
  let L6 : Cert.Lay := { L5 with U := Cert.isub (Cert.iadd (Cert.cI 1) dI) L5.g, V := V1 }
  have hb6 : LayBaseMem L6 LR := { hb5 with U := hU6, V := hV1.2 }
  -- 7. W restrictTo
  apply exists_bind
  have hlow7 : ((Cert.idiv (Cert.isq L6.a) HI).l : ℝ) ≤ 67108864 * LR.W := by
    have hdiv : MemC (Cert.idiv (Cert.isq L6.a) HI) (LR.a ^ 2 / H) := by
      have h := idiv_memC (isq_memC hb6.a) hH hHl
      convert h using 2 <;> ring
    have hle : LR.a ^ 2 / H ≤ LR.W := by
      rw [div_le_iff₀ hinv.hHpos]
      simpa [mul_comm] using ha2H
    exact le_trans hdiv.1 (mul_le_mul_of_nonneg_left hle (by norm_num))
  have hup7 : (67108864 : ℝ) * LR.W ≤ (L6.V.r : ℝ) := by
    have hWV' : LR.W ≤ LR.V := hWV
    have h := mul_le_mul_of_nonneg_left hWV' (by norm_num : (0:ℝ) ≤ 67108864)
    exact le_trans h hb6.V.2
  refine Exists.elim (cert_restrict_isSome hb6.W hlow7 hup7) ?_
  intro W1 hW1
  refine ⟨W1, hW1.1, ?_⟩
  let L7 : Cert.Lay := { L6 with W := W1 }
  have hb7 : LayBaseMem L7 LR := { hb6 with W := hW1.2 }
  -- 8. g cut
  apply exists_bind
  have hB8 : MemC (Cert.iadd dI (Cert.isub L7.W L7.f)) LR.g := by
    have hB : MemC (Cert.iadd dI (Cert.isub L7.W L7.f)) (d + (LR.W - LR.f)) :=
      iadd_memC hd (isub_memC hb7.W hb7.f)
    have heq : d + (LR.W - LR.f) = LR.g := by
      rw [hgdef, hfdef, hWdef]; linarith [hinv.sum]
    rwa [heq] at hB
  refine Exists.elim (cert_cut_isSome hb7.g hB8) ?_
  intro g3 hg3
  refine ⟨g3, hg3.1, ?_⟩
  let L8 : Cert.Lay := { L7 with g := g3 }
  have hb8 : LayBaseMem L8 LR := { hb7 with g := hg3.2 }
  -- 9. f cut
  apply exists_bind
  have hB9 : MemC (Cert.iadd dI (Cert.isub L8.W L8.g)) LR.f := by
    have hB : MemC (Cert.iadd dI (Cert.isub L8.W L8.g)) (d + (LR.W - LR.g)) :=
      iadd_memC hd (isub_memC hb8.W hb8.g)
    have heq : d + (LR.W - LR.g) = LR.f := by
      rw [hgdef, hfdef, hWdef]; linarith [hinv.sum]
    rwa [heq] at hB
  refine Exists.elim (cert_cut_isSome hb8.f hB9) ?_
  intro f3 hf3
  refine ⟨f3, hf3.1, ?_⟩
  let L9 : Cert.Lay := { L8 with f := f3 }
  have hb9 : LayBaseMem L9 LR := { hb8 with f := hf3.2 }
  -- 10. a cut
  apply exists_bind
  have hmin0 : 0 ≤ min ((Cert.imul (Cert.isub (Cert.iadd (Cert.cI 1) dI) L9.W) Cert.half).r)
      ((Cert.irt (Cert.imul L9.W HI)).r) := by
    apply le_min
    · have hE : MemC (Cert.imul (Cert.isub (Cert.iadd (Cert.cI 1) dI) L9.W) Cert.half)
          ((1 + d - LR.W) * (1 / 2)) := by
        have h1 := point_memC 1
        have h := imul_memC (isub_memC (iadd_memC h1 hd) hb9.W) half_memC
        convert h using 2 <;> ring
      have hWle : LR.W ≤ 3 / 4 := by rw [hWdef]; exact hinv.hW34
      have hreal : 0 ≤ (1 + d - LR.W) * (1 / 2) := by
        have hd0 : 0 ≤ d := le_of_lt hinv.hd0
        nlinarith
      have hD : (0:ℝ) ≤ 67108864 * ((1 + d - LR.W) * (1 / 2)) :=
        mul_nonneg (by norm_num) hreal
      have hR : (0:ℝ) ≤ ((Cert.imul (Cert.isub (Cert.iadd (Cert.cI 1) dI) L9.W) Cert.half).r : ℝ) :=
        le_trans hD hE.2
      exact_mod_cast hR
    · have hmem := irt_memC (imul_memC hb9.W hH)
      have hreal : 0 ≤ 67108864 * Real.sqrt (LR.W * H) :=
        mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
      have hR : (0:ℝ) ≤ ((Cert.irt (Cert.imul L9.W HI)).r : ℝ) := le_trans hreal hmem.2
      exact_mod_cast hR
  have haB : MemC ⟨0, min ((Cert.imul (Cert.isub (Cert.iadd (Cert.cI 1) dI) L9.W) Cert.half).r)
      ((Cert.irt (Cert.imul L9.W HI)).r)⟩ LR.a := by
    rw [memC_mk]
    constructor
    · have ha0' : 0 ≤ LR.a := by rw [hadef]; exact hinv.ha0
      have hD : (0:ℝ) ≤ 67108864 * LR.a := mul_nonneg (by norm_num) ha0'
      simpa using hD
    · have h2le1 : 67108864 * LR.a ≤
          ((Cert.imul (Cert.isub (Cert.iadd (Cert.cI 1) dI) L9.W) Cert.half).r : ℝ) := by
        have hE : MemC (Cert.imul (Cert.isub (Cert.iadd (Cert.cI 1) dI) L9.W) Cert.half)
            ((1 + d - LR.W) * (1 / 2)) := by
          have h1 := point_memC 1
          have h := imul_memC (isub_memC (iadd_memC h1 hd) hb9.W) half_memC
          convert h using 2 <;> ring
        have hmath : LR.a ≤ (1 + d - LR.W) / 2 := by linarith [h2a]
        have h1 := mul_le_mul_of_nonneg_left hmath (by norm_num : (0:ℝ) ≤ 67108864)
        have h2 : (67108864 : ℝ) * ((1 + d - LR.W) / 2) =
            (67108864 : ℝ) * ((1 + d - LR.W) * (1 / 2)) := by ring
        rw [h2] at h1; exact le_trans h1 hE.2
      have h2le2 : 67108864 * LR.a ≤ ((Cert.irt (Cert.imul L9.W HI)).r : ℝ) := by
        have hmem := irt_memC (imul_memC hb9.W hH)
        have hsqrt : LR.a ≤ Real.sqrt (LR.W * H) := by
          rw [Real.le_sqrt ha0r (mul_nonneg hW0r (le_of_lt hHpos))]
          simpa [pow_two] using ha2H
        have h1 := mul_le_mul_of_nonneg_left hsqrt (by norm_num : (0:ℝ) ≤ 67108864)
        exact le_trans h1 hmem.2
      exact int_min_cast_le h2le1 h2le2
  refine Exists.elim (cert_cut_isSome hb9.a haB) ?_
  intro a1 ha1
  refine ⟨a1, ha1.1, ?_⟩
  let L10 : Cert.Lay := { L9 with a := a1 }
  have hb10 : LayBaseMem L10 LR := { hb9 with a := ha1.2 }
  -- 11. b cut via CertRules.cut_b
  apply exists_bind
  refine Exists.elim (CertRules.cut_b (gI:=L10.g) (bI:=L10.b) (g:=LR.g) (b:=LR.b)
    hb10.g hb10.b ?_ h2b) ?_
  · have hb0' : 0 ≤ LR.b := by rw [hbdef]; exact hinv.hb0
    rw [hbdef] at hb0'
    exact hb0'
  intro b1 hb1
  refine ⟨b1, hb1.1, ?_⟩
  let L11 : Cert.Lay := { L10 with b := b1 }
  have hb11 : LayBaseMem L11 LR := { hb10 with b := hb1.2 }
  -- 12. c cut via CertRules.cut_c
  apply exists_bind
  refine Exists.elim (CertRules.cut_c (fI:=L11.f) (cI:=L11.c) (f:=LR.f) (c:=LR.c)
    hb11.f hb11.c h2c) ?_
  intro c1 hc1
  refine ⟨c1, hc1.1, ?_⟩
  let L12 : Cert.Lay := { L11 with c := c1 }
  have hb12 : LayBaseMem L12 LR := { hb11 with c := hc1.2 }
  -- 13. L cut
  apply exists_bind
  have hLdef' : LR.L = LR.a ^ 2 + LR.b ^ 2 + LR.c ^ 2 := by
    rw [hLdef, hadef, hbdef, hcdef]
  refine Exists.elim (CertRules.cut_L (aI:=L12.a) (bI:=L12.b) (cI:=L12.c) (LI:=lI)
    (a:=LR.a) (b:=LR.b) (c:=LR.c) (L:=LR.L) hb12.a hb12.b hb12.c hL hLdef') ?_
  intro Lv1 hLv1
  refine ⟨Lv1, hLv1.1, ?_⟩
  let L13 : Cert.Lay := { L12 with L := Lv1 }
  have hb13 : LayBaseMem L13 LR := { hb12 with L := hLv1.2 }
  have hLdef13 : LR.L = LR.a ^ 2 + LR.b ^ 2 + LR.c ^ 2 := by
    rw [hLdef, hadef, hbdef, hcdef]
  -- 14. sqrt a
  apply exists_bind
  refine Exists.elim (CertRules.cut_sqrt_a (bI:=L13.b) (cI:=L13.c) (LI:=L13.L) (aI:=L13.a)
    (a:=LR.a) (b:=LR.b) (c:=LR.c) (L:=LR.L) hb13.a hb13.b hb13.c hb13.L ha0r hLdef13) ?_
  intro a2 h14
  refine ⟨a2, h14.1, ?_⟩
  let L14 : Cert.Lay := { L13 with a := a2 }
  have hb14 : LayBaseMem L14 LR := { hb13 with a := h14.2 }
  -- 15. sqrt b
  apply exists_bind
  have hb0r : 0 ≤ LR.b := by rw [hbdef]; exact hinv.hb0
  refine Exists.elim (CertRules.cut_sqrt_b (aI:=L14.a) (cI:=L14.c) (LI:=L14.L) (bI:=L14.b)
    (a:=LR.a) (b:=LR.b) (c:=LR.c) (L:=LR.L) hb14.a hb14.b hb14.c hb14.L hb0r hLdef13) ?_
  intro b2 h15
  refine ⟨b2, h15.1, ?_⟩
  let L15 : Cert.Lay := { L14 with b := b2 }
  have hb15 : LayBaseMem L15 LR := { hb14 with b := h15.2 }
  -- 16. sqrt c
  apply exists_bind
  refine Exists.elim (CertRules.cut_sqrt_c (aI:=L15.a) (bI:=L15.b) (cI:=L15.c) (LI:=L15.L)
    (a:=LR.a) (b:=LR.b) (c:=LR.c) (L:=LR.L) hb15.a hb15.b hb15.c hb15.L hLdef13) ?_
  intro c2 h16
  refine ⟨c2, h16.1, ?_⟩
  let L16 : Cert.Lay := { L15 with c := c2 }
  have hb16 : LayBaseMem L16 LR := { hb15 with c := h16.2 }
  -- 17. determinant block: N = S*Q
  have ha2m : MemC (Cert.isq L16.a) (LR.a * LR.a) := isq_memC hb16.a
  have hb2m : MemC (Cert.isq L16.b) (LR.b * LR.b) := isq_memC hb16.b
  have hc2m : MemC (Cert.isq L16.c) (LR.c * LR.c) := isq_memC hb16.c
  have hSm : MemC (Cert.isub (Cert.imul L16.U L16.V) (Cert.isq L16.a))
      (LR.U * LR.V - LR.a * LR.a) := isub_memC (imul_memC hb16.U hb16.V) ha2m
  have hQm : MemC (Cert.isub (Cert.imul HI L16.W) (Cert.isq L16.a))
      (H * LR.W - LR.a * LR.a) := isub_memC (imul_memC hH hb16.W) ha2m
  have hHU : MemC (Cert.imul HI L16.U) (H * LR.U) := imul_memC hH hb16.U
  have hVW : MemC (Cert.imul L16.V L16.W) (LR.V * LR.W) := imul_memC hb16.V hb16.W
  have hHV : MemC (Cert.imul HI L16.V) (H * LR.V) := imul_memC hH hb16.V
  have hUW : MemC (Cert.imul L16.U L16.W) (LR.U * LR.W) := imul_memC hb16.U hb16.W
  have htwoa2 : MemC (Cert.iadd (Cert.isq L16.a) (Cert.isq L16.a)) (LR.a * LR.a + LR.a * LR.a) :=
    iadd_memC ha2m ha2m
  have hA1 : MemC (Cert.iadd (Cert.iadd (Cert.imul HI L16.U) (Cert.imul L16.V L16.W)) (Cert.iadd (Cert.isq L16.a) (Cert.isq L16.a)))
      ((H * LR.U + LR.V * LR.W) + (LR.a * LR.a + LR.a * LR.a)) :=
    iadd_memC (iadd_memC hHU hVW) htwoa2
  have hA2 : MemC (Cert.iadd (Cert.iadd (Cert.imul HI L16.V) (Cert.imul L16.U L16.W)) (Cert.iadd (Cert.isq L16.a) (Cert.isq L16.a)))
      ((H * LR.V + LR.U * LR.W) + (LR.a * LR.a + LR.a * LR.a)) :=
    iadd_memC (iadd_memC hHV hUW) htwoa2
  have hTerm1 : MemC (Cert.imul (Cert.iadd (Cert.iadd (Cert.imul HI L16.U) (Cert.imul L16.V L16.W)) (Cert.iadd (Cert.isq L16.a) (Cert.isq L16.a))) (Cert.isq L16.b))
      (((H * LR.U + LR.V * LR.W) + (LR.a * LR.a + LR.a * LR.a)) * (LR.b * LR.b)) :=
    imul_memC hA1 hb2m
  have hTerm2 : MemC (Cert.imul (Cert.iadd (Cert.iadd (Cert.imul HI L16.V) (Cert.imul L16.U L16.W)) (Cert.iadd (Cert.isq L16.a) (Cert.isq L16.a))) (Cert.isq L16.c))
      (((H * LR.V + LR.U * LR.W) + (LR.a * LR.a + LR.a * LR.a)) * (LR.c * LR.c)) :=
    imul_memC hA2 hc2m
  have h6 : MemC (Cert.cI 6) (6 : ℝ) := point_memC 6
  have h6a : MemC (Cert.imul (Cert.cI 6) L16.a) (6 * LR.a) := imul_memC h6 hb16.a
  have h6ab : MemC (Cert.imul (Cert.imul (Cert.cI 6) L16.a) L16.b) (6 * LR.a * LR.b) :=
    imul_memC h6a hb16.b
  have h6abc : MemC (Cert.imul (Cert.imul (Cert.imul (Cert.cI 6) L16.a) L16.b) L16.c) (6 * LR.a * LR.b * LR.c) :=
    imul_memC h6ab hb16.c
  have hN0m : MemC
      (Cert.iadd
        (Cert.iadd
          (Cert.imul (Cert.iadd (Cert.iadd (Cert.imul HI L16.U) (Cert.imul L16.V L16.W)) (Cert.iadd (Cert.isq L16.a) (Cert.isq L16.a))) (Cert.isq L16.b))
          (Cert.imul (Cert.iadd (Cert.iadd (Cert.imul HI L16.V) (Cert.imul L16.U L16.W)) (Cert.iadd (Cert.isq L16.a) (Cert.isq L16.a))) (Cert.isq L16.c)))
        (Cert.imul (Cert.imul (Cert.imul (Cert.cI 6) L16.a) L16.b) L16.c))
      (((H * LR.U + LR.V * LR.W) + (LR.a * LR.a + LR.a * LR.a)) * (LR.b * LR.b) +
       ((H * LR.V + LR.U * LR.W) + (LR.a * LR.a + LR.a * LR.a)) * (LR.c * LR.c) +
       6 * LR.a * LR.b * LR.c) :=
    iadd_memC (iadd_memC hTerm1 hTerm2) h6abc
  let Nval := (H * LR.U + LR.V * LR.W + 2 * LR.a ^ 2) * LR.b ^ 2 +
      (H * LR.V + LR.U * LR.W + 2 * LR.a ^ 2) * LR.c ^ 2 +
      6 * LR.a * LR.b * LR.c - (LR.b ^ 2 - LR.c ^ 2) ^ 2
  have hNm : MemC (Cert.isub
      (Cert.iadd
        (Cert.iadd
          (Cert.imul (Cert.iadd (Cert.iadd (Cert.imul HI L16.U) (Cert.imul L16.V L16.W)) (Cert.iadd (Cert.isq L16.a) (Cert.isq L16.a))) (Cert.isq L16.b))
          (Cert.imul (Cert.iadd (Cert.iadd (Cert.imul HI L16.V) (Cert.imul L16.U L16.W)) (Cert.iadd (Cert.isq L16.a) (Cert.isq L16.a))) (Cert.isq L16.c)))
        (Cert.imul (Cert.imul (Cert.imul (Cert.cI 6) L16.a) L16.b) L16.c))
      (Cert.isq (Cert.isub (Cert.isq L16.b) (Cert.isq L16.c)))) Nval := by
    have h := isub_memC hN0m (isq_memC (isub_memC hb2m hc2m))
    convert h using 1 <;> simp only [Nval] <;> ring
  let Sval := LR.U * LR.V - LR.a ^ 2
  let Qval := H * LR.W - LR.a ^ 2
  have hSQm : MemC (Cert.imul (Cert.isub (Cert.imul L16.U L16.V) (Cert.isq L16.a)) (Cert.isub (Cert.imul HI L16.W) (Cert.isq L16.a))) (Sval * Qval) := by
    have h := imul_memC hSm hQm
    convert h using 1 <;> simp only [Sval, Qval] <;> ring
  have hNval_eq : Nval = Sval * Qval := by
    simp only [Nval, Sval, Qval, hadef, hbdef, hcdef, hUdef, hVdef, hWdef]
    exact hinv.hdet.symm
  have hNr : MemC _ Nval := hNm
  have hSQN : MemC (Cert.imul (Cert.isub (Cert.imul L16.U L16.V) (Cert.isq L16.a)) (Cert.isub (Cert.imul HI L16.W) (Cert.isq L16.a))) Nval := by
    rwa [← hNval_eq] at hSQm
  apply exists_bind
  refine Exists.elim (cert_cut_isSome hNr hSQN) ?_
  intro N1 hN1
  refine ⟨N1, hN1.1, ?_⟩
  -- 18. bi = b^2 + c^2 cut against L - a^2
  apply exists_bind
  have hbim : MemC (Cert.iadd (Cert.isq L16.b) (Cert.isq L16.c)) (b ^ 2 + c ^ 2) := by
    have h := iadd_memC hb2m hc2m
    convert h using 1
    simp only [hbdef, hcdef]
    ring
  have hbiB : MemC (Cert.isub L16.L (Cert.isq L16.a)) (b ^ 2 + c ^ 2) := by
    have h := isub_memC hb16.L ha2m
    convert h using 1
    simp only [hLdef, hadef]
    ring
  refine Exists.elim (cert_cut_isSome hbim hbiB) ?_
  intro bi1 hbi1
  refine ⟨bi1, hbi1.1, ?_⟩
  -- 19. M0 = N - S*bi cut
  let Q0 := Cert.isub (Cert.imul HI L16.W) L16.L
  have hQ0m : MemC Q0 (H * W - LR.L) := isub_memC (imul_memC hH hb16.W) hb16.L
  let M0val := (U * ((1 + d - V) - 2 * d) + V * W + 3 * a ^ 2) * b ^ 2 +
      (V * ((1 + d - U) - 2 * d) + U * W + 3 * a ^ 2) * c ^ 2 +
      6 * a * b * c - (b ^ 2 - c ^ 2) ^ 2
  have hM0_eq1 : M0val = Nval - Sval * (b ^ 2 + c ^ 2) := by
    simp only [M0val, Nval, Sval, hadef, hbdef, hcdef, hUdef, hVdef, hWdef, hinv.hH]
    ring
  have hM0_eq2 : M0val = Sval * (H * W - (a ^ 2 + b ^ 2 + c ^ 2)) := by
    calc M0val = Nval - Sval * (b ^ 2 + c ^ 2) := hM0_eq1
      _ = Sval * Qval - Sval * (b ^ 2 + c ^ 2) := by rw [hNval_eq]
      _ = Sval * (H * W - (a ^ 2 + b ^ 2 + c ^ 2)) := by
          simp only [Qval, hadef, hbdef, hcdef, hUdef, hVdef, hWdef]
          ring
  have hf2d : MemC (Cert.isub L16.f (Cert.iadd dI dI)) (LR.f - (d + d)) :=
    isub_memC hb16.f (iadd_memC hd hd)
  have hg2d : MemC (Cert.isub L16.g (Cert.iadd dI dI)) (LR.g - (d + d)) :=
    isub_memC hb16.g (iadd_memC hd hd)
  have hUf2d : MemC (Cert.imul L16.U (Cert.isub L16.f (Cert.iadd dI dI)))
      (LR.U * (LR.f - (d + d))) := imul_memC hb16.U hf2d
  have hVg2d : MemC (Cert.imul L16.V (Cert.isub L16.g (Cert.iadd dI dI)))
      (LR.V * (LR.g - (d + d))) := imul_memC hb16.V hg2d
  have hVW0 : MemC (Cert.imul L16.V L16.W) (LR.V * LR.W) := imul_memC hb16.V hb16.W
  have hUW0 : MemC (Cert.imul L16.U L16.W) (LR.U * LR.W) := imul_memC hb16.U hb16.W
  have h3a : MemC (Cert.iadd (Cert.iadd (Cert.isq L16.a) (Cert.isq L16.a)) (Cert.isq L16.a))
      (LR.a * LR.a + LR.a * LR.a + LR.a * LR.a) :=
    iadd_memC (iadd_memC ha2m ha2m) ha2m
  have hA1 : MemC (Cert.iadd (Cert.iadd (Cert.imul L16.U (Cert.isub L16.f (Cert.iadd dI dI)))
      (Cert.imul L16.V L16.W)) (Cert.iadd (Cert.iadd (Cert.isq L16.a) (Cert.isq L16.a)) (Cert.isq L16.a)))
      (LR.U * (LR.f - (d + d)) + LR.V * LR.W + (LR.a * LR.a + LR.a * LR.a + LR.a * LR.a)) :=
    iadd_memC (iadd_memC hUf2d hVW0) h3a
  have hA2 : MemC (Cert.iadd (Cert.iadd (Cert.imul L16.V (Cert.isub L16.g (Cert.iadd dI dI)))
      (Cert.imul L16.U L16.W)) (Cert.iadd (Cert.iadd (Cert.isq L16.a) (Cert.isq L16.a)) (Cert.isq L16.a)))
      (LR.V * (LR.g - (d + d)) + LR.U * LR.W + (LR.a * LR.a + LR.a * LR.a + LR.a * LR.a)) :=
    iadd_memC (iadd_memC hVg2d hUW0) h3a
  have hMt1 : MemC (Cert.imul (Cert.iadd (Cert.iadd (Cert.imul L16.U (Cert.isub L16.f (Cert.iadd dI dI)))
      (Cert.imul L16.V L16.W)) (Cert.iadd (Cert.iadd (Cert.isq L16.a) (Cert.isq L16.a)) (Cert.isq L16.a))) (Cert.isq L16.b))
      ((LR.U * (LR.f - (d + d)) + LR.V * LR.W + (LR.a * LR.a + LR.a * LR.a + LR.a * LR.a)) * (LR.b * LR.b)) :=
    imul_memC hA1 hb2m
  have hMt2 : MemC (Cert.imul (Cert.iadd (Cert.iadd (Cert.imul L16.V (Cert.isub L16.g (Cert.iadd dI dI)))
      (Cert.imul L16.U L16.W)) (Cert.iadd (Cert.iadd (Cert.isq L16.a) (Cert.isq L16.a)) (Cert.isq L16.a))) (Cert.isq L16.c))
      ((LR.V * (LR.g - (d + d)) + LR.U * LR.W + (LR.a * LR.a + LR.a * LR.a + LR.a * LR.a)) * (LR.c * LR.c)) :=
    imul_memC hA2 hc2m
  let M0pre := (LR.U * (LR.f - (d + d)) + LR.V * LR.W + (LR.a * LR.a + LR.a * LR.a + LR.a * LR.a)) * (LR.b * LR.b) +
      (LR.V * (LR.g - (d + d)) + LR.U * LR.W + (LR.a * LR.a + LR.a * LR.a + LR.a * LR.a)) * (LR.c * LR.c) +
      6 * LR.a * LR.b * LR.c
  have hM0pre : MemC (Cert.iadd
      (Cert.iadd
        (Cert.imul (Cert.iadd (Cert.iadd (Cert.imul L16.U (Cert.isub L16.f (Cert.iadd dI dI))) (Cert.imul L16.V L16.W)) (Cert.iadd (Cert.iadd (Cert.isq L16.a) (Cert.isq L16.a)) (Cert.isq L16.a))) (Cert.isq L16.b))
        (Cert.imul (Cert.iadd (Cert.iadd (Cert.imul L16.V (Cert.isub L16.g (Cert.iadd dI dI))) (Cert.imul L16.U L16.W)) (Cert.iadd (Cert.iadd (Cert.isq L16.a) (Cert.isq L16.a)) (Cert.isq L16.a))) (Cert.isq L16.c)))
      (Cert.imul (Cert.imul (Cert.imul (Cert.cI 6) L16.a) L16.b) L16.c)) M0pre :=
    iadd_memC (iadd_memC hMt1 hMt2) h6abc
  have hM0m : MemC (Cert.isub
      (Cert.iadd
        (Cert.iadd
          (Cert.imul (Cert.iadd (Cert.iadd (Cert.imul L16.U (Cert.isub L16.f (Cert.iadd dI dI))) (Cert.imul L16.V L16.W)) (Cert.iadd (Cert.iadd (Cert.isq L16.a) (Cert.isq L16.a)) (Cert.isq L16.a))) (Cert.isq L16.b))
          (Cert.imul (Cert.iadd (Cert.iadd (Cert.imul L16.V (Cert.isub L16.g (Cert.iadd dI dI))) (Cert.imul L16.U L16.W)) (Cert.iadd (Cert.iadd (Cert.isq L16.a) (Cert.isq L16.a)) (Cert.isq L16.a))) (Cert.isq L16.c)))
        (Cert.imul (Cert.imul (Cert.imul (Cert.cI 6) L16.a) L16.b) L16.c))
      (Cert.isq (Cert.isub (Cert.isq L16.b) (Cert.isq L16.c)))) M0val := by
    have h := isub_memC hM0pre (isq_memC (isub_memC hb2m hc2m))
    convert h using 1
    simp only [M0val, M0pre, hadef, hbdef, hcdef, hUdef, hVdef, hWdef, hfdef, hgdef]
    ring
  apply exists_bind
  have hM0B1 : MemC (Cert.isub N1 (Cert.imul
      (Cert.isub (Cert.imul L16.U L16.V) (Cert.isq L16.a)) bi1)) M0val := by
    have h := isub_memC hN1.2 (imul_memC hSm hbi1.2)
    rw [hM0_eq1]
    convert h using 2
    simp only [Sval]
    ring
  refine Exists.elim (cert_cut_isSome hM0m hM0B1) ?_
  intro M01 hM01
  refine ⟨M01, hM01.1, ?_⟩
  -- 20. M0 cut against Q0*S
  apply exists_bind
  have hM0B2 : MemC (Cert.imul Q0 (Cert.isub (Cert.imul L16.U L16.V) (Cert.isq L16.a)))
      M0val := by
    have h := imul_memC hQ0m hSm
    rw [hM0_eq2]
    have h' : MemC (Cert.imul Q0 (Cert.isub (Cert.imul L16.U L16.V) (Cert.isq L16.a)))
        (Sval * (H * W - LR.L)) := by
      convert h using 1 <;> ring
    convert h' using 2
    rw [hLdef]
  refine Exists.elim (cert_cut_isSome hM01.2 hM0B2) ?_
  intro M02 hM02
  refine ⟨M02, hM02.1, ?_⟩
  -- assemble the remaining conditional blocks and final f cut
  have hSm_t : MemC (Cert.isub (Cert.imul L16.U L16.V) (Cert.isq L16.a)) (U * V - a ^ 2) := by
    simpa only [hadef, hbdef, hcdef, hUdef, hVdef, pow_two] using hSm
  have hQm_t : MemC (Cert.isub (Cert.imul HI L16.W) (Cert.isq L16.a)) (H * W - a ^ 2) := by
    simpa only [hadef, hbdef, hcdef, hWdef, pow_two] using hQm
  have hNm_t : MemC N1 ((U * V - a ^ 2) * (H * W - a ^ 2)) := by
    have h := hN1.2
    rw [hNval_eq] at h
    simpa only [Sval, Qval, hadef, hbdef, hcdef, hUdef, hVdef, hWdef, pow_two] using h
  have hQ0m_t : MemC Q0 (H * W - (a ^ 2 + b ^ 2 + c ^ 2)) := by
    have h := hQ0m
    rwa [hLdef] at h
  have hM0m_t : MemC M02 ((U * V - a ^ 2) * (H * W - (a ^ 2 + b ^ 2 + c ^ 2))) := by
    have h := hM02.2
    rw [hM0_eq2] at h
    simpa only [Sval, hadef, hbdef, hcdef, hUdef, hVdef, hWdef, pow_two] using h
  have ha2m_t : MemC (Cert.isq L16.a) (a * a) := by
    simpa only [hadef, pow_two] using ha2m
  exact layPass_tail dI HI
    (Cert.isub (Cert.imul L16.U L16.V) (Cert.isq L16.a))
    (Cert.isub (Cert.imul HI L16.W) (Cert.isq L16.a))
    N1 Q0 M02 (Cert.isq L16.a) L16
    d H U V W b c a hd hH hHl hinv hb16 hSm_t hQm_t hNm_t hQ0m_t hM0m_t ha2m_t

/-- Resetting `Qz` to `[0, D0]` preserves base membership: `Qz = H*W - a^2`
lies in `[0,1]`.  This is the initial state of the first `layPass` call in
`layCheck`. -/
lemma layBaseMem_qzReset (LI0 : Cert.Lay) (d H U V W b c a : ℝ)
    (hinv : LayInv d H U V W b c a)
    (hbase : LayBaseMem LI0 (mkLayR d H U V W b c a)) :
    LayBaseMem { LI0 with Qz := ⟨0, Cert.D0⟩ } (mkLayR d H U V W b c a) := by
  have hHle1 : H ≤ 1 := by rw [hinv.hH]; linarith [hinv.hd0]
  have hHW1 : H * W ≤ 1 := by nlinarith [hinv.hHpos, hHle1, hinv.hW0, hinv.hW34]
  have hlo : 0 ≤ H * W - a ^ 2 := by linarith [hinv.ha2]
  have hhi : H * W - a ^ 2 ≤ 1 := by nlinarith [hHW1, sq_nonneg a]
  have hmem : MemC (⟨0, Cert.D0⟩ : Cert.I) (H * W - a ^ 2) := by
    rw [memC_mk]
    unfold Cert.D0
    constructor <;> push_cast <;> nlinarith [hlo, hhi]
  exact { hbase with Qz := hmem }

/-- `layPass` when the initial `Qz` interval is reset to `[0, D0]`. -/
theorem layPass_sound_qzReset
    (dI HI lI : Cert.I) (LI0 : Cert.Lay)
    (d H U V W b c a : ℝ) (hd : MemC dI d) (hH : MemC HI H) (hHl : 0 < HI.l)
    (hinv : LayInv d H U V W b c a)
    (hL : MemC lI (mkLayR d H U V W b c a).L)
    (hbase : LayBaseMem LI0 (mkLayR d H U V W b c a)) :
    ∃ LI1, Cert.layPass dI HI lI { LI0 with Qz := ⟨0, Cert.D0⟩ } = some LI1 ∧
      LayBaseMem LI1 (mkLayR d H U V W b c a) :=
  layPass_sound dI HI lI { LI0 with Qz := ⟨0, Cert.D0⟩ } d H U V W b c a
    hd hH hHl hinv hL (layBaseMem_qzReset LI0 d H U V W b c a hinv hbase)

/-- Contrapositive (rejection) form: if `layPass` returns `none`, then no
real point satisfying `LayInv` and the base memberships can lie in the box.
This is the "no division with insufficient denominator, every failed cut
means empty intersection" content of the checker. -/
theorem layPass_reject_sound
    (dI HI lI : Cert.I) (LI0 : Cert.Lay)
    (hnone : Cert.layPass dI HI lI LI0 = none) :
    ¬ ∃ (d H U V W b c a : ℝ),
      MemC dI d ∧ MemC HI H ∧ 0 < HI.l ∧ LayInv d H U V W b c a ∧
      MemC lI (mkLayR d H U V W b c a).L ∧
      LayBaseMem LI0 (mkLayR d H U V W b c a) := by
  rintro ⟨d, H, U, V, W, b, c, a, hd, hH, hHl, hinv, hL, hbase⟩
  obtain ⟨LI1, hsome, -⟩ :=
    layPass_sound dI HI lI LI0 d H U V W b c a hd hH hHl hinv hL hbase
  rw [hnone] at hsome
  cases hsome

/-- The two consecutive `layPass` calls at the start of `layCheck` preserve
the real base membership (with the initial `Qz` reset). -/
theorem layCheck_passes_sound
    (dI HI lI : Cert.I) (LI0 : Cert.Lay)
    (d H U V W b c a : ℝ) (hd : MemC dI d) (hH : MemC HI H) (hHl : 0 < HI.l)
    (hinv : LayInv d H U V W b c a)
    (hL : MemC lI (mkLayR d H U V W b c a).L)
    (hbase : LayBaseMem LI0 (mkLayR d H U V W b c a)) :
    ∃ L2, (do
      let L1 ← Cert.layPass dI HI lI { LI0 with Qz := ⟨0, Cert.D0⟩ }
      Cert.layPass dI HI lI L1) = some L2 ∧
      LayBaseMem L2 (mkLayR d H U V W b c a) := by
  obtain ⟨L1, h1, hb1⟩ :=
    layPass_sound_qzReset dI HI lI LI0 d H U V W b c a hd hH hHl hinv hL hbase
  obtain ⟨L2, h2, hb2⟩ :=
    layPass_sound dI HI lI L1 d H U V W b c a hd hH hHl hinv hL hb1
  refine ⟨L2, ?_, hb2⟩
  simp only [h1]
  show Cert.layPass dI HI lI L1 = some L2
  exact h2

end Sphere.Work.M341.Far.ChkSound
