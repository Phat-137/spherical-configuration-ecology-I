-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/LayCheckSound.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.LayPassSound
import SphereWork.M341.Core.InitBaseSound

set_option maxHeartbeats 8000000

namespace Sphere.Work.M341.Far.ChkSound
open Sphere.Work.M341.Far

/-- Real value of `Ecost` (`Z = (2+d)/3 - W`, `r = U - V`). -/
noncomputable def ecostR (d U V W : ℝ) : ℝ :=
  (3 * ((2 + d) / 3 - W) ^ 2 + (U - V) ^ 2) / 2

/-- Real value of the `chk` scalar `z = 2E - T^2/3 + 4L + (2T-3L/H)(L/H)`. -/
noncomputable def chkZR (d H U V W b c a : ℝ) : ℝ :=
  let L := a ^ 2 + b ^ 2 + c ^ 2
  2 * ecostR d U V W - (2 + d) ^ 2 / 3 + 4 * L +
    (2 * (2 + d) - 3 * (L / H)) * (L / H)

/-- Real value of the second-loop scalar `delta`. -/
noncomputable def deltaR (d H U V W b c a : ℝ) : ℝ :=
  (1 - 4 * d) ^ 2 / 3 + ecostR d U V W +
    4 * (d * H - (a ^ 2 + b ^ 2 + c ^ 2))

/-- Geometric invariants of one layer needed by `layCheck`, `oneStep` and
`chkSecondOne` (all consequences of M336-M340). -/
structure LayerGeomInv (d H U V W b c a : ℝ) : Prop where
  basic : BasicInv d H U V W b c a
  hR00 : 0 ≤ U - b ^ 2 / H
  hR11 : 0 ≤ V - c ^ 2 / H
  hR22 : 0 ≤ W - a ^ 2 / H
  hq0 : 0 ≤ 1 - (1 - U) ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2) - b ^ 2
  hq1 : 0 ≤ 1 - (1 - V) ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2) - c ^ 2
  hq2 : 0 ≤ 1 - (1 - W) ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2) - a ^ 2
  hP0 : 0 ≤ (mkLayR d H U V W b c a).P
  hPle : (mkLayR d H U V W b c a).P ≤ 2 * (mkLayR d H U V W b c a).L
  hD0 : 0 ≤ (mkLayR d H U V W b c a).D
  hDle : (mkLayR d H U V W b c a).D ≤ 4
  hr0 : 0 ≤ U - V
  hr1 : U - V ≤ 1
  hZ0 : W ≤ (2 + d) / 3
  hdelta0 : 0 ≤ deltaR d H U V W b c a
  hdelta_b : (1 + d - U) ^ 2 - 4 * b ^ 2 ≤ deltaR d H U V W b c a
  hdelta_c : (1 + d - V) ^ 2 - 4 * c ^ 2 ≤ deltaR d H U V W b c a
  hdelta_a : (1 + d - W) ^ 2 - 4 * a ^ 2 ≤ deltaR d H U V W b c a
  hDchk : (mkLayR d H U V W b c a).D = chkZR d H U V W b c a - 4 * (mkLayR d H U V W b c a).P / H
  hR2test : |2 * (mkLayR d H U V W b c a).R2 - (mkLayR d H U V W b c a).T * (mkLayR d H U V W b c a).P| ≤
    (mkLayR d H U V W b c a).P * Real.sqrt (mkLayR d H U V W b c a).D

/-- Cross-layer geometric invariants needed by `chkRound` (M338/M340). -/
structure PairGeomInv (d H U V W b c a U' V' W' b' c' a' : ℝ) : Prop where
  invx : LayerGeomInv d H U V W b c a
  invy : LayerGeomInv d H U' V' W' b' c' a'
  hLsum : (a ^ 2 + b ^ 2 + c ^ 2) + (a' ^ 2 + b' ^ 2 + c' ^ 2) = 2 * d * H
  hLorder : (a ^ 2 + b ^ 2 + c ^ 2) ≤ (a' ^ 2 + b' ^ 2 + c' ^ 2)
  hD_eq : (mkLayR d H U V W b c a).D = (mkLayR d H U' V' W' b' c' a').D
  hP_eq : (mkLayR d H U V W b c a).P = (mkLayR d H U' V' W' b' c' a').P
  hR2sum : (mkLayR d H U V W b c a).R2 + (mkLayR d H U' V' W' b' c' a').R2 =
    2 * (mkLayR d H U V W b c a).P
  hEge : ecostR d U' V' W' ≤ ecostR d U V W
  hEbal : ecostR d U V W - ecostR d U' V' W' = 8 * (d * H - (a ^ 2 + b ^ 2 + c ^ 2))

lemma int_nn_of_memC {A : Cert.I} {x : ℝ} (h : MemC A x) (hx : 0 ≤ x) : 0 ≤ A.r := by
  have h1 := h.2
  have h2 : (0 : ℝ) ≤ 67108864 * x := mul_nonneg (by norm_num) hx
  have h3 : (0 : ℝ) ≤ (A.r : ℝ) := le_trans h2 h1
  exact_mod_cast h3

lemma int_np_of_memC {A : Cert.I} {x : ℝ} (h : MemC A x) (hx : x ≤ 0) : A.l ≤ 0 := by
  have h1 := h.1
  have h2 : 67108864 * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) hx
  have h3 : ((A.l : ℤ) : ℝ) ≤ 0 := le_trans h1 h2
  exact_mod_cast h3

lemma Qz_memC_zero_one {d H U V W b c a : ℝ} (hinv : LayerGeomInv d H U V W b c a) :
    MemC (Cert.I.mk 0 Cert.D0) (H * W - a ^ 2) := by
  rw [memC_mk]
  have hH : H = 1 - d := hinv.basic.hH
  have hd0 := hinv.basic.hd0
  have hW0 := hinv.basic.hW0
  have hW34 := hinv.basic.hW34
  have ha2 := hinv.basic.ha2
  have hHW : a ^ 2 ≤ H * W := by
    calc a ^ 2 ≤ W * H := ha2
      _ = H * W := by ring
  have hHs : H ≤ 1 := by linarith
  have hx0 : 0 ≤ H * W - a ^ 2 := sub_nonneg.mpr hHW
  have hx1 : H * W - a ^ 2 ≤ 1 := by
    have h1 : H * W ≤ 1 * W := mul_le_mul_of_nonneg_right hHs hW0
    nlinarith
  have hD0 : (0 : ℝ) ≤ 67108864 := by norm_num
  constructor
  · have := mul_nonneg hD0 hx0
    simpa using this
  · calc 67108864 * (H * W - a ^ 2) ≤ 67108864 * 1 :=
          mul_le_mul_of_nonneg_left hx1 hD0
      _ = ((Cert.D0 : ℤ) : ℝ) := by unfold Cert.D0; norm_num

lemma bind_cut {A B : Cert.I} {x : ℝ} {α : Type} {f : Cert.I → Option α} {P : α → Prop}
    (hA : MemC A x) (hB : MemC B x)
    (h : ∀ C, MemC C x → ∃ b, f C = some b ∧ P b) :
    ∃ b, (A.cut B).bind f = some b ∧ P b := by
  obtain ⟨C, hC, hCm⟩ := cert_cut_isSome hA hB
  obtain ⟨b, hb, hP⟩ := h C hCm
  exact ⟨b, by rw [hC]; exact hb, hP⟩

lemma memC_of_scaled_bounds {l r : ℤ} {x : ℝ}
    (hl : (l : ℝ) ≤ 67108864 * x) (hr : 67108864 * x ≤ (r : ℝ)) :
    MemC (Cert.I.mk l r) x := by
  rw [memC_mk]; exact ⟨hl, hr⟩

lemma memC_0_2D0 {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) :
    MemC (Cert.I.mk 0 (2 * Cert.D0)) x := by
  apply memC_of_scaled_bounds
  · have := mul_nonneg (by norm_num : (0:ℝ) ≤ 67108864) h0
    simpa using this
  · have h := mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 67108864)
    have hc : ((2 * Cert.D0 : ℤ) : ℝ) = 67108864 * 2 := by
      unfold Cert.D0; push_cast; ring
    rw [hc]; simpa using h

lemma memC_0_4D0 {x : ℝ} (h0 : 0 ≤ x) (h4 : x ≤ 4) :
    MemC (Cert.I.mk 0 (4 * Cert.D0)) x := by
  apply memC_of_scaled_bounds
  · have := mul_nonneg (by norm_num : (0:ℝ) ≤ 67108864) h0
    simpa using this
  · have h := mul_le_mul_of_nonneg_left h4 (by norm_num : (0:ℝ) ≤ 67108864)
    have hc : ((4 * Cert.D0 : ℤ) : ℝ) = 67108864 * 4 := by
      unfold Cert.D0; push_cast; ring
    rw [hc]; simpa using h

lemma memC_0_1 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    MemC (Cert.I.mk 0 Cert.D0) x := by
  apply memC_of_scaled_bounds
  · have := mul_nonneg (by norm_num : (0:ℝ) ≤ 67108864) h0
    simpa using this
  · have h := mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 67108864)
    have hc : ((Cert.D0 : ℤ) : ℝ) = 67108864 := by unfold Cert.D0; norm_num
    rw [hc]; simpa using h

theorem layCheck_sound
    (dI HI lI : Cert.I) (L0 : Cert.Lay)
    (d H U V W b c a : ℝ) (hd : MemC dI d) (hH : MemC HI H) (hHl : 0 < HI.l)
    (hinv : LayerGeomInv d H U V W b c a)
    (hL : MemC lI (mkLayR d H U V W b c a).L)
    (hbase : LayBaseMem L0 (mkLayR d H U V W b c a)) :
    ∃ L1, Cert.layCheck dI HI lI L0 = some L1 ∧
      LayMem L1 (mkLayR d H U V W b c a) := by
  let LR := mkLayR d H U V W b c a
  let dlt : ℝ := LR.f - LR.g + (LR.c * LR.c - LR.b * LR.b) / H
  have hb := hinv.basic
  have hd0 := hb.hd0
  have hd24 := hb.hdhi
  have hHdef : H = 1 - d := hb.hH
  have hHpos : 0 < H := hb.hHpos
  have hsum := hb.sum
  have hVU := hb.hVU
  have hWV := hb.hWV
  have hW0 := hb.hW0
  have hW34 := hb.hW34
  have hb0 := hb.hb0
  have hb14 := hb.hb14
  have ha0 := hb.ha0
  have ha58 := hb.ha58
  have hc38 := hb.hc38
  have h2b := hb.h2b
  have h2c := hb.h2c
  have h2a := hb.h2a
  have ha2 := hb.ha2
  have hdet := hb.hdet
  have hgdef : LR.g = 1 + d - U := rfl
  have hfdef : LR.f = 1 + d - V := rfl
  have hWdef : LR.W = W := rfl
  have hbdef : LR.b = b := rfl
  have hcdef : LR.c = c := rfl
  have hadef : LR.a = a := rfl
  have hUdef : LR.U = U := rfl
  have hVdef : LR.V = V := rfl
  have hLdef : LR.L = a ^ 2 + b ^ 2 + c ^ 2 := rfl
  -- first layPass
  unfold Cert.layCheck
  apply exists_bind
  have hQz1 : MemC (Cert.I.mk 0 Cert.D0) LR.Qz := by
    have h := Qz_memC_zero_one hinv
    simpa [LR, mkLayR] using h
  have hbase1 : LayBaseMem { L0 with Qz := Cert.I.mk 0 Cert.D0 } LR :=
    { hbase with Qz := hQz1 }
  obtain ⟨La, hLa_eq, hLa_mem⟩ :=
    layPass_sound dI HI lI { L0 with Qz := Cert.I.mk 0 Cert.D0 } d H U V W b c a
      hd hH hHl hb.toLayInv hL hbase1
  refine ⟨La, hLa_eq, ?_⟩
  -- second layPass
  apply exists_bind
  obtain ⟨Lb, hLb_eq, hLb_mem⟩ :=
    layPass_sound dI HI lI La d H U V W b c a hd hH hHl hb.toLayInv hL hLa_mem
  refine ⟨Lb, hLb_eq, ?_⟩
  -- basic derived bounds
  have hUle' : U ≤ 1 + d := by linarith [hb.h2b, hb.hb0]
  have hVle : V ≤ U := hVU
  have hU2 : U ≤ 2 := by linarith [hUle', hd24]
  have hW2 : W ≤ 2 := by linarith [hW34]
  have hLh : MemC (Cert.idiv Lb.L HI) (LR.L / H) := idiv_memC hLb_mem.L hH hHl
  -- R00
  have hR00_raw : MemC (Cert.isub Lb.U (Cert.idiv (Cert.isq Lb.b) HI))
      (LR.U - (LR.b * LR.b) / H) :=
    isub_memC hLb_mem.U (idiv_memC (isq_memC hLb_mem.b) hH hHl)
  have hR00_bd : MemC (Cert.I.mk 0 (2 * Cert.D0)) (LR.U - (LR.b * LR.b) / H) := by
    apply memC_0_2D0
    · have h0 : 0 ≤ U - b ^ 2 / H := hinv.hR00
      have hsq : b ^ 2 = b * b := by ring
      rw [hsq] at h0
      exact h0
    · have hb2H : 0 ≤ (LR.b * LR.b) / H :=
        div_nonneg (mul_self_nonneg _) (le_of_lt hHpos)
      linarith [hU2, hb2H]
  apply bind_cut hR00_raw hR00_bd
  intro R00a hR00a
  -- R11
  have hR11_raw : MemC (Cert.isub Lb.V (Cert.idiv (Cert.isq Lb.c) HI))
      (LR.V - (LR.c * LR.c) / H) :=
    isub_memC hLb_mem.V (idiv_memC (isq_memC hLb_mem.c) hH hHl)
  have hR11_bd : MemC (Cert.I.mk 0 (2 * Cert.D0)) (LR.V - (LR.c * LR.c) / H) := by
    apply memC_0_2D0
    · have h0 : 0 ≤ V - c ^ 2 / H := hinv.hR11
      have hsq : c ^ 2 = c * c := by ring
      rw [hsq] at h0
      exact h0
    · have hc2H : 0 ≤ (LR.c * LR.c) / H :=
        div_nonneg (mul_self_nonneg _) (le_of_lt hHpos)
      linarith [hVle, hU2, hc2H]
  apply bind_cut hR11_raw hR11_bd
  intro R11a hR11a
  -- R22
  have hR22_raw : MemC (Cert.isub Lb.W (Cert.idiv (Cert.isq Lb.a) HI))
      (LR.W - (LR.a * LR.a) / H) :=
    isub_memC hLb_mem.W (idiv_memC (isq_memC hLb_mem.a) hH hHl)
  have hR22_bd : MemC (Cert.I.mk 0 (2 * Cert.D0)) (LR.W - (LR.a * LR.a) / H) := by
    apply memC_0_2D0
    · have h0 : 0 ≤ W - a ^ 2 / H := hinv.hR22
      have hsq : a ^ 2 = a * a := by ring
      rw [hsq] at h0
      exact h0
    · have ha2H : 0 ≤ (LR.a * LR.a) / H :=
        div_nonneg (mul_self_nonneg _) (le_of_lt hHpos)
      linarith [hW2, ha2H]
  apply bind_cut hR22_raw hR22_bd
  intro R22a hR22a
  -- R01, R12, R02
  have hR01 : MemC (Cert.isub (Cert.ineg Lb.a) (Cert.idiv (Cert.imul Lb.b Lb.c) HI))
      (LR.R01) := by
    have h := isub_memC (ineg_memC hLb_mem.a) (idiv_memC (imul_memC hLb_mem.b hLb_mem.c) hH hHl)
    simp only [LR, mkLayR] at h ⊢
    convert h using 2 <;> ring
  have hR12 : MemC (Cert.isub (Cert.ineg Lb.b) (Cert.idiv (Cert.imul Lb.c Lb.a) HI))
      (LR.R12) := by
    have h := isub_memC (ineg_memC hLb_mem.b) (idiv_memC (imul_memC hLb_mem.c hLb_mem.a) hH hHl)
    simp only [LR, mkLayR] at h ⊢
    convert h using 2 <;> ring
  have hR02 : MemC (Cert.isub (Cert.ineg Lb.c) (Cert.idiv (Cert.imul Lb.a Lb.b) HI))
      (LR.R02) := by
    have h := isub_memC (ineg_memC hLb_mem.c) (idiv_memC (imul_memC hLb_mem.a hLb_mem.b) hH hHl)
    simp only [LR, mkLayR] at h ⊢
    convert h using 2 <;> ring
  -- p0,p1,p2
  have hp0 : MemC (Cert.isub (Cert.imul (Cert.isub Lb.U (Cert.idiv Lb.L HI)) Lb.b)
      (Cert.imul (Cert.iadd Lb.c Lb.c) Lb.a)) LR.p0 := by
    have h := isub_memC (imul_memC (isub_memC hLb_mem.U hLh) hLb_mem.b)
      (imul_memC (iadd_memC hLb_mem.c hLb_mem.c) hLb_mem.a)
    simp only [LR, mkLayR] at h ⊢
    convert h using 2 <;> ring
  have hp1 : MemC (Cert.isub (Cert.imul (Cert.isub Lb.V (Cert.idiv Lb.L HI)) Lb.c)
      (Cert.imul (Cert.iadd Lb.a Lb.a) Lb.b)) LR.p1 := by
    have h := isub_memC (imul_memC (isub_memC hLb_mem.V hLh) hLb_mem.c)
      (imul_memC (iadd_memC hLb_mem.a hLb_mem.a) hLb_mem.b)
    simp only [LR, mkLayR] at h ⊢
    convert h using 2 <;> ring
  have hp2 : MemC (Cert.isub (Cert.imul (Cert.isub Lb.W (Cert.idiv Lb.L HI)) Lb.a)
      (Cert.imul (Cert.iadd Lb.b Lb.b) Lb.c)) LR.p2 := by
    have h := isub_memC (imul_memC (isub_memC hLb_mem.W hLh) hLb_mem.a)
      (imul_memC (iadd_memC hLb_mem.b hLb_mem.b) hLb_mem.c)
    simp only [LR, mkLayR] at h ⊢
    convert h using 2 <;> ring
  -- q0,q1,q2
  have hq0 : MemC (Cert.isub (Cert.isub (Cert.isub (Cert.cI 1)
      (Cert.isq (Cert.isub (Cert.cI 1) Lb.U))) Lb.L) (Cert.isq Lb.b)) LR.q0 := by
    have h1 := point_memC 1
    have h := isub_memC (isub_memC (isub_memC h1 (isq_memC (isub_memC h1 hLb_mem.U)))
      hLb_mem.L) (isq_memC hLb_mem.b)
    simp only [LR, mkLayR] at h ⊢
    convert h using 2 <;> ring
  have hq1 : MemC (Cert.isub (Cert.isub (Cert.isub (Cert.cI 1)
      (Cert.isq (Cert.isub (Cert.cI 1) Lb.V))) Lb.L) (Cert.isq Lb.c)) LR.q1 := by
    have h1 := point_memC 1
    have h := isub_memC (isub_memC (isub_memC h1 (isq_memC (isub_memC h1 hLb_mem.V)))
      hLb_mem.L) (isq_memC hLb_mem.c)
    simp only [LR, mkLayR] at h ⊢
    convert h using 2 <;> ring
  have hq2 : MemC (Cert.isub (Cert.isub (Cert.isub (Cert.cI 1)
      (Cert.isq (Cert.isub (Cert.cI 1) Lb.W))) Lb.L) (Cert.isq Lb.a)) LR.q2 := by
    have h1 := point_memC 1
    have h := isub_memC (isub_memC (isub_memC h1 (isq_memC (isub_memC h1 hLb_mem.W)))
      hLb_mem.L) (isq_memC hLb_mem.a)
    simp only [LR, mkLayR] at h ⊢
    convert h using 2 <;> ring
  -- q test
  have hq0nn : 0 ≤ LR.q0 := by
    have h := hinv.hq0
    simpa [LR, mkLayR] using h
  have hq1nn : 0 ≤ LR.q1 := by
    have h := hinv.hq1
    simpa [LR, mkLayR] using h
  have hq2nn : 0 ≤ LR.q2 := by
    have h := hinv.hq2
    simpa [LR, mkLayR] using h
  have hq0r : 0 ≤ (Cert.isub (Cert.isub (Cert.isub (Cert.cI 1)
      (Cert.isq (Cert.isub (Cert.cI 1) Lb.U))) Lb.L) (Cert.isq Lb.b)).r :=
    int_nn_of_memC hq0 hq0nn
  have hq1r : 0 ≤ (Cert.isub (Cert.isub (Cert.isub (Cert.cI 1)
      (Cert.isq (Cert.isub (Cert.cI 1) Lb.V))) Lb.L) (Cert.isq Lb.c)).r :=
    int_nn_of_memC hq1 hq1nn
  have hq2r : 0 ≤ (Cert.isub (Cert.isub (Cert.isub (Cert.cI 1)
      (Cert.isq (Cert.isub (Cert.cI 1) Lb.W))) Lb.L) (Cert.isq Lb.a)).r :=
    int_nn_of_memC hq2 hq2nn
  have hqt : ((Cert.isub (Cert.isub (Cert.isub (Cert.cI 1)
      (Cert.isq (Cert.isub (Cert.cI 1) Lb.U))) Lb.L) (Cert.isq Lb.b)).r < 0 ||
      (Cert.isub (Cert.isub (Cert.isub (Cert.cI 1)
      (Cert.isq (Cert.isub (Cert.cI 1) Lb.V))) Lb.L) (Cert.isq Lb.c)).r < 0 ||
      (Cert.isub (Cert.isub (Cert.isub (Cert.cI 1)
      (Cert.isq (Cert.isub (Cert.cI 1) Lb.W))) Lb.L) (Cert.isq Lb.a)).r < 0) = false := by
    have h0 : ¬ ((Cert.isub (Cert.isub (Cert.isub (Cert.cI 1)
      (Cert.isq (Cert.isub (Cert.cI 1) Lb.U))) Lb.L) (Cert.isq Lb.b)).r < 0) := not_lt.mpr hq0r
    have h1 : ¬ ((Cert.isub (Cert.isub (Cert.isub (Cert.cI 1)
      (Cert.isq (Cert.isub (Cert.cI 1) Lb.V))) Lb.L) (Cert.isq Lb.c)).r < 0) := not_lt.mpr hq1r
    have h2 : ¬ ((Cert.isub (Cert.isub (Cert.isub (Cert.cI 1)
      (Cert.isq (Cert.isub (Cert.cI 1) Lb.W))) Lb.L) (Cert.isq Lb.a)).r < 0) := not_lt.mpr hq2r
    simp [h0, h1, h2]
  simp only [hqt, Bool.false_eq_true, if_false]
  -- R22 cut by Qz/H
  have hQzDiv : MemC (Cert.idiv Lb.Qz HI) (LR.W - (LR.a * LR.a) / H) := by
    have h := idiv_memC hLb_mem.Qz hH hHl
    simp only [LR, mkLayR] at h ⊢
    convert h using 2
    field_simp [ne_of_gt hHpos]
  apply bind_cut hR22a hQzDiv
  intro R22b hR22b
  -- T
  have hT : MemC (Cert.isub (Cert.iadd (Cert.cI 2) dI) (Cert.idiv Lb.L HI)) LR.T := by
    have h := isub_memC (iadd_memC (point_memC 2) hd) hLh
    simp only [LR, mkLayR] at h ⊢
    convert h using 2 <;> ring
  -- P
  have hP : MemC (Cert.isub
      (Cert.iadd (Cert.iadd (Cert.imul (Cert.isub Lb.U (Cert.idiv Lb.L HI)) (Cert.isq Lb.b))
        (Cert.imul (Cert.isub Lb.V (Cert.idiv Lb.L HI)) (Cert.isq Lb.c)))
        (Cert.imul (Cert.isub Lb.W (Cert.idiv Lb.L HI)) (Cert.isq Lb.a)))
      (Cert.imul (Cert.imul (Cert.imul (Cert.cI 6) Lb.a) Lb.b) Lb.c)) LR.P := by
    have h6 : MemC (Cert.cI 6) (6 : ℝ) := point_memC 6
    have h6a : MemC (Cert.imul (Cert.cI 6) Lb.a) (6 * LR.a) := imul_memC h6 hLb_mem.a
    have h6ab : MemC (Cert.imul (Cert.imul (Cert.cI 6) Lb.a) Lb.b) (6 * LR.a * LR.b) :=
      imul_memC h6a hLb_mem.b
    have h6abc : MemC (Cert.imul (Cert.imul (Cert.imul (Cert.cI 6) Lb.a) Lb.b) Lb.c)
        (6 * LR.a * LR.b * LR.c) := imul_memC h6ab hLb_mem.c
    have hA : MemC (Cert.imul (Cert.isub Lb.U (Cert.idiv Lb.L HI)) (Cert.isq Lb.b))
        ((LR.U - LR.L / H) * (LR.b * LR.b)) :=
      imul_memC (isub_memC hLb_mem.U hLh) (isq_memC hLb_mem.b)
    have hB : MemC (Cert.imul (Cert.isub Lb.V (Cert.idiv Lb.L HI)) (Cert.isq Lb.c))
        ((LR.V - LR.L / H) * (LR.c * LR.c)) :=
      imul_memC (isub_memC hLb_mem.V hLh) (isq_memC hLb_mem.c)
    have hC : MemC (Cert.imul (Cert.isub Lb.W (Cert.idiv Lb.L HI)) (Cert.isq Lb.a))
        ((LR.W - LR.L / H) * (LR.a * LR.a)) :=
      imul_memC (isub_memC hLb_mem.W hLh) (isq_memC hLb_mem.a)
    have h := isub_memC (iadd_memC (iadd_memC hA hB) hC) h6abc
    simp only [LR, mkLayR] at h ⊢
    convert h using 2 <;> ring
  -- B2
  have hB2raw : MemC (Cert.iadd (Cert.isq Lb.b) (Cert.isq Lb.c))
      (LR.b * LR.b + LR.c * LR.c) :=
    iadd_memC (isq_memC hLb_mem.b) (isq_memC hLb_mem.c)
  have hB2bd : MemC (Cert.isub Lb.L (Cert.isq Lb.a)) (LR.b * LR.b + LR.c * LR.c) := by
    have h := isub_memC hLb_mem.L (isq_memC hLb_mem.a)
    have heq : LR.L - LR.a * LR.a = LR.b * LR.b + LR.c * LR.c := by
      simp only [LR, mkLayR]; ring
    rwa [heq] at h
  apply bind_cut hB2raw hB2bd
  intro B2a hB2a
  -- p00
  have hp00 : MemC (Cert.isub
      (Cert.iadd (Cert.iadd (Cert.imul (Cert.isub Lb.W (Cert.idiv Lb.L HI)) Lb.L)
        (Cert.imul (Cert.isub Lb.V Lb.W) B2a))
        (Cert.imul (Cert.isub Lb.f Lb.g) (Cert.isq Lb.b)))
      (Cert.imul (Cert.imul (Cert.imul (Cert.cI 6) Lb.a) Lb.b) Lb.c)) LR.P := by
    have h6 : MemC (Cert.cI 6) (6 : ℝ) := point_memC 6
    have h6a : MemC (Cert.imul (Cert.cI 6) Lb.a) (6 * LR.a) := imul_memC h6 hLb_mem.a
    have h6ab : MemC (Cert.imul (Cert.imul (Cert.cI 6) Lb.a) Lb.b) (6 * LR.a * LR.b) :=
      imul_memC h6a hLb_mem.b
    have h6abc : MemC (Cert.imul (Cert.imul (Cert.imul (Cert.cI 6) Lb.a) Lb.b) Lb.c)
        (6 * LR.a * LR.b * LR.c) := imul_memC h6ab hLb_mem.c
    have h1 : MemC (Cert.imul (Cert.isub Lb.W (Cert.idiv Lb.L HI)) Lb.L)
        ((LR.W - LR.L / H) * LR.L) := imul_memC (isub_memC hLb_mem.W hLh) hLb_mem.L
    have h2 : MemC (Cert.imul (Cert.isub Lb.V Lb.W) B2a)
        ((LR.V - LR.W) * (LR.b * LR.b + LR.c * LR.c)) :=
      imul_memC (isub_memC hLb_mem.V hLb_mem.W) hB2a
    have h3 : MemC (Cert.imul (Cert.isub Lb.f Lb.g) (Cert.isq Lb.b))
        ((LR.f - LR.g) * (LR.b * LR.b)) :=
      imul_memC (isub_memC hLb_mem.f hLb_mem.g) (isq_memC hLb_mem.b)
    have h := isub_memC (iadd_memC (iadd_memC h1 h2) h3) h6abc
    simp only [LR, mkLayR] at h ⊢
    convert h using 2 <;> ring
  -- P cuts
  apply bind_cut hP hp00
  intro P1 hP1
  have hPbd : MemC (Cert.I.mk 0 (Cert.iadd Lb.L Lb.L).r) LR.P := by
    have hP0 := hinv.hP0
    have hPle := hinv.hPle
    rw [memC_mk]
    constructor
    · exact mul_nonneg (by norm_num) hP0
    · have h1 : 67108864 * LR.P ≤ 67108864 * (2 * LR.L) :=
        mul_le_mul_of_nonneg_left hPle (by norm_num)
      have h2 : 67108864 * (2 * LR.L) = 2 * (67108864 * LR.L) := by ring
      have h3 : 67108864 * LR.L ≤ (Lb.L.r : ℝ) := hLb_mem.L.2
      have h4 : ((Cert.iadd Lb.L Lb.L).r : ℝ) = (Lb.L.r : ℝ) + (Lb.L.r : ℝ) := by
        simp [Cert.iadd]
      rw [h4]
      linarith
  apply bind_cut hP1 hPbd
  intro P2 hP2
  -- R2
  have hR2 : MemC (Cert.iadd (Cert.iadd (Cert.isq (Cert.isub (Cert.imul (Cert.isub Lb.U (Cert.idiv Lb.L HI)) Lb.b) (Cert.imul (Cert.iadd Lb.c Lb.c) Lb.a)))
      (Cert.isq (Cert.isub (Cert.imul (Cert.isub Lb.V (Cert.idiv Lb.L HI)) Lb.c) (Cert.imul (Cert.iadd Lb.a Lb.a) Lb.b))))
      (Cert.isq (Cert.isub (Cert.imul (Cert.isub Lb.W (Cert.idiv Lb.L HI)) Lb.a) (Cert.imul (Cert.iadd Lb.b Lb.b) Lb.c)))) LR.R2 := by
    have h := iadd_memC (iadd_memC (isq_memC hp0) (isq_memC hp1)) (isq_memC hp2)
    simp only [LR, mkLayR] at h ⊢
    convert h using 2 <;> ring
  -- delta
  have hDelta : MemC (Cert.iadd (Cert.isub Lb.f Lb.g)
      (Cert.idiv (Cert.isub (Cert.isq Lb.c) (Cert.isq Lb.b)) HI)) dlt := by
    have h := iadd_memC (isub_memC hLb_mem.f hLb_mem.g)
      (idiv_memC (isub_memC (isq_memC hLb_mem.c) (isq_memC hLb_mem.b)) hH hHl)
    exact h
  -- Dv
  have hDv_raw : MemC (Cert.isub
      (Cert.iadd (Cert.iadd (Cert.iadd (Cert.isq (Cert.iadd (Cert.isub Lb.f Lb.g)
        (Cert.idiv (Cert.isub (Cert.isq Lb.c) (Cert.isq Lb.b)) HI)))
        (Cert.imul (Cert.cI 4) (Cert.isq (Cert.isub (Cert.ineg Lb.a) (Cert.idiv (Cert.imul Lb.b Lb.c) HI)))))
        (Cert.isq R22b))
        (Cert.imul (Cert.cI 4) (Cert.iadd (Cert.isq (Cert.isub (Cert.ineg Lb.b) (Cert.idiv (Cert.imul Lb.c Lb.a) HI)))
          (Cert.isq (Cert.isub (Cert.ineg Lb.c) (Cert.idiv (Cert.imul Lb.a Lb.b) HI))))))
      (Cert.imul (Cert.imul (Cert.cI 2) (Cert.isub (Cert.isub (Cert.iadd (Cert.cI 2) dI) (Cert.idiv Lb.L HI)) R22b)) R22b)) LR.D := by
    have h4 : MemC (Cert.cI 4) (4 : ℝ) := point_memC 4
    have h2 : MemC (Cert.cI 2) (2 : ℝ) := point_memC 2
    have h := isub_memC
      (iadd_memC (iadd_memC (iadd_memC (isq_memC hDelta)
        (imul_memC h4 (isq_memC hR01))) (isq_memC hR22b))
        (imul_memC h4 (iadd_memC (isq_memC hR12) (isq_memC hR02))))
      (imul_memC (imul_memC h2 (isub_memC hT hR22b)) hR22b)
    simp only [LR, mkLayR, dlt] at h ⊢
    convert h using 2 <;> ring
  -- Dv cut
  have hDv_bd : MemC (Cert.I.mk 0 (4 * Cert.D0)) LR.D := by
    apply memC_0_4D0 hinv.hD0 hinv.hDle
  apply bind_cut hDv_raw hDv_bd
  intro Dva hDva
  -- Aiso
  have hAiso : MemC (Cert.iadd (Cert.imul R00a (Cert.isub
      (Cert.iadd (Cert.isub Lb.f Lb.g) (Cert.idiv (Cert.isub (Cert.isq Lb.c) (Cert.isq Lb.b)) HI)) R22b))
      (Cert.imul (Cert.cI 2) (Cert.iadd (Cert.isq (Cert.isub (Cert.ineg Lb.a) (Cert.idiv (Cert.imul Lb.b Lb.c) HI)))
        (Cert.isq (Cert.isub (Cert.ineg Lb.c) (Cert.idiv (Cert.imul Lb.a Lb.b) HI)))))) LR.Aiso := by
    have h2 : MemC (Cert.cI 2) (2 : ℝ) := point_memC 2
    have h := iadd_memC (imul_memC hR00a (isub_memC hDelta hR22b))
      (imul_memC h2 (iadd_memC (isq_memC hR01) (isq_memC hR02)))
    simp only [LR, mkLayR, dlt] at h ⊢
    convert h using 2 <;> ring
  -- final assembly
  have hR00a' : MemC R00a LR.R00 := by simpa [LR, mkLayR, sq] using hR00a
  have hR11a' : MemC R11a LR.R11 := by simpa [LR, mkLayR, sq] using hR11a
  have hR22b' : MemC R22b LR.R22 := by simpa [LR, mkLayR, sq] using hR22b
  refine ⟨{ Lb with
    g := Lb.g, f := Lb.f, b := Lb.b, c := Lb.c, a := Lb.a, U := Lb.U, V := Lb.V, W := Lb.W, L := Lb.L,
    Aiso := Cert.iadd (Cert.imul R00a (Cert.isub
      (Cert.iadd (Cert.isub Lb.f Lb.g) (Cert.idiv (Cert.isub (Cert.isq Lb.c) (Cert.isq Lb.b)) HI)) R22b))
      (Cert.imul (Cert.cI 2) (Cert.iadd (Cert.isq (Cert.isub (Cert.ineg Lb.a) (Cert.idiv (Cert.imul Lb.b Lb.c) HI)))
        (Cert.isq (Cert.isub (Cert.ineg Lb.c) (Cert.idiv (Cert.imul Lb.a Lb.b) HI))))),
    Qz := Lb.Qz,
    R00 := R00a,
    R01 := Cert.isub (Cert.ineg Lb.a) (Cert.idiv (Cert.imul Lb.b Lb.c) HI),
    R02 := Cert.isub (Cert.ineg Lb.c) (Cert.idiv (Cert.imul Lb.a Lb.b) HI),
    R11 := R11a,
    R12 := Cert.isub (Cert.ineg Lb.b) (Cert.idiv (Cert.imul Lb.c Lb.a) HI),
    R22 := R22b,
    q0 := Cert.isub (Cert.isub (Cert.isub (Cert.cI 1) (Cert.isq (Cert.isub (Cert.cI 1) Lb.U))) Lb.L) (Cert.isq Lb.b),
    q1 := Cert.isub (Cert.isub (Cert.isub (Cert.cI 1) (Cert.isq (Cert.isub (Cert.cI 1) Lb.V))) Lb.L) (Cert.isq Lb.c),
    q2 := Cert.isub (Cert.isub (Cert.isub (Cert.cI 1) (Cert.isq (Cert.isub (Cert.cI 1) Lb.W))) Lb.L) (Cert.isq Lb.a),
    rv0 := Lb.b, rv1 := Lb.c, rv2 := Lb.a,
    p0 := Cert.isub (Cert.imul (Cert.isub Lb.U (Cert.idiv Lb.L HI)) Lb.b)
      (Cert.imul (Cert.iadd Lb.c Lb.c) Lb.a),
    p1 := Cert.isub (Cert.imul (Cert.isub Lb.V (Cert.idiv Lb.L HI)) Lb.c)
      (Cert.imul (Cert.iadd Lb.a Lb.a) Lb.b),
    p2 := Cert.isub (Cert.imul (Cert.isub Lb.W (Cert.idiv Lb.L HI)) Lb.a)
      (Cert.imul (Cert.iadd Lb.b Lb.b) Lb.c),
    T := Cert.isub (Cert.iadd (Cert.cI 2) dI) (Cert.idiv Lb.L HI),
    D := Dva, P := P2,
    R2 := Cert.iadd (Cert.iadd (Cert.isq (Cert.isub (Cert.imul (Cert.isub Lb.U (Cert.idiv Lb.L HI)) Lb.b) (Cert.imul (Cert.iadd Lb.c Lb.c) Lb.a)))
      (Cert.isq (Cert.isub (Cert.imul (Cert.isub Lb.V (Cert.idiv Lb.L HI)) Lb.c) (Cert.imul (Cert.iadd Lb.a Lb.a) Lb.b))))
      (Cert.isq (Cert.isub (Cert.imul (Cert.isub Lb.W (Cert.idiv Lb.L HI)) Lb.a) (Cert.imul (Cert.iadd Lb.b Lb.b) Lb.c))),
    A0 := Lb.U, A1 := Lb.V, A2 := Lb.W }, rfl, ?_⟩
  refine ⟨?_, ?_⟩
  · exact { g := hLb_mem.g, f := hLb_mem.f, b := hLb_mem.b, c := hLb_mem.c, a := hLb_mem.a, U := hLb_mem.U, V := hLb_mem.V, W := hLb_mem.W, L := hLb_mem.L, Qz := hLb_mem.Qz }
  · exact ⟨hAiso, hR00a', hR01, hR02, hR11a', hR12, hR22b', hq0, hq1, hq2, hLb_mem.b, hLb_mem.c, hLb_mem.a, hp0, hp1, hp2, hT, hDva, hP2, hR2, hLb_mem.U, hLb_mem.V, hLb_mem.W⟩


theorem layCheck_sound_weak0
    (dI HI lI : Cert.I) (L0 : Cert.Lay)
    (d H U V W b c a : ℝ) (hd : MemC dI d) (hH : MemC HI H) (hHl : 0 < HI.l)
    (hinv : LayerGeomInv d H U V W b c a)
    (hL : MemC lI (mkLayR d H U V W b c a).L)
    (hbase : LayInitMem0 L0 (mkLayR d H U V W b c a)) :
    ∃ L1, Cert.layCheck dI HI lI L0 = some L1 ∧
      LayMem L1 (mkLayR d H U V W b c a) := by
  let LR := mkLayR d H U V W b c a
  let dlt : ℝ := LR.f - LR.g + (LR.c * LR.c - LR.b * LR.b) / H
  have hb := hinv.basic
  have hd0 := hb.hd0
  have hd24 := hb.hdhi
  have hHdef : H = 1 - d := hb.hH
  have hHpos : 0 < H := hb.hHpos
  have hsum := hb.sum
  have hVU := hb.hVU
  have hWV := hb.hWV
  have hW0 := hb.hW0
  have hW34 := hb.hW34
  have hb0 := hb.hb0
  have hb14 := hb.hb14
  have ha0 := hb.ha0
  have ha58 := hb.ha58
  have hc38 := hb.hc38
  have h2b := hb.h2b
  have h2c := hb.h2c
  have h2a := hb.h2a
  have ha2 := hb.ha2
  have hdet := hb.hdet
  have hgdef : LR.g = 1 + d - U := rfl
  have hfdef : LR.f = 1 + d - V := rfl
  have hWdef : LR.W = W := rfl
  have hbdef : LR.b = b := rfl
  have hcdef : LR.c = c := rfl
  have hadef : LR.a = a := rfl
  have hUdef : LR.U = U := rfl
  have hVdef : LR.V = V := rfl
  have hLdef : LR.L = a ^ 2 + b ^ 2 + c ^ 2 := rfl
  -- first layPass
  unfold Cert.layCheck
  apply exists_bind
  have hQz1 : MemC (Cert.I.mk 0 Cert.D0) LR.Qz := by
    have h := Qz_memC_zero_one hinv
    simpa [LR, mkLayR] using h
  have hbase1 : LayInitMem { L0 with Qz := Cert.I.mk 0 Cert.D0 } LR :=
    { g := hbase.g, f := hbase.f, b := hbase.b, c := hbase.c, a := hbase.a,
      W := hbase.W, L := hbase.L, Qz := hQz1 }
  obtain ⟨La, hLa_eq, hLa_mem⟩ :=
    layPass_sound_weak dI HI lI { L0 with Qz := Cert.I.mk 0 Cert.D0 } d H U V W b c a
      hd hH hHl hb.toLayInv hL hbase1
  refine ⟨La, hLa_eq, ?_⟩
  -- second layPass
  apply exists_bind
  obtain ⟨Lb, hLb_eq, hLb_mem⟩ :=
    layPass_sound dI HI lI La d H U V W b c a hd hH hHl hb.toLayInv hL hLa_mem
  refine ⟨Lb, hLb_eq, ?_⟩
  -- basic derived bounds
  have hUle' : U ≤ 1 + d := by linarith [hb.h2b, hb.hb0]
  have hVle : V ≤ U := hVU
  have hU2 : U ≤ 2 := by linarith [hUle', hd24]
  have hW2 : W ≤ 2 := by linarith [hW34]
  have hLh : MemC (Cert.idiv Lb.L HI) (LR.L / H) := idiv_memC hLb_mem.L hH hHl
  -- R00
  have hR00_raw : MemC (Cert.isub Lb.U (Cert.idiv (Cert.isq Lb.b) HI))
      (LR.U - (LR.b * LR.b) / H) :=
    isub_memC hLb_mem.U (idiv_memC (isq_memC hLb_mem.b) hH hHl)
  have hR00_bd : MemC (Cert.I.mk 0 (2 * Cert.D0)) (LR.U - (LR.b * LR.b) / H) := by
    apply memC_0_2D0
    · have h0 : 0 ≤ U - b ^ 2 / H := hinv.hR00
      have hsq : b ^ 2 = b * b := by ring
      rw [hsq] at h0
      exact h0
    · have hb2H : 0 ≤ (LR.b * LR.b) / H :=
        div_nonneg (mul_self_nonneg _) (le_of_lt hHpos)
      linarith [hU2, hb2H]
  apply bind_cut hR00_raw hR00_bd
  intro R00a hR00a
  -- R11
  have hR11_raw : MemC (Cert.isub Lb.V (Cert.idiv (Cert.isq Lb.c) HI))
      (LR.V - (LR.c * LR.c) / H) :=
    isub_memC hLb_mem.V (idiv_memC (isq_memC hLb_mem.c) hH hHl)
  have hR11_bd : MemC (Cert.I.mk 0 (2 * Cert.D0)) (LR.V - (LR.c * LR.c) / H) := by
    apply memC_0_2D0
    · have h0 : 0 ≤ V - c ^ 2 / H := hinv.hR11
      have hsq : c ^ 2 = c * c := by ring
      rw [hsq] at h0
      exact h0
    · have hc2H : 0 ≤ (LR.c * LR.c) / H :=
        div_nonneg (mul_self_nonneg _) (le_of_lt hHpos)
      linarith [hVle, hU2, hc2H]
  apply bind_cut hR11_raw hR11_bd
  intro R11a hR11a
  -- R22
  have hR22_raw : MemC (Cert.isub Lb.W (Cert.idiv (Cert.isq Lb.a) HI))
      (LR.W - (LR.a * LR.a) / H) :=
    isub_memC hLb_mem.W (idiv_memC (isq_memC hLb_mem.a) hH hHl)
  have hR22_bd : MemC (Cert.I.mk 0 (2 * Cert.D0)) (LR.W - (LR.a * LR.a) / H) := by
    apply memC_0_2D0
    · have h0 : 0 ≤ W - a ^ 2 / H := hinv.hR22
      have hsq : a ^ 2 = a * a := by ring
      rw [hsq] at h0
      exact h0
    · have ha2H : 0 ≤ (LR.a * LR.a) / H :=
        div_nonneg (mul_self_nonneg _) (le_of_lt hHpos)
      linarith [hW2, ha2H]
  apply bind_cut hR22_raw hR22_bd
  intro R22a hR22a
  -- R01, R12, R02
  have hR01 : MemC (Cert.isub (Cert.ineg Lb.a) (Cert.idiv (Cert.imul Lb.b Lb.c) HI))
      (LR.R01) := by
    have h := isub_memC (ineg_memC hLb_mem.a) (idiv_memC (imul_memC hLb_mem.b hLb_mem.c) hH hHl)
    simp only [LR, mkLayR] at h ⊢
    convert h using 2 <;> ring
  have hR12 : MemC (Cert.isub (Cert.ineg Lb.b) (Cert.idiv (Cert.imul Lb.c Lb.a) HI))
      (LR.R12) := by
    have h := isub_memC (ineg_memC hLb_mem.b) (idiv_memC (imul_memC hLb_mem.c hLb_mem.a) hH hHl)
    simp only [LR, mkLayR] at h ⊢
    convert h using 2 <;> ring
  have hR02 : MemC (Cert.isub (Cert.ineg Lb.c) (Cert.idiv (Cert.imul Lb.a Lb.b) HI))
      (LR.R02) := by
    have h := isub_memC (ineg_memC hLb_mem.c) (idiv_memC (imul_memC hLb_mem.a hLb_mem.b) hH hHl)
    simp only [LR, mkLayR] at h ⊢
    convert h using 2 <;> ring
  -- p0,p1,p2
  have hp0 : MemC (Cert.isub (Cert.imul (Cert.isub Lb.U (Cert.idiv Lb.L HI)) Lb.b)
      (Cert.imul (Cert.iadd Lb.c Lb.c) Lb.a)) LR.p0 := by
    have h := isub_memC (imul_memC (isub_memC hLb_mem.U hLh) hLb_mem.b)
      (imul_memC (iadd_memC hLb_mem.c hLb_mem.c) hLb_mem.a)
    simp only [LR, mkLayR] at h ⊢
    convert h using 2 <;> ring
  have hp1 : MemC (Cert.isub (Cert.imul (Cert.isub Lb.V (Cert.idiv Lb.L HI)) Lb.c)
      (Cert.imul (Cert.iadd Lb.a Lb.a) Lb.b)) LR.p1 := by
    have h := isub_memC (imul_memC (isub_memC hLb_mem.V hLh) hLb_mem.c)
      (imul_memC (iadd_memC hLb_mem.a hLb_mem.a) hLb_mem.b)
    simp only [LR, mkLayR] at h ⊢
    convert h using 2 <;> ring
  have hp2 : MemC (Cert.isub (Cert.imul (Cert.isub Lb.W (Cert.idiv Lb.L HI)) Lb.a)
      (Cert.imul (Cert.iadd Lb.b Lb.b) Lb.c)) LR.p2 := by
    have h := isub_memC (imul_memC (isub_memC hLb_mem.W hLh) hLb_mem.a)
      (imul_memC (iadd_memC hLb_mem.b hLb_mem.b) hLb_mem.c)
    simp only [LR, mkLayR] at h ⊢
    convert h using 2 <;> ring
  -- q0,q1,q2
  have hq0 : MemC (Cert.isub (Cert.isub (Cert.isub (Cert.cI 1)
      (Cert.isq (Cert.isub (Cert.cI 1) Lb.U))) Lb.L) (Cert.isq Lb.b)) LR.q0 := by
    have h1 := point_memC 1
    have h := isub_memC (isub_memC (isub_memC h1 (isq_memC (isub_memC h1 hLb_mem.U)))
      hLb_mem.L) (isq_memC hLb_mem.b)
    simp only [LR, mkLayR] at h ⊢
    convert h using 2 <;> ring
  have hq1 : MemC (Cert.isub (Cert.isub (Cert.isub (Cert.cI 1)
      (Cert.isq (Cert.isub (Cert.cI 1) Lb.V))) Lb.L) (Cert.isq Lb.c)) LR.q1 := by
    have h1 := point_memC 1
    have h := isub_memC (isub_memC (isub_memC h1 (isq_memC (isub_memC h1 hLb_mem.V)))
      hLb_mem.L) (isq_memC hLb_mem.c)
    simp only [LR, mkLayR] at h ⊢
    convert h using 2 <;> ring
  have hq2 : MemC (Cert.isub (Cert.isub (Cert.isub (Cert.cI 1)
      (Cert.isq (Cert.isub (Cert.cI 1) Lb.W))) Lb.L) (Cert.isq Lb.a)) LR.q2 := by
    have h1 := point_memC 1
    have h := isub_memC (isub_memC (isub_memC h1 (isq_memC (isub_memC h1 hLb_mem.W)))
      hLb_mem.L) (isq_memC hLb_mem.a)
    simp only [LR, mkLayR] at h ⊢
    convert h using 2 <;> ring
  -- q test
  have hq0nn : 0 ≤ LR.q0 := by
    have h := hinv.hq0
    simpa [LR, mkLayR] using h
  have hq1nn : 0 ≤ LR.q1 := by
    have h := hinv.hq1
    simpa [LR, mkLayR] using h
  have hq2nn : 0 ≤ LR.q2 := by
    have h := hinv.hq2
    simpa [LR, mkLayR] using h
  have hq0r : 0 ≤ (Cert.isub (Cert.isub (Cert.isub (Cert.cI 1)
      (Cert.isq (Cert.isub (Cert.cI 1) Lb.U))) Lb.L) (Cert.isq Lb.b)).r :=
    int_nn_of_memC hq0 hq0nn
  have hq1r : 0 ≤ (Cert.isub (Cert.isub (Cert.isub (Cert.cI 1)
      (Cert.isq (Cert.isub (Cert.cI 1) Lb.V))) Lb.L) (Cert.isq Lb.c)).r :=
    int_nn_of_memC hq1 hq1nn
  have hq2r : 0 ≤ (Cert.isub (Cert.isub (Cert.isub (Cert.cI 1)
      (Cert.isq (Cert.isub (Cert.cI 1) Lb.W))) Lb.L) (Cert.isq Lb.a)).r :=
    int_nn_of_memC hq2 hq2nn
  have hqt : ((Cert.isub (Cert.isub (Cert.isub (Cert.cI 1)
      (Cert.isq (Cert.isub (Cert.cI 1) Lb.U))) Lb.L) (Cert.isq Lb.b)).r < 0 ||
      (Cert.isub (Cert.isub (Cert.isub (Cert.cI 1)
      (Cert.isq (Cert.isub (Cert.cI 1) Lb.V))) Lb.L) (Cert.isq Lb.c)).r < 0 ||
      (Cert.isub (Cert.isub (Cert.isub (Cert.cI 1)
      (Cert.isq (Cert.isub (Cert.cI 1) Lb.W))) Lb.L) (Cert.isq Lb.a)).r < 0) = false := by
    have h0 : ¬ ((Cert.isub (Cert.isub (Cert.isub (Cert.cI 1)
      (Cert.isq (Cert.isub (Cert.cI 1) Lb.U))) Lb.L) (Cert.isq Lb.b)).r < 0) := not_lt.mpr hq0r
    have h1 : ¬ ((Cert.isub (Cert.isub (Cert.isub (Cert.cI 1)
      (Cert.isq (Cert.isub (Cert.cI 1) Lb.V))) Lb.L) (Cert.isq Lb.c)).r < 0) := not_lt.mpr hq1r
    have h2 : ¬ ((Cert.isub (Cert.isub (Cert.isub (Cert.cI 1)
      (Cert.isq (Cert.isub (Cert.cI 1) Lb.W))) Lb.L) (Cert.isq Lb.a)).r < 0) := not_lt.mpr hq2r
    simp [h0, h1, h2]
  simp only [hqt, Bool.false_eq_true, if_false]
  -- R22 cut by Qz/H
  have hQzDiv : MemC (Cert.idiv Lb.Qz HI) (LR.W - (LR.a * LR.a) / H) := by
    have h := idiv_memC hLb_mem.Qz hH hHl
    simp only [LR, mkLayR] at h ⊢
    convert h using 2
    field_simp [ne_of_gt hHpos]
  apply bind_cut hR22a hQzDiv
  intro R22b hR22b
  -- T
  have hT : MemC (Cert.isub (Cert.iadd (Cert.cI 2) dI) (Cert.idiv Lb.L HI)) LR.T := by
    have h := isub_memC (iadd_memC (point_memC 2) hd) hLh
    simp only [LR, mkLayR] at h ⊢
    convert h using 2 <;> ring
  -- P
  have hP : MemC (Cert.isub
      (Cert.iadd (Cert.iadd (Cert.imul (Cert.isub Lb.U (Cert.idiv Lb.L HI)) (Cert.isq Lb.b))
        (Cert.imul (Cert.isub Lb.V (Cert.idiv Lb.L HI)) (Cert.isq Lb.c)))
        (Cert.imul (Cert.isub Lb.W (Cert.idiv Lb.L HI)) (Cert.isq Lb.a)))
      (Cert.imul (Cert.imul (Cert.imul (Cert.cI 6) Lb.a) Lb.b) Lb.c)) LR.P := by
    have h6 : MemC (Cert.cI 6) (6 : ℝ) := point_memC 6
    have h6a : MemC (Cert.imul (Cert.cI 6) Lb.a) (6 * LR.a) := imul_memC h6 hLb_mem.a
    have h6ab : MemC (Cert.imul (Cert.imul (Cert.cI 6) Lb.a) Lb.b) (6 * LR.a * LR.b) :=
      imul_memC h6a hLb_mem.b
    have h6abc : MemC (Cert.imul (Cert.imul (Cert.imul (Cert.cI 6) Lb.a) Lb.b) Lb.c)
        (6 * LR.a * LR.b * LR.c) := imul_memC h6ab hLb_mem.c
    have hA : MemC (Cert.imul (Cert.isub Lb.U (Cert.idiv Lb.L HI)) (Cert.isq Lb.b))
        ((LR.U - LR.L / H) * (LR.b * LR.b)) :=
      imul_memC (isub_memC hLb_mem.U hLh) (isq_memC hLb_mem.b)
    have hB : MemC (Cert.imul (Cert.isub Lb.V (Cert.idiv Lb.L HI)) (Cert.isq Lb.c))
        ((LR.V - LR.L / H) * (LR.c * LR.c)) :=
      imul_memC (isub_memC hLb_mem.V hLh) (isq_memC hLb_mem.c)
    have hC : MemC (Cert.imul (Cert.isub Lb.W (Cert.idiv Lb.L HI)) (Cert.isq Lb.a))
        ((LR.W - LR.L / H) * (LR.a * LR.a)) :=
      imul_memC (isub_memC hLb_mem.W hLh) (isq_memC hLb_mem.a)
    have h := isub_memC (iadd_memC (iadd_memC hA hB) hC) h6abc
    simp only [LR, mkLayR] at h ⊢
    convert h using 2 <;> ring
  -- B2
  have hB2raw : MemC (Cert.iadd (Cert.isq Lb.b) (Cert.isq Lb.c))
      (LR.b * LR.b + LR.c * LR.c) :=
    iadd_memC (isq_memC hLb_mem.b) (isq_memC hLb_mem.c)
  have hB2bd : MemC (Cert.isub Lb.L (Cert.isq Lb.a)) (LR.b * LR.b + LR.c * LR.c) := by
    have h := isub_memC hLb_mem.L (isq_memC hLb_mem.a)
    have heq : LR.L - LR.a * LR.a = LR.b * LR.b + LR.c * LR.c := by
      simp only [LR, mkLayR]; ring
    rwa [heq] at h
  apply bind_cut hB2raw hB2bd
  intro B2a hB2a
  -- p00
  have hp00 : MemC (Cert.isub
      (Cert.iadd (Cert.iadd (Cert.imul (Cert.isub Lb.W (Cert.idiv Lb.L HI)) Lb.L)
        (Cert.imul (Cert.isub Lb.V Lb.W) B2a))
        (Cert.imul (Cert.isub Lb.f Lb.g) (Cert.isq Lb.b)))
      (Cert.imul (Cert.imul (Cert.imul (Cert.cI 6) Lb.a) Lb.b) Lb.c)) LR.P := by
    have h6 : MemC (Cert.cI 6) (6 : ℝ) := point_memC 6
    have h6a : MemC (Cert.imul (Cert.cI 6) Lb.a) (6 * LR.a) := imul_memC h6 hLb_mem.a
    have h6ab : MemC (Cert.imul (Cert.imul (Cert.cI 6) Lb.a) Lb.b) (6 * LR.a * LR.b) :=
      imul_memC h6a hLb_mem.b
    have h6abc : MemC (Cert.imul (Cert.imul (Cert.imul (Cert.cI 6) Lb.a) Lb.b) Lb.c)
        (6 * LR.a * LR.b * LR.c) := imul_memC h6ab hLb_mem.c
    have h1 : MemC (Cert.imul (Cert.isub Lb.W (Cert.idiv Lb.L HI)) Lb.L)
        ((LR.W - LR.L / H) * LR.L) := imul_memC (isub_memC hLb_mem.W hLh) hLb_mem.L
    have h2 : MemC (Cert.imul (Cert.isub Lb.V Lb.W) B2a)
        ((LR.V - LR.W) * (LR.b * LR.b + LR.c * LR.c)) :=
      imul_memC (isub_memC hLb_mem.V hLb_mem.W) hB2a
    have h3 : MemC (Cert.imul (Cert.isub Lb.f Lb.g) (Cert.isq Lb.b))
        ((LR.f - LR.g) * (LR.b * LR.b)) :=
      imul_memC (isub_memC hLb_mem.f hLb_mem.g) (isq_memC hLb_mem.b)
    have h := isub_memC (iadd_memC (iadd_memC h1 h2) h3) h6abc
    simp only [LR, mkLayR] at h ⊢
    convert h using 2 <;> ring
  -- P cuts
  apply bind_cut hP hp00
  intro P1 hP1
  have hPbd : MemC (Cert.I.mk 0 (Cert.iadd Lb.L Lb.L).r) LR.P := by
    have hP0 := hinv.hP0
    have hPle := hinv.hPle
    rw [memC_mk]
    constructor
    · exact mul_nonneg (by norm_num) hP0
    · have h1 : 67108864 * LR.P ≤ 67108864 * (2 * LR.L) :=
        mul_le_mul_of_nonneg_left hPle (by norm_num)
      have h2 : 67108864 * (2 * LR.L) = 2 * (67108864 * LR.L) := by ring
      have h3 : 67108864 * LR.L ≤ (Lb.L.r : ℝ) := hLb_mem.L.2
      have h4 : ((Cert.iadd Lb.L Lb.L).r : ℝ) = (Lb.L.r : ℝ) + (Lb.L.r : ℝ) := by
        simp [Cert.iadd]
      rw [h4]
      linarith
  apply bind_cut hP1 hPbd
  intro P2 hP2
  -- R2
  have hR2 : MemC (Cert.iadd (Cert.iadd (Cert.isq (Cert.isub (Cert.imul (Cert.isub Lb.U (Cert.idiv Lb.L HI)) Lb.b) (Cert.imul (Cert.iadd Lb.c Lb.c) Lb.a)))
      (Cert.isq (Cert.isub (Cert.imul (Cert.isub Lb.V (Cert.idiv Lb.L HI)) Lb.c) (Cert.imul (Cert.iadd Lb.a Lb.a) Lb.b))))
      (Cert.isq (Cert.isub (Cert.imul (Cert.isub Lb.W (Cert.idiv Lb.L HI)) Lb.a) (Cert.imul (Cert.iadd Lb.b Lb.b) Lb.c)))) LR.R2 := by
    have h := iadd_memC (iadd_memC (isq_memC hp0) (isq_memC hp1)) (isq_memC hp2)
    simp only [LR, mkLayR] at h ⊢
    convert h using 2 <;> ring
  -- delta
  have hDelta : MemC (Cert.iadd (Cert.isub Lb.f Lb.g)
      (Cert.idiv (Cert.isub (Cert.isq Lb.c) (Cert.isq Lb.b)) HI)) dlt := by
    have h := iadd_memC (isub_memC hLb_mem.f hLb_mem.g)
      (idiv_memC (isub_memC (isq_memC hLb_mem.c) (isq_memC hLb_mem.b)) hH hHl)
    exact h
  -- Dv
  have hDv_raw : MemC (Cert.isub
      (Cert.iadd (Cert.iadd (Cert.iadd (Cert.isq (Cert.iadd (Cert.isub Lb.f Lb.g)
        (Cert.idiv (Cert.isub (Cert.isq Lb.c) (Cert.isq Lb.b)) HI)))
        (Cert.imul (Cert.cI 4) (Cert.isq (Cert.isub (Cert.ineg Lb.a) (Cert.idiv (Cert.imul Lb.b Lb.c) HI)))))
        (Cert.isq R22b))
        (Cert.imul (Cert.cI 4) (Cert.iadd (Cert.isq (Cert.isub (Cert.ineg Lb.b) (Cert.idiv (Cert.imul Lb.c Lb.a) HI)))
          (Cert.isq (Cert.isub (Cert.ineg Lb.c) (Cert.idiv (Cert.imul Lb.a Lb.b) HI))))))
      (Cert.imul (Cert.imul (Cert.cI 2) (Cert.isub (Cert.isub (Cert.iadd (Cert.cI 2) dI) (Cert.idiv Lb.L HI)) R22b)) R22b)) LR.D := by
    have h4 : MemC (Cert.cI 4) (4 : ℝ) := point_memC 4
    have h2 : MemC (Cert.cI 2) (2 : ℝ) := point_memC 2
    have h := isub_memC
      (iadd_memC (iadd_memC (iadd_memC (isq_memC hDelta)
        (imul_memC h4 (isq_memC hR01))) (isq_memC hR22b))
        (imul_memC h4 (iadd_memC (isq_memC hR12) (isq_memC hR02))))
      (imul_memC (imul_memC h2 (isub_memC hT hR22b)) hR22b)
    simp only [LR, mkLayR, dlt] at h ⊢
    convert h using 2 <;> ring
  -- Dv cut
  have hDv_bd : MemC (Cert.I.mk 0 (4 * Cert.D0)) LR.D := by
    apply memC_0_4D0 hinv.hD0 hinv.hDle
  apply bind_cut hDv_raw hDv_bd
  intro Dva hDva
  -- Aiso
  have hAiso : MemC (Cert.iadd (Cert.imul R00a (Cert.isub
      (Cert.iadd (Cert.isub Lb.f Lb.g) (Cert.idiv (Cert.isub (Cert.isq Lb.c) (Cert.isq Lb.b)) HI)) R22b))
      (Cert.imul (Cert.cI 2) (Cert.iadd (Cert.isq (Cert.isub (Cert.ineg Lb.a) (Cert.idiv (Cert.imul Lb.b Lb.c) HI)))
        (Cert.isq (Cert.isub (Cert.ineg Lb.c) (Cert.idiv (Cert.imul Lb.a Lb.b) HI)))))) LR.Aiso := by
    have h2 : MemC (Cert.cI 2) (2 : ℝ) := point_memC 2
    have h := iadd_memC (imul_memC hR00a (isub_memC hDelta hR22b))
      (imul_memC h2 (iadd_memC (isq_memC hR01) (isq_memC hR02)))
    simp only [LR, mkLayR, dlt] at h ⊢
    convert h using 2 <;> ring
  -- final assembly
  have hR00a' : MemC R00a LR.R00 := by simpa [LR, mkLayR, sq] using hR00a
  have hR11a' : MemC R11a LR.R11 := by simpa [LR, mkLayR, sq] using hR11a
  have hR22b' : MemC R22b LR.R22 := by simpa [LR, mkLayR, sq] using hR22b
  refine ⟨{ Lb with
    g := Lb.g, f := Lb.f, b := Lb.b, c := Lb.c, a := Lb.a, U := Lb.U, V := Lb.V, W := Lb.W, L := Lb.L,
    Aiso := Cert.iadd (Cert.imul R00a (Cert.isub
      (Cert.iadd (Cert.isub Lb.f Lb.g) (Cert.idiv (Cert.isub (Cert.isq Lb.c) (Cert.isq Lb.b)) HI)) R22b))
      (Cert.imul (Cert.cI 2) (Cert.iadd (Cert.isq (Cert.isub (Cert.ineg Lb.a) (Cert.idiv (Cert.imul Lb.b Lb.c) HI)))
        (Cert.isq (Cert.isub (Cert.ineg Lb.c) (Cert.idiv (Cert.imul Lb.a Lb.b) HI))))),
    Qz := Lb.Qz,
    R00 := R00a,
    R01 := Cert.isub (Cert.ineg Lb.a) (Cert.idiv (Cert.imul Lb.b Lb.c) HI),
    R02 := Cert.isub (Cert.ineg Lb.c) (Cert.idiv (Cert.imul Lb.a Lb.b) HI),
    R11 := R11a,
    R12 := Cert.isub (Cert.ineg Lb.b) (Cert.idiv (Cert.imul Lb.c Lb.a) HI),
    R22 := R22b,
    q0 := Cert.isub (Cert.isub (Cert.isub (Cert.cI 1) (Cert.isq (Cert.isub (Cert.cI 1) Lb.U))) Lb.L) (Cert.isq Lb.b),
    q1 := Cert.isub (Cert.isub (Cert.isub (Cert.cI 1) (Cert.isq (Cert.isub (Cert.cI 1) Lb.V))) Lb.L) (Cert.isq Lb.c),
    q2 := Cert.isub (Cert.isub (Cert.isub (Cert.cI 1) (Cert.isq (Cert.isub (Cert.cI 1) Lb.W))) Lb.L) (Cert.isq Lb.a),
    rv0 := Lb.b, rv1 := Lb.c, rv2 := Lb.a,
    p0 := Cert.isub (Cert.imul (Cert.isub Lb.U (Cert.idiv Lb.L HI)) Lb.b)
      (Cert.imul (Cert.iadd Lb.c Lb.c) Lb.a),
    p1 := Cert.isub (Cert.imul (Cert.isub Lb.V (Cert.idiv Lb.L HI)) Lb.c)
      (Cert.imul (Cert.iadd Lb.a Lb.a) Lb.b),
    p2 := Cert.isub (Cert.imul (Cert.isub Lb.W (Cert.idiv Lb.L HI)) Lb.a)
      (Cert.imul (Cert.iadd Lb.b Lb.b) Lb.c),
    T := Cert.isub (Cert.iadd (Cert.cI 2) dI) (Cert.idiv Lb.L HI),
    D := Dva, P := P2,
    R2 := Cert.iadd (Cert.iadd (Cert.isq (Cert.isub (Cert.imul (Cert.isub Lb.U (Cert.idiv Lb.L HI)) Lb.b) (Cert.imul (Cert.iadd Lb.c Lb.c) Lb.a)))
      (Cert.isq (Cert.isub (Cert.imul (Cert.isub Lb.V (Cert.idiv Lb.L HI)) Lb.c) (Cert.imul (Cert.iadd Lb.a Lb.a) Lb.b))))
      (Cert.isq (Cert.isub (Cert.imul (Cert.isub Lb.W (Cert.idiv Lb.L HI)) Lb.a) (Cert.imul (Cert.iadd Lb.b Lb.b) Lb.c))),
    A0 := Lb.U, A1 := Lb.V, A2 := Lb.W }, rfl, ?_⟩
  refine ⟨?_, ?_⟩
  · exact { g := hLb_mem.g, f := hLb_mem.f, b := hLb_mem.b, c := hLb_mem.c, a := hLb_mem.a, U := hLb_mem.U, V := hLb_mem.V, W := hLb_mem.W, L := hLb_mem.L, Qz := hLb_mem.Qz }
  · exact ⟨hAiso, hR00a', hR01, hR02, hR11a', hR12, hR22b', hq0, hq1, hq2, hLb_mem.b, hLb_mem.c, hLb_mem.a, hp0, hp1, hp2, hT, hDva, hP2, hR2, hLb_mem.U, hLb_mem.V, hLb_mem.W⟩


end Sphere.Work.M341.Far.ChkSound
