-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/ChkRoundWeak.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.LayCheckSound
import SphereWork.M341.Core.InitBaseSound

set_option maxHeartbeats 16000000

namespace Sphere.Work.M341.Far.ChkSound
open Sphere.Work.M341.Far

lemma memC_of_between {A : Cert.I} {x y z : ℝ} (hx : MemC A x) (hz : MemC A z)
    (h1 : x ≤ y) (h2 : y ≤ z) : MemC A y := by
  rw [memC_iff] at hx hz ⊢
  constructor
  · have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 67108864)
    linarith [hx.1]
  · have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 67108864)
    linarith [hz.2]

lemma memC_ineg_of {A : Cert.I} {x : ℝ} (h : MemC A x) : MemC (Cert.ineg A) (-x) := ineg_memC h

/-- Soundness of the per-layer second-loop update `chkSecondOne`. -/
theorem chkSecondOne_sound
    (dI HI dHI : Cert.I) (p : Cert.Lay) (eOwn eOther : Cert.I)
    (d H dH U V W b c a Eown Eother : ℝ)
    (hd : MemC dI d) (hH : MemC HI H) (hHl : 0 < HI.l) (hdH : MemC dHI (d * H))
    (hinv : LayerGeomInv d H U V W b c a)
    (hown : MemC eOwn Eown) (hother : MemC eOther Eother)
    (hEown : Eown = ecostR d U V W)
    (hEeq : Eother + 8 * (d * H - (a ^ 2 + b ^ 2 + c ^ 2)) = Eown)
    (hp : LayMem p (mkLayR d H U V W b c a)) :
    ∃ p', Cert.chkSecondOne dI HI dHI p eOwn eOther = some p' ∧
      LayMem p' (mkLayR d H U V W b c a) := by
  let LR := mkLayR d H U V W b c a
  have hb := hinv.basic
  have hHdef : H = 1 - d := hb.hH
  have hHpos : 0 < H := hb.hHpos
  have hsum : U + V + W = 2 + d := hb.sum
  have hVU : V ≤ U := hb.hVU
  have hWV : W ≤ V := hb.hWV
  have hW0 : 0 ≤ W := hb.hW0
  have hW34 : W ≤ 3 / 4 := hb.hW34
  have hb0 : 0 ≤ b := hb.hb0
  have hb14 : b ≤ 1 / 4 := hb.hb14
  have ha0 : 0 ≤ a := hb.ha0
  have ha58 : a ≤ 5 / 8 := hb.ha58
  have hc38 : |c| ≤ 3 / 8 := hb.hc38
  have h2b : 2 * b ≤ 1 + d - U := hb.h2b
  have h2c : 2 * |c| ≤ 1 + d - V := hb.h2c
  have h2a : 2 * a ≤ 1 + d - W := hb.h2a
  have hgdef : LR.g = 1 + d - U := rfl
  have hfdef : LR.f = 1 + d - V := rfl
  have hWdef : LR.W = W := rfl
  have hbdef : LR.b = b := rfl
  have hcdef : LR.c = c := rfl
  have hadef : LR.a = a := rfl
  have hUdef : LR.U = U := rfl
  have hVdef : LR.V = V := rfl
  have hLdef : LR.L = a ^ 2 + b ^ 2 + c ^ 2 := rfl
  unfold Cert.chkSecondOne
  -- r = f - g cut
  have hfg : LR.f - LR.g = U - V := by rw [hfdef, hgdef]; ring
  have hr_raw : MemC (Cert.isub p.f p.g) (U - V) := by
    have h := isub_memC hp.base.f hp.base.g
    rwa [hfg] at h
  have hr_bd : MemC (Cert.I.mk 0 Cert.D0) (U - V) := by
    apply memC_0_1 hinv.hr0 hinv.hr1
  apply bind_cut hr_raw hr_bd
  intro r1 hr1
  -- e0 = eOther + 8*(dH - L), cut with eOwn
  have he0_raw : MemC (Cert.iadd eOther (Cert.imul (Cert.cI 8) (Cert.isub dHI p.L))) Eown := by
    have h8 : MemC (Cert.cI 8) (8 : ℝ) := point_memC 8
    have h := iadd_memC hother (imul_memC h8 (isub_memC hdH hp.base.L))
    have h2 : MemC (Cert.iadd eOther (Cert.imul (Cert.cI 8) (Cert.isub dHI p.L)))
        (Eother + 8 * (d * H - LR.L)) := h
    have heq : Eother + 8 * (d * H - LR.L) = Eown := by
      simpa only [LR, mkLayR] using hEeq
    rwa [heq] at h2
  apply bind_cut he0_raw hown
  intro e1 he1
  -- t = rt((e - half*r^2)*2/3)
  let Z : ℝ := (2 + d) / 3 - W
  have hZ0 : 0 ≤ Z := by
    have h := hinv.hZ0
    simp only [Z]; linarith
  have hEform : Eown = (3 * Z ^ 2 + (U - V) ^ 2) / 2 := by
    rw [hEown]; simp only [Z, ecostR]
  have h3pos : (0 : ℤ) < (Cert.cI 3).l := by
    unfold Cert.cI Cert.D0; norm_num
  have ht_raw : MemC (Cert.irt (Cert.idiv (Cert.imul (Cert.isub e1 (Cert.imul Cert.half (Cert.isq r1))) (Cert.cI 2)) (Cert.cI 3)))
      Z := by
    have h1 := isq_memC hr1
    have h2 := imul_memC half_memC h1
    have h3 := isub_memC he1 h2
    have h4 := imul_memC h3 (point_memC 2)
    have h5 := idiv_memC h4 (point_memC 3) h3pos
    have h6 := irt_memC h5
    have hval : (Eown - (1 / 2 : ℝ) * ((U - V) * (U - V))) * 2 / 3 = Z ^ 2 := by
      rw [hEform]; ring
    have hsq : Real.sqrt ((Eown - (1 / 2 : ℝ) * ((U - V) * (U - V))) * 2 / 3) = Z := by
      rw [hval, Real.sqrt_sq_eq_abs, abs_of_nonneg hZ0]
    convert h6 using 2
    exact hsq.symm
  -- W cut
  have hs3 : MemC (Cert.idiv (Cert.iadd (Cert.cI 2) dI) (Cert.cI 3)) ((2 + d) / 3) :=
    idiv_memC (iadd_memC (point_memC 2) hd) (point_memC 3) h3pos
  have hW_raw : MemC (Cert.isub (Cert.idiv (Cert.iadd (Cert.cI 2) dI) (Cert.cI 3))
      (Cert.irt (Cert.idiv (Cert.imul (Cert.isub e1 (Cert.imul Cert.half (Cert.isq r1))) (Cert.cI 2)) (Cert.cI 3))))
      W := by
    have h := isub_memC hs3 ht_raw
    have heq : (2 + d) / 3 - Z = W := by simp only [Z]; ring
    rwa [heq] at h
  apply bind_cut hp.base.W hW_raw
  intro W1 hW1
  -- r second cut
  have hr2_raw : MemC (Cert.irt (Cert.isub (Cert.imul (Cert.cI 2) e1)
      (Cert.imul (Cert.cI 3) (Cert.isq (Cert.isub (Cert.idiv (Cert.iadd (Cert.cI 2) dI) (Cert.cI 3)) W1))))) (U - V) := by
    have h1 := isub_memC hs3 hW1
    have hZeq : (2 + d) / 3 - W = Z := by simp only [Z]
    have h2 := isq_memC h1
    have h3 := imul_memC (point_memC 3) h2
    have h4 := imul_memC (point_memC 2) he1
    have h5 := isub_memC h4 h3
    have h6 := irt_memC h5
    have hval : 2 * Eown - 3 * (((2 + d) / 3 - W) * ((2 + d) / 3 - W)) = (U - V) * (U - V) := by
      have hh : ((2 + d) / 3 - W) = Z := by simp only [Z]
      rw [hh, hEform]; ring
    have hsq : Real.sqrt (2 * Eown - 3 * (((2 + d) / 3 - W) * ((2 + d) / 3 - W))) = U - V := by
      rw [hval]
      have hsq2 : (U - V) * (U - V) = (U - V) ^ 2 := by ring
      rw [hsq2, Real.sqrt_sq_eq_abs, abs_of_nonneg hinv.hr0]
    convert h6 using 2
    exact hsq.symm
  apply bind_cut hr1 hr2_raw
  intro r2 hr2
  -- g cut
  have hg_raw : MemC (Cert.imul Cert.half
      (Cert.isub (Cert.iadd dI W1) r2)) LR.g := by
    have h := imul_memC half_memC (isub_memC (iadd_memC hd hW1) hr2)
    have h2 : MemC (Cert.imul Cert.half (Cert.isub (Cert.iadd dI W1) r2))
        (1 / 2 * (d + LR.W - (U - V))) := h
    have heq : 1 / 2 * (d + LR.W - (U - V)) = LR.g := by
      rw [hgdef]; linarith [hsum]
    rwa [heq] at h2
  apply bind_cut hp.base.g hg_raw
  intro g1 hg1
  -- f cut
  have hf_raw : MemC (Cert.imul Cert.half
      (Cert.iadd (Cert.iadd dI W1) r2)) LR.f := by
    have h := imul_memC half_memC (iadd_memC (iadd_memC hd hW1) hr2)
    have h2 : MemC (Cert.imul Cert.half (Cert.iadd (Cert.iadd dI W1) r2))
        (1 / 2 * (d + LR.W + (U - V))) := h
    have heq : 1 / 2 * (d + LR.W + (U - V)) = LR.f := by
      rw [hfdef]; linarith [hsum]
    rwa [heq] at h2
  apply bind_cut hp.base.f hf_raw
  intro f1 hf1
  -- delta membership
  let dExpr : Cert.I := Cert.iadd (Cert.iadd (Cert.idiv (Cert.isq (Cert.isub (Cert.cI 1) (Cert.imul (Cert.cI 4) dI))) (Cert.cI 3)) e1)
      (Cert.imul (Cert.cI 4) (Cert.isub dHI p.L))
  have hdelta_raw : MemC dExpr (deltaR d H U V W b c a) := by
    have h4 : MemC (Cert.cI 4) (4 : ℝ) := point_memC 4
    have h1 := point_memC 1
    have hA := isq_memC (isub_memC h1 (imul_memC h4 hd))
    have hB := idiv_memC hA (point_memC 3) h3pos
    have hC := iadd_memC hB he1
    have hD := imul_memC h4 (isub_memC hdH hp.base.L)
    have hE := iadd_memC hC hD
    have h2 : MemC dExpr ((((1 - 4 * d) * (1 - 4 * d)) / 3 + Eown) +
        4 * (d * H - LR.L)) := hE
    have hreal : ((((1 - 4 * d) * (1 - 4 * d)) / 3 + Eown) +
        4 * (d * H - LR.L)) = deltaR d H U V W b c a := by
      rw [hEown]
      simp only [deltaR, ecostR, LR, mkLayR]
      ring
    rwa [hreal] at h2
  have hdelta_nn : 0 ≤ dExpr.r := int_nn_of_memC hdelta_raw hinv.hdelta0
  have hdelta_nneg : ¬ (dExpr.r < 0) := not_lt.mpr hdelta_nn
  have hdneg' : ¬ ((Cert.iadd (Cert.iadd (Cert.idiv (Cert.isq (Cert.isub (Cert.cI 1) (Cert.imul (Cert.cI 4) dI))) (Cert.cI 3)) e1)
      (Cert.imul (Cert.cI 4) (Cert.isub dHI p.L))).r < 0) := by
    simpa only [dExpr] using hdelta_nneg
  -- branch split on delta.r < 0
  by_cases hdneg : (Cert.iadd (Cert.iadd (Cert.idiv (Cert.isq (Cert.isub (Cert.cI 1) (Cert.imul (Cert.cI 4) dI))) (Cert.cI 3)) e1)
      (Cert.imul (Cert.cI 4) (Cert.isub dHI p.L))).r < 0
  · exfalso; exact hdneg' hdneg
  · rw [if_neg hdneg]
    -- point interval [0, delta.r] contains deltaR
    have hpt : MemC (Cert.I.mk 0 dExpr.r) (deltaR d H U V W b c a) := by
      rw [memC_mk]
      exact ⟨mul_nonneg (by norm_num) hinv.hdelta0, hdelta_raw.2⟩
    have hpt0 : MemC (Cert.I.mk 0 dExpr.r) 0 := by
      rw [memC_mk]
      constructor <;> simp [hdelta_nn]
    -- b cut
    have hb_raw : MemC (Cert.irt (Cert.imul Cert.quarter (Cert.isub (Cert.isq g1) (Cert.I.mk 0 dExpr.r)))) b := by
      have hg2 := isq_memC hg1
      have hA1 : MemC (Cert.imul Cert.quarter (Cert.isub (Cert.isq g1) (Cert.I.mk 0 dExpr.r)))
          ((1 / 4 : ℝ) * (LR.g * LR.g - deltaR d H U V W b c a)) :=
        imul_memC quarter_memC (isub_memC hg2 hpt)
      have hA2 : MemC (Cert.imul Cert.quarter (Cert.isub (Cert.isq g1) (Cert.I.mk 0 dExpr.r)))
          ((1 / 4 : ℝ) * (LR.g * LR.g - 0)) :=
        imul_memC quarter_memC (isub_memC hg2 hpt0)
      have hlo : (1 / 4 : ℝ) * (LR.g * LR.g - deltaR d H U V W b c a) ≤ b * b := by
        have hdb := hinv.hdelta_b
        rw [← hgdef] at hdb
        nlinarith
      have hhi : b * b ≤ (1 / 4 : ℝ) * (LR.g * LR.g - 0) := by
        have h2b' : 2 * b ≤ LR.g := by rw [hgdef]; exact h2b
        nlinarith [sq_nonneg (LR.g - 2 * b)]
      have hAb : MemC (Cert.imul Cert.quarter (Cert.isub (Cert.isq g1) (Cert.I.mk 0 dExpr.r))) (b * b) :=
        memC_of_between hA1 hA2 hlo hhi
      have h := irt_memC hAb
      have hsq : Real.sqrt (b * b) = b := by
        have : b * b = b ^ 2 := by ring
        rw [this, Real.sqrt_sq_eq_abs, abs_of_nonneg hb0]
      simpa [hsq] using h
    apply bind_cut hp.base.b hb_raw
    intro b1 hb1
    -- a cut
    have hsW : MemC (Cert.isub (Cert.iadd (Cert.cI 1) dI) W1) (1 + d - W) := by
      have h := isub_memC (iadd_memC (point_memC 1) hd) hW1
      simpa [LR, mkLayR] using h
    have ha_raw : MemC (Cert.irt (Cert.imul Cert.quarter
        (Cert.isub (Cert.isq (Cert.isub (Cert.iadd (Cert.cI 1) dI) W1)) (Cert.I.mk 0 dExpr.r)))) a := by
      have hsW2 := isq_memC hsW
      have hA1 : MemC (Cert.imul Cert.quarter
          (Cert.isub (Cert.isq (Cert.isub (Cert.iadd (Cert.cI 1) dI) W1)) (Cert.I.mk 0 dExpr.r)))
          ((1 / 4 : ℝ) * ((1 + d - W) * (1 + d - W) - deltaR d H U V W b c a)) :=
        imul_memC quarter_memC (isub_memC hsW2 hpt)
      have hA2 : MemC (Cert.imul Cert.quarter
          (Cert.isub (Cert.isq (Cert.isub (Cert.iadd (Cert.cI 1) dI) W1)) (Cert.I.mk 0 dExpr.r)))
          ((1 / 4 : ℝ) * ((1 + d - W) * (1 + d - W) - 0)) :=
        imul_memC quarter_memC (isub_memC hsW2 hpt0)
      have hlo : (1 / 4 : ℝ) * ((1 + d - W) * (1 + d - W) - deltaR d H U V W b c a) ≤ a * a := by
        have hda := hinv.hdelta_a
        nlinarith
      have hhi : a * a ≤ (1 / 4 : ℝ) * ((1 + d - W) * (1 + d - W) - 0) := by
        nlinarith [h2a, ha0, sq_nonneg (1 + d - W - 2 * a)]
      have hAa : MemC (Cert.imul Cert.quarter
          (Cert.isub (Cert.isq (Cert.isub (Cert.iadd (Cert.cI 1) dI) W1)) (Cert.I.mk 0 dExpr.r))) (a * a) :=
        memC_of_between hA1 hA2 hlo hhi
      have h := irt_memC hAa
      have hsq : Real.sqrt (a * a) = a := by
        have : a * a = a ^ 2 := by ring
        rw [this, Real.sqrt_sq_eq_abs, abs_of_nonneg ha0]
      simpa [hsq] using h
    apply bind_cut hp.base.a ha_raw
    intro a1 ha1
    -- c0 membership: contains |c|
    have hc0_abs : MemC (Cert.irt (Cert.imul Cert.quarter
        (Cert.isub (Cert.isq f1) (Cert.I.mk 0 dExpr.r)))) |c| := by
      have hf2 := isq_memC hf1
      have hA1 : MemC (Cert.imul Cert.quarter (Cert.isub (Cert.isq f1) (Cert.I.mk 0 dExpr.r)))
          ((1 / 4 : ℝ) * (LR.f * LR.f - deltaR d H U V W b c a)) :=
        imul_memC quarter_memC (isub_memC hf2 hpt)
      have hA2 : MemC (Cert.imul Cert.quarter (Cert.isub (Cert.isq f1) (Cert.I.mk 0 dExpr.r)))
          ((1 / 4 : ℝ) * (LR.f * LR.f - 0)) :=
        imul_memC quarter_memC (isub_memC hf2 hpt0)
      have hlo : (1 / 4 : ℝ) * (LR.f * LR.f - deltaR d H U V W b c a) ≤ c * c := by
        have hdc := hinv.hdelta_c
        rw [← hfdef] at hdc
        nlinarith
      have hhi : c * c ≤ (1 / 4 : ℝ) * (LR.f * LR.f - 0) := by
        have h2c' : 2 * |c| ≤ LR.f := by rw [hfdef]; exact h2c
        have hc2 : c * c = |c| ^ 2 := by rw [sq_abs]; ring
        nlinarith [h2c', abs_nonneg c]
      have hAc : MemC (Cert.imul Cert.quarter (Cert.isub (Cert.isq f1) (Cert.I.mk 0 dExpr.r))) (c * c) :=
        memC_of_between hA1 hA2 hlo hhi
      have h := irt_memC hAc
      have hsq : Real.sqrt (c * c) = |c| := by
        have : c * c = c ^ 2 := by ring
        rw [this, Real.sqrt_sq_eq_abs]
      simpa [hsq] using h
    -- c cut with sign branches
    have hcc_mem : ∃ cc : Cert.I, (if 0 ≤ p.c.l then Cert.irt (Cert.imul Cert.quarter
        (Cert.isub (Cert.isq f1) (Cert.I.mk 0 dExpr.r)))
        else if p.c.r ≤ 0 then Cert.ineg (Cert.irt (Cert.imul Cert.quarter
          (Cert.isub (Cert.isq f1) (Cert.I.mk 0 dExpr.r))))
        else Cert.I.mk (-(Cert.irt (Cert.imul Cert.quarter
          (Cert.isub (Cert.isq f1) (Cert.I.mk 0 dExpr.r)))).r)
          (Cert.irt (Cert.imul Cert.quarter (Cert.isub (Cert.isq f1) (Cert.I.mk 0 dExpr.r)))).r) = some cc ∧ MemC cc c := by
      by_cases hcl : 0 ≤ p.c.l
      · rw [if_pos hcl]
        refine ⟨_, rfl, ?_⟩
        have hc_nonneg : 0 ≤ c := by
          have hc := hp.base.c
          rw [memC_iff] at hc
          have hclr : (0:ℝ) ≤ (p.c.l : ℝ) := by exact_mod_cast hcl
          have hD : (0:ℝ) ≤ 67108864 := by norm_num
          nlinarith [hc.1]
        simpa [abs_of_nonneg hc_nonneg] using hc0_abs
      · rw [if_neg hcl]
        by_cases hcr : p.c.r ≤ 0
        · rw [if_pos hcr]
          refine ⟨_, rfl, ?_⟩
          have hc_nonpos : c ≤ 0 := by
            have hc := hp.base.c
            rw [memC_iff] at hc
            have hcrr : (p.c.r : ℝ) ≤ 0 := by exact_mod_cast hcr
            have hD : (0:ℝ) ≤ 67108864 := by norm_num
            nlinarith [hc.2]
          have hneg : |c| = -c := abs_of_nonpos hc_nonpos
          have h := ineg_memC hc0_abs
          simpa [hneg] using h
        · rw [if_neg hcr]
          refine ⟨_, rfl, ?_⟩
          rw [memC_mk]
          have h := hc0_abs
          rw [memC_mk] at h
          simp only [Int.cast_neg]
          have hD : (0:ℝ) < 67108864 := by norm_num
          constructor
          · nlinarith [h.2, le_abs_self c, neg_abs_le c]
          · nlinarith [h.2, le_abs_self c]
    -- perform the c cut with sign branches
    have finish : ∀ c1 : Cert.I, MemC c1 LR.c →
        ∃ p', (pure { p with W := W1, g := g1, f := f1, b := b1, a := a1, c := c1 } : Option Cert.Lay) = some p' ∧
          LayMem p' LR := by
      intro c1 hc1
      refine ⟨_, rfl, ?_⟩
      refine ⟨?_, ?_⟩
      · exact { g := hg1, f := hf1, b := hb1, c := hc1, a := ha1, U := hp.base.U, V := hp.base.V, W := hW1, L := hp.base.L, Qz := hp.base.Qz }
      · exact ⟨hp.der.Aiso, hp.der.R00, hp.der.R01, hp.der.R02, hp.der.R11, hp.der.R12, hp.der.R22,
          hp.der.q0, hp.der.q1, hp.der.q2, hp.der.rv0, hp.der.rv1, hp.der.rv2,
          hp.der.p0, hp.der.p1, hp.der.p2, hp.der.T, hp.der.D, hp.der.P, hp.der.R2,
          hp.der.A0, hp.der.A1, hp.der.A2⟩
    by_cases hcl : 0 ≤ p.c.l
    · simp only [if_pos hcl]
      have hc_nonneg : 0 ≤ c := by
        have hc := hp.base.c
        rw [memC_iff] at hc
        have hclr : (0:ℝ) ≤ (p.c.l : ℝ) := by exact_mod_cast hcl
        have hD : (0:ℝ) ≤ 67108864 := by norm_num
        nlinarith [hc.1]
      have hcc : MemC (Cert.irt (Cert.imul Cert.quarter
          (Cert.isub (Cert.isq f1) (Cert.I.mk 0 dExpr.r)))) c := by
        simpa [abs_of_nonneg hc_nonneg] using hc0_abs
      apply bind_cut hp.base.c hcc
      intro c1 hc1
      exact finish c1 hc1
    · simp only [if_neg hcl]
      by_cases hcr : p.c.r ≤ 0
      · simp only [if_pos hcr]
        have hc_nonpos : c ≤ 0 := by
          have hc := hp.base.c
          rw [memC_iff] at hc
          have hcrr : (p.c.r : ℝ) ≤ 0 := by exact_mod_cast hcr
          have hD : (0:ℝ) ≤ 67108864 := by norm_num
          nlinarith [hc.2]
        have hneg : |c| = -c := abs_of_nonpos hc_nonpos
        have hcc : MemC (Cert.ineg (Cert.irt (Cert.imul Cert.quarter
            (Cert.isub (Cert.isq f1) (Cert.I.mk 0 dExpr.r))))) c := by
          have h := ineg_memC hc0_abs
          simpa [hneg] using h
        apply bind_cut hp.base.c hcc
        intro c1 hc1
        exact finish c1 hc1
      · simp only [if_neg hcr]
        have hcc : MemC
            (Cert.I.mk (-(Cert.irt (Cert.imul Cert.quarter (Cert.isub (Cert.isq f1) (Cert.I.mk 0 dExpr.r)))).r)
              (Cert.irt (Cert.imul Cert.quarter (Cert.isub (Cert.isq f1) (Cert.I.mk 0 dExpr.r)))).r) c := by
          rw [memC_mk]
          have h := hc0_abs
          rw [memC_mk] at h
          simp only [Int.cast_neg]
          have hD : (0:ℝ) < 67108864 := by norm_num
          constructor
          · nlinarith [h.2, le_abs_self c, neg_abs_le c]
          · nlinarith [h.2, le_abs_self c]
        apply bind_cut hp.base.c hcc
        intro c1 hc1
        exact finish c1 hc1


/-- Soundness of the per-layer `oneStep` block inside `chkRound`. -/
theorem oneStep_sound
    (dI HI TI : Cert.I) (p : Cert.Lay) (ef P dd : Cert.I)
    (d H T U V W b c a E Pv Dv : ℝ)
    (hd : MemC dI d) (hH : MemC HI H) (hHl : 0 < HI.l)
    (hT : MemC TI T) (hTval : T = 2 + d)
    (hinv : LayerGeomInv d H U V W b c a)
    (hef : MemC ef E) (hEval : E = ecostR d U V W)
    (hP : MemC P Pv) (hPval : Pv = (mkLayR d H U V W b c a).P)
    (hdd : MemC dd Dv) (hDval : Dv = (mkLayR d H U V W b c a).D)
    (hp : LayMem p (mkLayR d H U V W b c a)) :
    ∃ t : Cert.I × Cert.I × Cert.Lay, Cert.oneStep dI HI TI p ef P dd = some t ∧
      MemC t.1 Pv ∧ MemC t.2.1 Dv ∧ LayMem t.2.2 (mkLayR d H U V W b c a) := by
  let LR := mkLayR d H U V W b c a
  have hb := hinv.basic
  have hHdef : H = 1 - d := hb.hH
  have hHpos : 0 < H := hb.hHpos
  have hHne : H ≠ 0 := ne_of_gt hHpos
  have h3pos : (0 : ℤ) < (Cert.cI 3).l := by unfold Cert.cI Cert.D0; norm_num
  have h4pos : (0 : ℤ) < (Cert.cI 4).l := by unfold Cert.cI Cert.D0; norm_num
  have h2pos : (0 : ℤ) < (Cert.cI 2).l := by unfold Cert.cI Cert.D0; norm_num
  unfold Cert.oneStep
  dsimp only
  -- l = L/H
  have hlh : MemC (Cert.idiv p.L HI) (LR.L / H) := idiv_memC hp.base.L hH hHl
  -- z0 membership
  let z0I : Cert.I := Cert.iadd
    (Cert.iadd (Cert.isub (Cert.imul (Cert.cI 2) ef) (Cert.idiv (Cert.isq TI) (Cert.cI 3)))
      (Cert.imul (Cert.cI 4) p.L))
    (Cert.imul (Cert.isub (Cert.imul (Cert.cI 2) TI) (Cert.imul (Cert.cI 3) (Cert.idiv p.L HI))) (Cert.idiv p.L HI))
  have hz0 : MemC z0I (chkZR d H U V W b c a) := by
    have hA := imul_memC (point_memC 2) hef
    have hB := idiv_memC (isq_memC hT) (point_memC 3) h3pos
    have hC := isub_memC hA hB
    have hD := imul_memC (point_memC 4) hp.base.L
    have hE := iadd_memC hC hD
    have hf := imul_memC (point_memC 2) hT
    have hg := imul_memC (point_memC 3) hlh
    have hh := isub_memC hf hg
    have hi := imul_memC hh hlh
    have hj := iadd_memC hE hi
    have h2 : MemC z0I (((2 : ℤ) : ℝ) * E - T * T / ((3 : ℤ) : ℝ) + ((4 : ℤ) : ℝ) * LR.L +
        (((2 : ℤ) : ℝ) * T - ((3 : ℤ) : ℝ) * (LR.L / H)) * (LR.L / H)) := hj
    have hreal : (((2 : ℤ) : ℝ) * E - T * T / ((3 : ℤ) : ℝ) + ((4 : ℤ) : ℝ) * LR.L +
        (((2 : ℤ) : ℝ) * T - ((3 : ℤ) : ℝ) * (LR.L / H)) * (LR.L / H)) = chkZR d H U V W b c a := by
      rw [hTval, hEval]
      simp only [chkZR, ecostR, LR, mkLayR]
      norm_num
      ring
    rwa [hreal] at h2
  -- dd cut
  have hddB : MemC (Cert.isub z0I (Cert.idiv (Cert.imul (Cert.cI 4) P) HI)) Dv := by
    have h := isub_memC hz0 (idiv_memC (imul_memC (point_memC 4) hP) hH hHl)
    have h2 : MemC (Cert.isub z0I (Cert.idiv (Cert.imul (Cert.cI 4) P) HI))
        (chkZR d H U V W b c a - ((4 : ℤ) : ℝ) * Pv / H) := h
    have hreal : chkZR d H U V W b c a - ((4 : ℤ) : ℝ) * Pv / H = Dv := by
      rw [hPval, hDval, hinv.hDchk]
      norm_num
    rwa [hreal] at h2
  apply bind_cut hdd hddB
  intro dd1 hdd1
  -- P cut
  have hPB : MemC (Cert.imul (Cert.imul (Cert.isub z0I dd1) HI) Cert.quarter) Pv := by
    have h := imul_memC (imul_memC (isub_memC hz0 hdd1) hH) quarter_memC
    have h2 : MemC (Cert.imul (Cert.imul (Cert.isub z0I dd1) HI) Cert.quarter)
        ((chkZR d H U V W b c a - Dv) * H * (1 / 4)) := h
    have hreal : (chkZR d H U V W b c a - Dv) * H * (1 / 4) = Pv := by
      rw [hDval, hPval, hinv.hDchk]
      field_simp [hHne]
      ring
    rwa [hreal] at h2
  apply bind_cut hP hPB
  intro P1 hP1
  -- cc membership
  have hcc : MemC (Cert.irt dd1) (Real.sqrt Dv) := by
    have h := irt_memC hdd1
    exact h
  have hDv0 : 0 ≤ Dv := by rw [hDval]; exact hinv.hD0
  -- R2 cut: build membership
  have hpT : MemC p.T LR.T := hp.der.T
  have hpR2 : MemC p.R2 LR.R2 := hp.der.R2
  have hR2test : |2 * LR.R2 - LR.T * Pv| ≤ Pv * Real.sqrt Dv := by
    have h := hinv.hR2test
    rw [← hPval, ← hDval] at h
    simpa [LR] using h
  have hIcoord : ∀ x : ℝ, LR.T - Real.sqrt Dv ≤ x → x ≤ LR.T + Real.sqrt Dv →
      MemC (Cert.I.mk (Cert.isub p.T (Cert.irt dd1)).l (Cert.iadd p.T (Cert.irt dd1)).r) x := by
    intro x hx1 hx2
    rw [memC_mk]
    have hTmem := hpT
    rw [memC_mk] at hTmem
    have hccmem := hcc
    rw [memC_mk] at hccmem
    have hsqrt : 0 ≤ Real.sqrt Dv := Real.sqrt_nonneg Dv
    have hD : (0:ℝ) < 67108864 := by norm_num
    constructor
    · simp only [Cert.isub]; push_cast
      nlinarith [hTmem.1, hccmem.2, mul_le_mul_of_nonneg_left hx1 (le_of_lt hD)]
    · simp only [Cert.iadd]; push_cast
      nlinarith [hTmem.2, hccmem.2, mul_le_mul_of_nonneg_left hx2 (le_of_lt hD)]
  have hR2mem : MemC (Cert.imul (Cert.imul Cert.half
      (Cert.I.mk (Cert.isub p.T (Cert.irt dd1)).l (Cert.iadd p.T (Cert.irt dd1)).r)) P1) LR.R2 := by
    have hDvsqrt : Real.sqrt Dv * Real.sqrt Dv = Dv := Real.mul_self_sqrt hDv0
    by_cases hPpos : 0 < Pv
    · have hx1 : LR.T - Real.sqrt Dv ≤ 2 * LR.R2 / Pv := by
        have h := (abs_le.mp hR2test).1
        rw [le_div_iff₀ hPpos]
        nlinarith
      have hx2 : 2 * LR.R2 / Pv ≤ LR.T + Real.sqrt Dv := by
        have h := (abs_le.mp hR2test).2
        rw [div_le_iff₀ hPpos]
        nlinarith
      have hx := hIcoord (2 * LR.R2 / Pv) hx1 hx2
      have h := imul_memC (imul_memC half_memC hx) hP1
      have h2 : MemC (Cert.imul (Cert.imul Cert.half
          (Cert.I.mk (Cert.isub p.T (Cert.irt dd1)).l (Cert.iadd p.T (Cert.irt dd1)).r)) P1)
          (1 / 2 * (2 * LR.R2 / Pv) * Pv) := h
      have hreal : 1 / 2 * (2 * LR.R2 / Pv) * Pv = LR.R2 := by
        field_simp [ne_of_gt hPpos]
      rwa [hreal] at h2
    · have hPz : Pv = 0 := le_antisymm (not_lt.mp hPpos) (by rw [hPval]; exact hinv.hP0)
      have hR2z : LR.R2 = 0 := by
        have h := hR2test
        rw [hPz] at h
        have h2 : |2 * LR.R2 - LR.T * 0| ≤ 0 := by simpa using h
        have h3 := abs_nonneg (2 * LR.R2 - LR.T * 0)
        have h4 : 2 * LR.R2 - LR.T * 0 = 0 := abs_eq_zero.mp (le_antisymm h2 h3)
        linarith
      have hx := hIcoord LR.T (by linarith [Real.sqrt_nonneg Dv]) (by linarith [Real.sqrt_nonneg Dv])
      have h := imul_memC (imul_memC half_memC hx) hP1
      have h2 : MemC (Cert.imul (Cert.imul Cert.half
          (Cert.I.mk (Cert.isub p.T (Cert.irt dd1)).l (Cert.iadd p.T (Cert.irt dd1)).r)) P1)
          (1 / 2 * LR.T * Pv) := h
      have hreal : 1 / 2 * LR.T * Pv = LR.R2 := by rw [hPz, hR2z]; ring
      rwa [hreal] at h2
  apply bind_cut hpR2 hR2mem
  intro R2a hR2a
  let p1 : Cert.Lay := { p with R2 := R2a }
  have hp1 : LayMem p1 LR := by
    refine ⟨?_, ?_⟩
    · exact { g := hp.base.g, f := hp.base.f, b := hp.base.b, c := hp.base.c, a := hp.base.a, U := hp.base.U, V := hp.base.V, W := hp.base.W, L := hp.base.L, Qz := hp.base.Qz }
    · exact ⟨hp.der.Aiso, hp.der.R00, hp.der.R01, hp.der.R02, hp.der.R11, hp.der.R12, hp.der.R22,
      hp.der.q0, hp.der.q1, hp.der.q2, hp.der.rv0, hp.der.rv1, hp.der.rv2,
      hp.der.p0, hp.der.p1, hp.der.p2, hp.der.T, hp.der.D, hp.der.P, hR2a,
      hp.der.A0, hp.der.A1, hp.der.A2⟩
  -- test membership
  have htest : MemC (Cert.isub (Cert.imul p1.R2 (Cert.cI 2)) (Cert.imul p1.T P1))
      (2 * LR.R2 - LR.T * Pv) := by
    have h := isub_memC (imul_memC hR2a (point_memC 2)) (imul_memC hp1.der.T hP1)
    convert h using 2 <;> ring
  have htest_le :
      (Cert.isub (Cert.imul p1.R2 (Cert.cI 2)) (Cert.imul p1.T P1)).ma ≤
        (Cert.imul P1 (Cert.irt dd1)).r := by
    -- prove ma(test) <= (P1 * cc).r
    have hma := ma_le_abs_memC htest
    have hprod : MemC (Cert.imul P1 (Cert.irt dd1)) (Pv * Real.sqrt Dv) :=
      imul_memC hP1 hcc
    have hle : ((Cert.isub (Cert.imul p1.R2 (Cert.cI 2)) (Cert.imul p1.T P1)).ma : ℝ) ≤
        ((Cert.imul P1 (Cert.irt dd1)).r : ℝ) := by
      have habs : |67108864 * (2 * LR.R2 - LR.T * Pv)| =
          67108864 * |2 * LR.R2 - LR.T * Pv| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 67108864)]
      have hmul : 67108864 * |2 * LR.R2 - LR.T * Pv| ≤
          67108864 * (Pv * Real.sqrt Dv) :=
        mul_le_mul_of_nonneg_left hR2test (by norm_num)
      have h2 : 67108864 * (Pv * Real.sqrt Dv) ≤
          ((Cert.imul P1 (Cert.irt dd1)).r : ℝ) := hprod.2
      linarith [hma]
    exact_mod_cast hle
  -- the final if test
  by_cases htestcond : (Cert.imul P1 (Cert.irt dd1)).r <
      (Cert.isub (Cert.imul p1.R2 (Cert.cI 2)) (Cert.imul p1.T P1)).ma
  · exfalso; exact not_lt.mpr htest_le htestcond
  · rw [if_neg htestcond]
    refine ⟨(P1, dd1, p1), rfl, hP1, hdd1, hp1⟩


lemma bind_of_sound {α β : Type} {o : Option α} {f : α → Option β} {P : β → Prop}
    {a : α} (ho : o = some a) (h : ∃ b, f a = some b ∧ P b) :
    ∃ b, o.bind f = some b ∧ P b := by
  obtain ⟨b, hb, hP⟩ := h
  exact ⟨b, by rw [ho]; exact hb, hP⟩

lemma LayMem.withL {LI : Cert.Lay} {LR : LayR} (h : LayMem LI LR) {L' : Cert.I}
    (hL : MemC L' LR.L) : LayMem { LI with L := L' } LR := by
  refine ⟨?_, ?_⟩
  · exact { g := h.base.g, f := h.base.f, b := h.base.b, c := h.base.c, a := h.base.a, U := h.base.U, V := h.base.V, W := h.base.W, L := hL, Qz := h.base.Qz }
  · exact ⟨h.der.Aiso, h.der.R00, h.der.R01, h.der.R02, h.der.R11, h.der.R12, h.der.R22, h.der.q0, h.der.q1, h.der.q2, h.der.rv0, h.der.rv1, h.der.rv2, h.der.p0, h.der.p1, h.der.p2, h.der.T, h.der.D, h.der.P, h.der.R2, h.der.A0, h.der.A1, h.der.A2⟩

lemma LayMem.withD {LI : Cert.Lay} {LR : LayR} (h : LayMem LI LR) {D' : Cert.I}
    (hD : MemC D' LR.D) : LayMem { LI with D := D' } LR := by
  refine ⟨?_, ?_⟩
  · exact { g := h.base.g, f := h.base.f, b := h.base.b, c := h.base.c, a := h.base.a, U := h.base.U, V := h.base.V, W := h.base.W, L := h.base.L, Qz := h.base.Qz }
  · exact ⟨h.der.Aiso, h.der.R00, h.der.R01, h.der.R02, h.der.R11, h.der.R12, h.der.R22, h.der.q0, h.der.q1, h.der.q2, h.der.rv0, h.der.rv1, h.der.rv2, h.der.p0, h.der.p1, h.der.p2, h.der.T, hD, h.der.P, h.der.R2, h.der.A0, h.der.A1, h.der.A2⟩

lemma LayMem.withP {LI : Cert.Lay} {LR : LayR} (h : LayMem LI LR) {P' : Cert.I}
    (hP : MemC P' LR.P) : LayMem { LI with P := P' } LR := by
  refine ⟨?_, ?_⟩
  · exact { g := h.base.g, f := h.base.f, b := h.base.b, c := h.base.c, a := h.base.a, U := h.base.U, V := h.base.V, W := h.base.W, L := h.base.L, Qz := h.base.Qz }
  · exact ⟨h.der.Aiso, h.der.R00, h.der.R01, h.der.R02, h.der.R11, h.der.R12, h.der.R22, h.der.q0, h.der.q1, h.der.q2, h.der.rv0, h.der.rv1, h.der.rv2, h.der.p0, h.der.p1, h.der.p2, h.der.T, h.der.D, hP, h.der.R2, h.der.A0, h.der.A1, h.der.A2⟩

lemma BoxMem.withX {B : Cert.Box} {d : ℝ} {LRx LRy : LayR} (h : BoxMem B d LRx LRy)
    {x' : Cert.Lay} (hx : LayMem x' LRx) : BoxMem { B with x := x' } d LRx LRy :=
  ⟨h.d, hx, h.y⟩

lemma BoxMem.withY {B : Cert.Box} {d : ℝ} {LRx LRy : LayR} (h : BoxMem B d LRx LRy)
    {y' : Cert.Lay} (hy : LayMem y' LRy) : BoxMem { B with y := y' } d LRx LRy :=
  ⟨h.d, h.x, hy⟩

lemma ecost_memC (dI : Cert.I) (p : Cert.Lay) (d H U V W b c a : ℝ)
    (hd : MemC dI d) (hp : LayMem p (mkLayR d H U V W b c a)) :
    MemC (Cert.ecost p dI) (ecostR d U V W) := by
  have h3pos : (0 : ℤ) < (Cert.cI 3).l := by unfold Cert.cI Cert.D0; norm_num
  have hs := idiv_memC (iadd_memC (point_memC 2) hd) (point_memC 3) h3pos
  have hZ := isub_memC hs hp.base.W
  have hr := isub_memC hp.base.f hp.base.g
  have hr' : MemC (Cert.isub p.f p.g) (U - V) := by
    have heq : (mkLayR d H U V W b c a).f - (mkLayR d H U V W b c a).g = U - V := by
      simp only [mkLayR]; ring
    rwa [heq] at hr
  have h3h : MemC (Cert.imul (Cert.cI 3) Cert.half) (3 * (1 / 2 : ℝ)) :=
    imul_memC (point_memC 3) half_memC
  have h1 := imul_memC h3h (isq_memC hZ)
  have h2 := imul_memC half_memC (isq_memC hr')
  have h := iadd_memC h1 h2
  have hreal : 3 * (1 / 2 : ℝ) * (((2 + d) / 3 - W) * ((2 + d) / 3 - W)) +
      (1 / 2 : ℝ) * ((U - V) * (U - V)) = ecostR d U V W := by
    simp only [ecostR]; ring
  convert h using 2
  · simp only [Cert.ecost]
  · exact hreal.symm


/-- Minimal initial state of a box: only the deficit and the six visible
layer intervals plus the `L` interval; `U,V,Qz` and all derived fields are
overwritten by `chkRound`'s two `layCheck` calls and need not be members. -/
structure BoxInitMem (B : Cert.Box) (d : ℝ) (LRx LRy : LayR) : Prop where
  d : MemC B.d d
  x : LayInitMem0 B.x LRx
  y : LayInitMem0 B.y LRy

theorem chkRound_sound_weak0
    (dI HI L2I : Cert.I) (B : Cert.Box)
    (d H U V W b c a U' V' W' b' c' a' : ℝ)
    (hd : MemC dI d) (hH : MemC HI H) (hHl : 0 < HI.l)
    (hL2 : MemC L2I (2 * d * H))
    (hpair : PairGeomInv d H U V W b c a U' V' W' b' c' a')
    (hmem : BoxInitMem B d (mkLayR d H U V W b c a) (mkLayR d H U' V' W' b' c' a')) :
    ∃ B', Cert.chkRound dI HI L2I B = some B' ∧
      BoxMem B' d (mkLayR d H U V W b c a) (mkLayR d H U' V' W' b' c' a') := by
  let LRx := mkLayR d H U V W b c a
  let LRy := mkLayR d H U' V' W' b' c' a'
  have hLxdef : LRx.L = a ^ 2 + b ^ 2 + c ^ 2 := rfl
  have hLydef : LRy.L = a' ^ 2 + b' ^ 2 + c' ^ 2 := rfl
  have hLsum' : LRx.L + LRy.L = 2 * d * H := hpair.hLsum
  have hLorder' : LRx.L ≤ LRy.L := hpair.hLorder
  unfold Cert.chkRound
  dsimp only
  -- layCheck x from base-only initial state
  obtain ⟨x1, hx1eq, hx1mem⟩ :=
    layCheck_sound_weak0 dI HI B.x.L B.x d H U V W b c a hd hH hHl
      hpair.invx hmem.x.L hmem.x
  apply bind_of_sound hx1eq
  -- yL cut
  have hyLmem : MemC (Cert.isub L2I x1.L) LRy.L := by
    have h := isub_memC hL2 hx1mem.base.L
    have heq : 2 * d * H - LRx.L = LRy.L := by linarith [hLsum']
    rwa [heq] at h
  apply bind_cut hmem.y.L hyLmem
  intro yL1 hyL1
  -- layCheck y from base-only initial state (with L replaced by yL1)
  let b2 : Cert.Box := { { B with x := x1 } with y := { B.y with L := yL1 } }
  have hb2y : LayInitMem0 b2.y LRy :=
    { g := hmem.y.g, f := hmem.y.f, b := hmem.y.b, c := hmem.y.c, a := hmem.y.a,
      W := hmem.y.W, L := hyL1 }
  obtain ⟨y1, hy1eq, hy1mem⟩ :=
    layCheck_sound_weak0 dI HI b2.y.L b2.y d H U' V' W' b' c' a' hd hH hHl
      hpair.invy hb2y.L hb2y
  apply bind_of_sound hy1eq
  let b3 : Cert.Box := { b2 with y := y1 }
  have hb3 : BoxMem b3 d LRx LRy := ⟨hmem.d, hx1mem, hy1mem⟩
  -- xL cut
  have hxLmem : MemC (Cert.isub L2I b3.y.L) LRx.L := by
    have h := isub_memC hL2 hy1mem.base.L
    have heq : 2 * d * H - LRy.L = LRx.L := by linarith [hLsum']
    rwa [heq] at h
  apply bind_cut hb3.x.base.L hxLmem
  intro xL1 hxL1
  let b4 : Cert.Box := { b3 with x := { b3.x with L := xL1 } }
  have hb4 : BoxMem b4 d LRx LRy := hb3.withX (hb3.x.withL hxL1)
  -- xD cut
  have hxDmem : MemC b4.y.D LRx.D := by
    have h : MemC b4.y.D LRy.D := hb4.y.der.D
    rw [← hpair.hD_eq] at h
    exact h
  apply bind_cut hb4.x.der.D hxDmem
  intro xD1 hxD1
  let b5 : Cert.Box := { b4 with x := { b4.x with D := xD1 } }
  have hb5 : BoxMem b5 d LRx LRy := hb4.withX (hb4.x.withD hxD1)
  -- xP cut
  have hxPmem : MemC b5.y.P LRx.P := by
    have h : MemC b5.y.P LRy.P := hb5.y.der.P
    rw [← hpair.hP_eq] at h
    exact h
  apply bind_cut hb5.x.der.P hxPmem
  intro xP1 hxP1
  let b6 : Cert.Box := { b5 with x := { b5.x with P := xP1 } }
  have hb6 : BoxMem b6 d LRx LRy := hb5.withX (hb5.x.withP hxP1)
  -- zR2 zero test
  have hzR2 : MemC (Cert.isub (Cert.iadd b6.x.R2 b6.y.R2) (Cert.imul (Cert.cI 2) b6.x.P)) 0 := by
    have h := isub_memC (iadd_memC hb6.x.der.R2 hb6.y.der.R2)
      (imul_memC (point_memC 2) hb6.x.der.P)
    have h2 : MemC (Cert.isub (Cert.iadd b6.x.R2 b6.y.R2) (Cert.imul (Cert.cI 2) b6.x.P))
        (LRx.R2 + LRy.R2 - 2 * LRx.P) := h
    have heq : LRx.R2 + LRy.R2 - 2 * LRx.P = 0 := by linarith [hpair.hR2sum]
    rwa [heq] at h2
  have hzero : (Cert.isub (Cert.iadd b6.x.R2 b6.y.R2) (Cert.imul (Cert.cI 2) b6.x.P)).zero = true :=
    zero_memC_containsZero hzR2
  have hzero' : (Cert.isub (Cert.iadd x1.R2 y1.R2) (Cert.imul (Cert.cI 2) xP1)).zero = true := hzero
  simp only [hzero', Bool.not_true, Bool.false_eq_true, if_false]
  -- X, Y ecost
  have hX : MemC (Cert.ecost b6.x dI) (ecostR d U V W) := ecost_memC dI b6.x d H U V W b c a hd hb6.x
  have hY : MemC (Cert.ecost b6.y dI) (ecostR d U' V' W') :=
    ecost_memC dI b6.y d H U' V' W' b' c' a' hd hb6.y
  -- X.r < Y.l test
  have hXY : ¬ ((Cert.ecost b6.x dI).r < (Cert.ecost b6.y dI).l) := by
    intro hlt
    have hX' := hX; rw [memC_iff] at hX'
    have hY' := hY; rw [memC_iff] at hY'
    have h1 := hX'.2
    have h2 := hY'.1
    have h3 : 67108864 * ecostR d U' V' W' ≤ 67108864 * ecostR d U V W :=
      mul_le_mul_of_nonneg_left hpair.hEge (by norm_num)
    have hlt' : ((Cert.ecost b6.x dI).r : ℝ) < ((Cert.ecost b6.y dI).l : ℝ) := by exact_mod_cast hlt
    nlinarith
  try dsimp only
  rw [if_neg hXY]
  -- dH and gap
  have hdH : MemC (Cert.imul dI HI) (d * H) := imul_memC hd hH
  have hbal : ecostR d U V W - ecostR d U' V' W' = 8 * (d * H - LRx.L) := hpair.hEbal
  have hgap_raw : MemC (Cert.imul Cert.eighth (Cert.isub (Cert.ecost b6.x dI) (Cert.ecost b6.y dI)))
      (d * H - LRx.L) := by
    have h := imul_memC eighth_memC (isub_memC hX hY)
    have h2 : MemC (Cert.imul Cert.eighth (Cert.isub (Cert.ecost b6.x dI) (Cert.ecost b6.y dI)))
        ((1 / 8) * (ecostR d U V W - ecostR d U' V' W')) := h
    have heq : (1 / 8) * (ecostR d U V W - ecostR d U' V' W') = d * H - LRx.L := by linarith
    rwa [heq] at h2
  have hgap_bd : MemC (Cert.I.mk 0 Cert.D0) (d * H - LRx.L) := by
    apply memC_0_1
    · linarith [hLsum', hLorder']
    · have hd0 := hpair.invx.basic.hd0
      have hd24 := hpair.invx.basic.hdhi
      have hHle : H ≤ 1 := by have := hpair.invx.basic.hH; linarith
      have hL0 : 0 ≤ LRx.L := by rw [hLxdef]; positivity
      nlinarith
  apply bind_cut hgap_raw hgap_bd
  intro gap1 hgap1
  -- x.L and y.L cuts
  have hxL2 : MemC (Cert.isub (Cert.imul dI HI) gap1) LRx.L := by
    have h := isub_memC hdH hgap1
    have h2 : MemC (Cert.isub (Cert.imul dI HI) gap1) (d * H - (d * H - LRx.L)) := h
    have heq : d * H - (d * H - LRx.L) = LRx.L := by ring
    rwa [heq] at h2
  apply bind_cut hb6.x.base.L hxL2
  intro xL2a hxL2a
  have hyL2 : MemC (Cert.iadd (Cert.imul dI HI) gap1) LRy.L := by
    have h := iadd_memC hdH hgap1
    have h2 : MemC (Cert.iadd (Cert.imul dI HI) gap1) (d * H + (d * H - LRx.L)) := h
    have heq : d * H + (d * H - LRx.L) = LRy.L := by linarith [hLsum']
    rwa [heq] at h2
  apply bind_cut hb6.y.base.L hyL2
  intro yL2a hyL2a
  let b7 : Cert.Box := { b6 with x := { b6.x with L := xL2a }, y := { b6.y with L := yL2a } }
  have hb7 : BoxMem b7 d LRx LRy := (hb6.withX (hb6.x.withL hxL2a)).withY (hb6.y.withL hyL2a)
  -- T membership
  have hT : MemC (Cert.iadd (Cert.cI 2) dI) (2 + d) := iadd_memC (point_memC 2) hd
  -- oneStep x
  obtain ⟨t1, ht1eq, hP1, hdd1, hx1'mem⟩ :=
    oneStep_sound dI HI (Cert.iadd (Cert.cI 2) dI) b7.x (Cert.ecost b6.x dI) b7.x.P b7.x.D
      d H (2 + d) U V W b c a (ecostR d U V W) LRx.P LRx.D
      hd hH hHl hT rfl hpair.invx hX rfl hb7.x.der.P rfl hb7.x.der.D rfl hb7.x
  rcases t1 with ⟨P1, dd1, x1'⟩
  apply bind_of_sound (a := (P1, dd1, x1')) ht1eq
  -- oneStep y
  have hP1y : MemC P1 LRy.P := by
    have h := hP1; rwa [hpair.hP_eq] at h
  have hdd1y : MemC dd1 LRy.D := by
    have h := hdd1; rwa [hpair.hD_eq] at h
  obtain ⟨t2, ht2eq, hP2, hdd2, hy1'mem⟩ :=
    oneStep_sound dI HI (Cert.iadd (Cert.cI 2) dI) b7.y (Cert.ecost b6.y dI) P1 dd1
      d H (2 + d) U' V' W' b' c' a' (ecostR d U' V' W') LRy.P LRy.D
      hd hH hHl hT rfl hpair.invy hY rfl hP1y rfl hdd1y rfl hb7.y
  rcases t2 with ⟨P2, dd2, y1'⟩
  apply bind_of_sound (a := (P2, dd2, y1')) ht2eq
  let b8 : Cert.Box := { b7 with x := x1', y := y1' }
  have hb8 : BoxMem b8 d LRx LRy := (hb7.withX hx1'mem).withY hy1'mem
  -- chkSecondOne x
  have hEeqx : ecostR d U' V' W' + 8 * (d * H - (a ^ 2 + b ^ 2 + c ^ 2)) = ecostR d U V W := by
    have hbal' : ecostR d U V W - ecostR d U' V' W' = 8 * (d * H - LRx.L) := hbal
    linarith
  obtain ⟨x2, hx2eq, hx2mem⟩ :=
    chkSecondOne_sound dI HI (Cert.imul dI HI) b8.x (Cert.ecost b6.x dI) (Cert.ecost b6.y dI)
      d H (d * H) U V W b c a (ecostR d U V W) (ecostR d U' V' W')
      hd hH hHl hdH hpair.invx hX hY rfl hEeqx hb8.x
  apply bind_of_sound hx2eq
  let b9 : Cert.Box := { b8 with x := x2 }
  have hb9 : BoxMem b9 d LRx LRy := hb8.withX hx2mem
  -- chkSecondOne y
  have hEeqy : ecostR d U V W + 8 * (d * H - (a' ^ 2 + b' ^ 2 + c' ^ 2)) = ecostR d U' V' W' := by
    have hbal' : ecostR d U V W - ecostR d U' V' W' = 8 * (d * H - LRx.L) := hbal
    linarith [hLsum']
  obtain ⟨y2, hy2eq, hy2mem⟩ :=
    chkSecondOne_sound dI HI (Cert.imul dI HI) b9.y (Cert.ecost b6.y dI) (Cert.ecost b6.x dI)
      d H (d * H) U' V' W' b' c' a' (ecostR d U' V' W') (ecostR d U V W)
      hd hH hHl hdH hpair.invy hY hX rfl hEeqy hb9.y
  apply bind_of_sound hy2eq
  let b10 : Cert.Box := { b9 with y := y2 }
  exact ⟨b10, rfl, hb9.withY hy2mem⟩

end Sphere.Work.M341.Far.ChkSound
