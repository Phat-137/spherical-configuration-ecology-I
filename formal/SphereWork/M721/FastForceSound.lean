import SphereWork.M721.FastForceCore
import SphereWork.M721.ActualTailSigns

noncomputable section
namespace Sphere.Proofs.M721Work.TickForce
open Sphere.Tasks FastOps

private def trOf (ra rb ru rv x y z : ℝ) : Fin 11 → ℝ :=
  ![1 + tableBase ra rb ru rv 0 * Real.cos x,
    1 + tableBase ra rb ru rv 1 * Real.cos y,
    1 + tableBase ra rb ru rv 2 * Real.cos (x - z),
    1 + tableBase ra rb ru rv 3 * Real.cos (y - z),
    1 + tableBase ra rb ru rv 4 * Real.cos (x - y),
    1 + tableBase ra rb ru rv 5 * Real.cos (x - y),
    1 - ra * rb * Real.cos z + rimRadius ra * rimRadius rb,
    1 - ra * rb * Real.cos z - rimRadius ra * rimRadius rb,
    2 * ru ^ 2, 2 * rv ^ 2, 2 * rb ^ 2]

private def wrOf (ra rb ru rv x y z : ℝ) : Fin 6 → ℝ :=
  ![tableAmp ra rb ru rv 0 * Real.sin x,
    tableAmp ra rb ru rv 1 * Real.sin y,
    tableAmp ra rb ru rv 2 * Real.sin (x - z),
    tableAmp ra rb ru rv 3 * Real.sin (y - z),
    tableAmp ra rb ru rv 4 * Real.sin (x - y),
    tableAmp ra rb ru rv 5 * Real.sin (x - y)]

private lemma actual_edgePower_eq (n : ℕ) {ra rb ru rv x y z pxR nxR bxR pdR ndR dbR : ℝ}
    (ha0 : 0 < ra) (hb_sq : rb ^ 2 < 1) (hu_sq : ru ^ 2 < 1) (hv_sq : rv ^ 2 < 1)
    (hx : |x| < Real.pi / 2) (hy : |y| < Real.pi / 2) (hz : |z| < Real.pi / 2) :
    let X := Real.sin x / Real.cos x
    let Y := Real.sin y / Real.cos y
    let Z := Real.sin z / Real.cos z
    let P := pxR * X ^ 2 + pdR * (X - Y) ^ 2
    let N := nxR * X ^ 2 + ndR * (X - Y) ^ 2
    let Bv := -bxR * X ^ 2 - dbR * (X - Y) ^ 2
    edgePowerD (fourFixed ra rb ru rv x y z) (prescribedSpeed ra rb ru rv x y z P N Bv) n =
      2 * ((actualForceTerms n ra rb ru rv x y z).fullForceMat
        ⟨pxR, 0, pdR, 0, 0, 0⟩ ⟨nxR, 0, ndR, 0, 0, 0⟩ ⟨-bxR, 0, -dbR, 0, 0, 0⟩).eval X (Y - Z) (X - Y) := by
  dsimp only
  set X := Real.sin x / Real.cos x
  set Y := Real.sin y / Real.cos y
  set Z := Real.sin z / Real.cos z
  set P := pxR * X ^ 2 + pdR * (X - Y) ^ 2
  set N := nxR * X ^ 2 + ndR * (X - Y) ^ 2
  set Bv := -bxR * X ^ 2 - dbR * (X - Y) ^ 2
  have hPM : (⟨pxR, 0, pdR, 0, 0, 0⟩ : Mat6).eval X (Y - Z) (X - Y) = P := mk_quad_mat_eval _ _ _ _ _
  have hNM : (⟨nxR, 0, ndR, 0, 0, 0⟩ : Mat6).eval X (Y - Z) (X - Y) = N := mk_quad_mat_eval _ _ _ _ _
  have hBM : (⟨-bxR, 0, -dbR, 0, 0, 0⟩ : Mat6).eval X (Y - Z) (X - Y) = Bv := by
    have h := mk_quad_mat_eval (-bxR) (-dbR) X (Y - Z) (X - Y)
    dsimp only [Bv]; linarith only [h]
  have h := prescribed_force_matrix_exact n ra rb ru rv x y z
    ⟨pxR, 0, pdR, 0, 0, 0⟩ ⟨nxR, 0, ndR, 0, 0, 0⟩ ⟨-bxR, 0, -dbR, 0, 0, 0⟩
    ha0.ne' hb_sq hu_sq hv_sq hx hy hz
  dsimp only at h
  rw [hPM, hNM, hBM] at h
  exact h

private structure FastCtxOk (C : FastSignedCtx)
    (ra rb ru rv x y z pxR nxR bxR pdR ndR dbR : ℝ) : Prop where
  hQ : Configuration (fourFixed ra rb ru rv x y z)
  ha0 : 0 < ra
  ha1 : ra < 1
  hb0 : 0 < rb
  hb1 : rb < 1
  hu0 : 0 < ru
  hu1 : ru < 1
  hv0 : 0 < rv
  hv1 : rv < 1
  hx : |x| < Real.pi / 2
  hy : |y| < Real.pi / 2
  hz : |z| < Real.pi / 2
  hcx_pos : 0 < Real.cos x
  hcy_pos : 0 < Real.cos y
  hcz_pos : 0 < Real.cos z
  hcd_pos : 0 < Real.cos (x - y)
  hcw_pos : 0 < Real.cos (y - z)
  hct_pos : 0 < Real.cos (x - z)
  hhp0 : (C.hp = true → pxR = 0 ∧ nxR = 0 ∧ bxR = 0) ∧ (C.hp = false → bxR = dbR)
  hP0_nn : 0 ≤ tableBase ra rb ru rv 0
  hP4_nn : 0 ≤ tableBase ra rb ru rv 4
  hR0_pos : 0 < tableAmp ra rb ru rv 0
  hR3_pos : 0 < tableAmp ra rb ru rv 3
  hR4_pos : 0 < tableAmp ra rb ru rv 4
  hR0_lo : 0 < C.nR0.lo
  hR3_lo : 0 < C.nR3.lo
  hR4_lo : 0 < C.nR4.lo
  hN_nn : 0 ≤ nxR * (Real.sin x / Real.cos x) ^ 2 + ndR * (Real.sin x / Real.cos x - Real.sin y / Real.cos y) ^ 2
  htr_nn : ∀ i : Fin 11, 0 ≤ trOf ra rb ru rv x y z i
  hwt_abs : ∀ i : Fin 6, |wrOf ra rb ru rv x y z i| ≤ trOf ra rb ru rv x y z (Fin.castLE (by decide) i)
  hnb : C.nb.encloses rb
  hcx_e : C.cx.encloses (Real.cos x)
  hcd_e : C.cd.encloses (Real.cos (x - y))
  hcw_e : C.cw.encloses (Real.cos (y - z))
  hncx : C.ncx.encloses (Real.cos x)
  hncy : C.ncy.encloses (Real.cos y)
  hncd : C.ncd.encloses (Real.cos (x - y))
  hncw : C.ncw.encloses (Real.cos (y - z))
  hnct : C.nct.encloses (Real.cos (x - z))
  hnR0 : C.nR0.encloses (tableAmp ra rb ru rv 0)
  hnR3 : C.nR3.encloses (tableAmp ra rb ru rv 3)
  hnR4 : C.nR4.encloses (tableAmp ra rb ru rv 4)
  hNP0 : C.NP0.encloses (tableBase ra rb ru rv 0)
  hNP1 : C.NP1.encloses (-tableBase ra rb ru rv 1)
  hNP2 : C.NP2.encloses (-tableBase ra rb ru rv 2)
  hNP3 : C.NP3.encloses (tableBase ra rb ru rv 3)
  hNP4 : C.NP4.encloses (tableBase ra rb ru rv 4)
  hNP5 : C.NP5.encloses (-tableBase ra rb ru rv 5)
  hsxM_e : (⟨Int.negOfNat C.sxM, .ofNat C.sxM⟩ : I).encloses (Real.sin x)
  hsyM_e : (⟨Int.negOfNat C.syM, .ofNat C.syM⟩ : I).encloses (Real.sin y)
  hszM_e : (⟨Int.negOfNat C.szM, .ofNat C.szM⟩ : I).encloses (Real.sin z)
  hsx_e : C.nsx2.encloses (Real.sin x ^ 2)
  hsy_e : C.nsy2.encloses (Real.sin y ^ 2)
  hsd_e : C.nsd2.encloses (Real.sin (x - y) ^ 2)
  hsw_e : C.nsw2.encloses (Real.sin (y - z) ^ 2)
  hst_e : C.nst2.encloses (Real.sin (x - z) ^ 2)
  hsx_abs : Dyadic.scale * |Real.sin x| ≤ (C.sxM : ℝ)
  hsw_abs : Dyadic.scale * |Real.sin (y - z)| ≤ (C.swM : ℝ)
  hsd_abs : Dyadic.scale * |Real.sin (x - y)| ≤ (C.sdM : ℝ)
  h2a : C.twoa.encloses (2 * ra)
  h2b : C.twob.encloses (2 * rb)
  h2u : C.twou.encloses (2 * ru)
  h2v : C.twov.encloses (2 * rv)
  h2cx : C.twoCx.encloses (2 * Real.cos x)
  h2cy : C.twoCy.encloses (2 * Real.cos y)
  h2cxcz : C.twoCxCz.encloses (2 * Real.cos x * Real.cos z)
  h2cycz : C.twoCyCz.encloses (2 * Real.cos y * Real.cos z)
  hcxcy : C.cxcy.encloses (Real.cos x * Real.cos y)
  habcz : C.abcz.encloses (ra * rb * Real.cos z)
  hacz : C.acz.encloses (ra * Real.cos z)
  hbAB : C.bAB.encloses (rb * (rimRadius ra / rimRadius rb))
  h2invA : C.two_invA.encloses (2 * ra⁻¹)
  hinvCx : C.invCx.encloses (Real.cos x)⁻¹
  hinvCy : C.invCy.encloses (Real.cos y)⁻¹
  hpx_e : C.px.encloses pxR
  hnx_e : C.nx.encloses nxR
  hbx_e : C.bx.encloses bxR
  hpdN : C.pdN.encloses pdR
  hndN : C.ndN.encloses ndR
  hdbN : C.dbN.encloses dbR
  hvu1 : C.vu1.encloses (-rv + ru * rimRadius rv / rimRadius ru)
  huv1 : C.uv1.encloses (-ru + rv * rimRadius ru / rimRadius rv)
  hj40 : C.j40.encloses (((rv + ru * rimRadius rv / rimRadius ru) / Real.cos x) * pxR +
    ((ru + rv * rimRadius ru / rimRadius rv) / Real.cos y) * nxR)
  hj42 : C.j42.encloses (((rv + ru * rimRadius rv / rimRadius ru) / Real.cos x) * pdR +
    ((ru + rv * rimRadius ru / rimRadius rv) / Real.cos y) * ndR)
  hj42cd : C.j42cd.encloses ((((rv + ru * rimRadius rv / rimRadius ru) / Real.cos x) * pdR +
    ((ru + rv * rimRadius ru / rimRadius rv) / Real.cos y) * ndR) * Real.cos (x - y))
  ht0_e : C.t0.encloses (trOf ra rb ru rv x y z 0)
  ht1_e : C.t1.encloses (trOf ra rb ru rv x y z 1)
  ht2_e : C.t2.encloses (trOf ra rb ru rv x y z 2)
  ht3_e : C.t3.encloses (trOf ra rb ru rv x y z 3)
  ht4_e : C.t4.encloses (trOf ra rb ru rv x y z 4)
  ht5_e : C.t5.encloses (trOf ra rb ru rv x y z 5)
  ht6_e : C.t6.encloses (trOf ra rb ru rv x y z 6)
  ht7_e : C.t7.encloses (trOf ra rb ru rv x y z 7)
  ht8_e : C.t8.encloses (trOf ra rb ru rv x y z 8)
  ht9_e : C.t9.encloses (trOf ra rb ru rv x y z 9)
  ht10_e : C.t10.encloses (trOf ra rb ru rv x y z 10)
  hw0_e : C.w0.encloses (wrOf ra rb ru rv x y z 0 ^ 2)
  hw1_e : C.w1.encloses (wrOf ra rb ru rv x y z 1 ^ 2)
  hw2_e : C.w2.encloses (wrOf ra rb ru rv x y z 2 ^ 2)
  hw3_e : C.w3.encloses (wrOf ra rb ru rv x y z 3 ^ 2)
  hw4_e : C.w4.encloses (wrOf ra rb ru rv x y z 4 ^ 2)
  hw5_e : C.w5.encloses (wrOf ra rb ru rv x y z 5 ^ 2)
  hmr0 : Dyadic.scale * |wrOf ra rb ru rv x y z 0| ≤ (C.mr0 : ℝ)
  hmr1 : Dyadic.scale * |wrOf ra rb ru rv x y z 1| ≤ (C.mr1 : ℝ)
  hmr2 : Dyadic.scale * |wrOf ra rb ru rv x y z 2| ≤ (C.mr2 : ℝ)
  hmr3 : Dyadic.scale * |wrOf ra rb ru rv x y z 3| ≤ (C.mr3 : ℝ)
  hmr4 : Dyadic.scale * |wrOf ra rb ru rv x y z 4| ≤ (C.mr4 : ℝ)
  hmr5 : Dyadic.scale * |wrOf ra rb ru rv x y z 5| ≤ (C.mr5 : ℝ)
  hsrc0 : C.src0.encloses (tableAmp ra rb ru rv 0 ^ 2 * Real.cos x)
  hsrc1 : C.src1.encloses (tableAmp ra rb ru rv 1 ^ 2 * Real.cos y)
  hsrc2 : C.src2.encloses (tableAmp ra rb ru rv 2 ^ 2 * Real.cos (x - z))
  hsrc3 : C.src3.encloses (tableAmp ra rb ru rv 3 ^ 2 * Real.cos (y - z))
  hsrc4 : C.src4.encloses (tableAmp ra rb ru rv 4 ^ 2 * Real.cos (x - y))
  hsrc5 : C.src5.encloses (tableAmp ra rb ru rv 5 ^ 2 * Real.cos (x - y))

private lemma actualRow_eq_pairS (n : ℕ) (ra rb ru rv x y z : ℝ) (i : Fin 6) :
    pairS (trOf ra rb ru rv x y z (Fin.castLE (by decide) i)) |wrOf ra rb ru rv x y z i| n =
      (actualRowState n ra rb ru rv x y z i).1 := by
  fin_cases i <;>
    exact congrArg Prod.fst (pair_state_abs _ _ n)

private lemma actualRow_eq_pairL (n : ℕ) (ra rb ru rv x y z : ℝ) (i : Fin 6) :
    pairL (trOf ra rb ru rv x y z (Fin.castLE (by decide) i)) |wrOf ra rb ru rv x y z i| n =
      (actualRowState n ra rb ru rv x y z i).2 := by
  fin_cases i <;>
    exact congrArg Prod.snd (pair_state_abs _ _ n)

private lemma fastSignedFinite_sound {C : FastSignedCtx} {d n : Nat}
    {ra rb ru rv x y z pxR nxR bxR pdR ndR dbR : ℝ}
    (hfin : fastSignedFiniteOk C d = true)
    (K : FastCtxOk C ra rb ru rv x y z pxR nxR bxR pdR ndR dbR)
    (hn2 : 2 ≤ n) (hnd : n < d) :
    let X := Real.sin x / Real.cos x
    let Y := Real.sin y / Real.cos y
    let Z := Real.sin z / Real.cos z
    0 ≤ edgePowerD (fourFixed ra rb ru rv x y z)
      (prescribedSpeed ra rb ru rv x y z
        (pxR * X ^ 2 + pdR * (X - Y) ^ 2)
        (nxR * X ^ 2 + ndR * (X - Y) ^ 2)
        (-bxR * X ^ 2 - dbR * (X - Y) ^ 2)) n := by
  dsimp only
  set gR : ℝ := (7 : ℝ) / 5
  have hg_pos : 0 < gR := by norm_num [gR]
  set X := Real.sin x / Real.cos x
  set Y := Real.sin y / Real.cos y
  set Z := Real.sin z / Real.cos z
  have hb_sq : rb ^ 2 < 1 := by nlinarith only [K.hb0, K.hb1]
  have hu_sq : ru ^ 2 < 1 := by nlinarith only [K.hu0, K.hu1]
  have hv_sq : rv ^ 2 < 1 := by nlinarith only [K.hv0, K.hv1]
  have hloop_all := nfLoop_sound (d - 1) 1
    K.ht0_e K.ht1_e K.ht2_e K.ht3_e K.ht4_e K.ht5_e K.ht6_e K.ht7_e K.ht8_e K.ht9_e K.ht10_e
    K.hw0_e K.hw1_e K.hw2_e K.hw3_e K.hw4_e K.hw5_e
    (nfInit_sound (trOf ra rb ru rv x y z) (wrOf ra rb ru rv x y z)) hfin le_rfl
  obtain ⟨St, hSt, hStchk⟩ := hloop_all n (by omega) (by omega)
  unfold fastSignedChk at hStchk
  have hneq1 : (n == 1) = false := by
    cases h : (n == 1)
    · rfl
    · have := beq_iff_eq.mp h; omega
  simp only [hneq1, ↓reduceIte] at hStchk
  cases hr0 : nratioLo C.t0 C.mr0 n with
  | none => simp [hr0] at hStchk
  | some r0' =>
    cases hr3 : nratioLo C.t3 C.mr3 n with
    | none => simp [hr0, hr3] at hStchk
    | some r3' =>
      cases hr4 : nratioLo C.t4 C.mr4 n with
      | none => simp [hr0, hr3, hr4] at hStchk
      | some r4' =>
        simp only [hr0, hr3, hr4] at hStchk
        cases hC0_opt : fastTightenC C.src0 C.NP0 St.s0 St.l0 r0' with
        | none => simp [hC0_opt] at hStchk
        | some C0 =>
          cases hC3_opt : fastTightenC C.src3 C.NP3 St.s3 St.l3 r3' with
          | none => simp [hC0_opt, hC3_opt] at hStchk
          | some C3 =>
            cases hC4_opt : fastTightenC C.src4 C.NP4 St.s4 St.l4 r4' with
            | none => simp [hC0_opt, hC3_opt, hC4_opt] at hStchk
            | some C4 =>
              simp only [hC0_opt, hC3_opt, hC4_opt] at hStchk
              obtain ⟨m00, m11, m22, m01, m02, m12, hmm, hStchk⟩ := peel_mkMat_pos hStchk
              set T := actualForceTerms n ra rb ru rv x y z
              set sc : ℝ := (gR ^ n)⁻¹
              set Ts := T.scaleRows sc
              have hS_sc (i : Fin 11) : Ts.S i = T.S i / gR ^ n := by dsimp [Ts, ForceTerms.scaleRows, sc]; ring
              have hC_sc (i : Fin 6) : Ts.C i = T.C i / gR ^ n := by dsimp [Ts, ForceTerms.scaleRows, sc]; ring
              have hJ_sc (i : Fin 6) : Ts.J i = T.J i / gR ^ n := by dsimp [Ts, ForceTerms.scaleRows, sc]; ring
              have hl2_sc : Ts.lat2 = T.lat2 / gR ^ n := by dsimp [Ts, ForceTerms.scaleRows, sc]; ring
              have hl3_sc : Ts.lat3 = T.lat3 / gR ^ n := by dsimp [Ts, ForceTerms.scaleRows, sc]; ring
              have hP_pos (i : Fin 6) : 0 ≤ (actualRowState n ra rb ru rv x y z i).1 := by
                rw [← actualRow_eq_pairS n ra rb ru rv x y z i]
                exact (pair_nonnegative _ (K.htr_nn (Fin.castLE (by decide) i)) n).1
              have hL_pos (i : Fin 6) : 0 ≤ (actualRowState n ra rb ru rv x y z i).2 := by
                rw [← actualRow_eq_pairL n ra rb ru rv x y z i]
                exact (pair_nonnegative _ (K.htr_nn (Fin.castLE (by decide) i)) n).2
              have hS0_nn : 0 ≤ (actualRowState n ra rb ru rv x y z 0).1 / gR ^ n := div_nonneg (hP_pos 0) (pow_pos hg_pos n).le
              have hS3_nn : 0 ≤ (actualRowState n ra rb ru rv x y z 3).1 / gR ^ n := div_nonneg (hP_pos 3) (pow_pos hg_pos n).le
              have hS4_nn : 0 ≤ (actualRowState n ra rb ru rv x y z 4).1 / gR ^ n := div_nonneg (hP_pos 4) (pow_pos hg_pos n).le
              have hrel_row (i : Fin 6) (hti : 0 < trOf ra rb ru rv x y z (Fin.castLE (by decide) i)) :
                  (n : ℝ) / (trOf ra rb ru rv x y z (Fin.castLE (by decide) i) + ((n - 1 : Nat) : ℝ) * |wrOf ra rb ru rv x y z i|) *
                    ((actualRowState n ra rb ru rv x y z i).1 / gR ^ n) ≤
                  (actualRowState n ra rb ru rv x y z i).2 / gR ^ n := by
                obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
                rw [add_comm]
                have hnat : ((m + 1 - 1 : Nat) : ℝ) = (m : ℝ) := by simp
                have hnat1 : ((m + 1 : Nat) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
                rw [hnat, hnat1]
                have hd := pair_L_lower_div hti (abs_nonneg (wrOf ra rb ru rv x y z i)) (K.hwt_abs i) m
                rw [actualRow_eq_pairS (m + 1) ra rb ru rv x y z i,
                    actualRow_eq_pairL (m + 1) ra rb ru rv x y z i] at hd
                simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hd (pow_pos hg_pos (m + 1)).le
              have ht0_pos : 0 < trOf ra rb ru rv x y z 0 :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg K.hP0_nn K.hcx_pos.le)
              have ht3_pos : 0 < trOf ra rb ru rv x y z 3 :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg K.hv0.le K.hb0.le) K.hcw_pos.le)
              have ht4_pos : 0 < trOf ra rb ru rv x y z 4 :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg K.hP4_nn K.hcd_pos.le)
              have hC0_e : C0.encloses (Ts.C 0) := by
                have hq := nratioLo_sound K.ht0_e ht0_pos K.hmr0 (abs_nonneg _) hr0
                have hS0' : St.s0.encloses ((actualRowState n ra rb ru rv x y z 0).1 / gR ^ n) := by
                  convert hSt.hs0 using 1; dsimp [actualRowState, tableAngle, trOf, wrOf, pairS, gR]
                have hL0' : St.l0.encloses ((actualRowState n ra rb ru rv x y z 0).2 / gR ^ n) := by
                  convert hSt.hl0 using 1; dsimp [actualRowState, tableAngle, trOf, wrOf, pairL, gR]
                have h := fastTightenC_sound hC0_opt K.hsrc0 K.hNP0 hS0' hL0' hq (hrel_row 0 ht0_pos) hS0_nn
                rw [hC_sc]; dsimp [T, actualForceTerms, tableAngle]
                convert h using 1; ring
              have hC3_e : C3.encloses (Ts.C 3) := by
                have hq := nratioLo_sound K.ht3_e ht3_pos K.hmr3 (abs_nonneg _) hr3
                have hS3' : St.s3.encloses ((actualRowState n ra rb ru rv x y z 3).1 / gR ^ n) := by
                  convert hSt.hs3 using 1; dsimp [actualRowState, tableAngle, trOf, wrOf, pairS, gR]
                have hL3' : St.l3.encloses ((actualRowState n ra rb ru rv x y z 3).2 / gR ^ n) := by
                  convert hSt.hl3 using 1; dsimp [actualRowState, tableAngle, trOf, wrOf, pairL, gR]
                have h := fastTightenC_sound hC3_opt K.hsrc3 K.hNP3 hS3' hL3' hq (hrel_row 3 ht3_pos) hS3_nn
                rw [hC_sc]; dsimp [T, actualForceTerms, tableAngle]
                convert h using 1; ring
              have hC4_e : C4.encloses (Ts.C 4) := by
                have hq := nratioLo_sound K.ht4_e ht4_pos K.hmr4 (abs_nonneg _) hr4
                have hS4' : St.s4.encloses ((actualRowState n ra rb ru rv x y z 4).1 / gR ^ n) := by
                  convert hSt.hs4 using 1; dsimp [actualRowState, tableAngle, trOf, wrOf, pairS, gR]
                have hL4' : St.l4.encloses ((actualRowState n ra rb ru rv x y z 4).2 / gR ^ n) := by
                  convert hSt.hl4 using 1; dsimp [actualRowState, tableAngle, trOf, wrOf, pairL, gR]
                have h := fastTightenC_sound hC4_opt K.hsrc4 K.hNP4 hS4' hL4' hq (hrel_row 4 ht4_pos) hS4_nn
                rw [hC_sc]; dsimp [T, actualForceTerms, tableAngle]
                convert h using 1; ring
              have hC1_e : (nadd (nmul C.src1 St.l1) (nmul C.NP1 St.s1)).encloses (Ts.C 1) := by
                convert nadd_sound (nmul_sound K.hsrc1 hSt.hl1) (nmul_sound K.hNP1 hSt.hs1) using 1
                rw [hC_sc]; dsimp [T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, pairL, gR]; ring
              have hC2_e : (nadd (nmul C.src2 St.l2) (nmul C.NP2 St.s2)).encloses (Ts.C 2) := by
                convert nadd_sound (nmul_sound K.hsrc2 hSt.hl2) (nmul_sound K.hNP2 hSt.hs2) using 1
                rw [hC_sc]; dsimp [T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, pairL, gR]; ring
              have hC5_e : (nadd (nmul C.src5 St.l5) (nmul C.NP5 St.s5)).encloses (Ts.C 5) := by
                convert nadd_sound (nmul_sound K.hsrc5 hSt.hl5) (nmul_sound K.hNP5 hSt.hs5) using 1
                rw [hC_sc]; dsimp [T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, pairL, gR]; ring
              have hJ0_e : (nsubI (nmul St.s0 C.ncx) (nmul C.NP0 (nmul C.nsx2 St.l0))).encloses (Ts.J 0) := by
                convert nsubI_sound (nmul_sound hSt.hs0 K.hncx) (nmul_sound K.hNP0 (nmul_sound K.hsx_e hSt.hl0)) using 1
                rw [hJ_sc]; dsimp [T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, pairL, gR]; ring
              have hJ1_e : (nadd (nmul St.s1 C.ncy) (nmul C.NP1 (nmul C.nsy2 St.l1))).encloses (Ts.J 1) := by
                convert nadd_sound (nmul_sound hSt.hs1 K.hncy) (nmul_sound K.hNP1 (nmul_sound K.hsy_e hSt.hl1)) using 1
                rw [hJ_sc]; dsimp [T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, pairL, gR]; ring
              have hJ2_e : (nadd (nmul St.s2 C.nct) (nmul C.NP2 (nmul C.nst2 St.l2))).encloses (Ts.J 2) := by
                convert nadd_sound (nmul_sound hSt.hs2 K.hnct) (nmul_sound K.hNP2 (nmul_sound K.hst_e hSt.hl2)) using 1
                rw [hJ_sc]; dsimp [T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, pairL, gR]; ring
              have hJ3_e : (nsubI (nmul St.s3 C.ncw) (nmul C.NP3 (nmul C.nsw2 St.l3))).encloses (Ts.J 3) := by
                convert nsubI_sound (nmul_sound hSt.hs3 K.hncw) (nmul_sound K.hNP3 (nmul_sound K.hsw_e hSt.hl3)) using 1
                rw [hJ_sc]; dsimp [T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, pairL, gR]; ring
              have hJ4_e : (nsubI (nmul St.s4 C.ncd) (nmul C.NP4 (nmul C.nsd2 St.l4))).encloses (Ts.J 4) := by
                convert nsubI_sound (nmul_sound hSt.hs4 K.hncd) (nmul_sound K.hNP4 (nmul_sound K.hsd_e hSt.hl4)) using 1
                rw [hJ_sc]; dsimp [T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, pairL, gR]; ring
              have hJ5_e : (nadd (nmul St.s5 C.ncd) (nmul C.NP5 (nmul C.nsd2 St.l5))).encloses (Ts.J 5) := by
                convert nadd_sound (nmul_sound hSt.hs5 K.hncd) (nmul_sound K.hNP5 (nmul_sound K.hsd_e hSt.hl5)) using 1
                rw [hJ_sc]; dsimp [T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, pairL, gR]; ring
              have hPh_e : (mulNI C.two_invA (fadd (mulSym C0 C.sxM) (mulSym (nadd (nmul C.src1 St.l1) (nmul C.NP1 St.s1)).toI C.syM))).encloses
                  (2 * (Ts.C 0 * Ts.sx + Ts.C 1 * Ts.sy) / Ts.a) := by
                convert mulNI_sound K.h2invA (fadd_sound (mulSym_sound hC0_e K.hsxM_e) (mulSym_sound (NN.toI_encloses hC1_e) K.hsyM_e)) using 1
                dsimp [Ts, ForceTerms.scaleRows, T, actualForceTerms]; ring
              have hl2_e : (nmul C.nst2 St.l2).encloses Ts.lat2 := by
                convert nmul_sound K.hst_e hSt.hl2 using 1
                rw [hl2_sc]; dsimp [T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, pairL, gR]; ring
              have hl3_e : (nmul C.nsw2 St.l3).encloses Ts.lat3 := by
                convert nmul_sound K.hsw_e hSt.hl3 using 1
                rw [hl3_sc]; dsimp [T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, pairL, gR]; ring
              have hSe0 : St.s0.encloses (Ts.S 0) := by
                convert hSt.hs0 using 1; rw [hS_sc]; dsimp [T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, gR]
              have hSe1 : St.s1.encloses (Ts.S 1) := by
                convert hSt.hs1 using 1; rw [hS_sc]; dsimp [T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, gR]
              have hSe2 : St.s2.encloses (Ts.S 2) := by
                convert hSt.hs2 using 1; rw [hS_sc]; dsimp [T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, gR]
              have hSe3 : St.s3.encloses (Ts.S 3) := by
                convert hSt.hs3 using 1; rw [hS_sc]; dsimp [T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, gR]
              have hSe4 : St.s4.encloses (Ts.S 4) := by
                convert hSt.hs4 using 1; rw [hS_sc]; dsimp [T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, gR]
              have hSe5 : St.s5.encloses (Ts.S 5) := by
                convert hSt.hs5 using 1; rw [hS_sc]; dsimp [T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, gR]
              have hSe6 : St.s6.encloses (Ts.S 6) := by
                convert hSt.hs6 using 1; rw [hS_sc]; dsimp [T, actualForceTerms, trOf, gR]
              have hSe7 : St.s7.encloses (Ts.S 7) := by
                convert hSt.hs7 using 1; rw [hS_sc]; dsimp [T, actualForceTerms, trOf, gR]
              have hSe8 : St.s8.encloses (Ts.S 8) := by
                convert hSt.hs8 using 1; rw [hS_sc]; dsimp [T, actualForceTerms, trOf, gR]
              have hSe9 : St.s9.encloses (Ts.S 9) := by
                convert hSt.hs9 using 1; rw [hS_sc]; dsimp [T, actualForceTerms, trOf, gR]
              have hSe10 : St.s10.encloses (Ts.S 10) := by
                convert hSt.hs10 using 1; rw [hS_sc]; dsimp [T, actualForceTerms, trOf, gR]
              obtain ⟨M, hME, hMle⟩ := fastMkMat_sound (T := Ts) (F := RealForcePacket.actual Ts) hmm
                K.h2a K.h2b K.h2u K.h2v K.h2cx K.h2cy K.h2cxcz K.h2cycz K.hcxcy K.habcz K.hacz K.hbAB K.hinvCx K.hinvCy
                K.hvu1 K.huv1 K.hpx_e K.hnx_e K.hbx_e K.hpdN K.hndN K.hdbN K.hj42 K.hnb K.hj40
                K.hsxM_e K.hsyM_e K.hszM_e
                hSe0 hSe1 hSe2 hSe3 hSe4 hSe5 hSe6 hSe7 hSe8 hSe9 hSe10
                hC0_e le_rfl hC3_e le_rfl hC4_e le_rfl
                hC1_e hC2_e hC5_e hJ0_e hJ3_e hJ4_e hJ1_e hJ2_e hJ5_e
                hPh_e hl2_e hl3_e K.hcx_pos.le K.hcy_pos.le K.hcz_pos.le K.hhp0 rfl
                (fun r4 hreq => by
                  simp only [Option.some.injEq] at hreq; subst hreq
                  refine ⟨tableAmp ra rb ru rv 4 ^ 2 * Real.cos (x - y), tableBase ra rb ru rv 4, Real.cos (x - y),
                    K.hsrc4, K.hNP4, K.hj42cd, (by rw [show (RealForcePacket.actual Ts).S 4 = Ts.S 4 from rfl, hS_sc]; exact hS4_nn), ?_⟩
                  have htl := tail_C_ratio_from_nratio
                    (src_i := tableAmp ra rb ru rv 4 ^ 2 * Real.cos (x - y))
                    (p_i := tableBase ra rb ru rv 4) (r := tableAmp ra rb ru rv 4)
                    K.ht4_e ht4_pos (K.hwt_abs 4) K.hmr4 hr4 (by omega)
                    K.hcd_pos.le rfl n le_rfl
                  have hj42_nn : 0 ≤ ((rv + ru * rimRadius rv / rimRadius ru) / Real.cos x) * pdR +
                      ((ru + rv * rimRadius ru / rimRadius rv) / Real.cos y) * ndR :=
                    nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans K.hj42.1) Dyadic.scale_pos
                  have hJ4_le : Ts.J 4 ≤ Real.cos (x - y) * Ts.S 4 := by
                    rw [hJ_sc, hS_sc, ← mul_div_assoc]; dsimp [T, actualForceTerms, tableAngle]
                    apply div_le_div_of_nonneg_right _ (pow_pos hg_pos n).le
                    have hsub : 0 ≤ tableBase ra rb ru rv 4 * Real.sin (x - y) ^ 2 * (actualRowState n ra rb ru rv x y z 4).2 :=
                      mul_nonneg (mul_nonneg K.hP4_nn (sq_nonneg _)) (hL_pos 4)
                    linarith
                  have hterm2 := mul_le_mul_of_nonneg_left hJ4_le hj42_nn
                  have hS4eq : (RealForcePacket.actual Ts).S 4 = (actualRowState n ra rb ru rv x y z 4).1 / gR ^ n := hS_sc 4
                  have hC4eq : Ts.C 4 = (tableAmp ra rb ru rv 4 ^ 2 * Real.cos (x - y) * (actualRowState n ra rb ru rv x y z 4).2 -
                      tableBase ra rb ru rv 4 * (actualRowState n ra rb ru rv x y z 4).1) / gR ^ n := hC_sc 4
                  have hS4eq' : Ts.S 4 = (actualRowState n ra rb ru rv x y z 4).1 / gR ^ n := hS_sc 4
                  rw [hS4eq, hC4eq]
                  have htl' : (tableAmp ra rb ru rv 4 ^ 2 * Real.cos (x - y) * ((r4' : ℝ) / Dyadic.scale) - tableBase ra rb ru rv 4) *
                      (actualRowState n ra rb ru rv x y z 4).1 ≤
                      tableAmp ra rb ru rv 4 ^ 2 * Real.cos (x - y) * (actualRowState n ra rb ru rv x y z 4).2 -
                      tableBase ra rb ru rv 4 * (actualRowState n ra rb ru rv x y z 4).1 := by
                    exact htl
                  have hd := div_le_div_of_nonneg_right htl' (pow_pos hg_pos n).le
                  have h1 := mul_le_mul_of_nonneg_left hd (mul_nonneg K.hcx_pos.le K.hcy_pos.le)
                  rw [hS4eq'] at hterm2
                  dsimp only [RealForcePacket.actual, Ts, ForceTerms.scaleRows, T, actualForceTerms] at h1 hterm2 ⊢
                  rw [show (actualRowState n ra rb ru rv x y z 4).1 / gR ^ n *
                      (Real.cos x * Real.cos y *
                        (tableAmp ra rb ru rv 4 ^ 2 * Real.cos (x - y) * ((r4' : ℝ) / Dyadic.scale) - tableBase ra rb ru rv 4) -
                        (((rv + ru * rimRadius rv / rimRadius ru) / Real.cos x) * pdR +
                          ((ru + rv * rimRadius ru / rimRadius rv) / Real.cos y) * ndR) * Real.cos (x - y)) =
                      Real.cos x * Real.cos y *
                        ((tableAmp ra rb ru rv 4 ^ 2 * Real.cos (x - y) * ((r4' : ℝ) / Dyadic.scale) - tableBase ra rb ru rv 4) *
                          (actualRowState n ra rb ru rv x y z 4).1 / gR ^ n) -
                      (((rv + ru * rimRadius rv / rimRadius ru) / Real.cos x) * pdR +
                        ((ru + rv * rimRadius ru / rimRadius rv) / Real.cos y) * ndR) *
                        (Real.cos (x - y) * ((actualRowState n ra rb ru rv x y z 4).1 / gR ^ n)) by ring]
                  rw [show (tableAmp ra rb ru rv 4 ^ 2 * Real.cos (x - y) * (actualRowState n ra rb ru rv x y z 4).2 -
                      tableBase ra rb ru rv 4 * (actualRowState n ra rb ru rv x y z 4).1) / gR ^ n *
                      (Real.cos x * Real.cos y) =
                      Real.cos x * Real.cos y *
                        ((tableAmp ra rb ru rv 4 ^ 2 * Real.cos (x - y) * (actualRowState n ra rb ru rv x y z 4).2 -
                          tableBase ra rb ru rv 4 * (actualRowState n ra rb ru rv x y z 4).1) / gR ^ n) by ring]
                  linarith only [h1, hterm2])
              have hM_nn : 0 ≤ M.eval X (Y - Z) (X - Y) := by
                by_cases hz_ : X ≠ 0 ∨ Y - Z ≠ 0 ∨ X - Y ≠ 0
                · exact (fastPos3B_sound hStchk hME.1 hME.2.1 hME.2.2.1 hME.2.2.2.1 hME.2.2.2.2.1 hME.2.2.2.2.2 hz_).le
                · have h1 : X = 0 := Classical.not_not.mp (fun h => hz_ (Or.inl h))
                  have h2 : Y - Z = 0 := Classical.not_not.mp (fun h => hz_ (Or.inr (Or.inl h)))
                  have h3 : X - Y = 0 := Classical.not_not.mp (fun h => hz_ (Or.inr (Or.inr h)))
                  unfold Mat6.eval quad3; rw [h2, h3, h1]; norm_num
              have hval := hMle X (Y - Z) (X - Y)
              rw [show pxR * X ^ 2 + pdR * (X - Y) ^ 2 = (⟨pxR, 0, pdR, 0, 0, 0⟩ : Mat6).eval X (Y - Z) (X - Y) from (mk_quad_mat_eval _ _ _ _ _).symm,
                  show nxR * X ^ 2 + ndR * (X - Y) ^ 2 = (⟨nxR, 0, ndR, 0, 0, 0⟩ : Mat6).eval X (Y - Z) (X - Y) from (mk_quad_mat_eval _ _ _ _ _).symm,
                  show -bxR * X ^ 2 - dbR * (X - Y) ^ 2 = (⟨-bxR, 0, -dbR, 0, 0, 0⟩ : Mat6).eval X (Y - Z) (X - Y) by
                    have h := mk_quad_mat_eval (-bxR) (-dbR) X (Y - Z) (X - Y); linarith only [h]] at hval
              rw [RealForcePacket.actual_value, ForceTerms.finite_scaled_rows_correct] at hval
              have hdiv_nn : 0 ≤ (T.fullForceMat ⟨pxR, 0, pdR, 0, 0, 0⟩ ⟨nxR, 0, ndR, 0, 0, 0⟩ ⟨-bxR, 0, -dbR, 0, 0, 0⟩).eval X (Y - Z) (X - Y) / gR ^ n :=
                hM_nn.trans hval
              have hfull_nn : 0 ≤ (T.fullForceMat ⟨pxR, 0, pdR, 0, 0, 0⟩ ⟨nxR, 0, ndR, 0, 0, 0⟩ ⟨-bxR, 0, -dbR, 0, 0, 0⟩).eval X (Y - Z) (X - Y) := by
                have hm := mul_le_mul_of_nonneg_right hdiv_nn (pow_pos hg_pos n).le
                rwa [zero_mul, div_mul_cancel₀ _ (pow_pos hg_pos n).ne'] at hm
              rw [actual_edgePower_eq n K.ha0 hb_sq hu_sq hv_sq K.hx K.hy K.hz]; linarith

private lemma pairS_zero_eq_pow (t : ℝ) (n : ℕ) : pairS t 0 n = t ^ n := by
  induction n with
  | zero => simp [pairS, pairState]
  | succ k ih => rw [pairS_succ, ih]; simp [pow_succ]; ring

private lemma fastTailOwner0_sound {C : FastSignedCtx} {d n r0' : Nat}
    {S1 L1 S2 L2 S5 L5 S7 L7 S8 L8 S10 L10 : NN}
    {ra rb ru rv x y z pxR nxR bxR pdR ndR dbR : ℝ}
    (hok0 : fastTailOwner0Ok C r0' S1 L1 S2 L2 S5 L5 S7 S8 S10 = true)
    (K : FastCtxOk C ra rb ru rv x y z pxR nxR bxR pdR ndR dbR)
    (hd3 : 3 ≤ d) (hd50 : d ≤ 50) (hnd_ge : d ≤ n) (ht0_pos_nat : 0 < C.t0.lo)
    (hr0 : nratioLo C.t0 C.mr0 d = some r0')
    (hs1 : fastMkSig C.t0.lo d (C.t1.hi + C.mr1) = some (S1, L1))
    (hs2 : fastMkSig C.t0.lo d (C.t2.hi + C.mr2) = some (S2, L2))
    (hs5 : fastMkSig C.t0.lo d (C.t5.hi + C.mr5) = some (S5, L5))
    (hs7 : fastMkSig C.t0.lo d C.t7.hi = some (S7, L7))
    (hs8 : fastMkSig C.t0.lo d C.t8.hi = some (S8, L8))
    (hs10 : fastMkSig C.t0.lo d C.t10.hi = some (S10, L10)) :
    let T := actualForceTerms n ra rb ru rv x y z
    let F := RealForcePacket.actual T
    let X := Real.sin x / Real.cos x
    let Y := Real.sin y / Real.cos y
    let Z := Real.sin z / Real.cos z
    let P := pxR * X ^ 2 + pdR * (X - Y) ^ 2
    let N := nxR * X ^ 2 + ndR * (X - Y) ^ 2
    let Bv := -bxR * X ^ 2 - dbR * (X - Y) ^ 2
    0 ≤ RealForcePacket.value T ((F.zeroPart true).forOwner 0) X (Y - Z) (X - Y) P N Bv 0 := by
  dsimp only
  unfold fastTailOwner0Ok at hok0
  dsimp only at hok0
  obtain ⟨m00, m11, m22, m01, m02, m12, hmm, hok0⟩ := by
    split at hok0
    · rename_i a1 a2 a3 a4 a5 a6 hmm; exact (⟨a1, a2, a3, a4, a5, a6, hmm, hok0⟩ : ∃ m00 m11 m22 m01 m02 m12, _ = some (m00, m11, m22, m01, m02, m12) ∧ fastDiag3B m00 m11 m22 m01 m02 m12 = true)
    · exact Bool.noConfusion hok0
  set T := actualForceTerms n ra rb ru rv x y z
  set F := RealForcePacket.actual T
  set X := Real.sin x / Real.cos x
  set Y := Real.sin y / Real.cos y
  set Z := Real.sin z / Real.cos z
  set P := pxR * X ^ 2 + pdR * (X - Y) ^ 2
  set N := nxR * X ^ 2 + ndR * (X - Y) ^ 2
  set Bv := -bxR * X ^ 2 - dbR * (X - Y) ^ 2
  have ht0_pos : 0 < trOf ra rb ru rv x y z 0 :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg K.hP0_nn K.hcx_pos.le)
  have hS0_p : 0 < T.S 0 := (pow_pos ht0_pos n).trans_le (pairS_lower ht0_pos.le n)
  set G := ((F.zeroPart true).forOwner 0).scale (T.S 0)⁻¹
  have hsig_ok {ti : NN} {mri : Nat} {Si Li : NN} {t w : ℝ}
      (hs : fastMkSig C.t0.lo d (ti.hi + mri) = some (Si, Li))
      (ht : ti.encloses t) (hm : Dyadic.scale * |w| ≤ (mri : ℝ)) (ht0 : 0 ≤ t) :
      Si.encloses (pairS t w n / T.S 0) ∧ Li.encloses (pairL t w n / T.S 0) := by
    have hTW : Dyadic.scale * (t + |w|) ≤ ((ti.hi + mri : Nat) : ℝ) := by
      push_cast; rw [mul_add]; linarith [ht.2, hm]
    have hmk := fastMkSig_sound (T := trOf ra rb ru rv x y z 0) (W := |wrOf ra rb ru rv x y z 0|)
      hs (by omega) hd50 ht0_pos_nat K.ht0_e.1 hTW ht0 (abs_nonneg w)
    have hs1' := hmk.1 n hnd_ge; have hl1' := hmk.2 n hnd_ge
    rw [show pairS t |w| n = pairS t w n by unfold pairS; rw [pair_state_abs],
        show pairS (trOf ra rb ru rv x y z 0) |wrOf ra rb ru rv x y z 0| n = T.S 0 from
          actualRow_eq_pairS n ra rb ru rv x y z 0] at hs1'
    rw [show pairL t |w| n = pairL t w n by unfold pairL; rw [pair_state_abs],
        show pairS (trOf ra rb ru rv x y z 0) |wrOf ra rb ru rv x y z 0| n = T.S 0 from
          actualRow_eq_pairS n ra rb ru rv x y z 0] at hl1'
    exact ⟨hs1', hl1'⟩
  have hmk1 := hsig_ok hs1 K.ht1_e K.hmr1 (K.htr_nn 1)
  have hmk2 := hsig_ok hs2 K.ht2_e K.hmr2 (K.htr_nn 2)
  have hmk5 := hsig_ok hs5 K.ht5_e K.hmr5 (K.htr_nn 5)
  have hmk7 := hsig_ok (mri := 0) (w := 0) hs7 K.ht7_e (by simp) (K.htr_nn 7)
  have hmk8 := hsig_ok (mri := 0) (w := 0) hs8 K.ht8_e (by simp) (K.htr_nn 8)
  have hmk10 := hsig_ok (mri := 0) (w := 0) hs10 K.ht10_e (by simp) (K.htr_nn 10)
  have hS0_g : none_.encloses (G.S 0) := by
    convert none_sound using 1
    simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.actual, RealForcePacket.singleOwner, inv_mul_cancel₀ hS0_p.ne']
  have hS1_g : S1.encloses (G.S 1) := by
    convert hmk1.1 using 1
    simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.actual, RealForcePacket.singleOwner, T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, div_eq_inv_mul]
  have hS2_g : S2.encloses (G.S 2) := by
    convert hmk2.1 using 1
    simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.actual, RealForcePacket.singleOwner, T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, div_eq_inv_mul]
  have hS5_g : S5.encloses (G.S 5) := by
    convert hmk5.1 using 1
    simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.actual, RealForcePacket.singleOwner, T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, div_eq_inv_mul]
  have hS7_g : S7.encloses (G.S 7) := by
    convert hmk7.1 using 1
    simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.actual, RealForcePacket.singleOwner, T, actualForceTerms, trOf, pairS_zero_eq_pow, div_eq_inv_mul]
  have hS8_g : S8.encloses (G.S 8) := by
    convert hmk8.1 using 1
    simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.actual, RealForcePacket.singleOwner, T, actualForceTerms, trOf, pairS_zero_eq_pow, div_eq_inv_mul]
  have hS10_g : S10.encloses (G.S 10) := by
    convert hmk10.1 using 1
    simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.actual, RealForcePacket.singleOwner, T, actualForceTerms, trOf, pairS_zero_eq_pow, div_eq_inv_mul]
  have htl0 := tail_C_ratio_from_nratio
    (src_i := tableAmp ra rb ru rv 0 ^ 2 * Real.cos x)
    (p_i := tableBase ra rb ru rv 0) (r := tableAmp ra rb ru rv 0)
    K.ht0_e ht0_pos (K.hwt_abs 0) K.hmr0 hr0 (by omega) K.hcx_pos.le rfl n hnd_ge
  have hr0_encl : (⟨r0', r0'⟩ : NN).encloses ((r0' : ℝ) / Dyadic.scale) := by
    unfold NN.encloses; rw [mul_div_cancel₀ _ Dyadic.scale_pos.ne']; exact ⟨le_rfl, le_rfl⟩
  have hc0_lo : Dyadic.tickValue (nsubI (nmul C.src0 ⟨r0', r0'⟩) C.NP0).lo ≤ G.C 0 := by
    have hl := flo_le (nsubI_sound (nmul_sound K.hsrc0 hr0_encl) K.hNP0)
    have hdiv : (tableAmp ra rb ru rv 0 ^ 2 * Real.cos x * ((r0' : ℝ) / Dyadic.scale) - tableBase ra rb ru rv 0) ≤ T.C 0 / T.S 0 := by
      apply (le_div_iff₀ hS0_p).mpr
      exact htl0
    have hG0 : G.C 0 = T.C 0 / T.S 0 := by
      simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.actual, RealForcePacket.pairOwner, div_eq_inv_mul]
    rw [hG0]; exact hl.trans hdiv
  have hL0_nn : 0 ≤ (actualRowState n ra rb ru rv x y z 0).2 := by
    rw [← actualRow_eq_pairL n ra rb ru rv x y z 0]; exact (pair_nonnegative _ (K.htr_nn 0) n).2
  have hdivL0 := divided_tail_L_from_w (s := Real.sin x) K.hR0_pos hS0_p hL0_nn (by
    have h := pair_w_L_mul_le_S (K.htr_nn 0) (K.hwt_abs 0) n
    simpa [T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, pairL, abs_mul, abs_of_pos K.hR0_pos] using h)
  have hang0_e : (nrel (ndivN ⟨0, C.sxM⟩ C.nR0)).encloses (Real.sin x ^ 2 * ((actualRowState n ra rb ru rv x y z 0).2 / T.S 0)) := by
    have hsx_n : (⟨0, C.sxM⟩ : NN).encloses |Real.sin x| :=
      ⟨by change ((0 : Nat) : ℝ) ≤ _; simp only [Nat.cast_zero]; exact mul_nonneg Dyadic.scale_pos.le (abs_nonneg _), K.hsx_abs⟩
    have hq := ndivN_sound K.hR0_lo hsx_n K.hnR0
    exact ⟨by change ((0 : Nat) : ℝ) ≤ _; simp only [Nat.cast_zero]; exact mul_nonneg Dyadic.scale_pos.le hdivL0.1,
      (mul_le_mul_of_nonneg_left hdivL0.2 Dyadic.scale_pos.le).trans hq.2⟩
  have hJ0_g : (fsub C.cx (nmul C.NP0 (nrel (ndivN ⟨0, C.sxM⟩ C.nR0))).toI).encloses (G.J 0) := by
    have hEq : G.J 0 = Real.cos x - tableBase ra rb ru rv 0 * (Real.sin x ^ 2 * ((actualRowState n ra rb ru rv x y z 0).2 / T.S 0)) := by
      have hG0 : G.J 0 = (T.S 0)⁻¹ * (Real.cos x * T.S 0 - tableBase ra rb ru rv 0 * Real.sin x ^ 2 * (actualRowState n ra rb ru rv x y z 0).2) := by
        simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.actual, RealForcePacket.pairOwner, T, actualForceTerms, tableAngle]
      rw [hG0]; field_simp [hS0_p.ne']
    rw [hEq]; exact fsub_sound K.hcx_e (NN.toI_encloses (nmul_sound K.hNP0 hang0_e))
  have hJ1_g : (nadd (nmul C.ncy S1) (nmul C.NP1 (nmul C.nsy2 L1))).encloses (G.J 1) := by
    convert nadd_sound (nmul_sound K.hncy hmk1.1) (nmul_sound K.hNP1 (nmul_sound K.hsy_e hmk1.2)) using 1
    simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.actual, RealForcePacket.pairOwner, T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, pairL]; ring
  have hJ2_g : (nadd (nmul C.nct S2) (nmul C.NP2 (nmul C.nst2 L2))).encloses (G.J 2) := by
    convert nadd_sound (nmul_sound K.hnct hmk2.1) (nmul_sound K.hNP2 (nmul_sound K.hst_e hmk2.2)) using 1
    simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.actual, RealForcePacket.pairOwner, T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, pairL]; ring
  have hJ5_g : (nadd (nmul C.ncd S5) (nmul C.NP5 (nmul C.nsd2 L5))).encloses (G.J 5) := by
    convert nadd_sound (nmul_sound K.hncd hmk5.1) (nmul_sound K.hNP5 (nmul_sound K.hsd_e hmk5.2)) using 1
    simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.actual, RealForcePacket.pairOwner, T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, pairL]; ring
  have hh0_e : (mulNI C.two_invA (fsym (fadd (nmul C.nR0 C.ncx).toI ⟨0, .ofNat ((C.NP0.hi * C.sxM + 1099511627775) >>> 40)⟩))).encloses
      (2 * (T.C 0 * Real.sin x) / ra / T.S 0) := by
    have hcsx_abs : |T.C 0 * Real.sin x / T.S 0| ≤ tableAmp ra rb ru rv 0 * Real.cos x + tableBase ra rb ru rv 0 * ((C.sxM : ℝ) / Dyadic.scale) := by
      have hL_w := pair_w_L_mul_le_S (K.htr_nn 0) (K.hwt_abs 0) n
      have h1 : |tableAmp ra rb ru rv 0 ^ 2 * Real.cos x * (actualRowState n ra rb ru rv x y z 0).2 * Real.sin x / T.S 0| ≤
          tableAmp ra rb ru rv 0 * Real.cos x := by
        rw [abs_div, abs_of_pos hS0_p, div_le_iff₀ hS0_p]
        have hmul : |tableAmp ra rb ru rv 0 ^ 2 * Real.cos x * (actualRowState n ra rb ru rv x y z 0).2 * Real.sin x| =
            (tableAmp ra rb ru rv 0 * Real.cos x) * (|wrOf ra rb ru rv x y z 0| * (actualRowState n ra rb ru rv x y z 0).2) := by
          simp [abs_mul, abs_of_nonneg (sq_nonneg (tableAmp ra rb ru rv 0)), abs_of_pos K.hcx_pos, abs_of_nonneg hL0_nn, abs_of_pos K.hR0_pos, wrOf]; ring
        rw [hmul]
        exact mul_le_mul_of_nonneg_left (by simpa [T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, pairL] using hL_w) (mul_nonneg K.hR0_pos.le K.hcx_pos.le)
      have h2 : |tableBase ra rb ru rv 0 * T.S 0 * Real.sin x / T.S 0| ≤ tableBase ra rb ru rv 0 * ((C.sxM : ℝ) / Dyadic.scale) := by
        have hsx_le : |Real.sin x| ≤ (C.sxM : ℝ) / Dyadic.scale := (le_div_iff₀ Dyadic.scale_pos).mpr (by linarith [K.hsx_abs])
        rw [show tableBase ra rb ru rv 0 * T.S 0 * Real.sin x / T.S 0 = tableBase ra rb ru rv 0 * Real.sin x by field_simp [hS0_p.ne']]
        rw [abs_mul, abs_of_nonneg K.hP0_nn]
        exact mul_le_mul_of_nonneg_left hsx_le K.hP0_nn
      have h3 : T.C 0 * Real.sin x / T.S 0 =
          tableAmp ra rb ru rv 0 ^ 2 * Real.cos x * (actualRowState n ra rb ru rv x y z 0).2 * Real.sin x / T.S 0 -
          tableBase ra rb ru rv 0 * T.S 0 * Real.sin x / T.S 0 := by
        dsimp [T, actualForceTerms, actualRowState, tableAngle]; ring
      rw [h3]; exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hb_e := fadd_sound (NN.toI_encloses (nmul_sound K.hnR0 K.hncx)) (nmul_sym_bound (sm := C.sxM) K.hNP0 K.hP0_nn)
    have hsym_e := fsym_sound_abs hb_e (by rwa [← mul_div_assoc (tableBase ra rb ru rv 0)] at hcsx_abs)
    convert mulNI_sound K.h2invA hsym_e using 1; ring
  have hC1_g := nadd_sound (nmul_sound K.hsrc1 hmk1.2) (nmul_sound K.hNP1 hmk1.1)
  have hC1_eq : tableAmp ra rb ru rv 1 ^ 2 * Real.cos y * (pairL (trOf ra rb ru rv x y z 1) (wrOf ra rb ru rv x y z 1) n / T.S 0) +
      -tableBase ra rb ru rv 1 * (pairS (trOf ra rb ru rv x y z 1) (wrOf ra rb ru rv x y z 1) n / T.S 0) = T.C 1 / T.S 0 := by
    dsimp [T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, pairL]; ring
  rw [hC1_eq] at hC1_g
  have hh_g : (fadd (mulNI C.two_invA (fsym (fadd (nmul C.nR0 C.ncx).toI ⟨0, .ofNat ((C.NP0.hi * C.sxM + 1099511627775) >>> 40)⟩)))
      (mulNI C.two_invA (mulSym (nadd (nmul C.src1 L1) (nmul C.NP1 S1)).toI C.syM))).encloses (G.h) := by
    convert fadd_sound hh0_e (mulNI_sound K.h2invA (mulSym_sound (NN.toI_encloses hC1_g) K.hsyM_e)) using 1
    simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.actual, T, actualForceTerms]; ring
  have hl2_g : (nmul C.nst2 L2).encloses (G.l2) := by
    convert nmul_sound K.hst_e hmk2.2 using 1
    simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.actual, T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, pairL]; ring
  have hc0 := exact_const_sound.2.2.2.2.2.1
  obtain ⟨M, hME, hMle⟩ := fastMkMat_sound (T := T) (F := G) hmm
    K.h2a K.h2b K.h2u K.h2v K.h2cx K.h2cy K.h2cxcz K.h2cycz K.hcxcy K.habcz K.hacz K.hbAB K.hinvCx K.hinvCy
    K.hvu1 K.huv1 K.hpx_e K.hnx_e K.hbx_e K.hpdN K.hndN K.hdbN K.hj42 K.hnb K.hj40
    K.hsxM_e K.hsyM_e K.hszM_e
    hS0_g hS1_g hS2_g
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    hS5_g
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    hS7_g hS8_g
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    hS10_g
    (flo_sound (nsubI_sound (nmul_sound K.hsrc0 hr0_encl) K.hNP0)) hc0_lo
    hc0 (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner])
    hc0 (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner])
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact nzero_sound)
    hJ0_g
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact hc0)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact hc0)
    hJ1_g hJ2_g hJ5_g hh_g hl2_g
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart]; exact nzero_sound)
    K.hcx_pos.le K.hcy_pos.le K.hcz_pos.le K.hhp0 rfl (fun _ h => nomatch h)
  exact RealForcePacket.owner_positive_from_normalized T _ hS0_p _ _ _ _ _ _ _
    ((fastDiag3B_sound hok0 hME.1 hME.2.1 hME.2.2.1 hME.2.2.2.1 hME.2.2.2.2.1 hME.2.2.2.2.2 X (Y - Z) (X - Y)).trans (hMle X (Y - Z) (X - Y)))

private lemma fastTailOwner1_sound {C : FastSignedCtx} {d n r3' : Nat}
    {ra rb ru rv x y z pxR nxR bxR pdR ndR dbR : ℝ}
    (hok3 : fastTailOwner1Ok C r3' = true)
    (K : FastCtxOk C ra rb ru rv x y z pxR nxR bxR pdR ndR dbR)
    (hd3 : 3 ≤ d) (hnd_ge : d ≤ n) (hr3 : nratioLo C.t3 C.mr3 d = some r3') :
    let T := actualForceTerms n ra rb ru rv x y z
    let F := RealForcePacket.actual T
    let X := Real.sin x / Real.cos x
    let Y := Real.sin y / Real.cos y
    let Z := Real.sin z / Real.cos z
    let P := pxR * X ^ 2 + pdR * (X - Y) ^ 2
    let N := nxR * X ^ 2 + ndR * (X - Y) ^ 2
    let Bv := -bxR * X ^ 2 - dbR * (X - Y) ^ 2
    0 ≤ RealForcePacket.value T ((F.zeroPart true).forOwner 1) X (Y - Z) (X - Y) P N Bv 0 := by
  dsimp only
  unfold fastTailOwner1Ok at hok3
  dsimp only at hok3
  obtain ⟨m00, m11, m22, m01, m02, m12, hmm, hok3⟩ := by
    split at hok3
    · rename_i a1 a2 a3 a4 a5 a6 hmm; exact (⟨a1, a2, a3, a4, a5, a6, hmm, hok3⟩ : ∃ m00 m11 m22 m01 m02 m12, _ = some (m00, m11, m22, m01, m02, m12) ∧ fastDiag3B m00 m11 m22 m01 m02 m12 = true)
    · exact Bool.noConfusion hok3
  set T := actualForceTerms n ra rb ru rv x y z
  set F := RealForcePacket.actual T
  set X := Real.sin x / Real.cos x
  set Y := Real.sin y / Real.cos y
  set Z := Real.sin z / Real.cos z
  have ht3_pos : 0 < trOf ra rb ru rv x y z 3 :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg K.hv0.le K.hb0.le) K.hcw_pos.le)
  have hS3_p : 0 < T.S 3 := (pow_pos ht3_pos n).trans_le (pairS_lower ht3_pos.le n)
  set G := ((F.zeroPart true).forOwner 1).scale (T.S 3)⁻¹
  have htl3 := tail_C_ratio_from_nratio
    (src_i := tableAmp ra rb ru rv 3 ^ 2 * Real.cos (y - z))
    (p_i := tableBase ra rb ru rv 3) (r := tableAmp ra rb ru rv 3)
    K.ht3_e ht3_pos (K.hwt_abs 3) K.hmr3 hr3 (by omega) K.hcw_pos.le rfl n hnd_ge
  have hr3_encl : (⟨r3', r3'⟩ : NN).encloses ((r3' : ℝ) / Dyadic.scale) := by
    unfold NN.encloses; rw [mul_div_cancel₀ _ Dyadic.scale_pos.ne']; exact ⟨le_rfl, le_rfl⟩
  have hc3_lo : Dyadic.tickValue (nsubI (nmul C.src3 ⟨r3', r3'⟩) C.NP3).lo ≤ G.C 3 := by
    have hl := flo_le (nsubI_sound (nmul_sound K.hsrc3 hr3_encl) K.hNP3)
    have hdiv : (tableAmp ra rb ru rv 3 ^ 2 * Real.cos (y - z) * ((r3' : ℝ) / Dyadic.scale) - tableBase ra rb ru rv 3) ≤ T.C 3 / T.S 3 :=
      (le_div_iff₀ hS3_p).mpr htl3
    have hG3 : G.C 3 = T.C 3 / T.S 3 := by
      simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.actual, RealForcePacket.pairOwner, div_eq_inv_mul]
    rw [hG3]; exact hl.trans hdiv
  have hL3_nn : 0 ≤ (actualRowState n ra rb ru rv x y z 3).2 := by
    rw [← actualRow_eq_pairL n ra rb ru rv x y z 3]; exact (pair_nonnegative _ (K.htr_nn 3) n).2
  have hdivL3 := divided_tail_L_from_w (s := Real.sin (y - z)) K.hR3_pos hS3_p hL3_nn
    (by have h := pair_w_L_mul_le_S (K.htr_nn 3) (K.hwt_abs 3) n
        simpa [T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, pairL, abs_mul, abs_of_pos K.hR3_pos] using h)
  have hang3_e : (nrel (ndivN ⟨0, C.swM⟩ C.nR3)).encloses (Real.sin (y - z) ^ 2 * ((actualRowState n ra rb ru rv x y z 3).2 / T.S 3)) := by
    have hsw_n : (⟨0, C.swM⟩ : NN).encloses |Real.sin (y - z)| :=
      ⟨by change ((0 : Nat) : ℝ) ≤ _; simp only [Nat.cast_zero]; exact mul_nonneg Dyadic.scale_pos.le (abs_nonneg _), K.hsw_abs⟩
    have hq := ndivN_sound K.hR3_lo hsw_n K.hnR3
    exact ⟨by change ((0 : Nat) : ℝ) ≤ _; simp only [Nat.cast_zero]; exact mul_nonneg Dyadic.scale_pos.le hdivL3.1,
      (mul_le_mul_of_nonneg_left hdivL3.2 Dyadic.scale_pos.le).trans hq.2⟩
  have hJ3_g : (fsub C.cw (nmul C.NP3 (nrel (ndivN ⟨0, C.swM⟩ C.nR3))).toI).encloses (G.J 3) := by
    have hEq : G.J 3 = Real.cos (y - z) - tableBase ra rb ru rv 3 * (Real.sin (y - z) ^ 2 * ((actualRowState n ra rb ru rv x y z 3).2 / T.S 3)) := by
      have hG3 : G.J 3 = (T.S 3)⁻¹ * (Real.cos (y - z) * T.S 3 - tableBase ra rb ru rv 3 * Real.sin (y - z) ^ 2 * (actualRowState n ra rb ru rv x y z 3).2) := by
        simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.actual, RealForcePacket.pairOwner, T, actualForceTerms, tableAngle]
      rw [hG3]; field_simp [hS3_p.ne']
    rw [hEq]; exact fsub_sound K.hcw_e (NN.toI_encloses (nmul_sound K.hNP3 hang3_e))
  have hl3_g : (nrel (ndivN ⟨0, C.swM⟩ C.nR3)).encloses (G.l3) := by
    convert hang3_e using 1
    simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.actual, T, actualForceTerms]; ring
  have hc0 := exact_const_sound.2.2.2.2.2.1
  obtain ⟨M, hME, hMle⟩ := fastMkMat_sound (T := T) (F := G) hmm
    K.h2a K.h2b K.h2u K.h2v K.h2cx K.h2cy K.h2cxcz K.h2cycz K.hcxcy K.habcz K.hacz K.hbAB K.hinvCx K.hinvCy
    K.hvu1 K.huv1 K.hpx_e K.hnx_e K.hbx_e K.hpdN K.hndN K.hdbN K.hj42 K.hnb K.hj40
    K.hsxM_e K.hsyM_e K.hszM_e
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by convert none_sound using 1; simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.actual, RealForcePacket.singleOwner, inv_mul_cancel₀ hS3_p.ne'])
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    hc0 (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner])
    (flo_sound (nsubI_sound (nmul_sound K.hsrc3 hr3_encl) K.hNP3)) hc3_lo
    hc0 (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner])
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact hc0)
    hJ3_g
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact hc0)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart]; exact hc0)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart]; exact nzero_sound)
    hl3_g K.hcx_pos.le K.hcy_pos.le K.hcz_pos.le K.hhp0 rfl (fun _ h => nomatch h)
  exact RealForcePacket.owner_positive_from_normalized T _ hS3_p _ _ _ _ _ _ _
    ((fastDiag3B_sound hok3 hME.1 hME.2.1 hME.2.2.1 hME.2.2.2.1 hME.2.2.2.2.1 hME.2.2.2.2.2 X (Y - Z) (X - Y)).trans (hMle X (Y - Z) (X - Y)))

private lemma fastTailOwner2_sound {C : FastSignedCtx} {d n r4' : Nat}
    {ra rb ru rv x y z pxR nxR bxR pdR ndR dbR : ℝ}
    (hok4 : fastTailOwner2Ok C r4' = true)
    (K : FastCtxOk C ra rb ru rv x y z pxR nxR bxR pdR ndR dbR)
    (hd3 : 3 ≤ d) (hnd_ge : d ≤ n) (hr4 : nratioLo C.t4 C.mr4 d = some r4') :
    let T := actualForceTerms n ra rb ru rv x y z
    let F := RealForcePacket.actual T
    let X := Real.sin x / Real.cos x
    let Y := Real.sin y / Real.cos y
    let Z := Real.sin z / Real.cos z
    let P := pxR * X ^ 2 + pdR * (X - Y) ^ 2
    let N := nxR * X ^ 2 + ndR * (X - Y) ^ 2
    let Bv := -bxR * X ^ 2 - dbR * (X - Y) ^ 2
    0 ≤ RealForcePacket.value T ((F.zeroPart true).forOwner 2) X (Y - Z) (X - Y) P N Bv 0 := by
  dsimp only
  unfold fastTailOwner2Ok at hok4
  dsimp only at hok4
  obtain ⟨m00, m11, m22, m01, m02, m12, hmm, hok4⟩ := by
    split at hok4
    · rename_i a1 a2 a3 a4 a5 a6 hmm; exact (⟨a1, a2, a3, a4, a5, a6, hmm, hok4⟩ : ∃ m00 m11 m22 m01 m02 m12, _ = some (m00, m11, m22, m01, m02, m12) ∧ fastDiag3B m00 m11 m22 m01 m02 m12 = true)
    · exact Bool.noConfusion hok4
  set T := actualForceTerms n ra rb ru rv x y z
  set F := RealForcePacket.actual T
  set X := Real.sin x / Real.cos x
  set Y := Real.sin y / Real.cos y
  set Z := Real.sin z / Real.cos z
  have ht4_pos : 0 < trOf ra rb ru rv x y z 4 :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg K.hP4_nn K.hcd_pos.le)
  have hS4_p : 0 < T.S 4 := (pow_pos ht4_pos n).trans_le (pairS_lower ht4_pos.le n)
  set G := ((F.zeroPart true).forOwner 2).scale (T.S 4)⁻¹
  have htl4 := tail_C_ratio_from_nratio
    (src_i := tableAmp ra rb ru rv 4 ^ 2 * Real.cos (x - y))
    (p_i := tableBase ra rb ru rv 4) (r := tableAmp ra rb ru rv 4)
    K.ht4_e ht4_pos (K.hwt_abs 4) K.hmr4 hr4 (by omega) K.hcd_pos.le rfl n hnd_ge
  have hr4_encl : (⟨r4', r4'⟩ : NN).encloses ((r4' : ℝ) / Dyadic.scale) := by
    unfold NN.encloses; rw [mul_div_cancel₀ _ Dyadic.scale_pos.ne']; exact ⟨le_rfl, le_rfl⟩
  have hc4_lo : Dyadic.tickValue (nsubI (nmul C.src4 ⟨r4', r4'⟩) C.NP4).lo ≤ G.C 4 := by
    have hl := flo_le (nsubI_sound (nmul_sound K.hsrc4 hr4_encl) K.hNP4)
    have hdiv : (tableAmp ra rb ru rv 4 ^ 2 * Real.cos (x - y) * ((r4' : ℝ) / Dyadic.scale) - tableBase ra rb ru rv 4) ≤ T.C 4 / T.S 4 :=
      (le_div_iff₀ hS4_p).mpr htl4
    have hG4 : G.C 4 = T.C 4 / T.S 4 := by
      simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.actual, RealForcePacket.pairOwner, div_eq_inv_mul]
    rw [hG4]; exact hl.trans hdiv
  have hL4_nn : 0 ≤ (actualRowState n ra rb ru rv x y z 4).2 := by
    rw [← actualRow_eq_pairL n ra rb ru rv x y z 4]; exact (pair_nonnegative _ (K.htr_nn 4) n).2
  have hdivL4 := divided_tail_L_from_w (s := Real.sin (x - y)) K.hR4_pos hS4_p hL4_nn
    (by have h := pair_w_L_mul_le_S (K.htr_nn 4) (K.hwt_abs 4) n
        simpa [T, actualForceTerms, actualRowState, tableAngle, trOf, wrOf, pairS, pairL, abs_mul, abs_of_pos K.hR4_pos] using h)
  have hang4_e : (nrel (ndivN ⟨0, C.sdM⟩ C.nR4)).encloses (Real.sin (x - y) ^ 2 * ((actualRowState n ra rb ru rv x y z 4).2 / T.S 4)) := by
    have hsd_n : (⟨0, C.sdM⟩ : NN).encloses |Real.sin (x - y)| :=
      ⟨by change ((0 : Nat) : ℝ) ≤ _; simp only [Nat.cast_zero]; exact mul_nonneg Dyadic.scale_pos.le (abs_nonneg _), K.hsd_abs⟩
    have hq := ndivN_sound K.hR4_lo hsd_n K.hnR4
    exact ⟨by change ((0 : Nat) : ℝ) ≤ _; simp only [Nat.cast_zero]; exact mul_nonneg Dyadic.scale_pos.le hdivL4.1,
      (mul_le_mul_of_nonneg_left hdivL4.2 Dyadic.scale_pos.le).trans hq.2⟩
  have hJ4_g : (fsub C.cd (nmul C.NP4 (nrel (ndivN ⟨0, C.sdM⟩ C.nR4))).toI).encloses (G.J 4) := by
    have hEq : G.J 4 = Real.cos (x - y) - tableBase ra rb ru rv 4 * (Real.sin (x - y) ^ 2 * ((actualRowState n ra rb ru rv x y z 4).2 / T.S 4)) := by
      have hG4 : G.J 4 = (T.S 4)⁻¹ * (Real.cos (x - y) * T.S 4 - tableBase ra rb ru rv 4 * Real.sin (x - y) ^ 2 * (actualRowState n ra rb ru rv x y z 4).2) := by
        simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.actual, RealForcePacket.pairOwner, T, actualForceTerms, tableAngle]
      rw [hG4]; field_simp [hS4_p.ne']
    rw [hEq]; exact fsub_sound K.hcd_e (NN.toI_encloses (nmul_sound K.hNP4 hang4_e))
  have hc0 := exact_const_sound.2.2.2.2.2.1
  obtain ⟨M, hME, hMle⟩ := fastMkMat_sound (T := T) (F := G) hmm
    K.h2a K.h2b K.h2u K.h2v K.h2cx K.h2cy K.h2cxcz K.h2cycz K.hcxcy K.habcz K.hacz K.hbAB K.hinvCx K.hinvCy
    K.hvu1 K.huv1 K.hpx_e K.hnx_e K.hbx_e K.hpdN K.hndN K.hdbN K.hj42 K.hnb K.hj40
    K.hsxM_e K.hsyM_e K.hszM_e
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by convert none_sound using 1; simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.actual, RealForcePacket.singleOwner, inv_mul_cancel₀ hS4_p.ne'])
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    hc0 (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner])
    hc0 (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner])
    (flo_sound (nsubI_sound (nmul_sound K.hsrc4 hr4_encl) K.hNP4)) hc4_lo
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact hc0)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact hc0)
    hJ4_g
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart]; exact hc0)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart]; exact nzero_sound)
    K.hcx_pos.le K.hcy_pos.le K.hcz_pos.le K.hhp0 rfl (fun _ h => nomatch h)
  exact RealForcePacket.owner_positive_from_normalized T _ hS4_p _ _ _ _ _ _ _
    ((fastDiag3B_sound hok4 hME.1 hME.2.1 hME.2.2.1 hME.2.2.2.1 hME.2.2.2.2.1 hME.2.2.2.2.2 X (Y - Z) (X - Y)).trans (hMle X (Y - Z) (X - Y)))

private lemma fastTailOwner3_sound {C : FastSignedCtx} {n : Nat}
    {ra rb ru rv x y z pxR nxR bxR pdR ndR dbR : ℝ}
    (hok6 : fastTailOwner3Ok C = true)
    (K : FastCtxOk C ra rb ru rv x y z pxR nxR bxR pdR ndR dbR) :
    let T := actualForceTerms n ra rb ru rv x y z
    let F := RealForcePacket.actual T
    let X := Real.sin x / Real.cos x
    let Y := Real.sin y / Real.cos y
    let Z := Real.sin z / Real.cos z
    let P := pxR * X ^ 2 + pdR * (X - Y) ^ 2
    let N := nxR * X ^ 2 + ndR * (X - Y) ^ 2
    let Bv := -bxR * X ^ 2 - dbR * (X - Y) ^ 2
    0 ≤ RealForcePacket.value T ((F.zeroPart true).forOwner 3) X (Y - Z) (X - Y) P N Bv 0 := by
  dsimp only
  unfold fastTailOwner3Ok at hok6
  dsimp only at hok6
  obtain ⟨m00, m11, m22, m01, m02, m12, hmm, hok6⟩ := by
    split at hok6
    · rename_i a1 a2 a3 a4 a5 a6 hmm; exact (⟨a1, a2, a3, a4, a5, a6, hmm, hok6⟩ : ∃ m00 m11 m22 m01 m02 m12, _ = some (m00, m11, m22, m01, m02, m12) ∧ fastDiag3B m00 m11 m22 m01 m02 m12 = true)
    · exact Bool.noConfusion hok6
  set T := actualForceTerms n ra rb ru rv x y z
  set F := RealForcePacket.actual T
  set X := Real.sin x / Real.cos x
  set Y := Real.sin y / Real.cos y
  set Z := Real.sin z / Real.cos z
  have ht6_pos : 0 < trOf ra rb ru rv x y z 6 := by
    have hA_p : 0 < rimRadius ra := Real.sqrt_pos.2 (sub_pos.mpr (by nlinarith only [K.ha0, K.ha1]))
    have hB_p : 0 < rimRadius rb := Real.sqrt_pos.2 (sub_pos.mpr (by nlinarith only [K.hb0, K.hb1]))
    have h7 := K.htr_nn 7
    dsimp [trOf] at h7 ⊢; nlinarith only [h7, hA_p, hB_p]
  have hS6_pos : 0 < T.S 6 := pow_pos ht6_pos n
  set G := ((F.zeroPart true).forOwner 3).scale (T.S 6)⁻¹
  have hc0 := exact_const_sound.2.2.2.2.2.1
  obtain ⟨M, hME, hMle⟩ := fastMkMat_sound (T := T) (F := G) hmm
    K.h2a K.h2b K.h2u K.h2v K.h2cx K.h2cy K.h2cxcz K.h2cycz K.hcxcy K.habcz K.hacz K.hbAB K.hinvCx K.hinvCy
    K.hvu1 K.huv1 K.hpx_e K.hnx_e K.hbx_e K.hpdN K.hndN K.hdbN K.hj42 K.hnb K.hj40
    K.hsxM_e K.hsyM_e K.hszM_e
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by convert none_sound using 1; simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.actual, RealForcePacket.singleOwner, inv_mul_cancel₀ hS6_pos.ne'])
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.singleOwner]; exact nzero_sound)
    hc0 (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner])
    hc0 (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner])
    hc0 (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner])
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact hc0)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact hc0)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact hc0)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart, RealForcePacket.pairOwner]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart]; exact hc0)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart]; exact nzero_sound)
    (by simp [G, F, RealForcePacket.scale, RealForcePacket.forOwner, RealForcePacket.zeroPart]; exact nzero_sound)
    K.hcx_pos.le K.hcy_pos.le K.hcz_pos.le K.hhp0 rfl (fun _ h => nomatch h)
  exact RealForcePacket.owner_positive_from_normalized T _ hS6_pos _ _ _ _ _ _ _
    ((fastDiag3B_sound hok6 hME.1 hME.2.1 hME.2.2.1 hME.2.2.2.1 hME.2.2.2.2.1 hME.2.2.2.2.2 X (Y - Z) (X - Y)).trans (hMle X (Y - Z) (X - Y)))

private lemma peel_fastSignedTailOk {C : FastSignedCtx} {d : Nat} (h : fastSignedTailOk C d = true) :
    ∃ r3' r4' r0' S1 L1 S2 L2 S5 L5 S7 L7 S8 L8 S10 L10,
      0 < C.t0.lo ∧
      nratioLo C.t3 C.mr3 d = some r3' ∧
      nratioLo C.t4 C.mr4 d = some r4' ∧
      nratioLo C.t0 C.mr0 d = some r0' ∧
      fastMkSig C.t0.lo d (C.t1.hi + C.mr1) = some (S1, L1) ∧
      fastMkSig C.t0.lo d (C.t2.hi + C.mr2) = some (S2, L2) ∧
      fastMkSig C.t0.lo d (C.t5.hi + C.mr5) = some (S5, L5) ∧
      fastMkSig C.t0.lo d C.t7.hi = some (S7, L7) ∧
      fastMkSig C.t0.lo d C.t8.hi = some (S8, L8) ∧
      fastMkSig C.t0.lo d C.t10.hi = some (S10, L10) ∧
      fastTailOwner0Ok C r0' S1 L1 S2 L2 S5 L5 S7 S8 S10 = true ∧
      fastTailOwner1Ok C r3' = true ∧
      fastTailOwner2Ok C r4' = true ∧
      fastTailOwner3Ok C = true := by
  unfold fastSignedTailOk at h
  generalize hz : (C.t0.lo == 0) = bz at h
  cases bz with
  | true =>
    rw [ite_eq_left rfl] at h
    exact Bool.noConfusion h
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at h
    have hpos : 0 < C.t0.lo := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hz)
    generalize hr3 : nratioLo C.t3 C.mr3 d = o3 at h
    generalize hr4 : nratioLo C.t4 C.mr4 d = o4 at h
    generalize hr0 : nratioLo C.t0 C.mr0 d = o0 at h
    cases o3 with | none => exact Bool.noConfusion h | some r3' =>
    cases o4 with | none => exact Bool.noConfusion h | some r4' =>
    cases o0 with | none => exact Bool.noConfusion h | some r0' =>
    generalize hs1 : fastMkSig C.t0.lo d (C.t1.hi + C.mr1) = q1 at h
    generalize hs2 : fastMkSig C.t0.lo d (C.t2.hi + C.mr2) = q2 at h
    generalize hs5 : fastMkSig C.t0.lo d (C.t5.hi + C.mr5) = q5 at h
    generalize hs7 : fastMkSig C.t0.lo d C.t7.hi = q7 at h
    generalize hs8 : fastMkSig C.t0.lo d C.t8.hi = q8 at h
    generalize hs10 : fastMkSig C.t0.lo d C.t10.hi = q10 at h
    cases q1 with | none => exact Bool.noConfusion h | some p1 =>
    cases q2 with | none => exact Bool.noConfusion h | some p2 =>
    cases q5 with | none => exact Bool.noConfusion h | some p5 =>
    cases q7 with | none => exact Bool.noConfusion h | some p7 =>
    cases q8 with | none => exact Bool.noConfusion h | some p8 =>
    cases q10 with | none => exact Bool.noConfusion h | some p10 =>
    rcases p1 with ⟨S1, L1⟩; rcases p2 with ⟨S2, L2⟩; rcases p5 with ⟨S5, L5⟩
    rcases p7 with ⟨S7, L7⟩; rcases p8 with ⟨S8, L8⟩; rcases p10 with ⟨S10, L10⟩
    dsimp only at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    exact ⟨r3', r4', r0', S1, L1, S2, L2, S5, L5, S7, L7, S8, L8, S10, L10,
      hpos, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private lemma fastSignedTail_sound {C : FastSignedCtx} {d n : Nat}
    {ra rb ru rv x y z pxR nxR bxR pdR ndR dbR : ℝ}
    (htail : fastSignedTailOk C d = true)
    (K : FastCtxOk C ra rb ru rv x y z pxR nxR bxR pdR ndR dbR)
    (hd3 : 3 ≤ d) (hd50 : d ≤ 50) (hnd_ge : d ≤ n) :
    let X := Real.sin x / Real.cos x
    let Y := Real.sin y / Real.cos y
    let Z := Real.sin z / Real.cos z
    0 ≤ edgePowerD (fourFixed ra rb ru rv x y z)
      (prescribedSpeed ra rb ru rv x y z
        (pxR * X ^ 2 + pdR * (X - Y) ^ 2)
        (nxR * X ^ 2 + ndR * (X - Y) ^ 2)
        (-bxR * X ^ 2 - dbR * (X - Y) ^ 2)) n := by
  dsimp only
  obtain ⟨r3', r4', r0', S1, L1, S2, L2, S5, L5, S7, L7, S8, L8, S10, L10,
    ht0_pos_nat, hr3, hr4, hr0, hs1, hs2, hs5, hs7, hs8, hs10,
    hok0, hok3, hok4, hok6⟩ := peel_fastSignedTailOk htail
  set T := actualForceTerms n ra rb ru rv x y z
  set F := RealForcePacket.actual T
  set X := Real.sin x / Real.cos x
  set Y := Real.sin y / Real.cos y
  set Z := Real.sin z / Real.cos z
  set P := pxR * X ^ 2 + pdR * (X - Y) ^ 2
  set N := nxR * X ^ 2 + ndR * (X - Y) ^ 2
  set Bv := -bxR * X ^ 2 - dbR * (X - Y) ^ 2
  have hb_sq : rb ^ 2 < 1 := by nlinarith only [K.hb0, K.hb1]
  have hu_sq : ru ^ 2 < 1 := by nlinarith only [K.hu0, K.hu1]
  have hv_sq : rv ^ 2 < 1 := by nlinarith only [K.hv0, K.hv1]
  have hF_signs := actual_tail_omission_signs n ra rb ru rv x y z N K.hQ
    K.ha0.le K.hb0.le K.hu0.le K.hv0.le
    K.hcx_pos.le K.hcy_pos.le K.hcz_pos.le K.hcd_pos.le K.hct_pos.le K.hN_nn
  have htail_owners : ∀ k : Fin 4,
      0 ≤ RealForcePacket.value T ((F.zeroPart true).forOwner k) X (Y - Z) (X - Y) P N Bv 0 := by
    intro k
    fin_cases k
    · exact fastTailOwner0_sound hok0 K hd3 hd50 hnd_ge ht0_pos_nat hr0 hs1 hs2 hs5 hs7 hs8 hs10
    · exact fastTailOwner1_sound hok3 K hd3 hnd_ge hr3
    · exact fastTailOwner2_sound hok4 K hd3 hnd_ge hr4
    · exact fastTailOwner3_sound hok6 K
  have hval_nn := RealForcePacket.force_tail_of_owner_certificates T F X (Y - Z) (X - Y) P N Bv true
    hF_signs.1 hF_signs.2.1 hF_signs.2.2.1 hF_signs.2.2.2.1 hF_signs.2.2.2.2 htail_owners
  rw [show P = (⟨pxR, 0, pdR, 0, 0, 0⟩ : Mat6).eval X (Y - Z) (X - Y) from (mk_quad_mat_eval _ _ _ _ _).symm,
      show N = (⟨nxR, 0, ndR, 0, 0, 0⟩ : Mat6).eval X (Y - Z) (X - Y) from (mk_quad_mat_eval _ _ _ _ _).symm,
      show Bv = (⟨-bxR, 0, -dbR, 0, 0, 0⟩ : Mat6).eval X (Y - Z) (X - Y) by
        have h := mk_quad_mat_eval (-bxR) (-dbR) X (Y - Z) (X - Y); dsimp only [Bv]; linarith only [h]] at hval_nn
  rw [RealForcePacket.actual_value] at hval_nn
  rw [actual_edgePower_eq n K.ha0 hb_sq hu_sq hv_sq K.hx K.hy K.hz]; linarith only [hval_nn]

private lemma mkFastSignedCtx_ok
    {a b u v A BB U V cx cy cz cd cw ct ax ay az ad aw px nx bx pd nd db : I} {hp : Bool}
    {ra rb ru rv x y z rax ray raz rad raw pxR nxR bxR pdR ndR dbR : ℝ}
    (hQ : Configuration (fourFixed ra rb ru rv x y z))
    (ha0 : 0 < ra) (ha1 : ra < 1) (hb0 : 0 < rb) (hb1 : rb < 1)
    (hu0 : 0 < ru) (hu1 : ru < 1) (hv0 : 0 < rv) (hv1 : rv < 1)
    (hx : |x| < Real.pi / 2) (hy : |y| < Real.pi / 2) (hz : |z| < Real.pi / 2)
    (hcx_pos : 0 < Real.cos x) (hcy_pos : 0 < Real.cos y) (hcz_pos : 0 < Real.cos z)
    (hcd_pos : 0 < Real.cos (x - y)) (hcw_pos : 0 < Real.cos (y - z)) (hct_pos : 0 < Real.cos (x - z))
    (ha : a.encloses ra) (hb : b.encloses rb) (hu : u.encloses ru) (hv : v.encloses rv)
    (hA_e : A.encloses (rimRadius ra)) (hB_e : BB.encloses (rimRadius rb))
    (hU_e : U.encloses (rimRadius ru)) (hV_e : V.encloses (rimRadius rv))
    (hcx_e : cx.encloses (Real.cos x)) (hcy_e : cy.encloses (Real.cos y)) (hcz_e : cz.encloses (Real.cos z))
    (hcd_e : cd.encloses (Real.cos (x - y))) (hcw_e : cw.encloses (Real.cos (y - z))) (hct_e : ct.encloses (Real.cos (x - z)))
    (hax : ax.encloses rax) (hay : ay.encloses ray) (haz : az.encloses raz)
    (had : ad.encloses rad) (haw : aw.encloses raw)
    (hsx : |Real.sin x| ≤ rax) (hsy : |Real.sin y| ≤ ray) (hsz : |Real.sin z| ≤ raz)
    (hsd : |Real.sin (x - y)| ≤ rad) (hsw : |Real.sin (y - z)| ≤ raw) (hst : |Real.sin (x - z)| ≤ rad + raw)
    (hpx_e : px.encloses pxR) (hnx_e : nx.encloses nxR) (hbx_e : bx.encloses bxR)
    (hpd_e : pd.encloses pdR) (hnd_e : nd.encloses ndR) (hdb_e : db.encloses dbR)
    (hhp0 : (hp = true → pxR = 0 ∧ nxR = 0 ∧ bxR = 0) ∧ (hp = false → bxR = dbR))
    (hndR0 : 0 ≤ ndR) (hdbR0 : 0 ≤ dbR) (hnxR0 : 0 ≤ nxR)
    (hcx_lo : 0 < cx.lo) (hcy_lo : 0 < cy.lo)
    (hU_lo : 0 < U.lo) (hV_lo : 0 < V.lo) (hBB_lo : 0 < BB.lo) (ha_lo : 0 < a.lo)
    (hpd_lo : 0 ≤ pd.lo) (hP4_lo : 0 ≤ (fsub (fmul U V) (fmul u v)).lo)
    (hR0_lo : 0 < (fmul U a).lo) (hR1_lo : 0 ≤ (fmul V a).lo) (hR2_lo : 0 ≤ (fmul U b).lo)
    (hR3_lo : 0 < (fmul V b).lo) (hR4_lo : 0 < (fadd (fmul u V) (fmul v U)).lo)
    (hR5_lo : 0 ≤ (fsub (fmul v U) (fmul u V)).lo) :
    FastCtxOk (mkFastSignedCtx a b u v A BB U V cx cy cz cd cw ct
      (fsym ax) (fsym ay) (fsym az) (fsym ad) (fsym aw) (fsym (fadd ad aw))
      px nx bx pd nd db hp) ra rb ru rv x y z pxR nxR bxR pdR ndR dbR := by
  let sx := fsym ax; let sy := fsym ay; let sz := fsym az
  let sd := fsym ad; let sw_ := fsym aw; let st := fsym (fadd ad aw)
  have hsx_e : sx.encloses (Real.sin x) := fsym_sound_abs hax hsx
  have hsy_e : sy.encloses (Real.sin y) := fsym_sound_abs hay hsy
  have hsz_e : sz.encloses (Real.sin z) := fsym_sound_abs haz hsz
  have hsd_e : sd.encloses (Real.sin (x - y)) := fsym_sound_abs had hsd
  have hsw_e : sw_.encloses (Real.sin (y - z)) := fsym_sound_abs haw hsw
  have hst_e : st.encloses (Real.sin (x - z)) := fsym_sound_abs (fadd_sound had haw) hst
  obtain ⟨hc1, _, _, _, _, _, hc2N⟩ := exact_const_sound
  have hnn_of_lo {x : I} {r : ℝ} (he : x.encloses r) (hl : 0 ≤ x.lo) : 0 ≤ r :=
    nonneg_of_mul_nonneg_right ((by exact_mod_cast hl : (0 : ℝ) ≤ (x.lo : ℝ)).trans he.1) Dyadic.scale_pos
  have hpos_of_lo {x : I} {r : ℝ} (he : x.encloses r) (hl : 0 < x.lo) : 0 < r :=
    pos_of_mul_pos_right ((by exact_mod_cast hl : (0 : ℝ) < (x.lo : ℝ)).trans_le he.1) Dyadic.scale_pos.le
  have htoNat_pos {x : I} (h : 0 < x.lo) : 0 < (nclamp x).lo := by dsimp [nclamp]; omega
  have hP0_e : (fmul u a).encloses (tableBase ra rb ru rv 0) := fmul_sound hu ha
  have hP1_e : (fmul (fneg v) a).encloses (tableBase ra rb ru rv 1) := fmul_sound (fneg_sound hv) ha
  have hP2_e : (fmul (fneg u) b).encloses (tableBase ra rb ru rv 2) := fmul_sound (fneg_sound hu) hb
  have hP3_e : (fmul v b).encloses (tableBase ra rb ru rv 3) := fmul_sound hv hb
  have hP4_e : (fsub (fmul U V) (fmul u v)).encloses (tableBase ra rb ru rv 4) := fsub_sound (fmul_sound hU_e hV_e) (fmul_sound hu hv)
  have hP5_e : (fsub (fmul (fneg U) V) (fmul u v)).encloses (tableBase ra rb ru rv 5) := fsub_sound (fmul_sound (fneg_sound hU_e) hV_e) (fmul_sound hu hv)
  have hR0_e : (fmul U a).encloses (tableAmp ra rb ru rv 0) := fmul_sound hU_e ha
  have hR1_e : (fmul V a).encloses (tableAmp ra rb ru rv 1) := fmul_sound hV_e ha
  have hR2_e : (fmul U b).encloses (tableAmp ra rb ru rv 2) := fmul_sound hU_e hb
  have hR3_e : (fmul V b).encloses (tableAmp ra rb ru rv 3) := fmul_sound hV_e hb
  have hR4_e : (fadd (fmul u V) (fmul v U)).encloses (tableAmp ra rb ru rv 4) := fadd_sound (fmul_sound hu hV_e) (fmul_sound hv hU_e)
  have hR5_e : (fsub (fmul v U) (fmul u V)).encloses (tableAmp ra rb ru rv 5) := fsub_sound (fmul_sound hv hU_e) (fmul_sound hu hV_e)
  have hP0_nn : 0 ≤ tableBase ra rb ru rv 0 := mul_nonneg hu0.le ha0.le
  have hP1_np : 0 ≤ -tableBase ra rb ru rv 1 := by simp [tableBase]; positivity
  have hP2_np : 0 ≤ -tableBase ra rb ru rv 2 := by simp [tableBase]; positivity
  have hP3_nn : 0 ≤ tableBase ra rb ru rv 3 := mul_nonneg hv0.le hb0.le
  have hP4_nn : 0 ≤ tableBase ra rb ru rv 4 := hnn_of_lo hP4_e hP4_lo
  have hP5_np : 0 ≤ -tableBase ra rb ru rv 5 := by
    have h1 := mul_nonneg (Real.sqrt_nonneg (1 - ru ^ 2)) (Real.sqrt_nonneg (1 - rv ^ 2))
    have h2 := mul_nonneg hu0.le hv0.le
    simp only [tableBase, rimRadius, Matrix.cons_val]; linarith only [h1, h2]
  have hR0_pos : 0 < tableAmp ra rb ru rv 0 := hpos_of_lo hR0_e hR0_lo
  have hR1_nn : 0 ≤ tableAmp ra rb ru rv 1 := hnn_of_lo hR1_e hR1_lo
  have hR2_nn : 0 ≤ tableAmp ra rb ru rv 2 := hnn_of_lo hR2_e hR2_lo
  have hR3_pos : 0 < tableAmp ra rb ru rv 3 := hpos_of_lo hR3_e hR3_lo
  have hR4_pos : 0 < tableAmp ra rb ru rv 4 := hpos_of_lo hR4_e hR4_lo
  have hR5_nn : 0 ≤ tableAmp ra rb ru rv 5 := hnn_of_lo hR5_e hR5_lo
  have hna := NN.ofI_encloses ha ha0.le
  have hnb := NN.ofI_encloses hb hb0.le
  have hnu := NN.ofI_encloses hu hu0.le
  have hnv := NN.ofI_encloses hv hv0.le
  have hnA := NN.ofI_encloses hA_e (Real.sqrt_nonneg _)
  have hnBB := NN.ofI_encloses hB_e (Real.sqrt_nonneg _)
  have hnU := NN.ofI_encloses hU_e (Real.sqrt_nonneg _)
  have hnV := NN.ofI_encloses hV_e (Real.sqrt_nonneg _)
  have hNP0 := NN.ofI_encloses hP0_e hP0_nn
  have hNP1 := NN.ofI_encloses (fneg_sound hP1_e) hP1_np
  have hNP2 := NN.ofI_encloses (fneg_sound hP2_e) hP2_np
  have hNP3 := NN.ofI_encloses hP3_e hP3_nn
  have hNP4 := NN.ofI_encloses hP4_e hP4_nn
  have hNP5 := NN.ofI_encloses (fneg_sound hP5_e) hP5_np
  have hnR0 := NN.ofI_encloses hR0_e hR0_pos.le
  have hnR1 := NN.ofI_encloses hR1_e hR1_nn
  have hnR2 := NN.ofI_encloses hR2_e hR2_nn
  have hnR3 := NN.ofI_encloses hR3_e hR3_pos.le
  have hnR4 := NN.ofI_encloses hR4_e hR4_pos.le
  have hnR5 := NN.ofI_encloses hR5_e hR5_nn
  have hncx := NN.ofI_encloses hcx_e hcx_pos.le
  have hncy := NN.ofI_encloses hcy_e hcy_pos.le
  have hncz := NN.ofI_encloses hcz_e hcz_pos.le
  have hncd := NN.ofI_encloses hcd_e hcd_pos.le
  have hncw := NN.ofI_encloses hcw_e hcw_pos.le
  have hnct := NN.ofI_encloses hct_e hct_pos.le
  have hinvCx := ninv_sound (htoNat_pos hcx_lo) hncx
  have hinvCy := ninv_sound (htoNat_pos hcy_lo) hncy
  have hinvA := ninv_sound (htoNat_pos ha_lo) hna
  have hinvB := ninv_sound (htoNat_pos hBB_lo) hnBB
  have hinvU := ninv_sound (htoNat_pos hU_lo) hnU
  have hinvV := ninv_sound (htoNat_pos hV_lo) hnV
  have htr_nn (i : Fin 11) : 0 ≤ trOf ra rb ru rv x y z i := by
    fin_cases i
    · exact shifted_table_mean_nonnegative ra rb ru rv x y z hQ 0
    · exact shifted_table_mean_nonnegative ra rb ru rv x y z hQ 1
    · exact shifted_table_mean_nonnegative ra rb ru rv x y z hQ 2
    · exact shifted_table_mean_nonnegative ra rb ru rv x y z hQ 3
    · exact shifted_table_mean_nonnegative ra rb ru rv x y z hQ 4
    · exact shifted_table_mean_nonnegative ra rb ru rv x y z hQ 5
    · exact (shifted_mirror_rows_nonnegative ra rb ru rv x y z hQ).1
    · exact (shifted_mirror_rows_nonnegative ra rb ru rv x y z hQ).2
    · simp [trOf]; positivity
    · simp [trOf]; positivity
    · simp [trOf]; positivity
  have hwt_abs (i : Fin 6) : |wrOf ra rb ru rv x y z i| ≤ trOf ra rb ru rv x y z (Fin.castLE (by decide) i) := by
    fin_cases i <;> exact shifted_table_mean_abs_amp ra rb ru rv x y z hQ _
  have hmr_bound {nR : NN} {sm : Nat} {R s_ : ℝ} (hR : nR.encloses R) (hR0 : 0 ≤ R)
      (hs : Dyadic.scale * |s_| ≤ (sm : ℝ)) :
      Dyadic.scale * |R * s_| ≤ (((sm * nR.hi + 1099511627775) >>> 40 : Nat) : ℝ) := by
    have hS : Dyadic.scale = (S40 : ℝ) := by norm_num [Dyadic.scale, Dyadic.S, S40]
    have hSpos : (0 : ℝ) < (S40 : ℝ) := by norm_num [S40]
    have hhiN : sm * nR.hi ≤ ((sm * nR.hi + 1099511627775) >>> 40) * S40 := by
      rw [Nat.shiftRight_eq_div_pow, ← S40_eq_pow]; unfold S40; omega
    have hhiR : (sm : ℝ) * (nR.hi : ℝ) ≤ (((sm * nR.hi + 1099511627775) >>> 40 : Nat) : ℝ) * (S40 : ℝ) := by
      exact_mod_cast hhiN
    apply Dyadic.cancelRight hSpos
    have h1 := mul_le_mul hs hR.2 (mul_nonneg Dyadic.scale_pos.le hR0) (Nat.cast_nonneg sm)
    calc Dyadic.scale * |R * s_| * (S40 : ℝ)
        = (Dyadic.scale * |s_|) * (Dyadic.scale * R) := by rw [abs_mul, abs_of_nonneg hR0, hS]; ring
      _ ≤ (sm : ℝ) * (nR.hi : ℝ) := h1
      _ ≤ (((sm * nR.hi + 1099511627775) >>> 40 : Nat) : ℝ) * (S40 : ℝ) := hhiR
  have hpdN := NN.ofI_encloses hpd_e (hnn_of_lo hpd_e hpd_lo)
  have hndN := NN.ofI_encloses hnd_e hndR0
  have hdbN := NN.ofI_encloses hdb_e hdbR0
  have hu1_e := nmul_sound (nmul_sound hnu hnV) hinvU
  have hv1_e := nmul_sound (nmul_sound hnv hnU) hinvV
  have hpc := nmul_sound (nadd_sound hnv hu1_e) hinvCx
  have hnc := nmul_sound (nadd_sound hnu hv1_e) hinvCy
  have hj40 := fadd_sound (mulNI_sound hpc hpx_e) (mulNI_sound hnc hnx_e)
  rw [show (rv + ru * rimRadius rv * (rimRadius ru)⁻¹) * (Real.cos x)⁻¹ * pxR +
      (ru + rv * rimRadius ru * (rimRadius rv)⁻¹) * (Real.cos y)⁻¹ * nxR =
      ((rv + ru * rimRadius rv / rimRadius ru) / Real.cos x) * pxR +
      ((ru + rv * rimRadius ru / rimRadius rv) / Real.cos y) * nxR by ring] at hj40
  have hj42 := nadd_sound (nmul_sound hpc hpdN) (nmul_sound hnc hndN)
  rw [show (rv + ru * rimRadius rv * (rimRadius ru)⁻¹) * (Real.cos x)⁻¹ * pdR +
      (ru + rv * rimRadius ru * (rimRadius rv)⁻¹) * (Real.cos y)⁻¹ * ndR =
      ((rv + ru * rimRadius rv / rimRadius ru) / Real.cos x) * pdR +
      ((ru + rv * rimRadius ru / rimRadius rv) / Real.cos y) * ndR by ring] at hj42
  have hvu1 : (fsub (nmul (nmul (nclamp u) (nclamp V)) (ninv (nclamp U))).toI (nclamp v).toI).encloses
      (-rv + ru * rimRadius rv / rimRadius ru) := by
    have h := fsub_sound (NN.toI_encloses hu1_e) (NN.toI_encloses hnv); convert h using 1; ring
  have huv1 : (fsub (nmul (nmul (nclamp v) (nclamp U)) (ninv (nclamp V))).toI (nclamp u).toI).encloses
      (-ru + rv * rimRadius ru / rimRadius rv) := by
    have h := fsub_sound (NN.toI_encloses hv1_e) (NN.toI_encloses hnu); convert h using 1; ring
  exact
    { hQ := hQ, ha0 := ha0, ha1 := ha1, hb0 := hb0, hb1 := hb1, hu0 := hu0, hu1 := hu1, hv0 := hv0, hv1 := hv1
      hx := hx, hy := hy, hz := hz
      hcx_pos := hcx_pos, hcy_pos := hcy_pos, hcz_pos := hcz_pos
      hcd_pos := hcd_pos, hcw_pos := hcw_pos, hct_pos := hct_pos
      hhp0 := hhp0, hP0_nn := hP0_nn, hP4_nn := hP4_nn
      hR0_pos := hR0_pos, hR3_pos := hR3_pos, hR4_pos := hR4_pos
      hR0_lo := htoNat_pos hR0_lo, hR3_lo := htoNat_pos hR3_lo, hR4_lo := htoNat_pos hR4_lo
      hN_nn := add_nonneg (mul_nonneg hnxR0 (sq_nonneg _)) (mul_nonneg hndR0 (sq_nonneg _))
      htr_nn := htr_nn, hwt_abs := hwt_abs
      hnb := hnb, hcx_e := hcx_e, hcd_e := hcd_e, hcw_e := hcw_e
      hncx := hncx, hncy := hncy, hncd := hncd, hncw := hncw, hnct := hnct
      hnR0 := hnR0, hnR3 := hnR3, hnR4 := hnR4
      hNP0 := hNP0, hNP1 := hNP1, hNP2 := hNP2, hNP3 := hNP3, hNP4 := hNP4, hNP5 := hNP5
      hsxM_e := by change (⟨Int.negOfNat (fsym ax).hi.toNat, .ofNat (fsym ax).hi.toNat⟩ : I).encloses (Real.sin x); rw [sym_eq_of_fsym]; exact hsx_e
      hsyM_e := by change (⟨Int.negOfNat (fsym ay).hi.toNat, .ofNat (fsym ay).hi.toNat⟩ : I).encloses (Real.sin y); rw [sym_eq_of_fsym]; exact hsy_e
      hszM_e := by change (⟨Int.negOfNat (fsym az).hi.toNat, .ofNat (fsym az).hi.toNat⟩ : I).encloses (Real.sin z); rw [sym_eq_of_fsym]; exact hsz_e
      hsx_e := fsqNN_sound hsx_e, hsy_e := fsqNN_sound hsy_e, hsd_e := fsqNN_sound hsd_e
      hsw_e := fsqNN_sound hsw_e, hst_e := fsqNN_sound hst_e
      hsx_abs := fsym_hi_bound hax hsx, hsw_abs := fsym_hi_bound haw hsw, hsd_abs := fsym_hi_bound had hsd
      h2a := nmul_sound hc2N hna, h2b := nmul_sound hc2N hnb, h2u := nmul_sound hc2N hnu, h2v := nmul_sound hc2N hnv
      h2cx := nmul_sound hc2N hncx, h2cy := nmul_sound hc2N hncy
      h2cxcz := nmul_sound (nmul_sound hc2N hncx) hncz, h2cycz := nmul_sound (nmul_sound hc2N hncy) hncz
      hcxcy := nmul_sound hncx hncy, habcz := nmul_sound (nmul_sound hna hnb) hncz
      hacz := nmul_sound hna hncz, hbAB := nmul_sound hnb (nmul_sound hnA hinvB)
      h2invA := nmul_sound hc2N hinvA, hinvCx := hinvCx, hinvCy := hinvCy
      hpx_e := hpx_e, hnx_e := hnx_e, hbx_e := hbx_e, hpdN := hpdN, hndN := hndN, hdbN := hdbN
      hvu1 := hvu1, huv1 := huv1, hj40 := hj40, hj42 := hj42, hj42cd := nmul_sound hj42 hncd
      ht0_e := NN.ofI_encloses (fadd_sound hc1 (NN.toI_encloses (nmul_sound hNP0 hncx))) (htr_nn 0)
      ht1_e := by
        apply NN.ofI_encloses _ (htr_nn 1)
        have h := fadd_sound hc1 (fneg_sound (NN.toI_encloses (nmul_sound hNP1 hncy)))
        convert h using 1; dsimp [trOf]; ring
      ht2_e := by
        apply NN.ofI_encloses _ (htr_nn 2)
        have h := fadd_sound hc1 (fneg_sound (NN.toI_encloses (nmul_sound hNP2 hnct)))
        convert h using 1; dsimp [trOf]; ring
      ht3_e := NN.ofI_encloses (fadd_sound hc1 (NN.toI_encloses (nmul_sound hNP3 hncw))) (htr_nn 3)
      ht4_e := NN.ofI_encloses (fadd_sound hc1 (NN.toI_encloses (nmul_sound hNP4 hncd))) (htr_nn 4)
      ht5_e := by
        apply NN.ofI_encloses _ (htr_nn 5)
        have h := fadd_sound hc1 (fneg_sound (NN.toI_encloses (nmul_sound hNP5 hncd)))
        convert h using 1; dsimp [trOf]; ring
      ht6_e := NN.ofI_encloses (fadd_sound (fsub_sound hc1 (NN.toI_encloses (nmul_sound (nmul_sound hna hnb) hncz))) (NN.toI_encloses (nmul_sound hnA hnBB))) (htr_nn 6)
      ht7_e := NN.ofI_encloses (fsub_sound (fsub_sound hc1 (NN.toI_encloses (nmul_sound (nmul_sound hna hnb) hncz))) (NN.toI_encloses (nmul_sound hnA hnBB))) (htr_nn 7)
      ht8_e := nmul_sound hc2N (fsqNN_sound hu)
      ht9_e := nmul_sound hc2N (fsqNN_sound hv)
      ht10_e := nmul_sound hc2N (fsqNN_sound hb)
      hw0_e := by dsimp only [wrOf, Matrix.cons_val]; rw [mul_pow]; exact nmul_sound (fsqNN_sound hR0_e) (fsqNN_sound hsx_e)
      hw1_e := by dsimp only [wrOf, Matrix.cons_val]; rw [mul_pow]; exact nmul_sound (fsqNN_sound hR1_e) (fsqNN_sound hsy_e)
      hw2_e := by dsimp only [wrOf, Matrix.cons_val]; rw [mul_pow]; exact nmul_sound (fsqNN_sound hR2_e) (fsqNN_sound hst_e)
      hw3_e := by dsimp only [wrOf, Matrix.cons_val]; rw [mul_pow]; exact nmul_sound (fsqNN_sound hR3_e) (fsqNN_sound hsw_e)
      hw4_e := by dsimp only [wrOf, Matrix.cons_val]; rw [mul_pow]; exact nmul_sound (fsqNN_sound hR4_e) (fsqNN_sound hsd_e)
      hw5_e := by dsimp only [wrOf, Matrix.cons_val]; rw [mul_pow]; exact nmul_sound (fsqNN_sound hR5_e) (fsqNN_sound hsd_e)
      hmr0 := hmr_bound hnR0 hR0_pos.le (fsym_hi_bound hax hsx)
      hmr1 := hmr_bound hnR1 hR1_nn (fsym_hi_bound hay hsy)
      hmr2 := hmr_bound hnR2 hR2_nn (fsym_hi_bound (fadd_sound had haw) hst)
      hmr3 := hmr_bound hnR3 hR3_pos.le (fsym_hi_bound haw hsw)
      hmr4 := hmr_bound hnR4 hR4_pos.le (fsym_hi_bound had hsd)
      hmr5 := hmr_bound hnR5 hR5_nn (fsym_hi_bound had hsd)
      hsrc0 := by rw [pow_two]; exact nmul_sound (nmul_sound hnR0 hnR0) hncx
      hsrc1 := by rw [pow_two]; exact nmul_sound (nmul_sound hnR1 hnR1) hncy
      hsrc2 := by rw [pow_two]; exact nmul_sound (nmul_sound hnR2 hnR2) hnct
      hsrc3 := by rw [pow_two]; exact nmul_sound (nmul_sound hnR3 hnR3) hncw
      hsrc4 := by rw [pow_two]; exact nmul_sound (nmul_sound hnR4 hnR4) hncd
      hsrc5 := by rw [pow_two]; exact nmul_sound (nmul_sound hnR5 hnR5) hncd }

theorem fastSignedPassW_sound {a b u v H ax ay az ad aw : I} {hp : Bool} {sw : Option SignW}
    {ra rb ru rv x y z rax ray raz rad raw : ℝ}
    (hchk : fastSignedPassW a b u v H ax ay az ad aw hp sw = true)
    (ha : a.encloses ra) (hb : b.encloses rb) (hu : u.encloses ru) (hv : v.encloses rv)
    (hH : H.encloses (horizontalH ra rb ru rv x y z))
    (hax : ax.encloses rax) (hay : ay.encloses ray) (haz : az.encloses raz)
    (had : ad.encloses rad) (haw : aw.encloses raw)
    (hQ : Configuration (fourFixed ra rb ru rv x y z))
    (ha0 : 0 < ra) (ha1 : ra < 1) (hb0 : 0 < rb) (hb1 : rb < 1)
    (hu0 : 0 < ru) (hu1 : ru < 1) (hv0 : 0 < rv) (hv1 : rv < 1)
    (hx : |x| < Real.pi / 2) (hy : |y| < Real.pi / 2) (hz : |z| < Real.pi / 2)
    (hsx : |Real.sin x| ≤ rax) (hsy : |Real.sin y| ≤ ray) (hsz : |Real.sin z| ≤ raz)
    (hsd : |Real.sin (x - y)| ≤ rad) (hsw : |Real.sin (y - z)| ≤ raw)
    (hmx : rax ≤ (13 : ℝ) / 100) (hmy : ray ≤ (13 : ℝ) / 100) (hmz : raz ≤ (13 : ℝ) / 100)
    (hsign : if hp then 0 < horizontalH ra rb ru rv x y z else horizontalH ra rb ru rv x y z ≤ 0)
    (hne : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) :
    ∃ P N db : ℝ,
      let Q := fourFixed ra rb ru rv x y z
      let V := prescribedSpeed ra rb ru rv x y z P N db
      (∀ n, 0 ≤ edgePowerD Q V n) ∧ 0 < edgePowerD Q V 1 := by
  have ha_sq : ra ^ 2 ≤ 1 := by nlinarith only [ha0, ha1]
  have hb_sq : rb ^ 2 < 1 := by nlinarith only [hb0, hb1]
  have hu_sq : ru ^ 2 < 1 := by nlinarith only [hu0, hu1]
  have hv_sq : rv ^ 2 < 1 := by nlinarith only [hv0, hv1]
  have hcx_pos : 0 < Real.cos x := principal_cos_pos hx
  have hcy_pos : 0 < Real.cos y := principal_cos_pos hy
  have hcz_pos : 0 < Real.cos z := principal_cos_pos hz
  have hcd_pos : 0 < Real.cos (x - y) := cosine_difference_pos hx hy (hsx.trans hmx) (hsy.trans hmy)
  have hcw_pos : 0 < Real.cos (y - z) := cosine_difference_pos hy hz (hsy.trans hmy) (hsz.trans hmz)
  have hct_pos : 0 < Real.cos (x - z) := cosine_difference_pos hx hz (hsx.trans hmx) (hsz.trans hmz)
  have hst : |Real.sin (x - z)| ≤ rad + raw := by
    rw [show x - z = (x - y) + (y - z) by ring]
    exact (sine_add_abs (x - y) (y - z)).trans (add_le_add hsd hsw)
  unfold fastSignedPassW at hchk
  have hnot_skip : ¬ (if hp = true then H.hi ≤ 0 else 0 < H.lo) := by
    intro hs
    cases hhp : hp with
    | true =>
      simp only [hhp, ↓reduceIte] at hs hsign
      have h1 : Dyadic.scale * horizontalH ra rb ru rv x y z ≤ 0 := hH.2.trans (by exact_mod_cast hs)
      nlinarith only [Dyadic.scale_pos, hsign, h1]
    | false =>
      simp only [hhp, Bool.false_eq_true, ↓reduceIte] at hs hsign
      have h1 : 0 < Dyadic.scale * horizontalH ra rb ru rv x y z :=
        (by exact_mod_cast hs : (0 : ℝ) < (H.lo : ℝ)).trans_le hH.1
      nlinarith only [Dyadic.scale_pos, hsign, h1]
  have hchk := peel_skip hnot_skip hchk
  cases sw with
  | none => exact Bool.noConfusion hchk
  | some s =>
    obtain ⟨W, pct, d⟩ := s
    obtain ⟨hd_false, hchk⟩ := peel_if_false hchk
    have hd_ok : ¬ (decide (d < 3) || decide (d > 50)) = true := by rw [hd_false]; decide
    have hd3 : 3 ≤ d := by by_contra hlt; apply hd_ok; simp [show d < 3 by omega]
    have hd50 : d ≤ 50 := by by_contra hgt; apply hd_ok; simp [show d > 50 by omega]
    let rH := horizontalH ra rb ru rv x y z
    let H' : I := if hp then ⟨imax H.lo 0, H.hi⟩ else ⟨H.lo, imin H.hi 0⟩
    have hH' : H'.encloses rH := by
      cases hhp : hp with
      | true =>
        simp only [H', hhp, ↓reduceIte, Dyadic.encloses, imax_eq]
        refine ⟨?_, hH.2⟩
        rcases le_total H.lo 0 with h | h
        · rw [max_eq_right h, Int.cast_zero]; exact mul_nonneg Dyadic.scale_pos.le (by simpa [hhp] using hsign : 0 < rH).le
        · rw [max_eq_left h]; exact hH.1
      | false =>
        simp only [H', hhp, Dyadic.encloses, imin_eq]
        refine ⟨hH.1, ?_⟩
        rcases le_total H.hi 0 with h | h
        · rw [min_eq_left h]; exact hH.2
        · rw [min_eq_right h]; change Dyadic.scale * rH ≤ ((0 : ℤ) : ℝ); rw [Int.cast_zero]
          exact mul_nonpos_of_nonneg_of_nonpos Dyadic.scale_pos.le (by simpa [hhp] using hsign)
    let sx := fsym ax; let sy := fsym ay; let sz := fsym az
    let sd := fsym ad; let sw_ := fsym aw; let st := fsym (fadd ad aw)
    have hsx_e : sx.encloses (Real.sin x) := fsym_sound_abs hax hsx
    have hsy_e : sy.encloses (Real.sin y) := fsym_sound_abs hay hsy
    have hsz_e : sz.encloses (Real.sin z) := fsym_sound_abs haz hsz
    have hsd_e : sd.encloses (Real.sin (x - y)) := fsym_sound_abs had hsd
    have hsw_e : sw_.encloses (Real.sin (y - z)) := fsym_sound_abs haw hsw
    have hst_e : st.encloses (Real.sin (x - z)) := fsym_sound_abs (fadd_sound had haw) hst
    obtain ⟨hcos_ok, hchk⟩ := peel_if_not hchk
    unfold fastSignedCosOk at hcos_ok
    simp only [Bool.and_eq_true] at hcos_ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcA, hcB⟩, hcU⟩, hcV⟩, hccx⟩, hccy⟩, hccz⟩, hccd⟩, hccw⟩, hcct⟩ := hcos_ok
    have hA_e : W.wA.encloses (rimRadius ra) := checkCosW_sound hcA ha ha_sq
    have hB_e : W.wB.encloses (rimRadius rb) := checkCosW_sound hcB hb hb_sq.le
    have hU_e : W.wU.encloses (rimRadius ru) := checkCosW_sound hcU hu hu_sq.le
    have hV_e : W.wV.encloses (rimRadius rv) := checkCosW_sound hcV hv hv_sq.le
    have hcx_e : W.wcx.encloses (Real.cos x) := by
      rw [cosine_as_sqrt hcx_pos.le]; exact checkCosW_sound hccx hsx_e (Real.sin_sq_le_one x)
    have hcy_e : W.wcy.encloses (Real.cos y) := by
      rw [cosine_as_sqrt hcy_pos.le]; exact checkCosW_sound hccy hsy_e (Real.sin_sq_le_one y)
    have hcz_e : W.wcz.encloses (Real.cos z) := by
      rw [cosine_as_sqrt hcz_pos.le]; exact checkCosW_sound hccz hsz_e (Real.sin_sq_le_one z)
    have hcd_e : W.wcd.encloses (Real.cos (x - y)) := by
      rw [cosine_as_sqrt hcd_pos.le]; exact checkCosW_sound hccd hsd_e (Real.sin_sq_le_one (x - y))
    have hcw_e : W.wcw.encloses (Real.cos (y - z)) := by
      rw [cosine_as_sqrt hcw_pos.le]; exact checkCosW_sound hccw hsw_e (Real.sin_sq_le_one (y - z))
    have hct_e : W.wct.encloses (Real.cos (x - z)) := by
      rw [cosine_as_sqrt hct_pos.le]; exact checkCosW_sound hcct hst_e (Real.sin_sq_le_one (x - z))
    let p0 := fmul u W.wcx; let q0 := fmul v W.wcy; let r0 := fmul b W.wcz
    let z_ := fsub q0 p0; let w_ := fadd r0 H'
    obtain ⟨hzw_ok, hchk⟩ := peel_if_not hchk
    unfold fastSignedZwOk at hzw_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hzw_ok
    obtain ⟨⟨⟨hz_lo, hw_lo⟩, hcx_lo⟩, hcy_lo⟩ := hzw_ok
    let pR := ru * Real.cos x; let qR := rv * Real.cos y; let rR := rb * Real.cos z
    have hp0_e : p0.encloses pR := fmul_sound hu hcx_e
    have hq0_e : q0.encloses qR := fmul_sound hv hcy_e
    have hr0_e : r0.encloses rR := fmul_sound hb hcz_e
    have hz_e : z_.encloses (qR - pR) := fsub_sound hq0_e hp0_e
    have hw_e : w_.encloses (rR + rH) := fadd_sound hr0_e hH'
    have hzR_pos : 0 < qR - pR :=
      pos_of_mul_pos_right ((by exact_mod_cast hz_lo : (0 : ℝ) < (z_.lo : ℝ)).trans_le hz_e.1) Dyadic.scale_pos.le
    have hwR_pos : 0 < rR + rH :=
      pos_of_mul_pos_right ((by exact_mod_cast hw_lo : (0 : ℝ) < (w_.lo : ℝ)).trans_le hw_e.1) Dyadic.scale_pos.le
    obtain ⟨hc1, _, _, _, _, _, hc2N⟩ := exact_const_sound
    let db : I := c 30
    let bx : I := if hp then ⟨0, 0⟩ else db
    let bxR : ℝ := if hp then 0 else 0.03
    let dbR : ℝ := 0.03
    rcases hsc : fastSignedCoeffs p0 q0 z_ w_ hp with ⟨px, nx, pd, nd⟩
    rw [hsc] at hchk
    obtain ⟨pxR, nxR, pdR, ndR, hbx_e, hdb_e, hpx_e, hnx_e, hpd_e, hnd_e, hhp0, hnxR0, hndR0, hQ0_all⟩ :=
      fastSignedQ0_sound hsc hp0_e hq0_e hz_e hw_e hz_lo hw_lo hzR_pos hwR_pos hb0
        (mul_nonneg hv0.le hcy_pos.le) hcz_pos rfl hsign
    obtain ⟨hpct_b, hchk⟩ := peel_if_not hchk
    obtain ⟨hq1_ok, hchk⟩ := peel_if_not hchk
    obtain ⟨hsg1, hchk⟩ := peel_if_not hchk
    obtain ⟨hsg2, hchk⟩ := peel_if_not hchk
    unfold fastSignedPctOk at hpct_b
    have hpct_vals := pct_vals_of_bool hpct_b
    have hQ1_strict :=
      fastSignedQ1Ok_sound hq1_ok hpct_vals ha hb hu hv hH' rfl ha_sq ha0 hb_sq hu_sq hv_sq
        hx hy hz hcx_pos hcy_pos hcz_pos hcx_lo hcy_lo hcx_e hcy_e hcz_e hsx_e hsy_e hsz_e
        hp0_e hq0_e hr0_e rfl rfl rfl hpx_e hnx_e hbx_e hpd_e hnd_e hdb_e hne
    unfold fastSignedGuard1 at hsg1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsg1
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hU_lo, hV_lo⟩, hBB_lo⟩, ha_lo⟩, hb_lo⟩, _⟩, _⟩, _⟩, hpd_lo⟩, _⟩, _⟩, _⟩, _⟩, hP4_lo⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hcz_lo⟩, hcd_lo⟩, hcw_lo⟩, hct_lo⟩ := hsg1
    unfold fastSignedGuard2 at hsg2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsg2
    obtain ⟨⟨⟨⟨⟨hR0_lo, hR3_lo⟩, hR4_lo⟩, hR1_lo⟩, hR2_lo⟩, hR5_lo⟩ := hsg2
    unfold fastSignedAfterGuards at hchk
    rw [Bool.and_eq_true] at hchk
    obtain ⟨hfin, htail⟩ := hchk
    have K := mkFastSignedCtx_ok hQ ha0 ha1 hb0 hb1 hu0 hu1 hv0 hv1 hx hy hz
      hcx_pos hcy_pos hcz_pos hcd_pos hcw_pos hct_pos
      ha hb hu hv hA_e hB_e hU_e hV_e hcx_e hcy_e hcz_e hcd_e hcw_e hct_e
      hax hay haz had haw hsx hsy hsz hsd hsw hst
      hpx_e hnx_e hbx_e hpd_e hnd_e hdb_e hhp0 hndR0 (by norm_num [dbR]) hnxR0
      hcx_lo hcy_lo hU_lo hV_lo hBB_lo ha_lo hpd_lo hP4_lo
      hR0_lo hR1_lo hR2_lo hR3_lo hR4_lo hR5_lo
    let X := Real.sin x / Real.cos x
    let Y := Real.sin y / Real.cos y
    let Z := Real.sin z / Real.cos z
    let P := pxR * X ^ 2 + pdR * (X - Y) ^ 2
    let N := nxR * X ^ 2 + ndR * (X - Y) ^ 2
    let Bv := -bxR * X ^ 2 - dbR * (X - Y) ^ 2
    refine ⟨P, N, Bv, ?_, hQ1_strict⟩
    intro n
    cases n with
    | zero =>
      have hsxX : Real.sin x = Real.cos x * X := by dsimp [X]; rw [mul_comm, div_mul_cancel₀ _ hcx_pos.ne']
      have hsyY : Real.sin y = Real.cos y * Y := by dsimp [Y]; rw [mul_comm, div_mul_cancel₀ _ hcy_pos.ne']
      have hszZ : Real.sin z = Real.cos z * Z := by dsimp [Z]; rw [mul_comm, div_mul_cancel₀ _ hcz_pos.ne']
      have hz0 := prescribed_force_zero ra rb ru rv x y z P N Bv ha0.ne' hx hy hz hb_sq hu_sq hv_sq
      dsimp only at hz0; rw [hz0]
      have h4 : 4 * ((ru * Real.cos x - rv * Real.cos y + ra - rb * Real.cos z) *
          (P - N - Bv * Real.cos z - ru * Real.cos x * X ^ 2 + rv * Real.cos y * Y ^ 2 + rb * Real.cos z * Z ^ 2) +
          (ru * Real.sin x - rv * Real.sin y - rb * Real.sin z) ^ 2) =
        2 * (2 * ((pR * X - qR * Y - rR * Z) ^ 2 +
          rH * (P - N - Bv * Real.cos z - pR * X ^ 2 + qR * Y ^ 2 + rR * Z ^ 2))) := by
        simp only [pR, qR, rR, rH, horizontalH, hsxX, hsyY, hszZ]; ring
      rw [h4]; exact mul_nonneg (by norm_num) (hQ0_all X Y Z)
    | succ k =>
      cases k with
      | zero => exact hQ1_strict.le
      | succ m =>
        by_cases hnd : m + 2 < d
        · exact fastSignedFinite_sound hfin K (by omega) hnd
        · exact fastSignedTail_sound htail K hd3 hd50 (Nat.le_of_not_lt hnd)

theorem fastOuterRetainedPassW_sound {B : CubeBox} {W : RetW}
    {ra rb ru rv x y z : ℝ}
    (hchk : fastRetainedPassW true B W = true)
    (hB : B.Contains (outerPoint ra rb ru rv))
    (hQ : Configuration (fourFixed ra rb ru rv x y z))
    (hreg : fourCriticalRegion ra rb ru rv x y z)
    (hL : fourLarge ra rb ru rv x y z)
    (hne : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) :
    ∃ P N db : ℝ,
      let Q := fourFixed ra rb ru rv x y z
      let V := prescribedSpeed ra rb ru rv x y z P N db
      (∀ n, 0 ≤ edgePowerD Q V n) ∧ 0 < edgePowerD Q V 1 := by
  obtain ⟨hb0, hba, ha1, hu0, hu1, hv0, hv1, hx, hy, hz, _⟩ := hreg
  have ha0 : 0 < ra := hb0.trans hba
  have hb1 : rb < 1 := hba.trans ha1
  have hax : fouterAx.encloses (0.035 : ℝ) := by unfold fouterAx; convert decimal_point_sound 35 using 1; norm_num
  have hay : fouterAy.encloses (0.055 : ℝ) := by unfold fouterAy; convert decimal_point_sound 55 using 1; norm_num
  have haz : fouterAz.encloses (0.130 : ℝ) := by unfold fouterAz; convert decimal_point_sound 130 using 1; norm_num
  have had : fouterAd.encloses (0.025 : ℝ) := by unfold fouterAd; convert decimal_point_sound 25 using 1; norm_num
  have haw : fouterAw.encloses (0.110 : ℝ) := by unfold fouterAw; convert decimal_point_sound 110 using 1; norm_num
  have ⟨_, _, _, _, _, _, _, _, _, hsx, hsy, hsz, hsd, hsw⟩ := hL
  have hraw : (fmeet (fsub (fadd (fsub (B 0) (B 3)) (B 2)) (B 1)) (band1000 (-45) 45)).encloses (ra - rv + ru - rb) := by
    rw [fmeet_eq, fsub_eq, fadd_eq, fsub_eq]
    exact outer_raw_H_covered hB hL
  unfold fastRetainedPassW at hchk; simp only [↓reduceIte] at hchk
  have finish {wcx wcy wcz : I}
      (hcx_ok : checkCosW fouterAx wcx = true) (hcy_ok : checkCosW fouterAy wcy = true) (hcz_ok : checkCosW fouterAz wcz = true)
      (hpos : fastSignedPassW (B 0) (B 1) (B 2) (B 3)
        (fadd (fadd (fsub (fmeet (fsub (fadd (fsub (B 0) (B 3)) (B 2)) (B 1)) (band1000 (-45) 45))
          (fmul (B 2) (frel (fsub (Dyadic.point 1) wcx))))
          (fmul (B 3) (frel (fsub (Dyadic.point 1) wcy))))
          (fmul (B 1) (frel (fsub (Dyadic.point 1) wcz))))
        fouterAx fouterAy fouterAz fouterAd fouterAw true W.pos = true)
      (hneg : fastSignedPassW (B 0) (B 1) (B 2) (B 3)
        (fadd (fadd (fsub (fmeet (fsub (fadd (fsub (B 0) (B 3)) (B 2)) (B 1)) (band1000 (-45) 45))
          (fmul (B 2) (frel (fsub (Dyadic.point 1) wcx))))
          (fmul (B 3) (frel (fsub (Dyadic.point 1) wcy))))
          (fmul (B 1) (frel (fsub (Dyadic.point 1) wcz))))
        fouterAx fouterAy fouterAz fouterAd fouterAw false W.neg = true) := by
    have hH_e : (fadd (fadd (fsub (fmeet (fsub (fadd (fsub (B 0) (B 3)) (B 2)) (B 1)) (band1000 (-45) 45))
        (fmul (B 2) (frel (fsub (Dyadic.point 1) wcx))))
        (fmul (B 3) (frel (fsub (Dyadic.point 1) wcy))))
        (fmul (B 1) (frel (fsub (Dyadic.point 1) wcz)))).encloses (horizontalH ra rb ru rv x y z) := by
      rw [horizontal_correction]
      have hdx := checkCosDeficitW_sound hcx_ok hax (by norm_num) hsx (principal_cos_pos hx).le
      have hdy := checkCosDeficitW_sound hcy_ok hay (by norm_num) hsy (principal_cos_pos hy).le
      have hdz := checkCosDeficitW_sound hcz_ok haz (by norm_num) hsz (principal_cos_pos hz).le
      exact fadd_sound (fadd_sound (fsub_sound hraw (fmul_sound (hB 2) hdx)) (fmul_sound (hB 3) hdy)) (fmul_sound (hB 1) hdz)
    by_cases hs : 0 < horizontalH ra rb ru rv x y z
    · exact fastSignedPassW_sound hpos (hB 0) (hB 1) (hB 2) (hB 3) hH_e hax hay haz had haw hQ
        ha0 ha1 hb0 hb1 hu0 hu1 hv0 hv1 hx hy hz hsx hsy hsz hsd hsw
        (by norm_num) (by norm_num) (by norm_num) hs hne
    · exact fastSignedPassW_sound hneg (hB 0) (hB 1) (hB 2) (hB 3) hH_e hax hay haz had haw hQ
        ha0 ha1 hb0 hb1 hu0 hu1 hv0 hv1 hx hy hz hsx hsy hsz hsd hsw
        (by norm_num) (by norm_num) (by norm_num) (le_of_not_gt hs) hne
  cases hp : W.pos with
  | none =>
    cases hn : W.neg with
    | none => simp [hp, hn] at hchk
    | some nw =>
      simp only [hp, hn] at hchk
      by_cases hc : (checkCosW fouterAx nw.prep.wcx && checkCosW fouterAy nw.prep.wcy && checkCosW fouterAz nw.prep.wcz) = true
      · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
        simp only [Bool.and_eq_true] at hc
        exact finish hc.1.1 hc.1.2 hc.2 (by simpa [hp] using hchk.1) (by simpa [hn] using hchk.2)
      · have hnot : (!(checkCosW fouterAx nw.prep.wcx && checkCosW fouterAy nw.prep.wcy && checkCosW fouterAz nw.prep.wcz)) = true := by
          rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hc
        rw [ite_eq_left hnot] at hchk; exact Bool.noConfusion hchk
  | some pw =>
    simp only [hp] at hchk
    by_cases hc : (checkCosW fouterAx pw.prep.wcx && checkCosW fouterAy pw.prep.wcy && checkCosW fouterAz pw.prep.wcz) = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
      simp only [Bool.and_eq_true] at hc
      exact finish hc.1.1 hc.1.2 hc.2 (by simpa [hp] using hchk.1) hchk.2
    · have hnot : (!(checkCosW fouterAx pw.prep.wcx && checkCosW fouterAy pw.prep.wcy && checkCosW fouterAz pw.prep.wcz)) = true := by
        rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hc
      rw [ite_eq_left hnot] at hchk; exact Bool.noConfusion hchk

theorem fastMiddleRetainedPassW_sound {B : CubeBox} {W : RetW}
    {ra rb ru rv x y z : ℝ}
    (hchk : fastRetainedPassW false B W = true)
    (hB : B.Contains (middlePoint ra rb ru rv))
    (hQ : Configuration (fourFixed ra rb ru rv x y z))
    (hreg : fourCriticalRegion ra rb ru rv x y z)
    (hM : fourMiddle ra rb ru rv x y z)
    (hne : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) :
    ∃ P N db : ℝ,
      let Q := fourFixed ra rb ru rv x y z
      let V := prescribedSpeed ra rb ru rv x y z P N db
      (∀ n, 0 ≤ edgePowerD Q V n) ∧ 0 < edgePowerD Q V 1 := by
  obtain ⟨hb0, hba, ha1, hu0, hu1, hv0, hv1, hx, hy, hz, _⟩ := hreg
  have ha0 : 0 < ra := hb0.trans hba
  have hb1 : rb < 1 := hba.trans ha1
  unfold fastRetainedPassW at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  cases hsw : W.seed with
  | none => simp [hsw] at hchk
  | some sw =>
    simp only [hsw] at hchk
    by_cases hc : (checkRootW (middleSquareTick B) sw.m && checkCosW (fmul (c 200) (fsq (B 0))) sw.cx &&
        checkCosW (fmul (c 250) (fsq (B 0))) sw.cy && checkCosW (fmul (c 440) (fsq (B 0))) sw.cz) = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨hm_ok, hcx_ok⟩, hcy_ok⟩, hcz_ok⟩ := hc
      have hmp := checkRootW_sound hm_ok (middle_square_tick_sound hB hba) (sq_nonneg _)
      rw [Real.sqrt_sq (by linarith only [hb0, hba] : 0 ≤ (ra + rb) / 2)] at hmp
      have hd2 := fsq_sound (hB 0)
      have hgap : (fdiv (B 0) (Dyadic.point 2)).encloses (radialGap ra rb / 2) := by
        have h0 : (B 0).encloses (radialGap ra rb) := hB 0
        simpa only [Int.cast_ofNat] using fdiv_sound (by decide) h0 (Dyadic.exact_sound 2)
      have ha_e := fadd_sound hmp hgap
      rw [show (ra + rb) / 2 + radialGap ra rb / 2 = ra by unfold radialGap; ring] at ha_e
      have hb_e := fsub_sound hmp hgap
      rw [show (ra + rb) / 2 - radialGap ra rb / 2 = rb by unfold radialGap; ring] at hb_e
      obtain ⟨hu_eq, hv_eq⟩ := other_radii_from_normalized (u := ru) (v := rv) hba
      have hu_e : (fadd (fsub sw.m (fdiv (B 0) (Dyadic.point 2))) (fmul (B 2) (fsq (B 0)))).encloses ru := by
        rw [hu_eq]; exact fadd_sound hb_e (fmul_sound (hB 2) hd2)
      have hv_e : (fadd (fadd sw.m (fdiv (B 0) (Dyadic.point 2))) (fmul (B 3) (fsq (B 0)))).encloses rv := by
        rw [hv_eq]; exact fadd_sound ha_e (fmul_sound (hB 3) hd2)
      have hax_e : (fmul (c 200) (fsq (B 0))).encloses (0.20 * radialGap ra rb ^ 2) :=
        fmul_sound (by convert decimal_point_sound 200 using 1; norm_num) hd2
      have hay_e : (fmul (c 250) (fsq (B 0))).encloses (0.25 * radialGap ra rb ^ 2) :=
        fmul_sound (by convert decimal_point_sound 250 using 1; norm_num) hd2
      have haz_e : (fmul (c 440) (fsq (B 0))).encloses (0.44 * radialGap ra rb ^ 2) :=
        fmul_sound (by convert decimal_point_sound 440 using 1; norm_num) hd2
      obtain ⟨_, hd_hi, _, _, _, _, hsx, hsd, hH_abs, hsy, hsz, hsw_⟩ := hM
      have hd_sq_le : radialGap ra rb ^ 2 ≤ (0.40 : ℝ) ^ 2 :=
        (sq_le_sq₀ (sub_nonneg.mpr hba.le) (by norm_num)).mpr hd_hi
      have raw_e : (fmul (fsub (B 2) (B 3)) (fsq (B 0))).encloses (ra - rv + ru - rb) := by
        rw [normalized_horizontal_no_angles hba]
        exact fmul_sound (fsub_sound (hB 2) (hB 3)) hd2
      have hH_e := fmeet_sound
        (by
          have hhc := horizontal_correction ra rb ru rv x y z
          unfold horizontalH at hhc
          rw [hhc]
          exact fadd_sound (fadd_sound (fsub_sound raw_e
            (fmul_sound hu_e (checkCosDeficitW_sound hcx_ok hax_e (by nlinarith only [hd_sq_le]) hsx (principal_cos_pos hx).le)))
            (fmul_sound hv_e (checkCosDeficitW_sound hcy_ok hay_e (by nlinarith only [hd_sq_le]) hsy (principal_cos_pos hy).le)))
            (fmul_sound hb_e (checkCosDeficitW_sound hcz_ok haz_e (by nlinarith only [hd_sq_le]) hsz (principal_cos_pos hz).le)))
        (fsym_sound_abs hay_e hH_abs)
      by_cases hs : 0 < horizontalH ra rb ru rv x y z
      · exact fastSignedPassW_sound hchk.1 ha_e hb_e hu_e hv_e hH_e hax_e hay_e haz_e hax_e haz_e hQ
          ha0 ha1 hb0 hb1 hu0 hu1 hv0 hv1 hx hy hz hsx hsy hsz hsd hsw_
          (by nlinarith only [hd_sq_le]) (by nlinarith only [hd_sq_le]) (by nlinarith only [hd_sq_le]) hs hne
      · exact fastSignedPassW_sound hchk.2 ha_e hb_e hu_e hv_e hH_e hax_e hay_e haz_e hax_e haz_e hQ
          ha0 ha1 hb0 hb1 hu0 hu1 hv0 hv1 hx hy hz hsx hsy hsz hsd hsw_
          (by nlinarith only [hd_sq_le]) (by nlinarith only [hd_sq_le]) (by nlinarith only [hd_sq_le]) (le_of_not_gt hs) hne
    · have hnot : (!(checkRootW (middleSquareTick B) sw.m && checkCosW (fmul (c 200) (fsq (B 0))) sw.cx &&
          checkCosW (fmul (c 250) (fsq (B 0))) sw.cy && checkCosW (fmul (c 440) (fsq (B 0))) sw.cz)) = true := by
        rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr hc
      rw [ite_eq_left hnot] at hchk; exact Bool.noConfusion hchk

end Sphere.Proofs.M721Work.TickForce
