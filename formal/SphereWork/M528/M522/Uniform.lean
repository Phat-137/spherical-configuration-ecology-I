import SphereWork.M528.M522.Final

/-!
# M522 uniform in exponent on compact positive intervals

We prove the M522 localization with thresholds uniform for `s` in a compact
interval `[sMin,sMax] ⊂ (0,∞)`.  The only `s`-dependent step of the accepted
M522 proof is the choice of positive multipliers from M521 and the first-order
witness negativity.  We solve for the multipliers explicitly using the two
fixed test tangent fields `wN 0` and `wC1`, whose north/cross sums form a
diagonal matrix with positive diagonal entries.  Compactness then gives a
uniform witness neighbourhood and a uniform M522 bound.
-/

noncomputable section
set_option maxHeartbeats 2000000
open scoped RealInnerProductSpace BigOperators Topology
open Filter Topology

namespace Sphere.Proofs.M528Work.M522

open Sphere Sphere.Tasks

/-- First variation written without dividing by `s`, hence continuous in `s`. -/
def pFirst (s : ℝ) (X W : Points 7) : ℝ :=
  ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
    Real.exp (s * ⟪X i, X j⟫) * edgeD X W i j

lemma pFirst_eq_firstVar {s : ℝ} (hs : s ≠ 0) (X W : Points 7) :
    pFirst s X W = firstVar (softExp s) X W := by
  rw [firstVar_softExp hs]
  rfl

/-- The two fixed test tangent fields: `wN 0` (north) and the main part `wC1`
of the cross witness. -/
def testV1 : Points 7 := wN 0 optSeven
def testV2 : Points 7 := wC1 optSeven

lemma testV1_tangent : Tangent optSeven testV1 := wN_tangent 0 optSeven_norm

lemma testV2_tangent : Tangent optSeven testV2 := by
  have h := wC_tangent 0 optSeven_norm
  have he : wC 0 optSeven = testV2 := by
    unfold testV2 wC
    funext i
    simp
  rwa [he] at h

lemma northSum_testV1 : northSum optSeven testV1 = 3 * (1 - codeM ^ 2) * kN := by
  simp only [northSum, testV1, wN_row]
  simp [prow, gtab, typ, val, uq]
  ring

lemma crossSum_testV1 : crossSum optSeven testV1 = 0 := by
  simp only [crossSum, testV1, wN_row]
  simp [prow, gtab, typ, val, uq, gq, kN, lN]
  ring

lemma northSum_zero_V2 : northSum optSeven testV2 = 0 := by
  have h0 := (wC1_O).2.2.1
  have e01 : edgeD optSeven testV2 0 1 = 0 := h0 0 1 (by decide)
  have e03 : edgeD optSeven testV2 0 3 = 0 := h0 0 3 (by decide)
  have e05 : edgeD optSeven testV2 0 5 = 0 := h0 0 5 (by decide)
  unfold northSum
  rw [e01, e03, e05]
  ring

lemma crossSum_testV2 : 8 < crossSum optSeven testV2 := (wC1_O).2.2.2

lemma testV1_north_pos : 0 < northSum optSeven testV1 := by
  rw [northSum_testV1]
  obtain ⟨m1, m2, b1, b2, -⟩ := num_facts
  have hm2 : 0 < 1 - codeM ^ 2 := by nlinarith
  have hk : 0 < kN := by unfold kN; positivity
  positivity

def FN (s : ℝ) : ℝ := pFirst s optSeven testV1
def FC (s : ℝ) : ℝ := pFirst s optSeven testV2

lemma continuous_FN : Continuous FN := by
  unfold FN pFirst
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have h1 : Continuous (fun s : ℝ => ⟪optSeven i, optSeven j⟫) := continuous_const
  have h2 : Continuous (fun s : ℝ => Real.exp (s * ⟪optSeven i, optSeven j⟫)) := by fun_prop
  have h3 : Continuous (fun _s : ℝ => edgeD optSeven testV1 i j) := continuous_const
  exact h2.mul h3

lemma continuous_FC : Continuous FC := by
  unfold FC pFirst
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have h2 : Continuous (fun s : ℝ => Real.exp (s * ⟪optSeven i, optSeven j⟫)) := by fun_prop
  have h3 : Continuous (fun _s : ℝ => edgeD optSeven testV2 i j) := continuous_const
  exact h2.mul h3

/-- Explicit positive multipliers on a compact positive interval, from M521. -/
lemma multipliers_compact (hM521 : M521) {sMin sMax : ℝ} (hsMin : 0 < sMin) (hle : sMin ≤ sMax) :
    ∃ aFun bFun : ℝ → ℝ, ContinuousOn aFun (Set.Icc sMin sMax) ∧
      ContinuousOn bFun (Set.Icc sMin sMax) ∧
      ∃ a0 a1 b0 b1 : ℝ, 0 < a0 ∧ a0 ≤ a1 ∧ 0 < b0 ∧ b0 ≤ b1 ∧
        ∀ s ∈ Set.Icc sMin sMax, 0 < aFun s ∧ aFun s ≤ a1 ∧ a0 ≤ aFun s ∧
          0 < bFun s ∧ bFun s ≤ b1 ∧ b0 ≤ bFun s ∧
          ∀ v, Tangent optSeven v →
            sevenForce s v (aFun s) (bFun s) = 0 := by
  let nN := northSum optSeven testV1
  let cC := crossSum optSeven testV2
  have hnN : 0 < nN := testV1_north_pos
  have hcC : 0 < cC := by dsimp [cC]; linarith [crossSum_testV2]
  refine ⟨fun s => -FN s / nN, fun s => -FC s / cC, ?_, ?_, ?_⟩
  · simpa [div_eq_mul_inv] using (continuous_FN.continuousOn.neg.div_const nN)
  · simpa [div_eq_mul_inv] using (continuous_FC.continuousOn.neg.div_const cC)
  -- pointwise positivity and force equation
  have hpoint : ∀ s ∈ Set.Icc sMin sMax,
      0 < -FN s / nN ∧ 0 < -FC s / cC ∧
      ∀ v, Tangent optSeven v →
        sevenForce s v (-FN s / nN) (-FC s / cC) = 0 := by
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le hsMin hs.1
    obtain ⟨a, b, ha, hb, hforce⟩ := hM521 s hspos
    have hne : s ≠ 0 := hspos.ne'
    have hV1 : pFirst s optSeven testV1 = -a * northSum optSeven testV1 := by
      have h := hforce testV1 testV1_tangent
      change firstVar (softExp s) optSeven testV1 +
        a * northSum optSeven testV1 + b * crossSum optSeven testV1 = 0 at h
      rw [crossSum_testV1] at h
      rw [← pFirst_eq_firstVar hne] at h
      linarith
    have hV2 : pFirst s optSeven testV2 = -b * crossSum optSeven testV2 := by
      have h := hforce testV2 testV2_tangent
      change firstVar (softExp s) optSeven testV2 +
        a * northSum optSeven testV2 + b * crossSum optSeven testV2 = 0 at h
      rw [northSum_zero_V2] at h
      rw [← pFirst_eq_firstVar hne] at h
      linarith
    have haeq : -FN s / nN = a := by
      dsimp [FN, nN]
      rw [hV1]
      have hne0 : northSum optSeven testV1 ≠ 0 := ne_of_gt testV1_north_pos
      field_simp [hne0]
    have hbeq : -FC s / cC = b := by
      dsimp [FC, cC]
      rw [hV2]
      have hne0 : crossSum optSeven testV2 ≠ 0 := by
        have := crossSum_testV2
        linarith
      field_simp [hne0]
    refine ⟨?_, ?_, ?_⟩
    · rw [haeq]; exact ha
    · rw [hbeq]; exact hb
    · intro v hv
      rw [haeq, hbeq]
      exact hforce v hv
  -- compact positive bounds
  let aFun : ℝ → ℝ := fun s => -FN s / nN
  let bFun : ℝ → ℝ := fun s => -FC s / cC
  have haCont : ContinuousOn aFun (Set.Icc sMin sMax) := by
    simpa [aFun, div_eq_mul_inv] using (continuous_FN.continuousOn.neg.div_const nN)
  have hbCont : ContinuousOn bFun (Set.Icc sMin sMax) := by
    simpa [bFun, div_eq_mul_inv] using (continuous_FC.continuousOn.neg.div_const cC)
  have hneIcc : (Set.Icc sMin sMax).Nonempty := ⟨sMin, by simp [hle]⟩
  obtain ⟨xa, hxa, hamin⟩ := isCompact_Icc.exists_isMinOn hneIcc haCont
  obtain ⟨ya, hya, hamax⟩ := isCompact_Icc.exists_isMaxOn hneIcc haCont
  obtain ⟨xb, hxb, hbmin⟩ := isCompact_Icc.exists_isMinOn hneIcc hbCont
  obtain ⟨yb, hyb, hbmax⟩ := isCompact_Icc.exists_isMaxOn hneIcc hbCont
  have ha0pos : 0 < aFun xa := (hpoint xa hxa).1
  have hb0pos : 0 < bFun xb := (hpoint xb hxb).2.1
  refine ⟨aFun xa, aFun ya, bFun xb, bFun yb, ha0pos, ?_, hb0pos, ?_, ?_⟩
  · exact hamin hya
  · exact hbmin hyb
  · intro s hs
    refine ⟨(hpoint s hs).1, hamax hs, hamin hs, (hpoint s hs).2.1,
      hbmax hs, hbmin hs, (hpoint s hs).2.2⟩

/-! ## Joint continuity of the first variation on the two witness families -/

lemma continuous_pFirst_wN (eps : ℝ) :
    Continuous (fun z : Points 7 × ℝ => pFirst z.2 z.1 (wN eps z.1)) := by
  unfold pFirst
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have hi : Continuous (fun z : Points 7 × ℝ => ⟪z.1 i, z.1 j⟫) :=
    ((continuous_apply i).comp continuous_fst).inner
      ((continuous_apply j).comp continuous_fst)
  have he : Continuous (fun z : Points 7 × ℝ => Real.exp (z.2 * ⟪z.1 i, z.1 j⟫)) :=
    Real.continuous_exp.comp ((continuous_snd).mul hi)
  have hd : Continuous (fun z : Points 7 × ℝ => edgeD z.1 (wN eps z.1) i j) :=
    (cont_edgeD_wN eps i j).comp continuous_fst
  exact he.mul hd

lemma continuous_pFirst_wC (eps : ℝ) :
    Continuous (fun z : Points 7 × ℝ => pFirst z.2 z.1 (wC eps z.1)) := by
  unfold pFirst
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have hi : Continuous (fun z : Points 7 × ℝ => ⟪z.1 i, z.1 j⟫) :=
    ((continuous_apply i).comp continuous_fst).inner
      ((continuous_apply j).comp continuous_fst)
  have he : Continuous (fun z : Points 7 × ℝ => Real.exp (z.2 * ⟪z.1 i, z.1 j⟫)) :=
    Real.continuous_exp.comp ((continuous_snd).mul hi)
  have hd : Continuous (fun z : Points 7 × ℝ => edgeD z.1 (wC eps z.1) i j) :=
    (cont_edgeD_wC eps i j).comp continuous_fst
  exact he.mul hd

/-! ## Uniform nine contact equalities on a compact positive exponent interval -/

/-- Uniform version of `all_eq` over `s ∈ [sMin,sMax]`. -/
theorem uniform_all_eq (hM521 : M521) {sMin sMax : ℝ} (hsMin : 0 < sMin) (hle : sMin ≤ sMax) :
    ∃ r : ℝ, 0 < r ∧
      ∀ s ∈ Set.Icc sMin sMax, ∀ X : Points 7,
        dist X optSeven < r → ∀ M : ℝ, codeM ≤ M → M < 1 →
        capMin (softExp s) M X →
          ⟪X 0, X 1⟫ = M ∧ ⟪X 0, X 3⟫ = M ∧ ⟪X 0, X 5⟫ = M ∧
          ⟪X 1, X 2⟫ = M ∧ ⟪X 2, X 3⟫ = M ∧ ⟪X 3, X 4⟫ = M ∧
          ⟪X 4, X 5⟫ = M ∧ ⟪X 5, X 6⟫ = M ∧ ⟪X 1, X 6⟫ = M := by
  obtain ⟨aFun, bFun, haCont, hbCont, a0, a1, b0, b1, ha0, ha01, hb0, hb01, hbounds⟩ :=
    multipliers_compact hM521 hsMin hle
  have ha1pos : 0 < a1 := lt_of_lt_of_le ha0 ha01
  have hb1pos : 0 < b1 := lt_of_lt_of_le hb0 hb01
  obtain ⟨m1, m2, bq1, bq2, -⟩ := num_facts
  have hm2 : 0 < 1 - codeM ^ 2 := by nlinarith
  have hk : 0 < kN := by unfold kN; positivity
  have hl : 0 < lN := by unfold lN; positivity
  have hq_lt : bq - 3 * bq * codeM ^ 2 - 2 * codeM ^ 2 < 1 := by nlinarith
  have hq_pos : 0 < bq - 3 * bq * codeM ^ 2 - 2 * codeM ^ 2 := by nlinarith
  -- parameters for the two witness fields
  let epsN : ℝ := a0 * (1 - codeM ^ 2) * kN / (2 * b1 * lN + a0 * (1 - codeM ^ 2))
  let epsC : ℝ := min 1 (b0 / (a1 + 1))
  have hdenN : 0 < 2 * b1 * lN + a0 * (1 - codeM ^ 2) := by positivity
  have hA0 : 0 < a0 * (1 - codeM ^ 2) := mul_pos ha0 hm2
  have hepsN_pos : 0 < epsN := by
    dsimp [epsN]
    exact div_pos (mul_pos hA0 hk) hdenN
  have hepsN_lt : epsN < kN := by
    dsimp [epsN]
    rw [div_lt_iff₀ hdenN]
    nlinarith [mul_pos hA0 hk, mul_pos (mul_pos hb1pos hl) hk, mul_pos hA0 hk]
  have hepsN_ineq : 2 * b1 * epsN * lN < a0 * (1 - codeM ^ 2) * kN := by
    dsimp [epsN]
    rw [show 2 * b1 * (a0 * (1 - codeM ^ 2) * kN / (2 * b1 * lN + a0 * (1 - codeM ^ 2))) * lN
        = (2 * b1 * lN) * (a0 * (1 - codeM ^ 2) * kN) /
            (2 * b1 * lN + a0 * (1 - codeM ^ 2)) by
          field_simp]
    rw [div_lt_iff₀ hdenN]
    nlinarith [mul_pos hA0 hk, mul_pos hA0 hk]
  have hepsC_pos : 0 < epsC := by
    dsimp [epsC]
    exact lt_min one_pos (div_pos hb0 (by linarith))
  have hepsC_le : epsC ≤ 1 := by
    dsimp [epsC]
    exact min_le_left _ _
  have hepsC_ineq : 3 * a1 * epsC * (bq - 3 * bq * codeM ^ 2 - 2 * codeM ^ 2) < 8 * b0 := by
    have hle1 : epsC ≤ b0 / (a1 + 1) := min_le_right _ _
    have h1 : 3 * a1 * epsC * (bq - 3 * bq * codeM ^ 2 - 2 * codeM ^ 2) ≤
        3 * a1 * (b0 / (a1 + 1)) * (bq - 3 * bq * codeM ^ 2 - 2 * codeM ^ 2) := by
      have hp : 0 ≤ 3 * a1 * (bq - 3 * bq * codeM ^ 2 - 2 * codeM ^ 2) := by positivity
      have := mul_le_mul_of_nonneg_left hle1 hp
      linarith
    have h2 : 3 * a1 * (b0 / (a1 + 1)) * (bq - 3 * bq * codeM ^ 2 - 2 * codeM ^ 2) <
        3 * b0 := by
      have hposden : 0 < a1 + 1 := by linarith
      have hfrac : a1 / (a1 + 1) < 1 := by
        rw [div_lt_one hposden]
        linarith
      have hb0pos : 0 < b0 := hb0
      have : 3 * a1 * (b0 / (a1 + 1)) * (bq - 3 * bq * codeM ^ 2 - 2 * codeM ^ 2) =
          3 * (a1 / (a1 + 1)) * b0 * (bq - 3 * bq * codeM ^ 2 - 2 * codeM ^ 2) := by
        field_simp [hposden.ne']
      rw [this]
      have h3 : (a1 / (a1 + 1)) * (bq - 3 * bq * codeM ^ 2 - 2 * codeM ^ 2) < 1 := by
        nlinarith
      nlinarith
    linarith
  -- positivity at optSeven for every s in the compact interval
  have hpt : ∀ s ∈ Set.Icc sMin sMax,
      firstVar (softExp s) optSeven (wN epsN optSeven) < 0 ∧
      firstVar (softExp s) optSeven (wC epsC optSeven) < 0 := by
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le hsMin hs.1
    have hne : s ≠ 0 := hspos.ne'
    obtain ⟨ha, ha_le, ha_ge, hb, hb_le, hb_ge, hforce⟩ := hbounds s hs
    have hnN : northSum optSeven testV1 = 3 * (1 - codeM ^ 2) * kN := northSum_testV1
    have hforceAB := hforce
    have h1 := firstVar_O hforceAB (wN epsN optSeven)
      (wN_tangent epsN optSeven_norm)
    have hNvals := wN_O (ε := epsN) hepsN_pos hepsN_lt
    rw [hNvals.2.2.1, hNvals.2.2.2] at h1
    have hNneg : firstVar (softExp s) optSeven (wN epsN optSeven) < 0 := by
      have hb_le' : bFun s ≤ b1 := hb_le
      have ha_ge' : a0 ≤ aFun s := ha_ge
      have : 3 * (aFun s * (1 - codeM ^ 2) * (kN + epsN)) ≥
          3 * (a0 * (1 - codeM ^ 2) * (kN + epsN)) := by
        gcongr
      have : 6 * epsN * lN * bFun s ≤ 6 * epsN * lN * b1 := by
        gcongr
      rw [h1]
      have htest : 6 * epsN * lN * b1 = 3 * (2 * b1 * epsN * lN) := by ring
      have hineq : 2 * b1 * epsN * lN < a0 * (1 - codeM ^ 2) * kN := hepsN_ineq
      nlinarith [mul_pos ha0 hm2, hepsN_pos, ha0, hm2]
    have h2 := firstVar_O hforceAB (wC epsC optSeven)
      (wC_tangent epsC optSeven_norm)
    have hCvals := wC_O (ε := epsC) hepsC_pos hepsC_le
    rw [hCvals.2.2.1] at h2
    have hCneg : firstVar (softExp s) optSeven (wC epsC optSeven) < 0 := by
      have ha_le' : aFun s ≤ a1 := ha_le
      have hb_ge' : b0 ≤ bFun s := hb_ge
      rw [h2]
      have hAineq : aFun s * (-(3 * epsC * (bq - 3 * bq * codeM ^ 2 - 2 * codeM ^ 2))) ≥
          -(3 * a1 * epsC * (bq - 3 * bq * codeM ^ 2 - 2 * codeM ^ 2)) := by
        have hcoef : 0 ≤ 3 * epsC * (bq - 3 * bq * codeM ^ 2 - 2 * codeM ^ 2) :=
          mul_nonneg (by positivity) (le_of_lt hq_pos)
        have hdiff : 0 ≤ a1 - aFun s := sub_nonneg.mpr ha_le'
        nlinarith [mul_nonneg hdiff hcoef]
      have hBineq : bFun s * crossSum optSeven (wC epsC optSeven) ≥ 8 * b0 := by
        have hc8 : 8 < crossSum optSeven (wC epsC optSeven) := hCvals.2.2.2
        have hcs0 : 0 ≤ crossSum optSeven (wC epsC optSeven) := by linarith
        have hmul := mul_le_mul (le_of_lt hc8) hb_ge' (le_of_lt hb0) hcs0
        nlinarith [hmul]
      nlinarith [hepsC_ineq, hAineq, hBineq]
    exact ⟨hNneg, hCneg⟩
  -- uniform neighbourhood in X, compactness in s
  have hevFirst : ∀ᶠ X in 𝓝 optSeven, ∀ s ∈ Set.Icc sMin sMax,
      firstVar (softExp s) X (wN epsN X) < 0 ∧
      firstVar (softExp s) X (wC epsC X) < 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s0 hs0
    have hs0pos : 0 < s0 := lt_of_lt_of_le hsMin hs0.1
    have hNe : ContinuousAt (fun z : Points 7 × ℝ => pFirst z.2 z.1 (wN epsN z.1))
        (optSeven, s0) := (continuous_pFirst_wN epsN).continuousAt
    have hCe : ContinuousAt (fun z : Points 7 × ℝ => pFirst z.2 z.1 (wC epsC z.1))
        (optSeven, s0) := (continuous_pFirst_wC epsC).continuousAt
    have hN0 : pFirst s0 optSeven (wN epsN optSeven) < 0 := by
      rw [pFirst_eq_firstVar hs0pos.ne']
      exact (hpt s0 hs0).1
    have hC0 : pFirst s0 optSeven (wC epsC optSeven) < 0 := by
      rw [pFirst_eq_firstVar hs0pos.ne']
      exact (hpt s0 hs0).2
    have hev1 := hNe.eventually_lt continuousAt_const hN0
    have hev2 := hCe.eventually_lt continuousAt_const hC0
    have hne : ∀ᶠ z : Points 7 × ℝ in 𝓝 (optSeven, s0), z.2 ≠ 0 := by
      have hsnd : ContinuousAt (fun z : Points 7 × ℝ => z.2) (optSeven, s0) := continuous_snd.continuousAt
      exact hsnd.eventually_ne hs0pos.ne'
    filter_upwards [hev1, hev2, hne] with z hz1 hz2 hz0
    exact ⟨by rw [← pFirst_eq_firstVar hz0]; exact hz1, by rw [← pFirst_eq_firstVar hz0]; exact hz2⟩
  -- uniform edge inequalities
  have hNedge : ∀ᶠ X in 𝓝 optSeven,
      ∀ i j, i < j → isC i j → (i, j) ≠ (0, 1) →
        edgeD X (wN epsN X) i j < 0 := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro j
    by_cases h : i < j ∧ isC i j ∧ (i, j) ≠ (0, 1)
    · filter_upwards [((cont_edgeD_wN epsN i j).continuousAt).eventually_lt
        continuousAt_const ((wN_O (ε := epsN) hepsN_pos hepsN_lt).2.1 i j h.1 h.2.1 h.2.2)]
        with X hX
      intro _ _ _
      exact hX
    · exact Filter.Eventually.of_forall fun X h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  have hCedge : ∀ᶠ X in 𝓝 optSeven,
      ∀ i j, i < j → isC i j → (i, j) ≠ (1, 2) →
        edgeD X (wC epsC X) i j < 0 := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro j
    by_cases h : i < j ∧ isC i j ∧ (i, j) ≠ (1, 2)
    · filter_upwards [((cont_edgeD_wC epsC i j).continuousAt).eventually_lt
        continuousAt_const ((wC_O (ε := epsC) hepsC_pos hepsC_le).2.1 i j h.1 h.2.1 h.2.2)]
        with X hX
      intro _ _ _
      exact hX
    · exact Filter.Eventually.of_forall fun X h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (hevFirst.and (hNedge.and (hCedge.and near_noncontact)))
  refine ⟨r, hr, ?_⟩
  intro s hs X hX M hM hM1 hcap
  obtain ⟨hfirst, hNedgeX, hCedgeX, hnon⟩ := hball hX
  have hspos : 0 < s := lt_of_lt_of_le hsMin hs.1
  have hbase01 : ⟪X 0, X 1⟫ = M := by
    refine witness_eq hspos (by decide) hM hM1 hcap (wN_tangent epsN hcap.1.2)
      (fun i j hij hC => hnon i j hij hC)
      (fun i j hij hC hne => hNedgeX i j hij hC hne)
      (hfirst s hs).1
  have hbase12 : ⟪X 1, X 2⟫ = M := by
    refine witness_eq hspos (by decide) hM hM1 hcap (wC_tangent epsC hcap.1.2)
      (fun i j hij hC => hnon i j hij hC)
      (fun i j hij hC hne => hCedgeX i j hij hC hne)
      (hfirst s hs).2
  -- propagate to all nine contacts by the dihedral relabellings
  set Qr := turnO (2 * Real.pi / 3) 1 sign_one
  set Qf := turnO 0 (-1) sign_neg_one
  have dr : ∀ Y : Points 7, dist (rel Qr rotP Y) optSeven = dist Y optSeven :=
    rel_dist rotP_bij rotO_O
  have df : ∀ Y : Points 7, dist (rel Qf refP Y) optSeven = dist Y optSeven :=
    rel_dist refP_bij refO_O
  have cr : ∀ Y : Points 7, capMin (softExp s) M Y → capMin (softExp s) M (rel Qr rotP Y) :=
    fun Y hY => rel_capMin rotP_bij hY
  have cf : ∀ Y : Points 7, capMin (softExp s) M Y → capMin (softExp s) M (rel Qf refP Y) :=
    fun Y hY => rel_capMin refP_bij hY
  set X1 := rel Qr rotP X
  set X2 := rel Qr rotP X1
  set X3 := rel Qf refP X
  set X4 := rel Qr rotP X3
  set X5 := rel Qr rotP X4
  have hball' : ∀ Y : Points 7, dist Y optSeven < r → ∀ N : ℝ, codeM ≤ N → N < 1 →
      capMin (softExp s) N Y → ⟪Y 0, Y 1⟫ = N ∧ ⟪Y 1, Y 2⟫ = N := fun Y hY N hN0 hN1 hCap => by
    obtain ⟨hf, hne, hce, hnc⟩ := hball hY
    exact ⟨by
      refine witness_eq hspos (by decide) hN0 hN1 hCap (wN_tangent epsN hCap.1.2)
        (fun i j hij hC => hnc i j hij hC)
        (fun i j hij hC hne' => hne i j hij hC hne') (hf s hs).1,
      by
      refine witness_eq hspos (by decide) hN0 hN1 hCap (wC_tangent epsC hCap.1.2)
        (fun i j hij hC => hnc i j hij hC)
        (fun i j hij hC hne' => hce i j hij hC hne') (hf s hs).2⟩
  have e0 := hball' X (by simpa using hX) M hM hM1 hcap
  have e1 := hball' X1 (by rw [dr]; exact hX) M hM hM1 (cr X hcap)
  have e2 := hball' X2 (by rw [dr, dr]; exact hX) M hM hM1 (cr _ (cr X hcap))
  have e3 := hball' X3 (by rw [df]; exact hX) M hM hM1 (cf X hcap)
  have e4 := hball' X4 (by rw [dr, df]; exact hX) M hM hM1 (cr _ (cf X hcap))
  have e5 := hball' X5 (by rw [dr, dr, df]; exact hX) M hM hM1
    (cr _ (cr _ (cf X hcap)))
  simp only [X1, X2, X3, X4, X5, rel_inner] at e1 e2 e3 e4 e5
  simp only [rotP, refP, Matrix.cons_val] at e1 e2 e3 e4 e5
  refine ⟨e0.1, e1.1, e2.1, e0.2, ?_, e1.2, ?_, e2.2, e3.2⟩
  · rw [real_inner_comm]; exact e5.2
  · rw [real_inner_comm]; exact e4.2

/-! ## Uniform M522 localization on a compact positive exponent interval -/

theorem uniform_capMin_localization (hM518 : M518) (hM520 : M520) (hM521 : M521)
    {sMin sMax : ℝ} (hsMin : 0 < sMin) (hle : sMin ≤ sMax) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Set.Icc sMin sMax,
        ∀ X : Points 7, capMin (softExp s) (codeM + δ) X →
          ∃ z : Vec 3, (∑ i, z i) = 0 ∧ ‖z‖ ≤ C * δ ∧
            shape X = shape (gapPoints (codeM + δ) z) := by
  obtain ⟨C, hC, hloc⟩ := localize hM518 hM520
  obtain ⟨r1, hr1, heq⟩ := uniform_all_eq hM521 hsMin hle
  obtain ⟨K, hK0, ρ, hρ, hlip⟩ := lip_ang
  obtain ⟨r2, hr2, hor⟩ := Metric.eventually_nhds_iff.mp near_orient
  refine ⟨2 * (K * (1 + 2 * C)) + 1, by positivity, ?_⟩
  filter_upwards [hloc, self_mem_nhdsWithin, ev_mul_lt C hr1, ev_mul_lt C hr2,
    ev_mul_lt 1 hρ, ev_mul_lt (2 * C) hρ, ev_mul_lt 1 (by norm_num : (0 : ℝ) < 1 / 2),
    ev_mul_lt (K * (1 + 2 * C)) (by positivity : 0 < Real.pi / 12)]
    with δ hl hδ d1 d2 d3 d4 d5 d6
  intro s hs X hcap
  obtain ⟨Q, σ, hQ⟩ := hl X hcap.1 hcap.2.1
  have hsh : shape (fun i => Q (X (σ i))) = shape X := shape_of_pts Q σ fun i => rfl
  have hcapY : capMin (softExp s) (codeM + δ) (fun i => Q (X (σ i))) :=
    capMin_shape hcap hsh.symm
  obtain ⟨z, hz, hzn, hzs⟩ :=
    step522 (heq s hs) hlip hor hK0 hC hδ d1 d2 d3 d4 d5 d6 hcapY hQ
  exact ⟨z, hz, hzn, hsh.symm.trans hzs⟩

end Sphere.Proofs.M528Work.M522
