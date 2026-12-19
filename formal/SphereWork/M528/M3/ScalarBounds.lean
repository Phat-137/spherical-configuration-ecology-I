import SphereWork.M528.M529reuse.Numeric.M517
import SphereWork.M528.M529reuse.Numeric.M523.Series
import SphereWork.M528.M529reuse.Numeric.M523.Tree
import SphereWork.M528.M2CriticalWindow
import SphereWork.M528.M527.LowerSlopes

/-!
# Explicit scalar bounds for the critical window

Using the explicit algebraic formulas for `sevenCoef 2` and `sevenCoef 3`
and the verified interval estimates in `M529reuse/Numeric/M523/Tree.lean`,
we prove `2 * sevenAs < sevenL * sevenCoef 3 sevenThreshold codeM` and the
positivity of `sevenK + ρ * sevenAs` at both window endpoints.
-/

noncomputable section
open scoped BigOperators Topology
open Filter Set

namespace Sphere.Proofs.M528Work.M3

open Sphere Sphere.Tasks Sphere.Work.M523 Sphere.Proofs.M527Work

set_option maxHeartbeats 1600000

lemma codeM_facts :
    (21013831273060308 / 100000000000000000 : ℝ) < codeM ∧
      codeM < (21013831273060309 / 100000000000000000 : ℝ) ∧
      3 * codeM ^ 3 - 9 * codeM ^ 2 - 3 * codeM + 1 = 0 :=
  isCodeRoot_facts Sphere.Proofs.M529Work.Numeric.M517_proved

lemma codeM_pos' : 0 < codeM := by
  have h := codeM_facts.1
  norm_num at h
  linarith

lemma codeM_quarter' : codeM < 1 / 4 := by
  have h := codeM_facts.2.1
  norm_num at h
  linarith

lemma codeM_lt_half : codeM < 1 / 2 := by
  have h := codeM_facts.2.1
  norm_num at h
  linarith

lemma sevenCoef2_eq_C2formula (s : ℝ) (hs : s ≠ 0) :
    sevenCoef 2 s codeM = C2formula codeM s := by
  have h := sevenCoef_eq codeM codeM_pos' codeM_lt_half codeM_facts.2.2 s hs
  exact h.1

lemma sevenCoef3_eq_C3formula (s : ℝ) (hs : s ≠ 0) :
    sevenCoef 3 s codeM = C3formula codeM s := by
  have h := sevenCoef_eq codeM codeM_pos' codeM_lt_half codeM_facts.2.2 s hs
  exact h.2

lemma sevenThreshold_bounds (h523 : M523) :
    3.6015637 < sevenThreshold ∧ sevenThreshold < 3.6015639 :=
  ⟨h523.1, h523.2.1⟩

lemma sevenThreshold_pos' (h523 : M523) : 0 < sevenThreshold := by
  linarith [sevenThreshold_bounds h523]

/-- Fourth-order Taylor upper bound for `Real.exp` on `[0,1]`. -/
lemma exp_le_poly4 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + 5 / 96 := by
  have h := Real.exp_bound (x := x) (by rw [abs_le]; constructor <;> linarith)
    (n := 4) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 4, x ^ m / (m.factorial : ℝ)) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h
  have hxabs : |x| ≤ 1 := by rw [abs_le]; exact ⟨by linarith, hx1⟩
  have hrem : |x| ^ 4 * ((4 : ℕ).succ / ((4 : ℕ).factorial * (4 : ℕ)) : ℝ) ≤ 5 / 96 := by
    have hc : ((4 : ℕ).succ / ((4 : ℕ).factorial * (4 : ℕ)) : ℝ) = 5 / 96 := by
      norm_num [Nat.factorial]
    rw [hc]
    exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (abs_nonneg x) hxabs)
  have h2 := abs_le.mp (h.trans hrem)
  linarith [h2.2]

/-- The exponential factor at the critical point lies in `[7/4, 23/10]`. -/
lemma exp_crit_bounds (h523 : M523) :
    (2 : ℝ) ≤ Real.exp (g0_0 codeM * sevenThreshold) ∧
      Real.exp (g0_0 codeM * sevenThreshold) ≤ 23 / 10 := by
  have hm := codeM_facts
  have hs := sevenThreshold_bounds h523
  have hm0 : (21013831273060308 / 100000000000000000 : ℝ) ≤ codeM := le_of_lt hm.1
  have hm1 : codeM ≤ (21013831273060309 / 100000000000000000 : ℝ) := le_of_lt hm.2.1
  have hs0 : (3.6015637 : ℝ) ≤ sevenThreshold := le_of_lt hs.1
  have hs1 : sevenThreshold ≤ (3.6015639 : ℝ) := le_of_lt hs.2
  have hg0 : g0_0 codeM = codeM := by simp [g0_0]
  have hxlo : (3 / 4 : ℝ) ≤ codeM * sevenThreshold := by
    have := mul_le_mul hm0 hs0 (by norm_num) (by positivity)
    norm_num at this
    linarith
  have hxhi : codeM * sevenThreshold ≤ (4 / 5 : ℝ) := by
    have := mul_le_mul hm1 hs1 (by positivity) (by positivity)
    norm_num at this
    linarith
  rw [hg0]
  constructor
  · have hq := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ codeM * sevenThreshold)
    nlinarith
  · have h := exp_le_poly4 (x := codeM * sevenThreshold) (by linarith) (by linarith)
    have hsq : (codeM * sevenThreshold) ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by linarith) hxhi 2; simpa using this
    have hcube : (codeM * sevenThreshold) ^ 3 ≤ (4 / 5 : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by linarith) hxhi 3; simpa using this
    nlinarith

/-- Derivative of `C2formula` expressed through `C2normDeriv`. -/
lemma sevenAs_eq_exp_mul_c2normDeriv (h523 : M523) :
    sevenAs = Real.exp (g0_0 codeM * sevenThreshold) * C2normDeriv codeM sevenThreshold := by
  have hs7 : sevenThreshold ≠ 0 := (sevenThreshold_pos' h523).ne'
  have hc2zero : sevenCoef 2 sevenThreshold codeM = 0 :=
    sevenCoef_two_threshold_zero h523
  have hC2formula : C2formula codeM sevenThreshold = 0 := by
    rw [← sevenCoef2_eq_C2formula sevenThreshold hs7]; exact hc2zero
  have hC2norm : C2norm codeM sevenThreshold = 0 := by
    have h := C2formula_eq_mul_C2norm codeM sevenThreshold
    rw [hC2formula] at h
    have hexp : Real.exp (g0_0 codeM * sevenThreshold) ≠ 0 := (Real.exp_pos _).ne'
    exact (mul_eq_zero.mp h.symm).resolve_left hexp
  have hder : HasDerivAt (fun s : ℝ => C2formula codeM s)
      (Real.exp (g0_0 codeM * sevenThreshold) *
        (g0_0 codeM * C2norm codeM sevenThreshold + C2normDeriv codeM sevenThreshold))
      sevenThreshold := by
    have hfun : (fun s : ℝ => C2formula codeM s) =
        fun s => Real.exp (g0_0 codeM * s) * C2norm codeM s := by
      funext s; exact C2formula_eq_mul_C2norm codeM s
    rw [hfun]
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (g0_0 codeM * s))
        (Real.exp (g0_0 codeM * sevenThreshold) * g0_0 codeM) sevenThreshold := by
      have h := (((hasDerivAt_id sevenThreshold).const_mul (g0_0 codeM)).exp)
      simpa [mul_comm] using h
    have h2 := hasDerivAt_C2norm codeM sevenThreshold
    convert h1.mul h2 using 1
    ring
  have heq : (fun s : ℝ => sevenCoef 2 s codeM) =ᶠ[𝓝 sevenThreshold]
      (fun s : ℝ => C2formula codeM s) := by
    filter_upwards [isOpen_ne.mem_nhds hs7] with s hs
    exact sevenCoef2_eq_C2formula s hs
  rw [sevenAs, heq.deriv_eq, hder.deriv, hC2norm]
  ring

/-- The explicit bound `|sevenAs| ≤ 21/10`. -/
lemma sevenAs_abs_le (h523 : M523) : |sevenAs| ≤ 21 / 10 := by
  rw [sevenAs_eq_exp_mul_c2normDeriv h523]
  have hexp := exp_crit_bounds h523
  have hlo := sevenThreshold_bounds h523
  have hpos := Sphere.Work.M523.c2normDeriv_pos_on_win
    Sphere.Proofs.M529Work.Numeric.M517_proved (le_of_lt hlo.1) (le_of_lt hlo.2)
  have hle := Sphere.Work.M523.c2normDeriv_le_nine_tenths
    Sphere.Proofs.M529Work.Numeric.M517_proved (le_of_lt hlo.1) (le_of_lt hlo.2)
  rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hpos.le)]
  nlinarith [hexp.1, hexp.2, hpos, hle]

/-- The explicit bound `9 ≤ sevenCoef 3 sevenThreshold codeM`. -/
lemma sevenCoef3_ge_nine (h523 : M523) : 9 ≤ sevenCoef 3 sevenThreshold codeM := by
  have hs7 : sevenThreshold ≠ 0 := (sevenThreshold_pos' h523).ne'
  have hc2zero : sevenCoef 2 sevenThreshold codeM = 0 :=
    sevenCoef_two_threshold_zero h523
  have hC2formula : C2formula codeM sevenThreshold = 0 := by
    rw [← sevenCoef2_eq_C2formula sevenThreshold hs7]; exact hc2zero
  have hform : sevenCoef 3 sevenThreshold codeM = C3formula codeM sevenThreshold :=
    sevenCoef3_eq_C3formula sevenThreshold hs7
  have hd32 := D32formula_eq_mul_D32norm codeM sevenThreshold
  rw [hC2formula, mul_zero, sub_zero] at hd32
  rw [hform, hd32]
  have hexp := exp_crit_bounds h523
  have hlo := sevenThreshold_bounds h523
  have hfive := Sphere.Work.M523.five_le_d32norm_on_win
    Sphere.Proofs.M529Work.Numeric.M517_proved (le_of_lt hlo.1) (le_of_lt hlo.2)
  nlinarith [hexp.1, hexp.2, hfive]

/-- `sevenL` is at least `1`. -/
lemma sevenL_ge_one : 1 ≤ sevenL := by
  have hm := codeM_facts
  have hpos := codeM_pos'
  have hq := codeM_quarter'
  have hm0 : (0.21 : ℝ) < codeM := by
    have := hm.1; norm_num at this; linarith
  have hm1 : codeM < (0.211 : ℝ) := by
    have := hm.2.1; norm_num at this; linarith
  have hm2lo : (0.0441 : ℝ) ≤ codeM ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.21) (le_of_lt hm0) 2
    norm_num at this; linarith
  have hm2hi : codeM ^ 2 ≤ (0.0446 : ℝ) := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ codeM) (le_of_lt hm1) 2
    norm_num at this; linarith
  have hm4lo : (0.0441 : ℝ) ^ 2 ≤ codeM ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.0441) hm2lo 2
    norm_num at this; linarith
  have hm4hi : codeM ^ 4 ≤ (0.0446 : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ codeM ^ 2) hm2hi 2
    norm_num at this; linarith
  have hden1 : 0 < 1 + 3 * codeM ^ 2 := by nlinarith
  have hden2 : 0 < (1 + 3 * codeM ^ 2) ^ 2 := by positivity
  have hm2lt : codeM ^ 2 < 1 := by nlinarith
  have hb_lo : (0.688 : ℝ) ≤ depth codeM := by
    rw [depth_formula, le_div_iff₀ hden1]
    nlinarith
  have hb_hi : depth codeM ≤ (0.689 : ℝ) := by
    rw [depth_formula, div_le_iff₀ hden1]
    nlinarith
  have hdm_lo : (-2.63 : ℝ) ≤ depthM codeM := by
    unfold depthM
    rw [le_div_iff₀ hden2]
    nlinarith
  have hdm_hi : depthM codeM ≤ (-2.61 : ℝ) := by
    unfold depthM
    rw [div_le_iff₀ hden2]
    nlinarith
  have hs3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs3lo : (1.732 : ℝ) ≤ Real.sqrt 3 := by nlinarith [hs3sq, Real.sqrt_nonneg 3]
  have hs3hi : Real.sqrt 3 ≤ 1.733 := by nlinarith [hs3sq, Real.sqrt_nonneg 3]
  have hda_lo : (-0.47 : ℝ) ≤ depthA codeM := by
    unfold depthA
    rw [show -8 * Real.sqrt 3 * codeM ^ 2 * (1 - codeM ^ 2) / (1 + 3 * codeM ^ 2) ^ 2
        = (-8 * (Real.sqrt 3) * codeM ^ 2 * (1 - codeM ^ 2)) / (1 + 3 * codeM ^ 2) ^ 2 by ring]
    rw [le_div_iff₀ hden2]
    nlinarith [hs3lo, hs3hi, hs3sq, hm2lo, hm2hi, hm4lo, hm4hi, hm2lt]
  have hda_hi : depthA codeM ≤ (-0.45 : ℝ) := by
    unfold depthA
    rw [show -8 * Real.sqrt 3 * codeM ^ 2 * (1 - codeM ^ 2) / (1 + 3 * codeM ^ 2) ^ 2
        = (-8 * (Real.sqrt 3) * codeM ^ 2 * (1 - codeM ^ 2)) / (1 + 3 * codeM ^ 2) ^ 2 by ring]
    rw [div_le_iff₀ hden2]
    nlinarith [hs3lo, hs3hi, hs3sq, hm2lo, hm2hi, hm4lo, hm4hi, hm2lt]
  have hr2lo : (0.525 : ℝ) ≤ radius0 codeM ^ 2 := by
    unfold radius0
    rw [Real.sq_sqrt (by nlinarith)]
    nlinarith [hb_lo, hb_hi]
  have hr2hi : radius0 codeM ^ 2 ≤ (0.528 : ℝ) := by
    unfold radius0
    rw [Real.sq_sqrt (by nlinarith)]
    nlinarith [hb_lo, hb_hi]
  have hDlo : (0.44 : ℝ) ≤ lowerD codeM := by
    unfold lowerD
    nlinarith [hr2lo, hr2hi, hb_lo, hb_hi, hda_lo, hda_hi, hs3lo, hs3hi]
  have hDhi : lowerD codeM ≤ (0.9 : ℝ) := by
    unfold lowerD
    nlinarith [hr2lo, hr2hi, hb_lo, hb_hi, hda_lo, hda_hi, hs3lo, hs3hi]
  have hid := sevenL_identity
  have hN : 6 ≤ 1 - 3 * depth codeM * depthM codeM := by
    nlinarith [hb_lo, hb_hi, hdm_lo, hdm_hi]
  have hDpos := lowerD_pos hpos hq
  have h1 : lowerD codeM * 1 ≤ lowerD codeM * sevenL := by
    rw [hid]
    linarith [hDhi, hN, hDpos]
  exact le_of_mul_le_mul_left (by simpa using h1) hDpos

/-- The key inequality `2 * sevenAs < sevenL * sevenCoef 3 sevenThreshold codeM`. -/
lemma two_sevenAs_lt_sevenL_B0 (h523 : M523) :
    2 * sevenAs < sevenL * sevenCoef 3 sevenThreshold codeM := by
  have has := sevenAs_abs_le h523
  have hB := sevenCoef3_ge_nine h523
  have hL := sevenL_ge_one
  have hAsle : sevenAs ≤ 21 / 10 := (abs_le.mp has).2
  have hBpos : 0 < sevenCoef 3 sevenThreshold codeM := by linarith
  nlinarith [hAsle, hB, hL, hBpos]

/-- At the left endpoint `ρ₀ - 1` of the critical window,
`sevenK + ρ·sevenAs` is strictly positive. -/
lemma sevenK_add_rho0_sub_one_pos (h523 : M523) (h524 : M524) :
    0 < sevenK + (Sphere.Proofs.M528Work.sevenRho0 h523 h524 - 1) * sevenAs := by
  have hspec := Sphere.Proofs.M528Work.sevenRho0_spec h523 h524
  have hdef : sevenXi sevenThreshold = sevenK - sevenL * sevenCoef 3 sevenThreshold codeM := rfl
  rw [hdef] at hspec
  have hkey := two_sevenAs_lt_sevenL_B0 h523
  have haspos := sevenAs_pos h523
  have hB := sevenCoef3_ge_nine h523
  have hL := sevenL_ge_one
  nlinarith [hspec, hkey, haspos, hB, hL]

/-- At the right endpoint `ρ₀ + 1`, `sevenK + ρ·sevenAs` is positive. -/
lemma sevenK_add_rho0_add_one_pos (h523 : M523) (h524 : M524) :
    0 < sevenK + (Sphere.Proofs.M528Work.sevenRho0 h523 h524 + 1) * sevenAs := by
  have hspec := Sphere.Proofs.M528Work.sevenRho0_spec h523 h524
  have hdef : sevenXi sevenThreshold = sevenK - sevenL * sevenCoef 3 sevenThreshold codeM := rfl
  rw [hdef] at hspec
  have haspos := sevenAs_pos h523
  have hB := sevenCoef3_ge_nine h523
  have hL := sevenL_ge_one
  nlinarith [hspec, haspos, hB, hL]

end Sphere.Proofs.M528Work.M3
