import SphereWork.M528.M2WindowBase
import SphereWork.M528.M529reuse.Numeric.M523.Tree
import SphereWork.M528.M529reuse.Numeric.M524Proof
import SphereTasks.Part5
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Uniform signs and multiplier bounds on the moving critical window

We collect the concrete numerical estimates needed on the window
`s = sevenThreshold + ρ δ`, `M = codeM + δ` with `ρ ∈ [ρL, ρU]` near
`sevenRho0`: the derivative `sevenAs` and cubic coefficient `sevenCoef 3`
are controlled uniformly, and the plus vertex-curve first variation is
strictly negative uniformly on the window.
-/

set_option maxHeartbeats 1600000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.Finish

open Sphere Sphere.Tasks
open Sphere.Proofs.M528Work
open Sphere.Work.M523
open Sphere.Work.M524

/-- Explicit lower bound for `sevenL`. -/
lemma sevenL_gt_nine : (9 : ℝ) < sevenL := by
  have hM : InIV (Sphere.Work.M524.boxM) codeM := by
    have h := Sphere.Work.M524.codeM_isRoot
    unfold isCodeRoot at h
    rw [show (0.21013831273060308 : ℝ) =
        ((21013831273060308 : ℤ) : ℝ) / ((100000000000000000 : ℕ) : ℝ) by norm_num,
      show (0.21013831273060309 : ℝ) =
        ((21013831273060309 : ℤ) : ℝ) / ((100000000000000000 : ℕ) : ℝ) by norm_num] at h
    unfold Sphere.Work.M524.boxM Sphere.Work.M524.cover
    exact Sphere.Work.M523.inIV_bounds (by decide : 0 < (100000000000000000:ℕ)) h.1.le h.2.1.le
  have hS : InIV (ivRat 1 1) (1 : ℝ) := by
    simpa using Sphere.Work.M523.inIV_ivRat (p := 1) (q := 1) (by norm_num)
  have hgood : Expr.good lE Sphere.Work.M524.boxM (ivRat 1 1) = true := by
    decide +kernel
  obtain ⟨_, _, hLv, _⟩ := Expr.sound lE hM hS hgood
  rw [Sphere.Work.M524.lE_eq] at hLv
  have hgtZ : (9 * S_val : ℤ) < (Expr.value lE Sphere.Work.M524.boxM (ivRat 1 1)).1 := by
    decide +kernel
  have hgt : (9 : ℝ) * (S_nat : ℝ) <
      ((Expr.value lE Sphere.Work.M524.boxM (ivRat 1 1)).1 : ℝ) := by
    have h1 : ((9 * S_val : ℤ) : ℝ) <
        ((Expr.value lE Sphere.Work.M524.boxM (ivRat 1 1)).1 : ℝ) := by
      exact_mod_cast hgtZ
    simpa [S_val_eq] using h1
  have hstep : (9 : ℝ) * (S_nat : ℝ) < (S_nat : ℝ) * sevenL := by
    exact lt_of_lt_of_le hgt hLv.1
  exact (mul_lt_mul_iff_left₀ S_posR).mp (by simpa [mul_comm] using hstep)

/-- The cubic coefficient at the critical exponent is bounded below. -/
lemma five_lt_sevenCoef3 (h523 : M523) :
    (5 : ℝ) < sevenCoef 3 sevenThreshold codeM := by
  let h517 : M517 := Sphere.Proofs.M529Work.Numeric.M517_proved
  have hf := Sphere.Work.M523.isCodeRoot_facts h517
  have hm0 : 0 < codeM := by linarith [hf.1]
  have hm1 : codeM < 1 / 2 := by linarith [hf.2.1]
  have hs7pos : 0 < sevenThreshold := by linarith [h523.1]
  have hs7lo : (3.6015637 : ℝ) ≤ sevenThreshold := by linarith [h523.1]
  have hs7hi : sevenThreshold ≤ 3.6015639 := by linarith [h523.2.1]
  have hcoef := (Sphere.Work.M523.sevenCoef_eq codeM hm0 hm1 hf.2.2
    sevenThreshold hs7pos.ne').2
  have hC2 : Sphere.Work.M523.C2formula codeM sevenThreshold = 0 := by
    rw [← (Sphere.Work.M523.sevenCoef_eq codeM hm0 hm1 hf.2.2 sevenThreshold hs7pos.ne').1]
    exact sevenCoef_two_threshold_zero h523
  have hd32 := Sphere.Work.M523.D32formula_eq_mul_D32norm codeM sevenThreshold
  have hd32eq : Sphere.Work.M523.C3formula codeM sevenThreshold =
      Real.exp (Sphere.Work.M523.g0_0 codeM * sevenThreshold) *
        Sphere.Work.M523.D32norm codeM sevenThreshold := by
    linarith
  rw [hcoef, hd32eq]
  have hdlow : (5 : ℝ) ≤ Sphere.Work.M523.D32norm codeM sevenThreshold :=
    Sphere.Work.M523.five_le_d32norm_on_win h517 hs7lo hs7hi
  have hexp_ge : (1 : ℝ) < Real.exp (Sphere.Work.M523.g0_0 codeM * sevenThreshold) := by
    have hg : Sphere.Work.M523.g0_0 codeM = codeM := by
      unfold Sphere.Work.M523.g0_0; ring
    have hxpos : 0 < codeM * sevenThreshold := mul_pos hm0 hs7pos
    rw [hg]
    exact lt_of_lt_of_le (by linarith) (Real.add_one_le_exp (codeM * sevenThreshold))
  nlinarith [hdlow, hexp_ge]

/-- The two numerical bounds imply the sign needed for the plus vertex curve. -/
lemma two_sevenAs_lt_sevenL_B0 (h523 : M523) :
    2 * sevenAs < sevenL * sevenCoef 3 sevenThreshold codeM := by
  let h517 : M517 := Sphere.Proofs.M529Work.Numeric.M517_proved
  have hf := Sphere.Work.M523.isCodeRoot_facts h517
  have hm0 : 0 < codeM := by linarith [hf.1]
  have hm1 : codeM < 1 / 2 := by linarith [hf.2.1]
  have hs7pos : 0 < sevenThreshold := by linarith [h523.1]
  have hs7lo : (3.6015637 : ℝ) ≤ sevenThreshold := by linarith [h523.1]
  have hs7hi : sevenThreshold ≤ 3.6015639 := by linarith [h523.2.1]
  -- expression for sevenAs
  have hC2zero : Sphere.Work.M523.C2norm codeM sevenThreshold = 0 := by
    have heq := Sphere.Work.M523.C2formula_eq_mul_C2norm codeM sevenThreshold
    have hC2 : Sphere.Work.M523.C2formula codeM sevenThreshold = 0 := by
      rw [← (Sphere.Work.M523.sevenCoef_eq codeM hm0 hm1 hf.2.2 sevenThreshold hs7pos.ne').1]
      exact sevenCoef_two_threshold_zero h523
    rw [hC2] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left (Real.exp_pos _).ne'
  have hsevenAs_eq : sevenAs =
      Real.exp (codeM * sevenThreshold) *
        Sphere.Work.M523.C2normDeriv codeM sevenThreshold := by
    have hs := sevenThreshold_ne_zero h523
    have hg0 : Sphere.Work.M523.g0_0 codeM = codeM := by
      unfold Sphere.Work.M523.g0_0; ring
    -- derivative of the normalized formula
    have hd : HasDerivAt (fun s : ℝ =>
        Real.exp (codeM * s) *
          Sphere.Work.M523.C2norm codeM s)
        (Real.exp (codeM * sevenThreshold) *
          Sphere.Work.M523.C2normDeriv codeM sevenThreshold) sevenThreshold := by
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (codeM * s))
          (codeM * Real.exp (codeM * sevenThreshold)) sevenThreshold := by
        simpa [mul_comm] using ((hasDerivAt_id sevenThreshold).const_mul codeM).exp
      have hprod := hexp.fun_mul (Sphere.Work.M523.hasDerivAt_C2norm codeM sevenThreshold)
      refine hprod.congr_deriv ?_
      rw [hC2zero]; ring
    have hev : (fun s : ℝ => sevenCoef 2 s codeM) =ᶠ[𝓝 sevenThreshold]
        (fun s : ℝ => Real.exp (codeM * s) *
          Sphere.Work.M523.C2norm codeM s) := by
      filter_upwards [Ioi_mem_nhds hs7pos] with s hs
      rw [(Sphere.Work.M523.sevenCoef_eq codeM hm0 hm1 hf.2.2 s hs.ne').1,
        Sphere.Work.M523.C2formula_eq_mul_C2norm, hg0]
    have hd' := hd.congr_of_eventuallyEq hev
    have hderiv := hd'.deriv
    unfold sevenAs
    exact hderiv
  -- bound C2normDeriv ≤ 0.9
  have hderiv_le : Sphere.Work.M523.C2normDeriv codeM sevenThreshold ≤ 9 / 10 :=
    Sphere.Work.M523.c2normDeriv_le_nine_tenths h517 hs7lo hs7hi
  have hderiv_pos : 0 ≤ Sphere.Work.M523.C2normDeriv codeM sevenThreshold :=
    le_of_lt (Sphere.Work.M523.c2normDeriv_pos_on_win h517 hs7lo hs7hi)
  -- bound exp(codeM * sevenThreshold) ≤ 3
  have hprod_lt : codeM * sevenThreshold < 1 := by
    have h1 : codeM < 0.21013831273060309 := by linarith [hf.2.1]
    have h2 : sevenThreshold < 3.6015639 := h523.2.1
    nlinarith [hm0, hs7pos]
  have hexp_le : Real.exp (codeM * sevenThreshold) ≤ 3 := by
    have := Real.exp_lt_exp.mpr hprod_lt
    exact le_of_lt (lt_trans this Real.exp_one_lt_three)
  have hA_le : sevenAs ≤ 3 * (9 / 10) := by
    rw [hsevenAs_eq]
    have h1 := mul_le_mul hexp_le hderiv_le hderiv_pos (by norm_num : (0:ℝ) ≤ 3)
    simpa [mul_comm, mul_left_comm, mul_assoc] using h1
  have hA_lt : sevenAs < 3 := by nlinarith [hA_le]
  have hB_gt : (5 : ℝ) < sevenCoef 3 sevenThreshold codeM := five_lt_sevenCoef3 h523
  have hL_gt : (9 : ℝ) < sevenL := sevenL_gt_nine
  nlinarith [hA_lt, hB_gt, hL_gt]

end Sphere.Proofs.M528Work.Finish
