import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped BigOperators

namespace Sphere.Proofs.M528Work.M1Compact

/-- Elementary lower bound for one active-penalty bracket. -/
lemma penalty_bracket_lower
    {c lam Kco H t : ℝ}
    (hc : 0 < c) (hH : 0 < H) (hlam : 0 < lam)
    (hK : 0 < Kco) (hHbig : 8 * Kco ≤ c * H)
    (habs : 2 * Kco * |t| ≤ lam / 2) :
    -max c (lam ^ 2 / c) / H ≤
      (c / H) * (Real.exp (H * t) - 1) - lam * t - 2 * Kco * t ^ 2 := by
  let C : ℝ := max c (lam ^ 2 / c)
  change -C / H ≤ (c / H) * (Real.exp (H * t) - 1) - lam * t - 2 * Kco * t ^ 2
  have hCgec : c ≤ C := le_max_left _ _
  have hCge_lam : lam ^ 2 / c ≤ C := le_max_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le hc hCgec
  have hboundC : -C / H ≤ -c / H := by
    have h := div_le_div_of_nonneg_right hCgec hH.le
    -- h : c / H ≤ C / H
    have h' : -(C / H) ≤ -(c / H) := neg_le_neg h
    simpa [neg_div] using h'
  by_cases ht : t ≤ 0
  · have habst : |t| = -t := abs_of_nonpos ht
    have hstep1 : -c / H ≤ (c / H) * (Real.exp (H * t) - 1) := by
      have hle : -1 ≤ Real.exp (H * t) - 1 := by
        have := (Real.exp_pos (H * t)).le
        linarith
      have hcH : 0 ≤ c / H := (div_pos hc hH).le
      have := mul_le_mul_of_nonneg_left hle hcH
      calc -c / H = (c / H) * (-1) := by ring
        _ ≤ (c / H) * (Real.exp (H * t) - 1) := this
    have hquad : 2 * Kco * t ^ 2 ≤ lam / 2 * |t| := by
      have ht2 : t ^ 2 = |t| ^ 2 := by rw [sq_abs]
      have := mul_le_mul_of_nonneg_right habs (abs_nonneg t)
      nlinarith [ht2]
    have hlin : 0 ≤ lam * |t| := mul_nonneg hlam.le (abs_nonneg t)
    have hrew : -lam * t = lam * |t| := by rw [habst]; ring
    have hhalf : 0 ≤ lam / 2 * |t| := mul_nonneg (by positivity) (abs_nonneg t)
    have hfinal : -c / H ≤
        (c / H) * (Real.exp (H * t) - 1) - lam * t - 2 * Kco * t ^ 2 := by
      nlinarith [hstep1, hquad, hlin, hrew, hhalf]
    exact le_trans hboundC hfinal
  · push Not at ht
    have ht0 : 0 ≤ t := ht.le
    have hqexp := Real.quadratic_le_exp_of_nonneg (x := H * t) (mul_nonneg hH.le ht0)
    have hstep : (c / H) * (Real.exp (H * t) - 1) ≥ c * t + (c * H / 2) * t ^ 2 := by
      have hcH : 0 ≤ c / H := (div_pos hc hH).le
      have h1 := mul_le_mul_of_nonneg_left hqexp hcH
      have h2 : (c / H) * (1 + H * t + (H * t) ^ 2 / 2) =
          c / H + c * t + (c * H / 2) * t ^ 2 := by
        field_simp [hH.ne']
      linarith
    let a : ℝ := c * H / 4
    have hapos : 0 < a := by dsimp [a]; positivity
    have h4a : 4 * a = c * H := by dsimp [a]; field_simp [hH.ne']
    have hcoef : a ≤ c * H / 2 - 2 * Kco := by
      dsimp [a]
      linarith
    have hred : (c - lam) * t + (c * H / 2 - 2 * Kco) * t ^ 2 ≥
        (c - lam) * t + a * t ^ 2 := by
      have := mul_le_mul_of_nonneg_right hcoef (sq_nonneg t)
      linarith
    have hχ : (c / H) * (Real.exp (H * t) - 1) - lam * t - 2 * Kco * t ^ 2 ≥
        (c - lam) * t + a * t ^ 2 := by
      nlinarith [hstep, hred]
    by_cases hcl : c ≤ lam
    · have hcml : 0 ≤ lam - c := sub_nonneg.mpr hcl
      have hsq : 0 ≤ (a * t + (c - lam) / 2) ^ 2 := sq_nonneg _
      have hcomp : (c - lam) * t + a * t ^ 2 =
          (a * t + (c - lam) / 2) ^ 2 / a - (c - lam) ^ 2 / (4 * a) := by
        field_simp [hapos.ne']
        ring
      have hlower : -(c - lam) ^ 2 / (4 * a) ≤ (c - lam) * t + a * t ^ 2 := by
        have hA : 0 ≤ (a * t + (c - lam) / 2) ^ 2 / a := div_nonneg hsq hapos.le
        have hEq : (a * t + (c - lam) / 2) ^ 2 / a =
            (c - lam) * t + a * t ^ 2 + (c - lam) ^ 2 / (4 * a) := by
          field_simp [hapos.ne']
          ring
        have hA' : 0 ≤ (c - lam) * t + a * t ^ 2 + (c - lam) ^ 2 / (4 * a) := by
          rwa [hEq] at hA
        have h4apos : 0 < 4 * a := by positivity
        have hmul : 0 ≤ ((c - lam) * t + a * t ^ 2) * (4 * a) + (c - lam) ^ 2 := by
          have h := mul_le_mul_of_nonneg_left hA' h4apos.le
          have he : ((c - lam) * t + a * t ^ 2 + (c - lam) ^ 2 / (4 * a)) * (4 * a) =
              ((c - lam) * t + a * t ^ 2) * (4 * a) + (c - lam) ^ 2 := by
            field_simp [hapos.ne']
          linarith [h, he]
        rw [div_le_iff₀ h4apos]
        linarith [hmul]
      have h4a' : 4 * a = c * H := h4a
      have hsqle : (c - lam) ^ 2 ≤ lam ^ 2 := by
        have h1 : (c - lam) ^ 2 = (lam - c) ^ 2 := by ring
        rw [h1]
        exact pow_le_pow_left₀ hcml (by linarith) 2
      have hden : 0 < c * H := mul_pos hc hH
      have hdivle : (c - lam) ^ 2 / (c * H) ≤ lam ^ 2 / (c * H) :=
        div_le_div_of_nonneg_right hsqle hden.le
      have hCdiv : lam ^ 2 / (c * H) ≤ C / H := by
        have hC' : lam ^ 2 / c ≤ C := hCge_lam
        have h1 : lam ^ 2 / (c * H) = (lam ^ 2 / c) / H := by
          field_simp [hc.ne', hH.ne']
        rw [h1]
        exact div_le_div_of_nonneg_right hC' hH.le
      have hneg : -(c - lam) ^ 2 / (4 * a) = -((c - lam) ^ 2 / (c * H)) := by
        rw [h4a']; ring
      have htarget : -C / H ≤ -(c - lam) ^ 2 / (4 * a) := by
        rw [hneg]
        simpa [neg_div] using neg_le_neg (le_trans hdivle hCdiv)
      exact le_trans htarget (le_trans hlower hχ)
    · push Not at hcl
      have hnonneg : 0 ≤ (c - lam) * t := mul_nonneg (sub_nonneg.mpr hcl.le) ht0
      have hnonneg2 : 0 ≤ a * t ^ 2 := mul_nonneg hapos.le (sq_nonneg t)
      have hχ0 : 0 ≤ (c - lam) * t + a * t ^ 2 := by linarith
      have hrhs : -C / H ≤ 0 := by
        simpa [neg_div] using neg_nonpos.mpr (div_nonneg hCpos.le hH.le)
      exact le_trans hrhs (le_trans hχ0 hχ)

end Sphere.Proofs.M528Work.M1Compact
