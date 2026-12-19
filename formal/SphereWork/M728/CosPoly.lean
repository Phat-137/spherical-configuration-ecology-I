import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Sphere.Work.M728
open scoped Nat BigOperators Interval
noncomputable section

/-- The alternating polynomial actually computed by the fixed-point table,
where index j is half the polynomial degree. -/
def cosPoly (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m+1), (-1:ℝ)^j*x^(2*j)/(((2*j)!:ℕ):ℝ)

private lemma within_cos_even_zero (x : ℝ) (hx : 0 < x) (j : ℕ) :
    iteratedDerivWithin (2*j) Real.cos (Set.Icc 0 x) 0 = (-1:ℝ)^j := by
  rw [Real.iteratedDerivWithin_cos_Icc _ hx (show (0:ℝ) ∈ Set.Icc 0 x from ⟨le_rfl,hx.le⟩),
    Real.iteratedDeriv_even_cos]
  simp

private lemma within_cos_odd_zero (x : ℝ) (hx : 0 < x) (j : ℕ) :
    iteratedDerivWithin (2*j+1) Real.cos (Set.Icc 0 x) 0 = 0 := by
  rw [Real.iteratedDerivWithin_cos_Icc _ hx (show (0:ℝ) ∈ Set.Icc 0 x from ⟨le_rfl,hx.le⟩),
    Real.iteratedDeriv_odd_cos]
  simp

private lemma eval_cos_poly (x : ℝ) (hx : 0 < x) (m : ℕ) :
    taylorWithinEval Real.cos (2*m+1) (Set.Icc 0 x) 0 x = cosPoly m x := by
  induction m with
  | zero =>
    have h1 : iteratedDerivWithin 1 Real.cos (Set.Icc 0 x) 0 = 0 :=
      within_cos_odd_zero x hx 0
    change taylorWithinEval Real.cos (0+1) (Set.Icc 0 x) 0 x = _
    rw [taylorWithinEval_succ,h1]
    simp [cosPoly]
  | succ m ih =>
    have he : iteratedDerivWithin ((2*m+1)+1) Real.cos (Set.Icc 0 x) 0 = (-1:ℝ)^(m+1) := by
      rw [show ((2*m+1)+1) = 2*(m+1) by omega,within_cos_even_zero x hx]
    have ho : iteratedDerivWithin (((2*m+1)+1)+1) Real.cos (Set.Icc 0 x) 0 = 0 := by
      rw [show (((2*m+1)+1)+1) = 2*(m+1)+1 by omega,within_cos_odd_zero x hx]
    rw [show 2*m.succ+1 = ((2*m+1)+1)+1 by omega,
      taylorWithinEval_succ,taylorWithinEval_succ,he,ho,ih]
    simp only [smul_eq_mul,sub_zero,mul_zero,add_zero]
    have hterm :
        cosPoly m.succ x = cosPoly m x +
          (-1:ℝ)^(m+1)*x^(2*(m+1))/(((2*(m+1))!:ℕ):ℝ) := by
      unfold cosPoly
      rw [show m.succ+1=(m+1)+1 by omega,Finset.sum_range_succ]
    have hfac : (((2*(m+1))!:ℕ):ℝ) = ((2*m+1:ℕ)+1:ℕ)*(((2*m+1)!:ℕ):ℝ) := by
      rw [show 2*(m+1)=(2*m+1)+1 by omega,Nat.factorial_succ (2*m+1),Nat.cast_mul]
    rw [hterm,hfac,show 2*(m+1)=(2*m+1)+1 by omega]
    push_cast
    ring

/-- Rigorous roundoff-independent error: the missing odd coefficient is exactly
zero, so the Lagrange remainder is bounded at degree 38. -/
theorem cos_poly18_error {x : ℝ} (hx : 0 ≤ x) (hx4 : x ≤ 4) :
    |Real.cos x-cosPoly 18 x| ≤ (1:ℝ)/2^45 := by
  rcases eq_or_lt_of_le hx with h0 | hp
  · subst x
    norm_num [cosPoly,Finset.sum_range_succ]
  have hP : taylorWithinEval Real.cos 37 (Set.Icc 0 x) 0 x = cosPoly 18 x :=
    eval_cos_poly x hp 18
  obtain ⟨ξ,_,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.cos) (x₀ := 0) (x := x) (n := 37) hp.ne
    Real.contDiff_cos.contDiffOn
  rw [Set.uIcc_of_le hx,hP,sub_zero] at he
  rw [he,abs_div,abs_mul,abs_pow,abs_of_nonneg hx,
    abs_of_pos (by positivity : (0:ℝ) < ((38:ℕ)!:ℝ))]
  have hg : |iteratedDeriv (37+1) Real.cos ξ| ≤ 1 := Real.abs_iteratedDeriv_cos_le_one _ _
  have hs : x^(37+1) ≤ (4:ℝ)^(37+1) := pow_le_pow_left₀ hx hx4 _
  have hfin : (4:ℝ)^38/((38:ℕ)!:ℝ) < 1/2^45 := by norm_num [Nat.factorial]
  have hm := mul_le_mul hg hs (pow_nonneg hx _) (by norm_num : (0:ℝ) ≤ 1)
  rw [one_mul] at hm
  exact (div_le_div_of_nonneg_right hm (by positivity)).trans hfin.le

private lemma eval_cos_poly_even (x : ℝ) (hx : 0 < x) (m : ℕ) :
    taylorWithinEval Real.cos (2*m) (Set.Icc 0 x) 0 x = cosPoly m x := by
  have h := eval_cos_poly x hx m
  rw [taylorWithinEval_succ,within_cos_odd_zero x hx] at h
  simpa using h

/-- Optional signed bounds for the actual range of the cosine table. -/
theorem cos_poly18_sandwich {x : ℝ} (hx : 0 ≤ x) (hπ : x ≤ Real.pi) :
    cosPoly 19 x ≤ Real.cos x ∧ Real.cos x ≤ cosPoly 18 x := by
  rcases eq_or_lt_of_le hx with h0|hp
  · subst x
    norm_num [cosPoly,Finset.sum_range_succ]
  have H (m : ℕ) :
      ∃ ξ ∈ Set.Ioo 0 x, Real.cos x-cosPoly m x =
        iteratedDeriv (2*m+1) Real.cos ξ*x^(2*m+1)/(((2*m+1)!:ℕ):ℝ) := by
    obtain ⟨ξ,hξ,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (f := Real.cos) (x₀ := 0) (x := x) (n := 2*m) hp.ne Real.contDiff_cos.contDiffOn
    rw [Set.uIcc_of_le hx,eval_cos_poly_even x hp m,sub_zero] at he
    have hs : ξ ∈ Set.Ioo 0 x := by
      simpa only [Set.uIoo,min_eq_left hx,max_eq_right hx] using hξ
    exact ⟨ξ,hs,he⟩
  obtain ⟨ξ,hξ,hL⟩ := H 19
  obtain ⟨η,hη,hU⟩ := H 18
  have hsξ := Real.sin_nonneg_of_nonneg_of_le_pi hξ.1.le (hξ.2.le.trans hπ)
  have hsη := Real.sin_nonneg_of_nonneg_of_le_pi hη.1.le (hη.2.le.trans hπ)
  rw [Real.iteratedDeriv_odd_cos 19] at hL
  rw [Real.iteratedDeriv_odd_cos 18] at hU
  have hl' : 0 ≤ Real.cos x-cosPoly 19 x := by
    rw [hL]
    simp only [Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,Pi.one_apply]
    norm_num
    positivity
  have hu' : Real.cos x-cosPoly 18 x ≤ 0 := by
    rw [hU]
    simp only [Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,Pi.one_apply]
    norm_num
    apply div_nonpos_of_nonpos_of_nonneg
    · exact neg_nonpos.mpr (mul_nonneg hsη (pow_nonneg hx _))
    · positivity
  exact ⟨by linarith,by linarith⟩

end
end Sphere.Work.M728
