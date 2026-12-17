import SphereTasks.Part1B
import SphereTasks.Part4
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section

namespace Sphere.Proofs
open Sphere.Tasks
open Real

lemma hasSum_exp_div' (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp x
  simpa [Real.exp_eq_exp_ℝ] using h

lemma hasSum_exp_neg_div (x : ℝ) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n * x ^ n / (n.factorial : ℝ)) (Real.exp (-x)) := by
  refine (hasSum_exp_div' (-x)).congr_fun ?_
  intro n
  rw [neg_pow]
  ring

lemma hasSum_mul_exp_series (x : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * x ^ n / (n.factorial : ℝ)) (x * Real.exp x) := by
  have h0 := (hasSum_exp_div' x).mul_left x
  let g : ℕ → ℝ := fun n => (n : ℝ) * x ^ n / (n.factorial : ℝ)
  have hshift : HasSum (fun n => g (n+1)) (x * Real.exp x) := by
    refine h0.congr_fun ?_
    intro n
    dsimp [g]
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have hp := (hasSum_nat_add_iff (f := g) 1).mp hshift
  simpa [g] using hp

lemma hasSum_sq_mul_exp_series (x d : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * d ^ (n - 2) * x ^ n / (n.factorial : ℝ))
      (x ^ 2 * Real.exp (d * x)) := by
  have h0 := (hasSum_exp_div' (d * x)).mul_left (x^2)
  let g : ℕ → ℝ := fun n => (n : ℝ) * ((n : ℝ) - 1) * d ^ (n - 2) * x ^ n / (n.factorial : ℝ)
  have hshift : HasSum (fun n => g (n+2)) (x ^ 2 * Real.exp (d * x)) := by
    refine h0.congr_fun ?_
    intro n
    dsimp [g]
    have hfac : ((n + 2).factorial : ℝ) = (n + 2 : ℝ) * (n + 1 : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [hfac]
    rw [show (n + 2 : ℕ) - 2 = n by omega]
    push_cast
    have hx : x ^ (n + 2) = x ^ 2 * x ^ n := by ring
    rw [hx]
    have hdx : (d * x) ^ n = d ^ n * x ^ n := by ring
    rw [hdx]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hfacn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp [hn1, hn2, hfacn]
    ring
  have hp := (hasSum_nat_add_iff (f := g) 2).mp hshift
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 0 := by simp [g]
  have hsum : (∑ i ∈ Finset.range 2, g i) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, hg0, hg1]
    norm_num
  rw [hsum, add_zero] at hp
  exact hp

lemma hasSum_mul_neg_exp_series (x : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * (-1 : ℝ) ^ (n - 1) * x ^ n / (n.factorial : ℝ))
      (x * Real.exp (-x)) := by
  have h2 : HasSum (fun n : ℕ => (-1 : ℝ) * ((n : ℝ) * (-x) ^ n / (n.factorial : ℝ))) (x * Real.exp (-x)) := by
    have h := (hasSum_mul_exp_series (-x)).mul_left (-1)
    simpa using h
  refine h2.congr_fun ?_
  intro n
  cases n with
  | zero => simp
  | succ m =>
      dsimp
      rw [show (-x) ^ (m+1) = (-1 : ℝ) ^ (m+1) * x ^ (m+1) by rw [neg_pow]]
      rw [show (-1 : ℝ) ^ (m+1) = - ((-1 : ℝ) ^ m) by rw [pow_succ]; ring]
      push_cast
      ring

noncomputable def fc (n : ℕ) : ℝ :=
  let s5 := Real.sqrt 5
  (-3 / (2 * s5)) + ((1 + 3 / s5) / 2) * (n : ℝ) + (3 / (2 * s5)) * (-1 : ℝ) ^ n
    + ((3 / s5 - 1) / 2) * (n : ℝ) * (-1 : ℝ) ^ (n - 1)
    - (n : ℝ) * ((n : ℝ) - 1) * (1 / s5) ^ (n - 2)

lemma sqrt5_sq : (Real.sqrt 5) ^ 2 = 5 := by
  rw [Real.sq_sqrt] ; norm_num

lemma sqrt5_ne_zero : Real.sqrt 5 ≠ 0 := by positivity

noncomputable def F2 (x : ℝ) : ℝ :=
  x * Real.sinh x + (3 / Real.sqrt 5) * (x * Real.cosh x - Real.sinh x)
    - x ^ 2 * Real.exp (x / Real.sqrt 5)

lemma F2_hasSum (x : ℝ) :
    HasSum (fun n : ℕ => fc n * x ^ n / (n.factorial : ℝ)) (F2 x) := by
  let s5 := Real.sqrt 5
  have hA := (hasSum_exp_div' x).mul_left (-3 / (2 * s5))
  have hB := (hasSum_mul_exp_series x).mul_left ((1 + 3 / s5) / 2)
  have hC := (hasSum_exp_neg_div x).mul_left (3 / (2 * s5))
  have hD := (hasSum_mul_neg_exp_series x).mul_left ((3 / s5 - 1) / 2)
  have hE := (hasSum_sq_mul_exp_series x (1 / s5)).mul_left (-1)
  have h := hA.add (hB.add (hC.add (hD.add hE)))
  convert h using 1
  · ext n
    dsimp [fc, s5]
    ring
  · simp only [F2, s5]
    rw [Real.sinh_eq, Real.cosh_eq]
    have hden : Real.sqrt 5 ≠ 0 := sqrt5_ne_zero
    field_simp [hden]
    ring_nf

lemma fc_zero : fc 0 = 0 := by
  simp [fc]
  field_simp [sqrt5_ne_zero]
  ring

lemma fc_one : fc 1 = 0 := by
  simp [fc]
  field_simp [sqrt5_ne_zero]
  ring

lemma inv_sqrt5_sq : (1 / Real.sqrt 5) ^ 2 = (1 / 5 : ℝ) := by
  field_simp [sqrt5_ne_zero]
  nlinarith [sqrt5_sq]

lemma fc_even_succ (k : ℕ) :
    fc (2 * (k + 1)) = 2 * (k + 1 : ℝ) * ((5 : ℝ) ^ k - (2 * (k + 1 : ℝ) - 1)) / (5 : ℝ) ^ k := by
  have h1 : 2 * (k + 1) - 2 = 2 * k := by omega
  have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hpow : (1 / Real.sqrt 5) ^ (2 * k) = 1 / (5 : ℝ) ^ k := by
    rw [pow_mul, inv_sqrt5_sq, one_div_pow]
  have hneg1 : (-1 : ℝ) ^ (2 * (k + 1)) = 1 := by
    have hE : Even (2 * (k + 1)) := ⟨k + 1, by ring⟩
    exact hE.neg_one_pow
  have hneg2 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  dsimp only [fc]
  rw [h1, h2, hpow, hneg1, hneg2]
  push_cast
  field_simp [sqrt5_ne_zero, pow_ne_zero k (by norm_num : (5 : ℝ) ≠ 0)]
  ring_nf

lemma fc_odd_succ (k : ℕ) :
    fc (2 * (k + 1) + 1) =
      (2 * (k + 1 : ℝ) / Real.sqrt 5) * (3 - (2 * (k + 1 : ℝ) + 1) / (5 : ℝ) ^ k) := by
  have h1 : 2 * (k + 1) + 1 - 2 = 2 * k + 1 := by omega
  have h2 : 2 * (k + 1) + 1 - 1 = 2 * k + 2 := by omega
  have hpow : (1 / Real.sqrt 5) ^ (2 * k + 1) = (1 / Real.sqrt 5) / (5 : ℝ) ^ k := by
    rw [pow_add, pow_one, pow_mul, inv_sqrt5_sq, one_div_pow]
    ring
  have hneg_even : (-1 : ℝ) ^ (2 * k + 2) = 1 := by
    have hE : Even (2 * k + 2) := ⟨k + 1, by ring⟩
    exact hE.neg_one_pow
  have hneg_odd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  have hneg_n : (-1 : ℝ) ^ (2 * (k + 1) + 1) = -1 := by
    have he : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
    rw [he, pow_add, hneg_odd, pow_two]
    norm_num
  dsimp only [fc]
  rw [h1, h2, hpow, hneg_n, hneg_even]
  push_cast
  field_simp [sqrt5_ne_zero, pow_ne_zero k (by norm_num : (5 : ℝ) ≠ 0)]
  ring_nf

lemma nat_linear_le_pow5 (k : ℕ) : 2 * k + 1 ≤ 5 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      calc
        2 * (k + 1) + 1 = 2 * k + 3 := by ring
        _ ≤ 5 * (2 * k + 1) := by omega
        _ ≤ 5 * 5 ^ k := Nat.mul_le_mul_left 5 ih
        _ = 5 ^ (k + 1) := by rw [pow_succ]; ring

lemma nat_linear_le_three_pow5 (k : ℕ) : 2 * k + 3 ≤ 3 * 5 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      calc
        2 * (k + 1) + 3 = 2 * k + 5 := by ring
        _ ≤ 5 * (2 * k + 3) := by omega
        _ ≤ 5 * (3 * 5 ^ k) := Nat.mul_le_mul_left 5 ih
        _ = 3 * 5 ^ (k + 1) := by rw [pow_succ]; ring

lemma fc_nonneg (n : ℕ) : 0 ≤ fc n := by
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · subst hk
    rcases k with _ | k
    · rw [show 2 * 0 = 0 by ring, fc_zero]
    · rw [fc_even_succ k]
      have hineq : (2 * (k + 1 : ℝ) - 1) ≤ (5 : ℝ) ^ k := by
        have h := nat_linear_le_pow5 k
        have h' : (2 * (k : ℝ) + 1) ≤ (5 : ℝ) ^ k := by exact_mod_cast h
        have heq : (2 * (k + 1 : ℝ) - 1) = 2 * (k : ℝ) + 1 := by ring
        rw [heq]
        exact h'
      have hnum : 0 ≤ (5 : ℝ) ^ k - (2 * (k + 1 : ℝ) - 1) := sub_nonneg.mpr hineq
      exact div_nonneg (mul_nonneg (by positivity) hnum) (by positivity)
  · subst hk
    rcases k with _ | k
    · rw [show 2 * 0 + 1 = 1 by ring, fc_one]
    · rw [fc_odd_succ k]
      have hineq : (2 * (k + 1 : ℝ) + 1) ≤ 3 * (5 : ℝ) ^ k := by
        have h := nat_linear_le_three_pow5 k
        have h' : (2 * (k : ℝ) + 3) ≤ 3 * (5 : ℝ) ^ k := by exact_mod_cast h
        have heq : (2 * (k + 1 : ℝ) + 1) = 2 * (k : ℝ) + 3 := by ring
        rw [heq]
        exact h'
      have hpos5 : (0 : ℝ) < (5 : ℝ) ^ k := by positivity
      have hinner : 0 ≤ 3 - (2 * (k + 1 : ℝ) + 1) / (5 : ℝ) ^ k := by
        rw [sub_nonneg, div_le_iff₀ hpos5]
        nlinarith
      exact mul_nonneg (by positivity) hinner

lemma fc_four_pos : 0 < fc 4 := by
  have h := fc_even_succ 1
  norm_num at h
  rw [show (4 : ℕ) = 2 * (1 + 1) by norm_num, h]
  norm_num


lemma F2_pos {x : ℝ} (hx : 0 < x) : 0 < F2 x := by
  have hser := F2_hasSum x
  have hsumm := hser.summable
  have hnonneg : ∀ n : ℕ, 0 ≤ fc n * x ^ n / (n.factorial : ℝ) := by
    intro n
    have hfc := fc_nonneg n
    have hxpow : 0 ≤ x ^ n := by positivity
    have hfac : 0 ≤ (n.factorial : ℝ) := by positivity
    positivity
  have hterm4 : 0 < fc 4 * x ^ 4 / ((Nat.factorial 4 : ℝ) : ℝ) := by
    have hfc := fc_four_pos
    have hx4 : 0 < x ^ 4 := by positivity
    have hfac : (0 : ℝ) < ((Nat.factorial 4 : ℝ) : ℝ) := by norm_num
    positivity
  have hpos : 0 < ∑' n : ℕ, fc n * x ^ n / (n.factorial : ℝ) :=
    Summable.tsum_pos hsumm hnonneg 4 hterm4
  rw [hser.tsum_eq] at hpos
  exact hpos

lemma deriv_expPot' (s t : ℝ) : deriv (expPot s) t = s * Real.exp (s * t) := by
  have hlin : HasDerivAt (fun x : ℝ => s * x) s t := by
    simpa using ((hasDerivAt_id t).const_mul s)
  have h : HasDerivAt (fun x : ℝ => Real.exp (s * x)) (Real.exp (s * t) * s) t := hlin.exp
  have hd : deriv (fun x : ℝ => Real.exp (s * x)) t = Real.exp (s * t) * s := h.deriv
  rw [show expPot s = (fun x : ℝ => Real.exp (s * x)) by rfl]
  rw [hd]
  ring

lemma cubicAt_eq_hermite (f : ℝ → ℝ) (a b t : ℝ) (hab : a ≠ b) :
    cubicAt f a b t =
      let d := b - a
      let u := (t - a) / d
      (2*u^3 - 3*u^2 + 1)*f a + (-2*u^3 + 3*u^2)*f b
        + d*(u^3 - 2*u^2 + u)*deriv f a + d*(u^3 - u^2)*deriv f b := by
  have hd : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  unfold cubicAt
  dsimp only
  field_simp [hd]
  ring

lemma cos_sq_expand (θ : ℝ) :
    Real.cos θ ^ 2 = (1 + Real.cos (2*θ))/2 := by
  rw [Real.cos_two_mul]
  ring

lemma Q_cos_expand (C D E F θ : ℝ) :
    C + D*(Real.cos θ + 1/4) + E*(Real.cos θ + 1/4)^2 + F*(Real.cos θ + 1/4)^3
      = (C + D/4 + 9*E/16 + 25*F/64)
        + (D + E/2 + 15*F/16) * Real.cos θ
        + (E/2 + 3*F/8) * Real.cos (2*θ)
        + (F/4) * Real.cos (3*θ) := by
  rw [Real.cos_two_mul θ, Real.cos_three_mul θ]
  ring


noncomputable def r5 : ℝ := Real.sqrt 5 / 4
noncomputable def E5 (s : ℝ) : ℝ := s * Real.sinh (s * r5) / (2 * r5)
noncomputable def F5 (s : ℝ) : ℝ :=
  (s * Real.cosh (s * r5) - Real.sinh (s * r5) / r5) / (2 * r5 ^ 2)
noncomputable def C5 (s : ℝ) : ℝ := Real.cosh (s * r5) - r5 ^ 2 * E5 s
noncomputable def D5 (s : ℝ) : ℝ := Real.sinh (s * r5) / r5 - r5 ^ 2 * F5 s

lemma r5_pos : 0 < r5 := by
  unfold r5
  positivity

lemma r5_ne_zero : r5 ≠ 0 := ne_of_gt r5_pos

lemma r5_sq : r5 ^ 2 = (5 : ℝ) / 16 := by
  unfold r5
  rw [div_pow, Real.sq_sqrt] <;> norm_num

lemma Q_r (s : ℝ) :
    C5 s + D5 s * r5 + E5 s * r5 ^ 2 + F5 s * r5 ^ 3 = Real.exp (s * r5) := by
  unfold C5 D5 E5 F5
  have hsq := r5_sq
  field_simp [r5_ne_zero]
  ring_nf
  linarith [Real.cosh_add_sinh (s * r5)]

lemma Q_mr (s : ℝ) :
    C5 s - D5 s * r5 + E5 s * r5 ^ 2 - F5 s * r5 ^ 3 = Real.exp (-(s * r5)) := by
  unfold C5 D5 E5 F5
  have hsq := r5_sq
  field_simp [r5_ne_zero]
  ring_nf
  linarith [Real.cosh_sub_sinh (s * r5)]

lemma Qp_r (s : ℝ) :
    D5 s + 2 * E5 s * r5 + 3 * F5 s * r5 ^ 2 = s * Real.exp (s * r5) := by
  unfold D5 E5 F5
  have hsq := r5_sq
  field_simp [r5_ne_zero]
  ring_nf
  have hcs := Real.cosh_add_sinh (s * r5)
  calc
    s * r5 * Real.sinh (s * r5) * 2 + s * r5 * Real.cosh (s * r5) * 2
        = (2 * (s * r5)) * (Real.cosh (s * r5) + Real.sinh (s * r5)) := by ring
    _ = (2 * (s * r5)) * Real.exp (s * r5) := by rw [hcs]
    _ = s * r5 * Real.exp (s * r5) * 2 := by ring

lemma Qp_mr (s : ℝ) :
    D5 s - 2 * E5 s * r5 + 3 * F5 s * r5 ^ 2 = s * Real.exp (-(s * r5)) := by
  unfold D5 E5 F5
  have hsq := r5_sq
  field_simp [r5_ne_zero]
  ring_nf
  have hcs := Real.cosh_sub_sinh (s * r5)
  calc
    -(s * r5 * Real.sinh (s * r5) * 2) + s * r5 * Real.cosh (s * r5) * 2
        = (2 * (s * r5)) * (Real.cosh (s * r5) - Real.sinh (s * r5)) := by ring
    _ = (2 * (s * r5)) * Real.exp (-(s * r5)) := by rw [hcs]
    _ = s * r5 * Real.exp (-(s * r5)) * 2 := by ring

lemma cubic_hermite_identity (C D E F y : ℝ) :
    C + D*y + E*y^2 + F*y^3 =
      let u := (y + r5)/(2*r5)
      (2*u^3 - 3*u^2 + 1)*(C - D*r5 + E*r5^2 - F*r5^3)
      + (-2*u^3 + 3*u^2)*(C + D*r5 + E*r5^2 + F*r5^3)
      + (2*r5)*(u^3 - 2*u^2 + u)*(D - 2*E*r5 + 3*F*r5^2)
      + (2*r5)*(u^3 - u^2)*(D + 2*E*r5 + 3*F*r5^2) := by
  dsimp only
  field_simp [r5_ne_zero]
  ring

lemma Q_expand_hermite (s y : ℝ) :
    C5 s + D5 s * y + E5 s * y ^ 2 + F5 s * y ^ 3 =
      let u := (y + r5)/(2*r5)
      (2*u^3 - 3*u^2 + 1) * Real.exp (-(s * r5))
      + (-2*u^3 + 3*u^2) * Real.exp (s * r5)
      + (2*r5)*(u^3 - 2*u^2 + u) * (s * Real.exp (-(s * r5)))
      + (2*r5)*(u^3 - u^2) * (s * Real.exp (s * r5)) := by
  rw [cubic_hermite_identity]
  rw [Q_mr, Q_r, Qp_mr, Qp_r]

lemma cubicAt_closed (s t : ℝ) :
    cubicAt (expPot s) ((-1 - Real.sqrt 5)/4) ((-1 + Real.sqrt 5)/4) t =
      Real.exp (-(s/4)) * (C5 s + D5 s * (t + 1/4) + E5 s * (t + 1/4)^2 + F5 s * (t + 1/4)^3) := by
  have ha : (-1 - Real.sqrt 5)/4 = -1/4 - r5 := by unfold r5; ring
  have hb : (-1 + Real.sqrt 5)/4 = -1/4 + r5 := by unfold r5; ring
  have hne : (-1/4 - r5 : ℝ) ≠ -1/4 + r5 := by
    intro h
    have : (2:ℝ)*r5 = 0 := by linarith
    nlinarith [r5_pos]
  rw [ha, hb, cubicAt_eq_hermite _ _ _ _ hne]
  dsimp only
  have hba : (-1/4 + r5) - (-1/4 - r5) = 2*r5 := by ring
  rw [hba]
  have hu : (t - (-1/4 - r5)) / (2*r5) = ((t + 1/4) + r5)/(2*r5) := by ring
  rw [hu]
  have hfa : expPot s (-1/4 - r5) = Real.exp (-(s/4)) * Real.exp (-(s * r5)) := by
    unfold expPot
    rw [← Real.exp_add]
    congr 1
    ring
  have hfb : expPot s (-1/4 + r5) = Real.exp (-(s/4)) * Real.exp (s * r5) := by
    unfold expPot
    rw [← Real.exp_add]
    congr 1
    ring
  have hda : deriv (expPot s) (-1/4 - r5) = s * (Real.exp (-(s/4)) * Real.exp (-(s * r5))) := by
    rw [deriv_expPot']
    rw [show s * (-1/4 - r5) = -(s/4) + -(s * r5) by ring, Real.exp_add]
  have hdb : deriv (expPot s) (-1/4 + r5) = s * (Real.exp (-(s/4)) * Real.exp (s * r5)) := by
    rw [deriv_expPot']
    rw [show s * (-1/4 + r5) = -(s/4) + s * r5 by ring, Real.exp_add]
  rw [hfa, hfb, hda, hdb]
  -- goal is combination of hermite basis with e factors = e^{-s/4} times Q
  have hQ := Q_expand_hermite s (t + 1/4)
  dsimp only at hQ
  rw [hQ]
  ring


lemma A1_identity (s : ℝ) :
    D5 s + E5 s / 2 + 15 * F5 s / 16 =
      s * (Real.cosh (s * r5) + Real.sinh (s * r5) / Real.sqrt 5) := by
  unfold D5 E5 F5
  rw [r5_sq]
  have hr : r5 = Real.sqrt 5 / 4 := rfl
  rw [hr]
  field_simp [sqrt5_ne_zero]
  ring_nf

lemma B_identity (s : ℝ) :
    E5 s + 3 * F5 s / 4 =
      s^2 / 2 * Real.exp (s/4) + (8/5) * F2 (s * r5) := by
  unfold E5 F5 F2
  have hr : r5 = Real.sqrt 5 / 4 := rfl
  rw [hr]
  have hdiv : s * (Real.sqrt 5 / 4) / Real.sqrt 5 = s / 4 := by
    field_simp [sqrt5_ne_zero]
  rw [hdiv]
  field_simp [sqrt5_ne_zero]
  ring_nf
  have h3 : (Real.sqrt 5)^3 = 5 * Real.sqrt 5 := by
    calc (Real.sqrt 5)^3 = (Real.sqrt 5)^2 * Real.sqrt 5 := by ring
      _ = 5 * Real.sqrt 5 := by rw [sqrt5_sq]
  have h4 : (Real.sqrt 5)^4 = 25 := by
    calc (Real.sqrt 5)^4 = ((Real.sqrt 5)^2)^2 := by ring
      _ = 25 := by rw [sqrt5_sq]; norm_num
  have h5 : (Real.sqrt 5)^5 = 25 * Real.sqrt 5 := by
    calc (Real.sqrt 5)^5 = (Real.sqrt 5)^4 * Real.sqrt 5 := by ring
      _ = 25 * Real.sqrt 5 := by rw [h4]
  rw [h3, h4, h5, sqrt5_sq]
  ring

lemma hasDerivAt_cosh_real (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have h1 : HasDerivAt (fun y : ℝ => Real.exp y) (Real.exp x) x := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    have hlin : HasDerivAt (fun y : ℝ => (-1) * y) (-1) x := by
      simpa using ((hasDerivAt_id x).const_mul (-1))
    have h := hlin.exp
    simpa [mul_comm] using h
  have h := (h1.add h2).div_const 2
  have hc : Real.cosh = fun y => (Real.exp y + Real.exp (-y))/2 := by
    funext y; rw [Real.cosh_eq]
  rw [hc]
  convert h using 1
  rw [Real.sinh_eq]
  ring

lemma hasDerivAt_sinh_real (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have h1 : HasDerivAt (fun y : ℝ => Real.exp y) (Real.exp x) x := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    have hlin : HasDerivAt (fun y : ℝ => (-1) * y) (-1) x := by
      simpa using ((hasDerivAt_id x).const_mul (-1))
    have h := hlin.exp
    simpa [mul_comm] using h
  have h := (h1.sub h2).div_const 2
  have hs : Real.sinh = fun y => (Real.exp y - Real.exp (-y))/2 := by
    funext y; rw [Real.sinh_eq]
  rw [hs]
  convert h using 1
  rw [Real.cosh_eq]
  ring

lemma L_cosh_sub_sinh_pos {x : ℝ} (hx : 0 < x) :
    0 < x * Real.cosh x - Real.sinh x := by
  let h : ℝ → ℝ := fun y => y * Real.cosh y - Real.sinh y
  have hderiv : ∀ y, HasDerivAt h (y * Real.sinh y) y := by
    intro y
    have h1 : HasDerivAt (fun z : ℝ => z * Real.cosh z)
        (1 * Real.cosh y + y * Real.sinh y) y :=
      (hasDerivAt_id y).mul (hasDerivAt_cosh_real y)
    have h2 : HasDerivAt (fun z : ℝ => Real.sinh z) (Real.cosh y) y :=
      hasDerivAt_sinh_real y
    convert h1.sub h2 using 1
    ring
  have hcont : ContinuousOn h (Set.Icc 0 x) := by
    apply Continuous.continuousOn
    have : Continuous h := by
      unfold h
      fun_prop
    exact this
  have hmono : StrictMonoOn h (Set.Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) hcont ?_
    intro y hy
    rw [interior_Icc] at hy
    rw [(hderiv y).deriv]
    have hy0 : 0 < y := hy.1
    have hyx : y < x := hy.2
    have hsinh : 0 < Real.sinh y := by
      rw [Real.sinh_eq]
      have he : Real.exp (-y) < Real.exp y := Real.exp_lt_exp.mpr (by linarith)
      linarith
    positivity
  have h0 : h 0 = 0 := by simp [h]
  have hxmem : x ∈ Set.Icc 0 x := ⟨le_of_lt hx, le_rfl⟩
  have h0mem : (0:ℝ) ∈ Set.Icc 0 x := ⟨le_rfl, le_of_lt hx⟩
  have hlt : h 0 < h x := hmono h0mem hxmem hx
  simpa [h, h0] using hlt


private lemma abs_inv_sqrt5_le_one : |(1 : ℝ) / Real.sqrt 5| ≤ 1 := by
  have hs : 1 ≤ Real.sqrt 5 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    nlinarith
  have hpos : 0 < Real.sqrt 5 := by positivity
  rw [abs_le]
  constructor
  · have : 0 < (1 : ℝ) / Real.sqrt 5 := by positivity
    linarith
  · rw [div_le_one hpos]
    exact hs

private lemma exp_neg_quarter_mul_exp_quarter (s : ℝ) :
    Real.exp (-(s/4)) * Real.exp (s/4) = 1 := by
  rw [← Real.exp_add]
  have h : -(s/4) + s/4 = 0 := by ring
  rw [h, Real.exp_zero]

private lemma exp_quarter_pos (s : ℝ) : 0 < Real.exp (s/4) := Real.exp_pos _

private lemma exp_neg_quarter_pos (s : ℝ) : 0 < Real.exp (-(s/4)) := Real.exp_pos _

private lemma F5_pos {s : ℝ} (hs : 0 < s) : 0 < F5 s := by
  unfold F5
  have hL : 0 < s * r5 := mul_pos hs r5_pos
  have hbase := L_cosh_sub_sinh_pos hL
  have hnum : 0 < s * Real.cosh (s * r5) - Real.sinh (s * r5) / r5 := by
    have heq : s * Real.cosh (s * r5) - Real.sinh (s * r5) / r5
        = (1 / r5) * ((s * r5) * Real.cosh (s * r5) - Real.sinh (s * r5)) := by
      field_simp [r5_ne_zero]
    rw [heq]
    exact mul_pos (one_div_pos.mpr r5_pos) hbase
  have hden : 0 < 2 * r5 ^ 2 := by
    exact mul_pos (by norm_num) (pow_pos r5_pos 2)
  exact div_pos hnum hden

theorem verifiedM433 (hM407 : M407) : M433 := by
  intro s hs
  let c : ℝ := Real.exp (-(s/4)) * (C5 s + D5 s / 4 + 9 * E5 s / 16 + 25 * F5 s / 64)
  let a : ℝ := Real.exp (-(s/4)) * (D5 s + E5 s / 2 + 15 * F5 s / 16) / 2
  let b : ℝ := Real.exp (-(s/4)) * (E5 s + 3 * F5 s / 4) / 4
  let d : ℝ := Real.exp (-(s/4)) * F5 s / 8
  refine ⟨c, a, b, d, ?_, ?_, ?_, ?_⟩
  · -- a >= s/2
    have harg : (1 / Real.sqrt 5) * (s * r5) = s / 4 := by
      unfold r5
      field_simp [sqrt5_ne_zero]
    have hbound : Real.exp (s/4) ≤
        Real.cosh (s * r5) + Real.sinh (s * r5) / Real.sqrt 5 := by
      have h := Real.exp_mul_le_cosh_add_mul_sinh (t := (1 : ℝ)/Real.sqrt 5) (x := s * r5)
        abs_inv_sqrt5_le_one
      rw [harg] at h
      simpa [div_eq_mul_inv, mul_comm] using h
    have ha_eq : a = Real.exp (-(s/4)) * (s / 2 * (Real.cosh (s * r5) + Real.sinh (s * r5) / Real.sqrt 5)) := by
      dsimp [a]
      rw [A1_identity s]
      ring
    rw [ha_eq]
    have hcancel := exp_neg_quarter_mul_exp_quarter s
    have hpos1 : 0 ≤ Real.exp (-(s/4)) := le_of_lt (exp_neg_quarter_pos s)
    have hs2 : 0 ≤ s / 2 := by positivity
    calc
      s / 2 = Real.exp (-(s/4)) * (s / 2) * Real.exp (s/4) := by
        calc
          s / 2 = (s / 2) * 1 := by ring
          _ = (s / 2) * (Real.exp (-(s/4)) * Real.exp (s/4)) := by rw [hcancel]
          _ = Real.exp (-(s/4)) * (s / 2) * Real.exp (s/4) := by ring
      _ ≤ Real.exp (-(s/4)) * (s / 2) *
            (Real.cosh (s * r5) + Real.sinh (s * r5) / Real.sqrt 5) := by
        gcongr
      _ = Real.exp (-(s/4)) * (s / 2 *
            (Real.cosh (s * r5) + Real.sinh (s * r5) / Real.sqrt 5)) := by ring
  · -- b >= s^2/8
    have hL : 0 < s * r5 := mul_pos hs r5_pos
    have hF2 := F2_pos hL
    have hB := B_identity s
    have hstrict : s ^ 2 / 2 * Real.exp (s/4) < E5 s + 3 * F5 s / 4 := by
      nlinarith
    have hcancel := exp_neg_quarter_mul_exp_quarter s
    have hmul : s ^ 2 / 2 ≤ Real.exp (-(s/4)) * (E5 s + 3 * F5 s / 4) := by
      have hnonneg : 0 ≤ Real.exp (-(s/4)) := le_of_lt (exp_neg_quarter_pos s)
      have hm := mul_le_mul_of_nonneg_left (le_of_lt hstrict) hnonneg
      calc
        s ^ 2 / 2 = Real.exp (-(s/4)) * (s ^ 2 / 2 * Real.exp (s/4)) := by
          rw [← mul_assoc, mul_comm (Real.exp (-(s/4))) (s^2/2), mul_assoc, hcancel, mul_one]
        _ ≤ Real.exp (-(s/4)) * (E5 s + 3 * F5 s / 4) := hm
    dsimp [b]
    nlinarith
  · -- d > 0
    dsimp [d]
    have hF := F5_pos hs
    positivity
  · -- Fourier identity
    intro θ
    rw [cubicAt_closed s (Real.cos θ)]
    have hQ := Q_cos_expand (C5 s) (D5 s) (E5 s) (F5 s) θ
    dsimp [c, a, b, d]
    rw [hQ]
    ring

end Sphere.Proofs
