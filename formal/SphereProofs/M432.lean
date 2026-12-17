import SphereTasks.Part1B
import SphereTasks.Part4
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

namespace M432Taylor

open Set

/-- Second-order Taylor remainder bound on `[0,1]`, with the sharp constant `1/2`.

If `f` is `C²` on `ℝ` and `|f''| ≤ M` everywhere, then
`|f 1 - f 0 - deriv f 0| ≤ M / 2`. -/
lemma taylor2_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ}
    (hM : ∀ y, |iteratedDeriv 2 f y| ≤ M) :
    |f 1 - f 0 - deriv f 0| ≤ M / 2 := by
  have hcd : ContDiffOn ℝ (1 + 1) f (uIcc (0 : ℝ) 1) := hf.contDiffOn
  obtain ⟨x', _, hx⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (x := 1) (x₀ := 0) (n := 1)
      (by norm_num) hcd
  have hmem0 : (0 : ℝ) ∈ uIcc 0 1 := by simp
  have huniq : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := uniqueDiffOn_uIcc (by norm_num)
  have ht : taylorWithinEval f 1 (uIcc (0 : ℝ) 1) 0 1 = f 0 + deriv f 0 := by
    rw [taylor_within_apply]
    have h0 : iteratedDerivWithin 0 f (uIcc (0 : ℝ) 1) 0 = f 0 := by simp
    have h1 : iteratedDerivWithin 1 f (uIcc (0 : ℝ) 1) 0 = deriv f 0 := by
      rw [iteratedDerivWithin_one]
      exact (hf.contDiffAt.differentiableAt (by simp)).derivWithin (huniq 0 hmem0)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero, pow_one, sub_zero,
      Nat.factorial_one, smul_eq_mul]
    rw [h0, h1]
  rw [ht] at hx
  have h2 : iteratedDeriv (1 + 1) f x' = iteratedDeriv 2 f x' := by norm_num
  rw [h2] at hx
  rw [show f 1 - f 0 - deriv f 0 = f 1 - (f 0 + deriv f 0) by ring]
  rw [hx]
  rw [show (((1 + 1 : ℕ).factorial : ℕ) : ℝ) = 2 by norm_num]
  simp only [sub_zero, one_pow, mul_one]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
  simpa using hM x'

/-- Third-order Taylor remainder bound on `[0,1]`, with constant `1/6`.

If `f` is `C³` on `ℝ` and `|f'''| ≤ M` everywhere, then
`|f 1 - f 0 - f' 0 - f''(0)/2| ≤ M / 6`. -/
lemma taylor3_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {M : ℝ}
    (hM : ∀ y, |iteratedDeriv 3 f y| ≤ M) :
    |f 1 - f 0 - deriv f 0 - iteratedDeriv 2 f 0 / 2| ≤ M / 6 := by
  have hcd : ContDiffOn ℝ (2 + 1) f (uIcc (0 : ℝ) 1) := hf.contDiffOn
  obtain ⟨x', _, hx⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (x := 1) (x₀ := 0) (n := 2)
      (by norm_num) hcd
  have hmem0 : (0 : ℝ) ∈ uIcc 0 1 := by simp
  have huniq : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := uniqueDiffOn_uIcc (by norm_num)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have ht : taylorWithinEval f 2 (uIcc (0 : ℝ) 1) 0 1 =
      f 0 + deriv f 0 + iteratedDeriv 2 f 0 / 2 := by
    rw [taylor_within_apply]
    have h0 : iteratedDerivWithin 0 f (uIcc (0 : ℝ) 1) 0 = f 0 := by simp
    have h1 : iteratedDerivWithin 1 f (uIcc (0 : ℝ) 1) 0 = deriv f 0 := by
      rw [iteratedDerivWithin_one]
      exact (hf.contDiffAt.differentiableAt (by simp)).derivWithin (huniq 0 hmem0)
    have h2 : iteratedDerivWithin 2 f (uIcc (0 : ℝ) 1) 0 = iteratedDeriv 2 f 0 := by
      exact iteratedDerivWithin_eq_iteratedDeriv huniq (hf2.contDiffAt) hmem0
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      inv_one, one_mul, pow_zero, pow_one, sub_zero, smul_eq_mul]
    rw [h0, h1, h2]
    ring
  rw [ht] at hx
  rw [show f 1 - f 0 - deriv f 0 - iteratedDeriv 2 f 0 / 2 =
      f 1 - (f 0 + deriv f 0 + iteratedDeriv 2 f 0 / 2) by ring]
  rw [hx]
  rw [show (((2 + 1 : ℕ).factorial : ℕ) : ℝ) = 6 by norm_num]
  simp only [sub_zero, one_pow, mul_one]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 6)]
  simpa using hM x'
end M432Taylor


namespace M432Bounds

lemma abs_add_abs_le_of_abs_add_sub {x y : ℝ}
    (hp : |x + y| ≤ 1) (hm : |x - y| ≤ 1) : |x| + |y| ≤ 1 := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · have hp' : x + y ≤ 1 := by
      have : |x + y| = x + y := abs_of_nonneg (by linarith)
      linarith
    rw [abs_of_nonneg hx, abs_of_nonneg hy]
    exact hp'
  · have hm' : x - y ≤ 1 := by
      have : |x - y| = x - y := abs_of_nonneg (by linarith)
      linarith
    rw [abs_of_nonneg hx, abs_of_nonpos hy]
    linarith
  · have hm' : y - x ≤ 1 := by
      have : |x - y| = y - x := by
        rw [abs_of_nonpos (by linarith)]
        ring
      linarith
    rw [abs_of_nonpos hx, abs_of_nonneg hy]
    linarith
  · have hp' : -(x + y) ≤ 1 := by
      have : |x + y| = -(x + y) := by
        rw [abs_of_nonpos (by linarith)]
      linarith
    rw [abs_of_nonpos hx, abs_of_nonpos hy]
    linarith

lemma abs_cos_mul_add_abs_sin_mul_le (A B : ℝ) :
    |Real.cos A * Real.cos B| + |Real.sin A * Real.sin B| ≤ 1 := by
  apply abs_add_abs_le_of_abs_add_sub
  · rw [← Real.cos_sub A B]
    exact Real.abs_cos_le_one _
  · rw [← Real.cos_add A B]
    exact Real.abs_cos_le_one _

lemma abs_sin_mul_add_abs_cos_mul_le (A B : ℝ) :
    |Real.sin A * Real.cos B| + |Real.cos A * Real.sin B| ≤ 1 := by
  apply abs_add_abs_le_of_abs_add_sub
  · rw [← Real.sin_add A B]
    exact Real.abs_sin_le_one _
  · rw [← Real.sin_sub A B]
    exact Real.abs_sin_le_one _

lemma abs_sign_eq_one {s : ℝ} (hs : s = 1 ∨ s = -1) : |s| = 1 := by
  rcases hs with h | h <;> simp [h]

lemma abs_prod3_le_one {u v w : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    |u * v * w| ≤ 1 := by
  have h1 : |u * v * w| = |u| * |v| * |w| := by simp [abs_mul]
  rw [h1]
  have huv : |u| * |v| ≤ 1 := by
    calc |u| * |v| ≤ 1 * 1 := by
          gcongr
      _ = 1 := by norm_num
  calc |u| * |v| * |w| ≤ 1 * 1 := by
        gcongr
    _ = 1 := by norm_num

lemma bound_cos_cos_cos (A B C : ℝ) :
    |Real.cos A * Real.cos B * Real.cos C| ≤ 1 :=
  abs_prod3_le_one (Real.abs_cos_le_one A) (Real.abs_cos_le_one B) (Real.abs_cos_le_one C)

lemma bound_sin_sin_sin (A B C : ℝ) :
    |Real.sin A * Real.sin B * Real.sin C| ≤ 1 :=
  abs_prod3_le_one (Real.abs_sin_le_one A) (Real.abs_sin_le_one B) (Real.abs_sin_le_one C)

lemma bound_sin_cos_cos (A B C : ℝ) :
    |Real.sin A * Real.cos B * Real.cos C| ≤ 1 :=
  abs_prod3_le_one (Real.abs_sin_le_one A) (Real.abs_cos_le_one B) (Real.abs_cos_le_one C)

lemma bound_cos_sin_cos (A B C : ℝ) :
    |Real.cos A * Real.sin B * Real.cos C| ≤ 1 :=
  abs_prod3_le_one (Real.abs_cos_le_one A) (Real.abs_sin_le_one B) (Real.abs_cos_le_one C)

lemma bound_sin_sin_cos (A B C : ℝ) :
    |Real.sin A * Real.sin B * Real.cos C| ≤ 1 :=
  abs_prod3_le_one (Real.abs_sin_le_one A) (Real.abs_sin_le_one B) (Real.abs_cos_le_one C)

lemma bound_two_cos (A B C s t : ℝ) (hs : |s| = 1) (ht : |t| = 1) :
    |t * Real.cos A * Real.cos B * Real.cos C + s * Real.sin A * Real.sin B| ≤ 1 := by
  calc
    |t * Real.cos A * Real.cos B * Real.cos C + s * Real.sin A * Real.sin B|
        ≤ |t * Real.cos A * Real.cos B * Real.cos C| + |s * Real.sin A * Real.sin B| :=
          abs_add_le _ _
    _ = |Real.cos A * Real.cos B| * |Real.cos C| + |Real.sin A * Real.sin B| := by
          simp only [abs_mul, ht, hs, one_mul]
    _ ≤ |Real.cos A * Real.cos B| + |Real.sin A * Real.sin B| := by
          have hc : |Real.cos A * Real.cos B| * |Real.cos C| ≤
              |Real.cos A * Real.cos B| :=
            mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one C)
          linarith
    _ ≤ 1 := abs_cos_mul_add_abs_sin_mul_le A B

lemma bound_two_sin (A B C s t : ℝ) (hs : |s| = 1) (ht : |t| = 1) :
    |t * Real.sin A * Real.sin B * Real.cos C + s * Real.cos A * Real.cos B| ≤ 1 := by
  calc
    |t * Real.sin A * Real.sin B * Real.cos C + s * Real.cos A * Real.cos B|
        ≤ |t * Real.sin A * Real.sin B * Real.cos C| + |s * Real.cos A * Real.cos B| :=
          abs_add_le _ _
    _ = |Real.sin A * Real.sin B| * |Real.cos C| + |Real.cos A * Real.cos B| := by
          simp only [abs_mul, ht, hs, one_mul]
    _ ≤ |Real.sin A * Real.sin B| + |Real.cos A * Real.cos B| := by
          have hc : |Real.sin A * Real.sin B| * |Real.cos C| ≤
              |Real.sin A * Real.sin B| :=
            mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one C)
          linarith
    _ ≤ 1 := by
          rw [add_comm]
          exact abs_cos_mul_add_abs_sin_mul_le A B

lemma bound_three (A B C s t : ℝ) (hs : |s| = 1) (ht : |t| = 1) :
    |t * Real.sin A * Real.cos B * Real.cos C - s * Real.sin B * Real.cos A| ≤ 1 := by
  calc
    |t * Real.sin A * Real.cos B * Real.cos C - s * Real.sin B * Real.cos A|
        ≤ |t * Real.sin A * Real.cos B * Real.cos C| + |s * Real.sin B * Real.cos A| := by
          simpa [sub_eq_add_neg, abs_neg] using
            (abs_add_le (t * Real.sin A * Real.cos B * Real.cos C)
              (-(s * Real.sin B * Real.cos A)))
    _ = |Real.sin A * Real.cos B| * |Real.cos C| + |Real.sin B * Real.cos A| := by
          simp only [abs_mul, ht, hs, one_mul]
    _ ≤ |Real.sin A * Real.cos B| + |Real.sin B * Real.cos A| := by
          have hc : |Real.sin A * Real.cos B| * |Real.cos C| ≤
              |Real.sin A * Real.cos B| :=
            mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one C)
          linarith
    _ ≤ 1 := by
          have h := abs_sin_mul_add_abs_cos_mul_le A B
          have h' : |Real.sin B * Real.cos A| = |Real.cos A * Real.sin B| := by
            rw [mul_comm]
          rw [h']
          exact h

lemma bound_three' (A B C s t : ℝ) (hs : |s| = 1) (ht : |t| = 1) :
    |t * Real.sin B * Real.cos A * Real.cos C - s * Real.sin A * Real.cos B| ≤ 1 := by
  have h := bound_three B A C s t hs ht
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

end M432Bounds

namespace M432

open Sphere.Tasks

noncomputable section

def PA (s t A B C : ℝ) : ℝ :=
  -t * Real.sin A * Real.cos B * Real.cos C + s * Real.cos A * Real.sin B
def PB (s t A B C : ℝ) : ℝ :=
  -t * Real.cos A * Real.sin B * Real.cos C + s * Real.sin A * Real.cos B
def PC (s t A B C : ℝ) : ℝ :=
  -t * Real.cos A * Real.cos B * Real.sin C

def PAA (s t A B C : ℝ) : ℝ :=
  -t * Real.cos A * Real.cos B * Real.cos C - s * Real.sin A * Real.sin B
def PAB (s t A B C : ℝ) : ℝ :=
  t * Real.sin A * Real.sin B * Real.cos C + s * Real.cos A * Real.cos B
def PAC (s t A B C : ℝ) : ℝ :=
  t * Real.sin A * Real.cos B * Real.sin C
def PBC (s t A B C : ℝ) : ℝ :=
  t * Real.cos A * Real.sin B * Real.sin C
def PCC (s t A B C : ℝ) : ℝ :=
  -t * Real.cos A * Real.cos B * Real.cos C

def G1 (s t A B C : ℝ) : ℝ :=
  t * Real.sin A * Real.cos B * Real.cos C - s * Real.sin B * Real.cos A
def G2 (s t A B C : ℝ) : ℝ :=
  t * Real.sin B * Real.cos A * Real.cos C - s * Real.sin A * Real.cos B
def G3 (s t A B C : ℝ) : ℝ :=
  t * Real.sin C * Real.cos A * Real.cos B
def G4 (s t A B C : ℝ) : ℝ :=
  -t * Real.sin A * Real.sin B * Real.sin C
def G5 (s t A B C : ℝ) : ℝ :=
  t * Real.sin A * Real.cos B * Real.cos C
def G6 (s t A B C : ℝ) : ℝ :=
  t * Real.sin B * Real.cos A * Real.cos C

def F0 (s t v w u x y z : ℝ) : ℝ → ℝ :=
  fun h => angleDot s t (v + h*x) (w + h*y) (u + h*z)

def F1 (s t v w u x y z : ℝ) : ℝ → ℝ :=
  fun h =>
    x * PA s t (v + h*x) (w + h*y) (u + h*z) +
    y * PB s t (v + h*x) (w + h*y) (u + h*z) +
    z * PC s t (v + h*x) (w + h*y) (u + h*z)

def F2 (s t v w u x y z : ℝ) : ℝ → ℝ :=
  fun h =>
    x^2 * PAA s t (v + h*x) (w + h*y) (u + h*z) +
    y^2 * PAA s t (v + h*x) (w + h*y) (u + h*z) +
    z^2 * PCC s t (v + h*x) (w + h*y) (u + h*z) +
    2*x*y * PAB s t (v + h*x) (w + h*y) (u + h*z) +
    2*x*z * PAC s t (v + h*x) (w + h*y) (u + h*z) +
    2*y*z * PBC s t (v + h*x) (w + h*y) (u + h*z)

def F3 (s t v w u x y z : ℝ) : ℝ → ℝ :=
  fun h =>
    (x^3 + 3*x*y^2) * G1 s t (v + h*x) (w + h*y) (u + h*z) +
    (3*x^2*y + y^3) * G2 s t (v + h*x) (w + h*y) (u + h*z) +
    (3*x^2*z + 3*y^2*z + z^3) * G3 s t (v + h*x) (w + h*y) (u + h*z) +
    6*x*y*z * G4 s t (v + h*x) (w + h*y) (u + h*z) +
    3*x*z^2 * G5 s t (v + h*x) (w + h*y) (u + h*z) +
    3*y*z^2 * G6 s t (v + h*x) (w + h*y) (u + h*z)

lemma deriv_F0 (s t v w u x y z h : ℝ) : deriv (F0 s t v w u x y z) h = F1 s t v w u x y z h := by
  unfold F0 F1 PA PB PC angleDot
  simp (discharger := fun_prop)
  ring_nf

lemma deriv_F1 (s t v w u x y z h : ℝ) : deriv (F1 s t v w u x y z) h = F2 s t v w u x y z h := by
  unfold F1 F2 PA PB PC PAA PAB PAC PBC PCC
  simp (discharger := fun_prop)
  ring_nf

lemma deriv_F2 (s t v w u x y z h : ℝ) : deriv (F2 s t v w u x y z) h = F3 s t v w u x y z h := by
  unfold F2 F3 PAA PAB PAC PBC PCC G1 G2 G3 G4 G5 G6
  simp (discharger := fun_prop)
  ring_nf

end
end M432

namespace M432

open Sphere.Tasks

noncomputable section

lemma deriv_F0_fun (s t v w u x y z : ℝ) :
    deriv (F0 s t v w u x y z) = F1 s t v w u x y z := by
  funext h
  exact deriv_F0 s t v w u x y z h

lemma deriv_F1_fun (s t v w u x y z : ℝ) :
    deriv (F1 s t v w u x y z) = F2 s t v w u x y z := by
  funext h
  exact deriv_F1 s t v w u x y z h

lemma deriv_F2_fun (s t v w u x y z : ℝ) :
    deriv (F2 s t v w u x y z) = F3 s t v w u x y z := by
  funext h
  exact deriv_F2 s t v w u x y z h

lemma iteratedDeriv_one_F0 (s t v w u x y z : ℝ) :
    iteratedDeriv 1 (F0 s t v w u x y z) = F1 s t v w u x y z := by
  rw [iteratedDeriv_one]
  exact deriv_F0_fun s t v w u x y z

lemma iteratedDeriv_two_F0 (s t v w u x y z : ℝ) :
    iteratedDeriv 2 (F0 s t v w u x y z) = F2 s t v w u x y z := by
  rw [iteratedDeriv_succ, iteratedDeriv_one_F0]
  exact deriv_F1_fun s t v w u x y z

lemma iteratedDeriv_three_F0 (s t v w u x y z : ℝ) :
    iteratedDeriv 3 (F0 s t v w u x y z) = F3 s t v w u x y z := by
  rw [iteratedDeriv_succ, iteratedDeriv_two_F0]
  exact deriv_F2_fun s t v w u x y z

lemma contDiff_F0 (s t v w u x y z : ℝ) (n : ℕ) :
    ContDiff ℝ n (F0 s t v w u x y z) := by
  unfold F0 angleDot
  fun_prop

end
end M432

namespace M432

open Sphere Sphere.Tasks M432Bounds

lemma abs_mul_le_abs_of_abs_le_one {a b : ℝ} (hb : |b| ≤ 1) : |a * b| ≤ |a| := by
  rw [abs_mul]
  calc |a| * |b| ≤ |a| * 1 := by
        gcongr
    _ = |a| := by ring

lemma abs_sum6_le (a b c d e f : ℝ) :
    |a+b+c+d+e+f| ≤ |a|+|b|+|c|+|d|+|e|+|f| := by
  have h1 := abs_add_le (a+b+c+d+e) f
  have h2 := abs_add_le (a+b+c+d) e
  have h3 := abs_add_le (a+b+c) d
  have h4 := abs_add_le (a+b) c
  have h5 := abs_add_le a b
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  have hd := abs_nonneg d
  have he := abs_nonneg e
  have hf := abs_nonneg f
  linarith

lemma abs_PAA_le (s t A B C : ℝ) (hs : |s| = 1) (ht : |t| = 1) :
    |PAA s t A B C| ≤ 1 := by
  unfold PAA
  have h := bound_two_cos A B C s t hs ht
  have heq : -t * Real.cos A * Real.cos B * Real.cos C - s * Real.sin A * Real.sin B
      = -(t * Real.cos A * Real.cos B * Real.cos C + s * Real.sin A * Real.sin B) := by ring
  rw [heq, abs_neg]
  exact h

lemma abs_PAB_le (s t A B C : ℝ) (hs : |s| = 1) (ht : |t| = 1) :
    |PAB s t A B C| ≤ 1 := by
  unfold PAB
  exact bound_two_sin A B C s t hs ht

lemma abs_PAC_le (s t A B C : ℝ) (hs : |s| = 1) (ht : |t| = 1) :
    |PAC s t A B C| ≤ 1 := by
  unfold PAC
  have heq : t * Real.sin A * Real.cos B * Real.sin C
      = t * (Real.sin A * Real.cos B * Real.sin C) := by ring
  rw [heq, abs_mul, ht, one_mul]
  exact abs_prod3_le_one (Real.abs_sin_le_one A) (Real.abs_cos_le_one B) (Real.abs_sin_le_one C)

lemma abs_PBC_le (s t A B C : ℝ) (hs : |s| = 1) (ht : |t| = 1) :
    |PBC s t A B C| ≤ 1 := by
  unfold PBC
  have heq : t * Real.cos A * Real.sin B * Real.sin C
      = t * (Real.cos A * Real.sin B * Real.sin C) := by ring
  rw [heq, abs_mul, ht, one_mul]
  exact abs_prod3_le_one (Real.abs_cos_le_one A) (Real.abs_sin_le_one B) (Real.abs_sin_le_one C)

lemma abs_PCC_le (s t A B C : ℝ) (hs : |s| = 1) (ht : |t| = 1) :
    |PCC s t A B C| ≤ 1 := by
  unfold PCC
  have heq : -t * Real.cos A * Real.cos B * Real.cos C
      = -(t * (Real.cos A * Real.cos B * Real.cos C)) := by ring
  rw [heq, abs_neg, abs_mul, ht, one_mul]
  exact bound_cos_cos_cos A B C

lemma abs_G1_le (s t A B C : ℝ) (hs : |s| = 1) (ht : |t| = 1) :
    |G1 s t A B C| ≤ 1 := by
  unfold G1
  exact bound_three A B C s t hs ht

lemma abs_G2_le (s t A B C : ℝ) (hs : |s| = 1) (ht : |t| = 1) :
    |G2 s t A B C| ≤ 1 := by
  unfold G2
  exact bound_three' A B C s t hs ht

lemma abs_G3_le (s t A B C : ℝ) (hs : |s| = 1) (ht : |t| = 1) :
    |G3 s t A B C| ≤ 1 := by
  unfold G3
  have heq : t * Real.sin C * Real.cos A * Real.cos B
      = t * (Real.sin C * Real.cos A * Real.cos B) := by ring
  rw [heq, abs_mul, ht, one_mul]
  exact abs_prod3_le_one (Real.abs_sin_le_one C) (Real.abs_cos_le_one A) (Real.abs_cos_le_one B)

lemma abs_G4_le (s t A B C : ℝ) (hs : |s| = 1) (ht : |t| = 1) :
    |G4 s t A B C| ≤ 1 := by
  unfold G4
  have heq : -t * Real.sin A * Real.sin B * Real.sin C
      = -(t * (Real.sin A * Real.sin B * Real.sin C)) := by ring
  rw [heq, abs_neg, abs_mul, ht, one_mul]
  exact bound_sin_sin_sin A B C

lemma abs_G5_le (s t A B C : ℝ) (hs : |s| = 1) (ht : |t| = 1) :
    |G5 s t A B C| ≤ 1 := by
  unfold G5
  have heq : t * Real.sin A * Real.cos B * Real.cos C
      = t * (Real.sin A * Real.cos B * Real.cos C) := by ring
  rw [heq, abs_mul, ht, one_mul]
  exact abs_prod3_le_one (Real.abs_sin_le_one A) (Real.abs_cos_le_one B) (Real.abs_cos_le_one C)

lemma abs_G6_le (s t A B C : ℝ) (hs : |s| = 1) (ht : |t| = 1) :
    |G6 s t A B C| ≤ 1 := by
  unfold G6
  have heq : t * Real.sin B * Real.cos A * Real.cos C
      = t * (Real.sin B * Real.cos A * Real.cos C) := by ring
  rw [heq, abs_mul, ht, one_mul]
  exact abs_prod3_le_one (Real.abs_sin_le_one B) (Real.abs_cos_le_one A) (Real.abs_cos_le_one C)

lemma abs_F2_le_sum (s t v w u x y z h : ℝ) (hs : Sign s) (ht : Sign t) :
    |F2 s t v w u x y z h| ≤ (|x| + |y| + |z|)^2 := by
  have hs1 : |s| = 1 := abs_sign_eq_one hs
  have ht1 : |t| = 1 := abs_sign_eq_one ht
  set A := v + h * x
  set B := w + h * y
  set C := u + h * z
  have hPAA := abs_PAA_le s t A B C hs1 ht1
  have hPAB := abs_PAB_le s t A B C hs1 ht1
  have hPAC := abs_PAC_le s t A B C hs1 ht1
  have hPBC := abs_PBC_le s t A B C hs1 ht1
  have hPCC := abs_PCC_le s t A B C hs1 ht1
  have htri := abs_sum6_le
    (x^2 * PAA s t A B C) (y^2 * PAA s t A B C) (z^2 * PCC s t A B C)
    (2*x*y * PAB s t A B C) (2*x*z * PAC s t A B C) (2*y*z * PBC s t A B C)
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  have hz := abs_nonneg z
  have h1 : |x^2 * PAA s t A B C| ≤ |x|^2 := by
    have h := abs_mul_le_abs_of_abs_le_one (a := x^2) hPAA
    simpa [abs_pow] using h
  have h2 : |y^2 * PAA s t A B C| ≤ |y|^2 := by
    have h := abs_mul_le_abs_of_abs_le_one (a := y^2) hPAA
    simpa [abs_pow] using h
  have h3 : |z^2 * PCC s t A B C| ≤ |z|^2 := by
    have h := abs_mul_le_abs_of_abs_le_one (a := z^2) hPCC
    simpa [abs_pow] using h
  have h4 : |2*x*y * PAB s t A B C| ≤ 2* |x| * |y| := by
    have hxy : |2*x*y| = 2* |x| * |y| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc |2*x*y * PAB s t A B C| ≤ |2*x*y| := abs_mul_le_abs_of_abs_le_one hPAB
      _ = 2* |x| * |y| := hxy
  have h5 : |2*x*z * PAC s t A B C| ≤ 2* |x| * |z| := by
    have hxz : |2*x*z| = 2* |x| * |z| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc |2*x*z * PAC s t A B C| ≤ |2*x*z| := abs_mul_le_abs_of_abs_le_one hPAC
      _ = 2* |x| * |z| := hxz
  have h6 : |2*y*z * PBC s t A B C| ≤ 2* |y| * |z| := by
    have hyz : |2*y*z| = 2* |y| * |z| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc |2*y*z * PBC s t A B C| ≤ |2*y*z| := abs_mul_le_abs_of_abs_le_one hPBC
      _ = 2* |y| * |z| := hyz
  unfold F2
  change |x^2 * PAA s t A B C + y^2 * PAA s t A B C + z^2 * PCC s t A B C +
    2*x*y * PAB s t A B C + 2*x*z * PAC s t A B C + 2*y*z * PBC s t A B C| ≤ _
  have hsq : (|x| + |y| + |z|)^2 =
      |x|^2 + |y|^2 + |z|^2 + 2* |x| * |y| + 2* |x| * |z| + 2* |y| * |z| := by ring
  rw [hsq]
  linarith

lemma abs_F3_le_sum (s t v w u x y z h : ℝ) (hs : Sign s) (ht : Sign t) :
    |F3 s t v w u x y z h| ≤ (|x| + |y| + |z|)^3 := by
  have hs1 : |s| = 1 := abs_sign_eq_one hs
  have ht1 : |t| = 1 := abs_sign_eq_one ht
  set A := v + h * x
  set B := w + h * y
  set C := u + h * z
  have hG1 := abs_G1_le s t A B C hs1 ht1
  have hG2 := abs_G2_le s t A B C hs1 ht1
  have hG3 := abs_G3_le s t A B C hs1 ht1
  have hG4 := abs_G4_le s t A B C hs1 ht1
  have hG5 := abs_G5_le s t A B C hs1 ht1
  have hG6 := abs_G6_le s t A B C hs1 ht1
  have htri := abs_sum6_le
    ((x^3 + 3*x*y^2) * G1 s t A B C)
    ((3*x^2*y + y^3) * G2 s t A B C)
    ((3*x^2*z + 3*y^2*z + z^3) * G3 s t A B C)
    (6*x*y*z * G4 s t A B C)
    (3*x*z^2 * G5 s t A B C)
    (3*y*z^2 * G6 s t A B C)
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  have hz := abs_nonneg z
  have h1 : |(x^3 + 3*x*y^2) * G1 s t A B C| ≤ |x|^3 + 3* |x| * |y|^2 := by
    calc |(x^3 + 3*x*y^2) * G1 s t A B C| ≤ |x^3 + 3*x*y^2| :=
          abs_mul_le_abs_of_abs_le_one hG1
      _ ≤ |x^3| + |3*x*y^2| := abs_add_le _ _
      _ = |x|^3 + 3* |x| * |y|^2 := by
          rw [abs_pow, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  have h2 : |(3*x^2*y + y^3) * G2 s t A B C| ≤ 3* |x|^2* |y| + |y|^3 := by
    calc |(3*x^2*y + y^3) * G2 s t A B C| ≤ |3*x^2*y + y^3| :=
          abs_mul_le_abs_of_abs_le_one hG2
      _ ≤ |3*x^2*y| + |y^3| := abs_add_le _ _
      _ = 3* |x|^2* |y| + |y|^3 := by
          rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  have h3 : |(3*x^2*z + 3*y^2*z + z^3) * G3 s t A B C| ≤
      3* |x|^2* |z| + 3* |y|^2* |z| + |z|^3 := by
    have hcoef : |3*x^2*z + 3*y^2*z + z^3| ≤ 3* |x|^2* |z| + 3* |y|^2* |z| + |z|^3 := by
      have hs1 := abs_add_le (3*x^2*z + 3*y^2*z) (z^3)
      have hs2 := abs_add_le (3*x^2*z) (3*y^2*z)
      have e1 : |3*x^2*z| = 3* |x|^2* |z| := by
        rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 3)]
      have e2 : |3*y^2*z| = 3* |y|^2* |z| := by
        rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 3)]
      have e3 : |z^3| = |z|^3 := by rw [abs_pow]
      have hz3 := abs_nonneg (z^3)
      have h3x := abs_nonneg (3*x^2*z)
      have h3y := abs_nonneg (3*y^2*z)
      linarith
    calc |(3*x^2*z + 3*y^2*z + z^3) * G3 s t A B C|
        ≤ |3*x^2*z + 3*y^2*z + z^3| := abs_mul_le_abs_of_abs_le_one hG3
      _ ≤ _ := hcoef
  have h4 : |6*x*y*z * G4 s t A B C| ≤ 6* |x| * |y| * |z| := by
    have hcoef : |6*x*y*z| = 6* |x| * |y| * |z| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6)]
    calc |6*x*y*z * G4 s t A B C| ≤ |6*x*y*z| := abs_mul_le_abs_of_abs_le_one hG4
      _ = 6* |x| * |y| * |z| := hcoef
  have h5 : |3*x*z^2 * G5 s t A B C| ≤ 3* |x| * |z|^2 := by
    have hcoef : |3*x*z^2| = 3* |x| * |z|^2 := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    calc |3*x*z^2 * G5 s t A B C| ≤ |3*x*z^2| := abs_mul_le_abs_of_abs_le_one hG5
      _ = 3* |x| * |z|^2 := hcoef
  have h6 : |3*y*z^2 * G6 s t A B C| ≤ 3* |y| * |z|^2 := by
    have hcoef : |3*y*z^2| = 3* |y| * |z|^2 := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    calc |3*y*z^2 * G6 s t A B C| ≤ |3*y*z^2| := abs_mul_le_abs_of_abs_le_one hG6
      _ = 3* |y| * |z|^2 := hcoef
  unfold F3
  change |(x^3 + 3*x*y^2) * G1 s t A B C +
    (3*x^2*y + y^3) * G2 s t A B C +
    (3*x^2*z + 3*y^2*z + z^3) * G3 s t A B C +
    6*x*y*z * G4 s t A B C +
    3*x*z^2 * G5 s t A B C +
    3*y*z^2 * G6 s t A B C| ≤ _
  have hcube : (|x| + |y| + |z|)^3 =
      |x|^3 + |y|^3 + |z|^3 + 3* |x|^2* |y| + 3* |x| * |y|^2 +
      3* |x|^2* |z| + 3* |x| * |z|^2 + 3* |y|^2* |z| + 3* |y| * |z|^2 +
      6* |x| * |y| * |z| := by ring
  rw [hcube]
  linarith

lemma abs_F2_le (s t v w u x y z R S W h : ℝ) (hs : Sign s) (ht : Sign t)
    (hx : |x| ≤ R) (hy : |y| ≤ S) (hz : |z| ≤ W) (hR : 0 ≤ R) :
    |F2 s t v w u x y z h| ≤ (R + S + W)^2 := by
  have h := abs_F2_le_sum s t v w u x y z h hs ht
  have hR0 : 0 ≤ R := hR
  have hS0 : 0 ≤ S := le_trans (abs_nonneg y) hy
  have hW0 : 0 ≤ W := le_trans (abs_nonneg z) hz
  have hsum : |x| + |y| + |z| ≤ R + S + W := by linarith
  have hnn : 0 ≤ |x| + |y| + |z| := by positivity
  have hpow : (|x| + |y| + |z|)^2 ≤ (R + S + W)^2 := by
    exact pow_le_pow_left₀ hnn hsum 2
  linarith

lemma abs_F3_le (s t v w u x y z R S W h : ℝ) (hs : Sign s) (ht : Sign t)
    (hx : |x| ≤ R) (hy : |y| ≤ S) (hz : |z| ≤ W) (hR : 0 ≤ R) :
    |F3 s t v w u x y z h| ≤ (R + S + W)^3 := by
  have h := abs_F3_le_sum s t v w u x y z h hs ht
  have hS0 : 0 ≤ S := le_trans (abs_nonneg y) hy
  have hW0 : 0 ≤ W := le_trans (abs_nonneg z) hz
  have hsum : |x| + |y| + |z| ≤ R + S + W := by linarith
  have hnn : 0 ≤ |x| + |y| + |z| := by positivity
  have hpow : (|x| + |y| + |z|)^3 ≤ (R + S + W)^3 := by
    exact pow_le_pow_left₀ hnn hsum 3
  linarith

end M432

namespace M432Alg

lemma mul_le_mul_max0 {u A c : ℝ} (hu0 : 0 ≤ u) (hA : 0 ≤ A) (huA : u ≤ A) :
    u * c ≤ A * max 0 c := by
  by_cases hc : 0 ≤ c
  · rw [max_eq_right hc]
    exact mul_le_mul_of_nonneg_right huA hc
  · have hcl : c < 0 := not_le.mp hc
    rw [max_eq_left (le_of_lt hcl), mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hu0 (le_of_lt hcl)

lemma pure_quad_bound (x y R S f0 : ℝ) (hx : |x| ≤ R) (hy : |y| ≤ S) :
    -((x^2 + y^2) * f0 / 2) ≥ -((R^2 + S^2) * max 0 f0 / 2) := by
  have hx2 : x^2 ≤ R^2 := by
    have hR : 0 ≤ R := le_trans (abs_nonneg x) hx
    have hx' : |x| ≤ |R| := by rwa [abs_of_nonneg hR]
    exact sq_le_sq.mpr hx'
  have hy2 : y^2 ≤ S^2 := by
    have hS : 0 ≤ S := le_trans (abs_nonneg y) hy
    have hy' : |y| ≤ |S| := by rwa [abs_of_nonneg hS]
    exact sq_le_sq.mpr hy'
  have hu0 : 0 ≤ x^2 + y^2 := by positivity
  have hA0 : 0 ≤ R^2 + S^2 := by positivity
  have huA : x^2 + y^2 ≤ R^2 + S^2 := by linarith
  have h := mul_le_mul_max0 hu0 hA0 huA (c := f0)
  linarith

lemma mixed_max_le (a b c lam mu nu : ℝ)
    (hl : |lam| ≤ 1) (hm : |mu| ≤ 1) (hn : |nu| ≤ 1) :
    a*lam*mu + b*lam*nu + c*mu*nu ≤ max (a + |b+c|) (-a + |b-c|) := by
  obtain ⟨hl1, hl2⟩ := abs_le.mp hl
  obtain ⟨hm1, hm2⟩ := abs_le.mp hm
  obtain ⟨hn1, hn2⟩ := abs_le.mp hn
  have h1l : 0 ≤ 1 + lam := by linarith
  have h2l : 0 ≤ 1 - lam := by linarith
  have h1m : 0 ≤ 1 + mu := by linarith
  have h2m : 0 ≤ 1 - mu := by linarith
  have h1n : 0 ≤ 1 + nu := by linarith
  have h2n : 0 ≤ 1 - nu := by linarith
  let S1 := a + b + c
  let S2 := a - b - c
  let S3 := -a + b - c
  let S4 := -a - b + c
  let M := max (a + |b+c|) (-a + |b-c|)
  have hS1 : S1 ≤ M := by
    have h : b + c ≤ |b + c| := le_abs_self _
    dsimp [S1, M]
    calc a + b + c = a + (b + c) := by ring
      _ ≤ a + |b+c| := by linarith
      _ ≤ max (a + |b+c|) (-a + |b-c|) := le_max_left _ _
  have hS2 : S2 ≤ M := by
    have h : -(b + c) ≤ |b + c| := neg_le_abs _
    dsimp [S2, M]
    calc a - b - c = a + -(b + c) := by ring
      _ ≤ a + |b+c| := by linarith
      _ ≤ max (a + |b+c|) (-a + |b-c|) := le_max_left _ _
  have hS3 : S3 ≤ M := by
    have h : b - c ≤ |b - c| := le_abs_self _
    dsimp [S3, M]
    calc -a + b - c = -a + (b - c) := by ring
      _ ≤ -a + |b-c| := by linarith
      _ ≤ max (a + |b+c|) (-a + |b-c|) := le_max_right _ _
  have hS4 : S4 ≤ M := by
    have h : -(b - c) ≤ |b - c| := neg_le_abs _
    dsimp [S4, M]
    calc -a - b + c = -a + -(b - c) := by ring
      _ ≤ -a + |b-c| := by linarith
      _ ≤ max (a + |b+c|) (-a + |b-c|) := le_max_right _ _
  let w1 := ((1 + lam)*(1 + mu)*(1 + nu) + (1 - lam)*(1 - mu)*(1 - nu))/8
  let w2 := ((1 + lam)*(1 + mu)*(1 - nu) + (1 - lam)*(1 - mu)*(1 + nu))/8
  let w3 := ((1 + lam)*(1 - mu)*(1 + nu) + (1 - lam)*(1 + mu)*(1 - nu))/8
  let w4 := ((1 + lam)*(1 - mu)*(1 - nu) + (1 - lam)*(1 + mu)*(1 + nu))/8
  have hw1 : 0 ≤ w1 := by
    dsimp [w1]
    exact div_nonneg (by positivity) (by norm_num)
  have hw2 : 0 ≤ w2 := by
    dsimp [w2]
    exact div_nonneg (by positivity) (by norm_num)
  have hw3 : 0 ≤ w3 := by
    dsimp [w3]
    exact div_nonneg (by positivity) (by norm_num)
  have hw4 : 0 ≤ w4 := by
    dsimp [w4]
    exact div_nonneg (by positivity) (by norm_num)
  have hid : a*lam*mu + b*lam*nu + c*mu*nu = w1*S1 + w2*S2 + w3*S3 + w4*S4 := by
    dsimp [w1, w2, w3, w4, S1, S2, S3, S4]
    ring
  rw [hid]
  calc w1*S1 + w2*S2 + w3*S3 + w4*S4
      ≤ w1*M + w2*M + w3*M + w4*M := by
        gcongr
      _ = (w1 + w2 + w3 + w4) * M := by ring
      _ = M := by
        have hws : w1 + w2 + w3 + w4 = 1 := by
          dsimp [w1, w2, w3, w4]
          ring
        rw [hws, one_mul]

end M432Alg

namespace M432Alg

lemma norm_le_one_div (x R : ℝ) (hx : |x| ≤ R) :
    |(if R = 0 then (0:ℝ) else x / R)| ≤ 1 := by
  by_cases hR : R = 0
  · simp [hR]
  · rw [if_neg hR]
    have hR0 : 0 ≤ R := le_trans (abs_nonneg x) hx
    have hRpos : 0 < R := lt_of_le_of_ne hR0 (Ne.symm hR)
    rw [abs_div, abs_of_pos hRpos]
    exact (div_le_one hRpos).mpr hx

lemma eq_mul_div_self (x R : ℝ) (hx : |x| ≤ R) :
    x = R * (if R = 0 then (0:ℝ) else x / R) := by
  by_cases hR : R = 0
  · rw [if_pos hR, mul_zero]
    have hx0 : |x| ≤ 0 := by simpa [hR] using hx
    have hxeq : x = 0 := abs_eq_zero.mp (le_antisymm hx0 (abs_nonneg x))
    rw [hxeq]
  · rw [if_neg hR]
    field_simp

lemma mixed_quad_bound (Q P T R S W x y z a b c : ℝ)
    (ha : a = -Q*R*S) (hb : b = -P*R*W) (hc : c = -T*S*W)
    (hx : |x| ≤ R) (hy : |y| ≤ S) (hz : |z| ≤ W) :
    - max (a + |b + c|) (-a + |b - c|) ≤ Q*x*y + P*x*z + T*y*z := by
  let lam := if R = 0 then (0:ℝ) else x / R
  let mu := if S = 0 then (0:ℝ) else y / S
  let nu := if W = 0 then (0:ℝ) else z / W
  have hlx : x = R * lam := eq_mul_div_self x R hx
  have hmy : y = S * mu := eq_mul_div_self y S hy
  have hnz : z = W * nu := eq_mul_div_self z W hz
  have hl : |lam| ≤ 1 := norm_le_one_div x R hx
  have hm : |mu| ≤ 1 := norm_le_one_div y S hy
  have hn : |nu| ≤ 1 := norm_le_one_div z W hz
  have hmax := mixed_max_le a b c lam mu nu hl hm hn
  have heq : Q*x*y + P*x*z + T*y*z = -(a*lam*mu + b*lam*nu + c*mu*nu) := by
    rw [hlx, hmy, hnz]
    subst ha; subst hb; subst hc
    ring
  rw [heq]
  linarith

end M432Alg

namespace M432D8
open Sphere Sphere.Tasks

/-! ### Sign and symmetry lemmas -/

lemma Sign.sq' {s : ℝ} (h : Sign s) : s ^ 2 = 1 := by
  rcases h with rfl | rfl <;> norm_num

lemma Sign.abs' {s : ℝ} (h : Sign s) : |s| = 1 := by
  rcases h with rfl | rfl <;> norm_num

lemma angleDot_shift_v_pi (s t v w u : ℝ) :
    angleDot s t (v + Real.pi) w u = - angleDot s t v w u := by
  unfold angleDot
  rw [Real.cos_add_pi, Real.sin_add_pi]
  ring

lemma angleDot_shift_w_pi (s t v w u : ℝ) :
    angleDot s t v (w + Real.pi) u = - angleDot s t v w u := by
  unfold angleDot
  rw [Real.cos_add_pi, Real.sin_add_pi]
  ring

lemma angleDot_shift_vw_pi (s t v w u : ℝ) :
    angleDot s t (v + Real.pi) (w + Real.pi) u = angleDot s t v w u := by
  unfold angleDot
  rw [Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi, Real.sin_add_pi]
  ring

lemma angleDot_shift_u_pi (s t v w u : ℝ) :
    angleDot s t v w (u + Real.pi) =
      angleDot s t v w u - 2 * t * Real.cos v * Real.cos w * Real.cos u := by
  unfold angleDot
  rw [Real.cos_add_pi]
  ring

lemma angleDot_neg_neg_vw (s t v w u : ℝ) :
    angleDot s t (-v) (-w) u = angleDot s t v w u := by
  unfold angleDot
  rw [Real.cos_neg, Real.cos_neg, Real.sin_neg, Real.sin_neg]
  ring

lemma angleDot_neg_st (s t v w u : ℝ) :
    angleDot (-s) (-t) v w u = - angleDot s t v w u := by
  unfold angleDot
  ring

lemma angleDot_swap_vw (s t v w u : ℝ) :
    angleDot s t w v u = angleDot s t v w u := by
  unfold angleDot
  ring

/-! ### Zero-radius and degenerate cases -/

lemma eq_zero_of_abs_le_zero {x : ℝ} (h : |x| ≤ 0) : x = 0 := by
  have hx := abs_nonneg x
  exact abs_eq_zero.mp (le_antisymm h hx)

lemma eq_zero_of_abs_le_zero_right {x R : ℝ} (hR : R = 0) (h : |x| ≤ R) : x = 0 :=
  eq_zero_of_abs_le_zero (by simpa [hR] using h)

lemma degenerate_all_zero {x y z R S W : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ S) (hz : |z| ≤ W)
    (hD : R + S + W = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hR : 0 ≤ R := le_trans (abs_nonneg x) hx
  have hS : 0 ≤ S := le_trans (abs_nonneg y) hy
  have hW : 0 ≤ W := le_trans (abs_nonneg z) hz
  refine ⟨eq_zero_of_abs_le_zero (by linarith), eq_zero_of_abs_le_zero (by linarith),
    eq_zero_of_abs_le_zero (by linarith)⟩

/-! ### Division-free endpoint bound on the box -/

lemma linear_endpoint_min (a x L U : ℝ) (hLU : L ≤ U) (hx : L ≤ x ∧ x ≤ U) :
    min (a * L) (a * U) ≤ a * x := by
  rcases le_total 0 a with ha | ha
  · have : a * L ≤ a * x := mul_le_mul_of_nonneg_left hx.1 ha
    exact le_trans (min_le_left _ _) this
  · have : a * U ≤ a * x := mul_le_mul_of_nonpos_left hx.2 ha
    exact le_trans (min_le_right _ _) this

lemma min_add_const (A B c : ℝ) : min (A + c) (B + c) = min A B + c := by
  rcases le_total A B with h | h <;> simp [min_eq_left, min_eq_right, h]

lemma linear_endpoint_min_affine (a c x L U : ℝ) (hLU : L ≤ U) (hx : L ≤ x ∧ x ≤ U) :
    min (a * L + c) (a * U + c) ≤ a * x + c := by
  rw [min_add_const]
  have h := linear_endpoint_min a x L U hLU hx
  linarith

lemma bilinear_box_lower (Q P T R S W x y z : ℝ)
    (hx : |x| ≤ R) (hy : |y| ≤ S) (hz : |z| ≤ W) :
    - max ((-Q*R*S) + |(-P*R*W) + (-T*S*W)|)
          (-(-Q*R*S) + |(-P*R*W) - (-T*S*W)|)
      ≤ Q*x*y + P*x*z + T*y*z := by
  set a := -Q*R*S
  set b := -P*R*W
  set c := -T*S*W
  set M := max (a + |b+c|) (-a + |b-c|)
  have hR : -R ≤ x ∧ x ≤ R := abs_le.mp hx
  have hS : -S ≤ y ∧ y ≤ S := abs_le.mp hy
  have hW : -W ≤ z ∧ z ≤ W := abs_le.mp hz
  have stepx : min (Q*R*y + P*R*z + T*y*z) (Q*(-R)*y + P*(-R)*z + T*y*z)
      ≤ Q*x*y + P*x*z + T*y*z := by
    have h := linear_endpoint_min_affine (Q*y + P*z) (T*y*z) x (-R) R (by linarith) hR
    have h' : min ((Q*y + P*z) * R + T*y*z) ((Q*y + P*z) * (-R) + T*y*z)
        ≤ (Q*y + P*z) * x + T*y*z := by simpa [min_comm] using h
    calc min (Q*R*y + P*R*z + T*y*z) (Q*(-R)*y + P*(-R)*z + T*y*z)
        = min ((Q*y + P*z) * R + T*y*z) ((Q*y + P*z) * (-R) + T*y*z) := by congr 1 <;> ring
      _ ≤ (Q*y + P*z) * x + T*y*z := h'
      _ = Q*x*y + P*x*z + T*y*z := by ring
  have stepy (e : ℝ) : min (Q*e*S + P*e*z + T*S*z) (Q*e*(-S) + P*e*z + T*(-S)*z)
      ≤ Q*e*y + P*e*z + T*y*z := by
    have h := linear_endpoint_min_affine (Q*e + T*z) (P*e*z) y (-S) S (by linarith) hS
    have h' : min ((Q*e + T*z) * S + P*e*z) ((Q*e + T*z) * (-S) + P*e*z)
        ≤ (Q*e + T*z) * y + P*e*z := by simpa [min_comm] using h
    calc min (Q*e*S + P*e*z + T*S*z) (Q*e*(-S) + P*e*z + T*(-S)*z)
        = min ((Q*e + T*z) * S + P*e*z) ((Q*e + T*z) * (-S) + P*e*z) := by congr 1 <;> ring
      _ ≤ (Q*e + T*z) * y + P*e*z := h'
      _ = Q*e*y + P*e*z + T*y*z := by ring
  have stepz (e f : ℝ) : min (Q*e*f + P*e*W + T*f*W) (Q*e*f + P*e*(-W) + T*f*(-W))
      ≤ Q*e*f + P*e*z + T*f*z := by
    have h := linear_endpoint_min_affine (P*e + T*f) (Q*e*f) z (-W) W (by linarith) hW
    have h' : min ((P*e + T*f) * W + Q*e*f) ((P*e + T*f) * (-W) + Q*e*f)
        ≤ (P*e + T*f) * z + Q*e*f := by simpa [min_comm] using h
    calc min (Q*e*f + P*e*W + T*f*W) (Q*e*f + P*e*(-W) + T*f*(-W))
        = min ((P*e + T*f) * W + Q*e*f) ((P*e + T*f) * (-W) + Q*e*f) := by congr 1 <;> ring
      _ ≤ (P*e + T*f) * z + Q*e*f := h'
      _ = Q*e*f + P*e*z + T*f*z := by ring
  have h2 : min (min (Q*R*S + P*R*z + T*S*z) (Q*R*(-S) + P*R*z + T*(-S)*z))
              (min (Q*(-R)*S + P*(-R)*z + T*S*z) (Q*(-R)*(-S) + P*(-R)*z + T*(-S)*z))
      ≤ min (Q*R*y + P*R*z + T*y*z) (Q*(-R)*y + P*(-R)*z + T*y*z) :=
    min_le_min (stepy R) (stepy (-R))
  have h3 : min (min (min (Q*R*S + P*R*W + T*S*W) (Q*R*S + P*R*(-W) + T*S*(-W)))
                    (min (Q*R*(-S) + P*R*W + T*(-S)*W) (Q*R*(-S) + P*R*(-W) + T*(-S)*(-W))))
                (min (min (Q*(-R)*S + P*(-R)*W + T*S*W) (Q*(-R)*S + P*(-R)*(-W) + T*S*(-W)))
                    (min (Q*(-R)*(-S) + P*(-R)*W + T*(-S)*W) (Q*(-R)*(-S) + P*(-R)*(-W) + T*(-S)*(-W))))
      ≤ min (min (Q*R*S + P*R*z + T*S*z) (Q*R*(-S) + P*R*z + T*(-S)*z))
            (min (Q*(-R)*S + P*(-R)*z + T*S*z) (Q*(-R)*(-S) + P*(-R)*z + T*(-S)*z)) :=
    min_le_min (min_le_min (stepz R S) (stepz R (-S))) (min_le_min (stepz (-R) S) (stepz (-R) (-S)))
  have hchain : min (min (min (Q*R*S + P*R*W + T*S*W) (Q*R*S + P*R*(-W) + T*S*(-W)))
                    (min (Q*R*(-S) + P*R*W + T*(-S)*W) (Q*R*(-S) + P*R*(-W) + T*(-S)*(-W))))
                (min (min (Q*(-R)*S + P*(-R)*W + T*S*W) (Q*(-R)*S + P*(-R)*(-W) + T*S*(-W)))
                    (min (Q*(-R)*(-S) + P*(-R)*W + T*(-S)*W) (Q*(-R)*(-S) + P*(-R)*(-W) + T*(-S)*(-W))))
      ≤ Q*x*y + P*x*z + T*y*z := le_trans h3 (le_trans h2 stepx)
  -- each of the eight vertex values is ≥ -M
  have hvertex : ∀ e1 e2 e3 : ℝ, (e1 = 1 ∨ e1 = -1) → (e2 = 1 ∨ e2 = -1) → (e3 = 1 ∨ e3 = -1) →
      -M ≤ Q*(e1*R)*(e2*S) + P*(e1*R)*(e3*W) + T*(e2*S)*(e3*W) := by
    intro e1 e2 e3 h1 h2 h3
    have hb1 : b + c ≤ |b + c| := le_abs_self _
    have hb2 : -(b + c) ≤ |b + c| := neg_le_abs _
    have hb3 : b - c ≤ |b - c| := le_abs_self _
    have hb4 : -(b - c) ≤ |b - c| := neg_le_abs _
    have hM1 : a + |b + c| ≤ M := le_max_left _ _
    have hM2 : -a + |b - c| ≤ M := le_max_right _ _
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
      (simp only [one_mul, mul_one, mul_neg, neg_neg, neg_mul];
       simp only [M, a, b, c] at hb1 hb2 hb3 hb4 hM1 hM2;
       nlinarith [hb1, hb2, hb3, hb4, hM1, hM2])
  have hM : -M ≤ min (min (min (Q*R*S + P*R*W + T*S*W) (Q*R*S + P*R*(-W) + T*S*(-W)))
                    (min (Q*R*(-S) + P*R*W + T*(-S)*W) (Q*R*(-S) + P*R*(-W) + T*(-S)*(-W))))
                (min (min (Q*(-R)*S + P*(-R)*W + T*S*W) (Q*(-R)*S + P*(-R)*(-W) + T*S*(-W)))
                    (min (Q*(-R)*(-S) + P*(-R)*W + T*(-S)*W) (Q*(-R)*(-S) + P*(-R)*(-W) + T*(-S)*(-W)))) := by
    apply le_min
    · apply le_min
      · apply le_min
        · simpa only [one_mul, mul_one, mul_neg, neg_neg, neg_mul] using hvertex 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        · simpa only [one_mul, mul_one, mul_neg, neg_neg, neg_mul] using hvertex 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
      · apply le_min
        · simpa only [one_mul, mul_one, mul_neg, neg_neg, neg_mul] using hvertex 1 (-1) 1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
        · simpa only [one_mul, mul_one, mul_neg, neg_neg, neg_mul] using hvertex 1 (-1) (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
    · apply le_min
      · apply le_min
        · simpa only [one_mul, mul_one, mul_neg, neg_neg, neg_mul] using hvertex (-1) 1 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
        · simpa only [one_mul, mul_one, mul_neg, neg_neg, neg_mul] using hvertex (-1) 1 (-1) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
      · apply le_min
        · simpa only [one_mul, mul_one, mul_neg, neg_neg, neg_mul] using hvertex (-1) (-1) 1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
        · simpa only [one_mul, mul_one, mul_neg, neg_neg, neg_mul] using hvertex (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
  exact le_trans hM hchain

end M432D8
set_option maxHeartbeats 4000000

namespace M432Glue
open Sphere Sphere.Tasks
open M432 M432Bounds M432Alg M432Taylor

lemma pure_sq_bound (z W C : ℝ) (hz : |z| ≤ W) :
    -(W^2 * max 0 C / 2) ≤ -(C * z^2 / 2) := by
  have hW0 : 0 ≤ W := le_trans (abs_nonneg z) hz
  have hzabs : |z| ≤ |W| := by rwa [abs_of_nonneg hW0]
  have hz2 : z^2 ≤ W^2 := sq_le_sq.mpr hzabs
  have h := mul_le_mul_max0 (u := z^2) (A := W^2) (c := C) (by positivity) (by positivity) hz2
  linarith

lemma F2_zero_eq (s t v w u x y z : ℝ) :
    F2 s t v w u x y z 0 / 2 =
      -((x^2 + y^2) * angleDot s t v w u / 2)
        - (t * Real.cos v * Real.cos w * Real.cos u / 2) * z^2
        + (t * Real.sin v * Real.sin w * Real.cos u + s * Real.cos v * Real.cos w) * x * y
        + (t * Real.sin v * Real.cos w * Real.sin u) * x * z
        + (t * Real.cos v * Real.sin w * Real.sin u) * y * z := by
  unfold F2 PAA PCC PAB PAC PBC angleDot
  simp only [zero_mul, add_zero, mul_zero]
  ring

lemma center_bound (s t v w u x y z R S W a b c : ℝ)
    (hs : Sign s) (ht : Sign t)
    (hx : |x| ≤ R) (hy : |y| ≤ S) (hz : |z| ≤ W)
    (ha : a = -(t * Real.sin v * Real.sin w * Real.cos u + s * Real.cos v * Real.cos w) * R * S)
    (hb : b = -(t * Real.sin v * Real.cos w * Real.sin u) * R * W)
    (hc : c = -(t * Real.cos v * Real.sin w * Real.sin u) * S * W) :
    -((R^2 + S^2) * max 0 (angleDot s t v w u) / 2
      + W^2 * max 0 (t * Real.cos v * Real.cos w * Real.cos u) / 2
      + max (a + |b + c|) (-a + |b - c|))
      ≤ F2 s t v w u x y z 0 / 2 := by
  rw [F2_zero_eq]
  have h1 := pure_quad_bound x y R S (angleDot s t v w u) hx hy
  have h2 := pure_sq_bound z W (t * Real.cos v * Real.cos w * Real.cos u) hz
  have h3 := mixed_quad_bound (t * Real.sin v * Real.sin w * Real.cos u + s * Real.cos v * Real.cos w)
      (t * Real.sin v * Real.cos w * Real.sin u) (t * Real.cos v * Real.sin w * Real.sin u)
      R S W x y z a b c ha hb hc hx hy hz
  linarith

lemma max_neg_neg (A B : ℝ) : max (-A) (-B) = - min A B := by
  rcases le_total A B with h | h <;> simp [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h]

end M432Glue

namespace Sphere.Proofs
open Sphere Sphere.Tasks
open M432 M432Bounds M432Alg M432Taylor M432Glue

theorem verifiedM432 : M432 := by
  intro s t v w u x y z R S W hs ht hx hy hz
  let f : ℝ → ℝ := fun h => angleDot s t (v + h*x) (w + h*y) (u + h*z)
  let D : ℝ := R + S + W
  let a : ℝ := -(t*Real.sin v*Real.sin w*Real.cos u+s*Real.cos v*Real.cos w)*R*S
  let b : ℝ := -t*Real.sin v*Real.cos w*Real.sin u*R*W
  let c : ℝ := -t*Real.cos v*Real.sin w*Real.sin u*S*W
  let L : ℝ := (R^2+S^2)*max 0 (f 0)/2 + W^2*max 0 (t*Real.cos v*Real.cos w*Real.cos u)/2 +
    max (a+|b+c|) (-a+|b-c|) + D^3/6
  change f 0 + deriv f 0 - min (D^2/2) L ≤ f 1
  have hR : 0 ≤ R := le_trans (abs_nonneg x) hx
  have hf_eq : f = F0 s t v w u x y z := rfl
  have hCont3 : ContDiff ℝ 3 f := by
    rw [hf_eq]
    exact contDiff_F0 s t v w u x y z 3
  have hCont2 : ContDiff ℝ 2 f := by
    rw [hf_eq]
    exact contDiff_F0 s t v w u x y z 2
  have hD2 : ∀ q : ℝ, |iteratedDeriv 2 f q| ≤ D^2 := by
    intro q
    have h := abs_F2_le s t v w u x y z R S W q hs ht hx hy hz hR
    have h2 : iteratedDeriv 2 f q = F2 s t v w u x y z q := by
      rw [hf_eq]
      exact congrFun (iteratedDeriv_two_F0 s t v w u x y z) q
    rw [h2]
    have hD : D = R + S + W := rfl
    rw [hD]
    exact h
  have hD3 : ∀ q : ℝ, |iteratedDeriv 3 f q| ≤ D^3 := by
    intro q
    have h := abs_F3_le s t v w u x y z R S W q hs ht hx hy hz hR
    have h3 : iteratedDeriv 3 f q = F3 s t v w u x y z q := by
      rw [hf_eq]
      exact congrFun (iteratedDeriv_three_F0 s t v w u x y z) q
    rw [h3]
    have hD : D = R + S + W := rfl
    rw [hD]
    exact h
  have hT2 := taylor2_bound (f := f) hCont2 hD2
  have hT3 := taylor3_bound (f := f) hCont3 hD3
  have hbound1 : f 0 + deriv f 0 - D^2/2 ≤ f 1 := by
    have h := abs_le.mp hT2
    linarith
  have hcenter := center_bound s t v w u x y z R S W a b c hs ht hx hy hz (by ring) (by ring) (by ring)
  have hcenter' : -( (R^2 + S^2) * max 0 (f 0) / 2
      + W^2 * max 0 (t * Real.cos v * Real.cos w * Real.cos u) / 2
      + max (a + |b + c|) (-a + |b - c|)) ≤ iteratedDeriv 2 f 0 / 2 := by
    have h2 : iteratedDeriv 2 f 0 = F2 s t v w u x y z 0 := by
      rw [hf_eq]
      exact congrFun (iteratedDeriv_two_F0 s t v w u x y z) 0
    rw [h2]
    have hf0 : f 0 = angleDot s t v w u := by simp [f]
    rw [hf0]
    exact hcenter
  have hbound2 : f 0 + deriv f 0 - L ≤ f 1 := by
    have h := abs_le.mp hT3
    have hL : L = (R^2+S^2)*max 0 (f 0)/2 + W^2*max 0 (t*Real.cos v*Real.cos w*Real.cos u)/2 +
        max (a+|b+c|) (-a+|b-c|) + D^3/6 := rfl
    linarith
  have hA : -(D^2/2) ≤ f 1 - (f 0 + deriv f 0) := by linarith
  have hB : -L ≤ f 1 - (f 0 + deriv f 0) := by linarith
  have hmax := max_le hA hB
  rw [max_neg_neg] at hmax
  linarith

end Sphere.Proofs
