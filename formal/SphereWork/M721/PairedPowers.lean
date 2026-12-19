import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two-state recurrence, its endpoint interpretation, and tail bounds
used by the fixed-point certificate.  The state is polynomial even at
w = 0, where forming a divided difference by division would be invalid. -/
namespace Sphere.Proofs.M721Work

def pairState (t w : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | n+1 =>
    let p := pairState t w n
    (t*p.1+w^2*p.2,p.1+t*p.2)

def pairS (t w : ℝ) (n : ℕ) : ℝ := (pairState t w n).1
def pairL (t w : ℝ) (n : ℕ) : ℝ := (pairState t w n).2

lemma pairS_succ (t w : ℝ) (n : ℕ) :
    pairS t w (n+1) = t*pairS t w n+w^2*pairL t w n := rfl

lemma pairL_succ (t w : ℝ) (n : ℕ) :
    pairL t w (n+1) = pairS t w n+t*pairL t w n := rfl

lemma pair_plus (t w : ℝ) (n : ℕ) : pairS t w n+w*pairL t w n=(t+w)^n := by
  induction n with
  | zero => simp [pairS,pairL,pairState]
  | succ n ih =>
    rw [pow_succ,← ih,pairS_succ,pairL_succ]
    ring

lemma pair_minus (t w : ℝ) (n : ℕ) : pairS t w n-w*pairL t w n=(t-w)^n := by
  induction n with
  | zero => simp [pairS,pairL,pairState]
  | succ n ih =>
    rw [pow_succ,← ih,pairS_succ,pairL_succ]
    ring

lemma pair_nonnegative {t : ℝ} (w : ℝ) (ht : 0≤t) (n : ℕ) :
    0≤pairS t w n ∧ 0≤pairL t w n := by
  induction n with
  | zero => simp [pairS,pairL,pairState]
  | succ n ih =>
    rw [pairS_succ,pairL_succ]
    exact ⟨add_nonneg (mul_nonneg ht ih.1) (mul_nonneg (sq_nonneg w) ih.2),
      add_nonneg ih.1 (mul_nonneg ht ih.2)⟩

lemma pair_L_upper {t w : ℝ} (htw : w≤t) (n : ℕ) : w*pairL t w n ≤ pairS t w n := by
  exact sub_nonneg.mp (by rw [pair_minus]; exact pow_nonneg (sub_nonneg.mpr htw) n)

lemma pair_L_lower {t w : ℝ} (hw : 0≤w) (htw : w≤t) (n : ℕ) :
    ((n:ℝ)+1)*pairS t w (n+1) ≤ (t+(n:ℝ)*w)*pairL t w (n+1) := by
  induction n with
  | zero => simp [pairS,pairL,pairState]
  | succ n ih =>
    have hp := (pair_nonnegative w (hw.trans htw) (n+1)).2
    have extend : 0 ≤ (t+((n:ℝ)+2)*w)*pairL t w (n+1) -
        ((n:ℝ)+1)*pairS t w (n+1) := by
      have h := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by positivity) hw) hp
      nlinarith only [ih,h]
    rw [Nat.cast_succ,pairS_succ t w (n+1),pairL_succ t w (n+1)]
    have hf :
        (t + ((n:ℝ)+1)*w)*(pairS t w (n+1)+t*pairL t w (n+1)) -
          ((n:ℝ)+1+1)*(t*pairS t w (n+1)+w^2*pairL t w (n+1)) =
        (t-w)*((t+((n:ℝ)+2)*w)*pairL t w (n+1)-
          ((n:ℝ)+1)*pairS t w (n+1)) := by ring
    have hh := mul_nonneg (sub_nonneg.mpr htw) extend
    rw [← hf] at hh
    exact sub_nonneg.mp hh

/-- The lower bound used instead of separately enclosing L and S in the
positive-force cases.  The statement divides only by the positive endpoint. -/
lemma pair_L_lower_div {t w : ℝ} (ht : 0<t) (hw : 0≤w) (htw : w≤t) (n : ℕ) :
    (((n:ℝ)+1)/(t+(n:ℝ)*w))*pairS t w (n+1) ≤ pairL t w (n+1) := by
  have he : 0 < t+(n:ℝ)*w := add_pos_of_pos_of_nonneg ht (mul_nonneg (by positivity) hw)
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ he).mpr (by simpa only [mul_comm] using pair_L_lower hw htw n)

theorem geometric_tail_step {r : ℝ} (hr : 0≤r) (hr1 : r≤1)
    {N : ℕ} (hstart : (N:ℝ)*r ≤ (N:ℝ)-1) {n : ℕ} (hn : N≤n+1) :
    ((n:ℝ)+1)*r^(n+1) ≤ (n:ℝ)*r^n := by
  have hgap : (N:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hn
  have h := mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hgap)
  have ht : ((n:ℝ)+1)*r ≤ (n:ℝ) := by nlinarith only [h,hstart]
  rw [pow_succ,mul_left_comm ((n:ℝ)+1)]
  have hf := mul_le_mul_of_nonneg_right ht (pow_nonneg hr n)
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hf

end Sphere.Proofs.M721Work
