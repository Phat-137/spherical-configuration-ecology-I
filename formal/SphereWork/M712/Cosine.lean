import SphereWork.M712.Angles
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
noncomputable section
namespace Sphere.M712Bridge.Cosine
open Real

-- Mean-value argument adapted from SphereProofs/M432.
private lemma positive {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hz : f 0 = 0) (hp : ∀ x, 0 ≤ x → 0 ≤ g x) : ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  rcases hx.eq_or_lt with h | h
  · rw [←h,hz]
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f g h
    (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => hd y)
  have hn := hp c hc.1.le
  rw [he,hz,sub_zero,sub_zero,le_div_iff₀ h,zero_mul] at hn
  exact hn

def P (n : ℕ) (x : ℝ) := x^n / n.factorial

theorem step (n : ℕ) (x : ℝ) :
    P (n+2) x = P n x * x^2 / ((n+1 : ℝ)*(n+2)) := by
  unfold P
  rw [Nat.factorial_succ, Nat.factorial_succ,pow_add]
  push_cast
  field_simp
  ring

theorem dP (n : ℕ) (x : ℝ) : HasDerivAt (P (n+1)) (P n x) x := by
  apply ((hasDerivAt_pow (n+1) x).div_const ((n+1).factorial : ℝ)).congr_deriv
  unfold P
  rw [Nat.factorial_succ,Nat.add_sub_cancel]
  push_cast
  field_simp

def C : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun x => C n x + (-1:ℝ)^(n+1)*P (2*n+2) x

def S : ℕ → ℝ → ℝ
  | 0 => fun x => x
  | n+1 => fun x => S n x + (-1:ℝ)^(n+1)*P (2*n+3) x

theorem atZero (n : ℕ) : C n 0 = 1 ∧ S n 0 = 0 := by
  induction n with
  | zero => simp [C,S]
  | succ n ih => simp [C,S,ih.1,ih.2,P]

theorem dS (n : ℕ) (x : ℝ) : HasDerivAt (S n) (C n x) x := by
  induction n with
  | zero => exact hasDerivAt_id' x
  | succ n ih => exact ih.add ((dP (2*n+2) x).const_mul _)

theorem dC (n : ℕ) (x : ℝ) : HasDerivAt (C (n+1)) (-S n x) x := by
  induction n with
  | zero =>
    apply ((hasDerivAt_const x (1:ℝ)).add ((dP 1 x).const_mul ((-1:ℝ)^1))).congr_deriv
    simp [P,S]
  | succ n ih =>
    rw [C]
    rw [show 2*(n+1)+2=2*n+3+1 by omega]
    apply (ih.add ((dP (2*n+3) x).const_mul ((-1:ℝ)^(n+1+1)))).congr_deriv
    rw [S,pow_succ (-1:ℝ) (n+1)]; ring

theorem alternate (n : ℕ) : ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1:ℝ)^n * (C n x - cos x) := by
  induction n with
  | zero => intro x hx; simpa [C] using sub_nonneg.mpr (cos_le_one x)
  | succ n ih =>
    have hs := positive (fun x => ((dS n x).sub (hasDerivAt_sin x)).const_mul ((-1:ℝ)^n))
      (by simp [(atZero n).2]) ih
    apply positive (fun x => ((dC n x).sub (hasDerivAt_cos x)).const_mul ((-1:ℝ)^(n+1)))
    · simp [(atZero (n+1)).1]
    intro x hx
    rw [pow_succ]
    simp only [Pi.sub_apply] at hs
    linarith only [hs x hx]

set_option maxRecDepth 2048 in
theorem table_error {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 4) :
    |cos x - C 18 x| ≤ 1/unit := by
  have h := alternate 18 x hx.1
  have g := alternate 19 x hx.1
  rw [show C 19 x = C 18 x + (-1:ℝ)^19 * P 38 x from rfl] at g
  have e : P 38 x ≤ 1/unit := by
    apply le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 38)
      (Nat.cast_nonneg (Nat.factorial 38)))
    norm_num [unit,Nat.factorial]
  rw [abs_le]; constructor <;> norm_num at h g <;> linarith
private lemma tangent (x y s : ℝ) (hs : |s| ≤ 1) :
    s*(cos (x+y) - cos x + y*sin x) ≤ y^2/2 := by
  let F := fun t => (t^2*y^2)/2 - s*(cos (x+t*y)-cos x+t*(y*sin x))
  let G := fun t => t*y^2 - s*(-sin (x+t*y)*y+y*sin x)
  have dg (t : ℝ) : HasDerivAt G (y^2*(1+s*cos (x+t*y))) t := by
    have hp := ((hasDerivAt_id' t).mul_const y).const_add x
    have he := ((hp.sin.neg.mul_const y).add_const (y*sin x)).const_mul s
    apply (((hasDerivAt_id' t).mul_const (y^2)).sub he).congr_deriv
    ring
  have df (t : ℝ) : HasDerivAt F (G t) t := by
    have hp := ((hasDerivAt_id' t).mul_const y).const_add x
    have he := ((hp.cos.sub_const (cos x)).add ((hasDerivAt_id' t).mul_const (y*sin x))).const_mul s
    apply ((((hasDerivAt_pow 2 t).mul_const (y^2)).div_const 2).sub he).congr_deriv
    unfold G; norm_num; ring
  have pos (t : ℝ) (_ : 0 ≤ t) : 0 ≤ y^2*(1+s*cos (x+t*y)) := by
    have hb : |s*cos (x+t*y)| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans hs
    exact mul_nonneg (sq_nonneg _) (by linarith [(abs_le.mp hb).1])
  have h := positive df (by simp [F]) (positive dg (by simp [G,mul_comm]) pos) 1 zero_le_one
  simpa [F] using sub_nonneg.mp h

theorem interpolate (x y t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hw : |y-x| ≤ 4/65536) :
    |(1-t)*cos x + t*cos y - cos ((1-t)*x+t*y)| ≤ 2/65536^2 := by
  let z := (1-t)*x+t*y
  have bound (s : ℝ) (hs : |s| ≤ 1) :
      s*((1-t)*cos x + t*cos y - cos z) ≤ 2/65536^2 := by
    have a := tangent z (x-z) s hs
    have b := tangent z (y-z) s hs
    rw [add_sub_cancel] at a b
    have he : s*((1-t)*cos x+t*cos y-cos z) ≤ (1-t)*t*(y-x)^2/2 := by
      have eq : (1-t)*(x-z) + t*(y-z) = 0 := by unfold z; ring
      have hv : (1-t)*(x-z)^2/2 + t*(y-z)^2/2 = (1-t)*t*(y-x)^2/2 := by unfold z; ring
      linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr ht.2),
        mul_le_mul_of_nonneg_left b ht.1,congrArg (fun u => s*u*sin z) eq,hv]
    have hy := pow_le_pow_left₀ (abs_nonneg _) hw 2
    rw [sq_abs] at hy
    linarith only [he,mul_le_mul_of_nonneg_right
      (show (1-t)*t ≤ 1/4 by nlinarith [sq_nonneg (t-1/2)]) (sq_nonneg (y-x)),hy]
  exact abs_le.mpr ⟨by linarith only [bound (-1) (by norm_num)], by linarith only [bound 1 (by norm_num)]⟩

theorem folded {x : ℝ} :
    cos (π*x) = cos (π * min |x| (2-|x|)) := by
  have h : cos (π*x) = cos (π*|x|) := by
    rcases le_total 0 x with hp|hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn,mul_neg,cos_neg]
  rcases le_total |x| (2-|x|) with hp|hn
  · rw [min_eq_left hp]; exact h
  · rw [min_eq_right hn,show π*(2-|x|)=2*π-π*|x| by ring,cos_two_pi_sub]
    exact h

theorem cosine_bound (x l u : ℝ) (hl : 0 ≤ l) (hu : u ≤ 2)
    (hx : |x| ∈ Set.Icc l u) :
    -1 ≤ cos (π*x) ∧ cos (π*x) ≤ cos (π*min l (2-u)) := by
  rw [folded (x:=x)]
  refine ⟨neg_one_le_cos _,?_⟩
  apply cos_le_cos_of_nonneg_of_le_pi
  · exact mul_nonneg pi_pos.le (le_min hl (sub_nonneg.mpr hu))
  · exact mul_le_of_le_one_right pi_pos.le (by
      rcases le_total |x| 1 with h|h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith))
  · exact mul_le_mul_of_nonneg_left (min_le_min hx.1 (by linarith [hx.2])) pi_pos.le

end Sphere.M712Bridge.Cosine

