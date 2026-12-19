import SphereWork.M728.SegmentTaylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Sphere.Work.M728
noncomputable section

def sideT3 (a b y : ℝ) : ℝ :=
  Real.cos a*Real.cos b*Real.cos y+Real.sin a*Real.sin b

def sideT3a (a b y : ℝ) : ℝ :=
  -(Real.sin a)*Real.cos b*Real.cos y+Real.cos a*Real.sin b

def sideT3b (a b y : ℝ) : ℝ :=
  -(Real.cos a)*Real.sin b*Real.cos y+Real.sin a*Real.cos b

def sideT3y (a b y : ℝ) : ℝ :=
  -(Real.cos a)*Real.cos b*Real.sin y

private def sideT3ab (a b y : ℝ) : ℝ :=
  Real.sin a*Real.sin b*Real.cos y+Real.cos a*Real.cos b

private def sideT3Jet (a b y A B Y : ℝ) : ℝ :=
  A*sideT3a a b y+B*sideT3b a b y+Y*sideT3y a b y

private def sideT3Second (a b y A B Y : ℝ) : ℝ :=
  -(A^2+B^2)*sideT3 a b y+(2*A*B)*sideT3ab a b y+
  (2*A*Y)*(Real.sin a*Real.cos b*Real.sin y)+
  (2*B*Y)*(Real.cos a*Real.sin b*Real.sin y)-
  Y^2*(Real.cos a*Real.cos b*Real.cos y)

private lemma aff (a d t : ℝ) : HasDerivAt (fun s : ℝ => a+d*s) d t := by
  simpa only [zero_add,mul_one] using! (hasDerivAt_const t a).add ((hasDerivAt_id t).const_mul d)

private lemma firstAlong (a b y A B Y t : ℝ) :
    HasDerivAt (fun s => sideT3 (a+A*s) (b+B*s) (y+Y*s))
      (sideT3Jet (a+A*t) (b+B*t) (y+Y*t) A B Y) t := by
  have ca := (aff a A t).cos
  have cb := (aff b B t).cos
  have cy := (aff y Y t).cos
  have sa := (aff a A t).sin
  have sb := (aff b B t).sin
  have h := ((ca.mul cb).mul cy).add (sa.mul sb)
  convert! h using 1 <;> simp [sideT3,sideT3Jet,sideT3a,sideT3b,sideT3y] <;> ring

private lemma secondAlong (a b y A B Y t : ℝ) :
    HasDerivAt (fun s => sideT3Jet (a+A*s) (b+B*s) (y+Y*s) A B Y)
      (sideT3Second (a+A*t) (b+B*t) (y+Y*t) A B Y) t := by
  have ca := (aff a A t).cos
  have cb := (aff b B t).cos
  have cy := (aff y Y t).cos
  have sa := (aff a A t).sin
  have sb := (aff b B t).sin
  have sy := (aff y Y t).sin
  have hA := ((sa.neg.mul cb).mul cy).add (ca.mul sb)
  have hB := ((ca.neg.mul sb).mul cy).add (sa.mul cb)
  have hY := (ca.neg.mul cb).mul sy
  have h := ((hA.const_mul A).add (hB.const_mul B)).add (hY.const_mul Y)
  convert! h using 1 <;>
    simp [sideT3Second,sideT3,sideT3Jet,sideT3a,sideT3b,sideT3y,sideT3ab] <;> ring

private lemma abs_pair_sum_le_one (a b : ℝ) :
    |Real.cos a| * |Real.cos b|+|Real.sin a| * |Real.sin b| ≤ 1 := by
  have h₁ := sq_nonneg (|Real.cos a| -|Real.cos b|)
  have h₂ := sq_nonneg (|Real.sin a| -|Real.sin b|)
  have h₃ : |Real.sin a|^2+|Real.cos a|^2=1 := by simp only [sq_abs,Real.sin_sq_add_cos_sq]
  have h₄ : |Real.sin b|^2+|Real.cos b|^2=1 := by simp only [sq_abs,Real.sin_sq_add_cos_sq]
  nlinarith only [h₁,h₂,h₃,h₄]

private lemma product_abs_le (x y z : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |x*y*z| ≤ 1 := by
  rw [abs_mul,abs_mul]
  have hxy : |x| * |y| ≤ 1 := by
    exact (mul_le_of_le_one_right (abs_nonneg x) hy).trans hx
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg x) (abs_nonneg y)) hz).trans hxy

private lemma sideT3_abs_le (a b y : ℝ) : |sideT3 a b y| ≤ 1 := by
  unfold sideT3
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul]
  have h := mul_le_of_le_one_right (mul_nonneg (abs_nonneg (Real.cos a))
    (abs_nonneg (Real.cos b))) (Real.abs_cos_le_one y)
  linarith [abs_pair_sum_le_one a b]

private lemma sideT3ab_abs_le (a b y : ℝ) : |sideT3ab a b y| ≤ 1 := by
  unfold sideT3ab
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul]
  have h := mul_le_of_le_one_right (mul_nonneg (abs_nonneg (Real.sin a))
    (abs_nonneg (Real.sin b))) (Real.abs_cos_le_one y)
  linarith [abs_pair_sum_le_one a b]

private lemma abs_second (a b y A B Y : ℝ) :
    |sideT3Second a b y A B Y| ≤ (|A|+|B|+|Y|)^2 := by
  have h₀ : |-(A^2+B^2)*sideT3 a b y| ≤ A^2+B^2 := by
    rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ A^2+B^2)]
    exact mul_le_of_le_one_right (by positivity) (sideT3_abs_le a b y)
  have h₁ : |(2*A*B)*sideT3ab a b y| ≤ 2*|A| * |B| := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_of_le_one_right (by positivity) (sideT3ab_abs_le a b y)
  have h₂ : |(2*A*Y)*(Real.sin a*Real.cos b*Real.sin y)| ≤ 2*|A| * |Y| := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_of_le_one_right (by positivity)
      (product_abs_le _ _ _ (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (Real.abs_sin_le_one _))
  have h₃ : |(2*B*Y)*(Real.cos a*Real.sin b*Real.sin y)| ≤ 2*|B| * |Y| := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_of_le_one_right (by positivity)
      (product_abs_le _ _ _ (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) (Real.abs_sin_le_one _))
  have h₄ : |Y^2*(Real.cos a*Real.cos b*Real.cos y)| ≤ Y^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg Y)]
    exact mul_le_of_le_one_right (sq_nonneg Y)
      (product_abs_le _ _ _ (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (Real.abs_cos_le_one _))
  let t₀ := -(A^2+B^2)*sideT3 a b y
  let t₁ := (2*A*B)*sideT3ab a b y
  let t₂ := (2*A*Y)*(Real.sin a*Real.cos b*Real.sin y)
  let t₃ := (2*B*Y)*(Real.cos a*Real.sin b*Real.sin y)
  let t₄ := Y^2*(Real.cos a*Real.cos b*Real.cos y)
  have htriangle := abs_sub (t₀+t₁+t₂+t₃) t₄
  have hp₀ := abs_add_le t₀ t₁
  have hp₁ := abs_add_le (t₀+t₁) t₂
  have hp₂ := abs_add_le (t₀+t₁+t₂) t₃
  have hd : (|A|+|B|+|Y|)^2 =
      A^2+B^2+Y^2+2*|A| * |B|+2*|A| * |Y|+2*|B| * |Y| := by
    calc
      _ = |A|^2+|B|^2+|Y|^2+2*|A| * |B|+2*|A| * |Y|+2*|B| * |Y| := by ring
      _ = _ := by simp only [sq_abs]
  change |t₀+t₁+t₂+t₃-t₄| ≤ _
  change |t₀| ≤ _ at h₀
  change |t₁| ≤ _ at h₁
  change |t₂| ≤ _ at h₂
  change |t₃| ≤ _ at h₃
  change |t₄| ≤ _ at h₄
  rw [hd]
  linarith

/-- The same-sign cross edge uses the full mixed Hessian bound 1, not the
sum of independent bounds for its sine and cosine terms. Angles are radians. -/
theorem sideT3_linear_error (a b y A B Y : ℝ) :
    |sideT3 (a+A) (b+B) (y+Y)-sideT3 a b y-
      (A*sideT3a a b y+B*sideT3b a b y+Y*sideT3y a b y)| ≤ (|A|+|B|+|Y|)^2/2 := by
  have h := segment_second_order (firstAlong a b y A B Y) (secondAlong a b y A B Y)
    (fun t => abs_second (a+A*t) (b+B*t) (y+Y*t) A B Y)
  simpa [sideT3Jet] using h

end
end Sphere.Work.M728
