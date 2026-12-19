import SphereWork.M728.T3Jet

namespace Sphere.Work.M728
noncomputable section

private lemma affine_deriv' (a d t : ℝ) : HasDerivAt (fun s : ℝ => a+d*s) d t := by
  simpa only [zero_add,mul_one] using! (hasDerivAt_const t a).add ((hasDerivAt_id t).const_mul d)

theorem cosine_linear_error (a d : ℝ) :
    |Real.cos (a+d)-Real.cos a-(-d*Real.sin a)| ≤ d^2/2 := by
  have h₁ (t : ℝ) : HasDerivAt (fun s => Real.cos (a+d*s)) (-d*Real.sin (a+d*t)) t := by
    convert! (affine_deriv' a d t).cos using 1 <;> ring
  have h₂ (t : ℝ) : HasDerivAt (fun s => -d*Real.sin (a+d*s)) (-d^2*Real.cos (a+d*t)) t := by
    convert! ((affine_deriv' a d t).sin.const_mul (-d)) using 1 <;> ring
  have hM (t : ℝ) : |-d^2*Real.cos (a+d*t)| ≤ d^2 := by
    rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg d)]
    exact mul_le_of_le_one_right (sq_nonneg d) (Real.abs_cos_le_one _)
  simpa using segment_second_order h₁ h₂ hM

private def t2d (a x A X : ℝ) :=
  -A*Real.sin a*Real.cos x-X*Real.cos a*Real.sin x

private def t2dd (a x A X : ℝ) :=
  -(A^2+X^2)*(Real.cos a*Real.cos x)+2*A*X*(Real.sin a*Real.sin x)

theorem cosine_product_linear_error (a x A X : ℝ) :
    |Real.cos (a+A)*Real.cos (x+X)-Real.cos a*Real.cos x-
      (-A*Real.sin a*Real.cos x-X*Real.cos a*Real.sin x)| ≤ (|A|+|X|)^2/2 := by
  have h₁ (t : ℝ) :
      HasDerivAt (fun s => Real.cos (a+A*s)*Real.cos (x+X*s))
        (t2d (a+A*t) (x+X*t) A X) t := by
    convert! ((affine_deriv' a A t).cos.mul (affine_deriv' x X t).cos) using 1 <;>
      simp [t2d] <;> ring
  have h₂ (t : ℝ) :
      HasDerivAt (fun s => t2d (a+A*s) (x+X*s) A X)
        (t2dd (a+A*t) (x+X*t) A X) t := by
    have ca := (affine_deriv' a A t).cos
    have sa := (affine_deriv' a A t).sin
    have cx := (affine_deriv' x X t).cos
    have sx := (affine_deriv' x X t).sin
    have h := ((sa.const_mul (-A)).mul cx).sub ((ca.const_mul X).mul sx)
    convert! h using 1 <;> simp [t2d,t2dd] <;> ring
  have hM (t : ℝ) : |t2dd (a+A*t) (x+X*t) A X| ≤ (|A|+|X|)^2 := by
    let u := a+A*t
    let v := x+X*t
    have hc : |Real.cos u*Real.cos v| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (Real.abs_cos_le_one _)
    have hs : |Real.sin u*Real.sin v| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (Real.abs_sin_le_one _)
    change |-(A^2+X^2)*(Real.cos u*Real.cos v)+2*A*X*(Real.sin u*Real.sin v)| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (-(A^2+X^2)),abs_neg,abs_of_nonneg (by positivity : 0 ≤ A^2+X^2),
      abs_mul (2*A*X),abs_mul (2*A),abs_mul (2:ℝ),
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hC := mul_le_of_le_one_right (show 0 ≤ A^2+X^2 by positivity) hc
    have hS := mul_le_of_le_one_right (show 0 ≤ 2*|A| * |X| by positivity) hs
    have he : (|A|+|X|)^2 = A^2+X^2+2*|A| * |X| := by
      calc
        _ = |A|^2+|X|^2+2*|A| * |X| := by ring
        _ = _ := by simp only [sq_abs]
    linarith
  simpa [t2d] using segment_second_order h₁ h₂ hM

/-- The actual four terms of a high-exponent side, in radians. -/
def highSideTerms (a b x y : ℝ) : Fin 4 → ℝ :=
  ![Real.cos (2*a),Real.cos (2*b),Real.cos a*Real.cos x,sideT3 a b y]

/-- Linear part in the angles A, B, X, Y. -/
def highSideLinear (a b x y A B X Y : ℝ) : Fin 4 → ℝ :=
  ![-(2*A)*Real.sin (2*a),-(2*B)*Real.sin (2*b),
    -A*Real.sin a*Real.cos x-X*Real.cos a*Real.sin x,
    A*sideT3a a b y+B*sideT3b a b y+Y*sideT3y a b y]

def highSideRadius (A B X Y : ℝ) : Fin 4 → ℝ :=
  ![2*|A|,2*|B|,|A|+|X|,|A|+|B|+|Y|]

/-- Taylor remainder for every one of the four actual high-side terms.
The radii are exactly the four used by the integer replay, before converting
from units of π to radians. -/
theorem highSide_linear (a b x y A B X Y : ℝ) (i : Fin 4) :
    |highSideTerms (a+A) (b+B) (x+X) (y+Y) i-highSideTerms a b x y i-
      highSideLinear a b x y A B X Y i| ≤ (highSideRadius A B X Y i)^2/2 := by
  fin_cases i
  · have h := cosine_linear_error (2*a) (2*A)
    rw [← mul_add] at h
    have he : (2*A)^2 = (2*|A|)^2 := by rw [mul_pow,mul_pow,sq_abs]
    rwa [he] at h
  · have h := cosine_linear_error (2*b) (2*B)
    rw [← mul_add] at h
    have he : (2*B)^2 = (2*|B|)^2 := by rw [mul_pow,mul_pow,sq_abs]
    rwa [he] at h
  · exact cosine_product_linear_error a x A X
  · exact sideT3_linear_error a b y A B Y

end
end Sphere.Work.M728
