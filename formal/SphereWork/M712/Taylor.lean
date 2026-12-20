import SphereTasks.Part4
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Sphere.M712Bridge
open Sphere.Tasks

namespace Taylor
-- Segment-local form of the derivative calculations in SphereProofs/M432.

private lemma positive {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hz : f 0 = 0) (hp : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ g x) : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ f x := by
  intro x hx hx1
  rcases hx.eq_or_lt with h | h
  · rw [←h,hz]
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f g h
    (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => hd y)
  have hn := hp c hc.1.le (hc.2.le.trans hx1)
  rw [he,hz,sub_zero,sub_zero,le_div_iff₀ h,zero_mul] at hn
  exact hn

private lemma estimate {f g j : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (j x) x) (A B : ℝ) (hj : ∀ x, 0 ≤ x → x ≤ 1 → -A-B*x ≤ j x) :
    f 0 + deriv f 0 - (A/2+B/6) ≤ f 1 := by
  let G := fun x => g x-g 0+A*x+B/2*x^2
  let F := fun x => f x-f 0-g 0*x+A/2*x^2+B/6*x^3
  have dG (x : ℝ) : HasDerivAt G (j x+A+B*x) x := by
    have e := ((hg x).sub_const (g 0)).add ((hasDerivAt_id' x).const_mul A)
    exact (e.add ((hasDerivAt_pow 2 x).const_mul (B/2))).congr_deriv (by norm_num; ring)
  have dF (x : ℝ) : HasDerivAt F (G x) x := by
    have e := ((hf x).sub_const (f 0)).sub ((hasDerivAt_id' x).const_mul (g 0))
    have k := e.add ((hasDerivAt_pow 2 x).const_mul (A/2))
    exact (k.add ((hasDerivAt_pow 3 x).const_mul (B/6))).congr_deriv (by unfold G; norm_num; ring)
  have h := positive dF (by simp [F]) (positive dG (by simp [G])
    (fun x h hx => by linarith [hj x h hx])) 1 zero_le_one le_rfl
  rw [(hf 0).deriv]
  unfold F at h
  linarith

noncomputable def path (s t v w u x y z h : ℝ) :=
  angleDot s t (v+h*x) (w+h*y) (u+h*z)

noncomputable def velocity (s t v w u x y z h : ℝ) :=
  x*path s t (v+Real.pi/2) w u x y z h + y*path s t v (w+Real.pi/2) u x y z h +
    z*path 0 t v w (u+Real.pi/2) x y z h

private noncomputable def quad (x y z a b c d e : ℝ) :=
  -(x^2+y^2)*a-z^2*b+2*x*y*c+2*x*z*d+2*y*z*e

private noncomputable def accel (s t v w u x y z h : ℝ) :=
  quad x y z (path s t v w u x y z h) (path 0 t v w u x y z h)
    (path s t (v+Real.pi/2) (w+Real.pi/2) u x y z h)
    (path 0 t (v+Real.pi/2) w (u+Real.pi/2) x y z h)
    (path 0 t v (w+Real.pi/2) (u+Real.pi/2) x y z h)

private lemma dpath (s t v w u x y z h : ℝ) :
    HasDerivAt (path s t v w u x y z) (velocity s t v w u x y z h) h := by
  have p (a b : ℝ) := ((hasDerivAt_id' h).mul_const b).const_add a
  have m := ((((p v x).cos.const_mul t).mul (p w y).cos).mul (p u z).cos)
  have n := ((p v x).sin.const_mul s).mul (p w y).sin
  refine (m.add n).congr_deriv ?_
  have id (a b : ℝ) : a+Real.pi/2+h*b = a+h*b+Real.pi/2 := by ring
  unfold velocity path angleDot
  rw [id v x,id w y,id u z]
  simp only [Real.cos_add_pi_div_two,Real.sin_add_pi_div_two,Pi.mul_apply]
  ring

private lemma dvel (s t v w u x y z h : ℝ) :
    HasDerivAt (velocity s t v w u x y z) (accel s t v w u x y z h) h := by
  have m := (dpath s t (v+Real.pi/2) w u x y z h).const_mul x
  have n := (dpath s t v (w+Real.pi/2) u x y z h).const_mul y
  have p := (dpath 0 t v w (u+Real.pi/2) x y z h).const_mul z
  refine ((m.add n).add p).congr_deriv ?_
  have h₁ : path s t (v+Real.pi/2+Real.pi/2) w u x y z h = -path s t v w u x y z h := by
    unfold path angleDot
    rw [show v+Real.pi/2+Real.pi/2+h*x = v+h*x+Real.pi by ring,Real.cos_add_pi,Real.sin_add_pi]
    ring
  have h₂ : path s t v (w+Real.pi/2+Real.pi/2) u x y z h = -path s t v w u x y z h := by
    unfold path angleDot
    rw [show w+Real.pi/2+Real.pi/2+h*y = w+h*y+Real.pi by ring,Real.cos_add_pi,Real.sin_add_pi]
    ring
  have h₃ : path 0 t v w (u+Real.pi/2+Real.pi/2) x y z h = -path 0 t v w u x y z h := by
    unfold path angleDot
    rw [show u+Real.pi/2+Real.pi/2+h*z = u+h*z+Real.pi by ring,Real.cos_add_pi]
    ring
  unfold velocity accel quad
  rw [h₁,h₂,h₃]
  ring

private theorem mixed {x y z X Y Z : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) :
    -(X*Y*Z) ≤ x*y*z := by
  apply (abs_le.mp _).1
  rw [abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)) hz
    (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hx) ((abs_nonneg _).trans hy))

private theorem diag {x X a A : ℝ} (hx : |x| ≤ X) (ha : a ≤ A) (hA : 0 ≤ A) :
    x^2*a ≤ X^2*A := by
  have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at h
  exact (mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right h hA)

theorem minorant (s t v w u x y z X Y Z A B C D E : ℝ)
    (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (bound : ∀ h ∈ Set.Icc (0:ℝ) 1,
      path s t v w u x y z h ≤ A ∧ path 0 t v w u x y z h ≤ B ∧
      |path s t (v+Real.pi/2) (w+Real.pi/2) u x y z h| ≤ C ∧
      |path 0 t (v+Real.pi/2) w (u+Real.pi/2) x y z h| ≤ D ∧
      |path 0 t v (w+Real.pi/2) (u+Real.pi/2) x y z h| ≤ E) :
    path s t v w u x y z 0 + velocity s t v w u x y z 0 -
      (((X^2+Y^2)*A + Z^2*B)/2 + X*Y*C + X*Z*D + Y*Z*E) ≤
      path s t v w u x y z 1 := by
  let K := (X^2+Y^2)*A + Z^2*B + 2*(X*Y*C + X*Z*D + Y*Z*E)
  have hb (h : ℝ) (hl : 0 ≤ h) (hu : h ≤ 1) :
      -K-0*h ≤ accel s t v w u x y z h := by
    obtain ⟨ha,hb,hc,hd,he⟩ := bound h ⟨hl,hu⟩
    unfold accel quad K
    linarith only [diag hx ha hA,diag hy ha hA,diag hz hb hB,
      mixed hx hy hc,mixed hx hz hd,mixed hy hz he]
  have q := estimate (dpath s t v w u x y z) (dvel s t v w u x y z) K 0 hb
  rw [(dpath s t v w u x y z 0).deriv] at q
  unfold K at q
  linarith only [q]

end Taylor
end Sphere.M712Bridge
