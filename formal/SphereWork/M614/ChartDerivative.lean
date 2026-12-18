import SphereTasks.Part6
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module

/-! The bounded chart differentiates by the quotient rule. The inverse
denominator multiplies the entire tangent expression, not just its
rank-one correction. -/
noncomputable section
open scoped RealInnerProductSpace
namespace Sphere.Proofs.M614Work
open Sphere.Tasks

def pointChart (x u : E) : E :=
  (1+‖u‖^2)⁻¹ • ((1-‖u‖^2) • x + (2:ℝ) • u)

theorem chartDerivative_factor (d a : ℝ) (x v w : E) :
    d • ((-(2*a)) • x + (2:ℝ) • v) + (-(2*a)*d^2) • w =
      (2*d) • (v - a • (x+d • w)) := by
  module

set_option backward.isDefEq.respectTransparency false in
theorem pointChart_line_hasDerivAt (x u v : E) :
    HasDerivAt (fun t : ℝ => pointChart x (u+t • v))
      ((2*(1+‖u‖^2)⁻¹) •
        (v - ⟪u,v⟫ • (x+pointChart x u))) 0 := by
  let U (t : ℝ) : E := u+t • v
  let q (t : ℝ) : ℝ := ‖U t‖^2
  let N (t : ℝ) : E := (1-q t) • x + (2:ℝ) • U t
  let a : ℝ := ⟪u,v⟫
  have hU0 : U 0 = u := by simp [U]
  have hq0 : q 0 = ‖u‖^2 := by change ‖U 0‖^2 = _; rw [hU0]
  have hN0 : N 0 = (1-‖u‖^2) • x + (2:ℝ) • u := by
    change (1-q 0) • x+(2:ℝ) • U 0 = _
    rw [hq0,hU0]
  have hlo : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const v
  have hU : HasDerivAt U v 0 := hlo.const_add u
  have hq : HasDerivAt q (2*a) 0 := by
    have h := hU.inner ℝ hU
    have he : (fun t => ⟪U t,U t⟫) = q := funext fun t => real_inner_self_eq_norm_sq _
    rw [he] at h
    simp only [hU0,real_inner_comm u v,← two_mul] at h
    exact h
  have hN : HasDerivAt N ((-(2*a)) • x + (2:ℝ) • v) 0 := by
    have h := (((hasDerivAt_const (0:ℝ) (1:ℝ)).sub hq).smul_const x).add
      (hU.const_smul (2:ℝ))
    rw [zero_sub] at h
    exact h
  have hd : HasDerivAt (fun t => 1+q t) (2*a) 0 := hq.const_add 1
  have hd0 : (1+q 0) ≠ 0 := by rw [hq0]; positivity
  have h := (hd.inv hd0).smul hN
  change HasDerivAt (fun t : ℝ => (1+q t)⁻¹ • N t)
    ((1+q 0)⁻¹ • ((-(2*a)) • x+(2:ℝ) • v) + (-(2*a)/(1+q 0)^2) • N 0) 0 at h
  rw [hq0,hN0,div_eq_mul_inv,← inv_pow] at h
  exact h.congr_deriv (chartDerivative_factor _ _ _ _ _)

end Sphere.Proofs.M614Work
