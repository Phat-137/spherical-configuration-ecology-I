import SphereWork.M715.RawBounds
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace Sphere.M715
open Sphere.Tasks
open scoped RealInnerProductSpace

def massF (a b h k da db dh dk : ℝ) :=
  (1-2*a+4*b)*(4*db-2*da)+(2*h-4*k)*(2*dh-4*dk)

def momentF (a b m h k d da db dm dh dk dd : ℝ) :=
  let xx := 1+2*a^2+4*(b^2+d^2)
  let yy := 2*h^2+4*(m^2+k^2)
  let zz := 7-xx-yy
  let xy := -2*a*h+4*(d*m-b*k)
  2*(xx-zz)*(a*da+2*b*db+2*d*dd)+2*(yy-zz)*(h*dh+2*m*dm+2*k*dk)+
    xy*(4*(d*dm-k*db+m*dd-b*dk)-2*(h*da+a*dh))

private lemma ip (x y : E) : ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [RCLike.inner_apply,conj_trivial,mul_comm]

private theorem vel (x y dx dy : ℝ) (h : 0 < 1-x^2-y^2) :
    Real.sqrt (1-x^2-y^2)*radialSpeed x y dx dy = -(x*dx+y*dy) := by
  unfold radialSpeed
  rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr h).ne']

set_option maxHeartbeats 2900000 in
theorem mass_moment (a b m h k d da db dm dh dk dd : ℝ)
    (hr : 0 < 1-(-a)^2-h^2) (hu : 0 < 1-(b+d)^2-(m-k)^2)
    (hv : 0 < 1-(b-d)^2-(-m-k)^2) :
    let X := oneFixed a b m h k d
    let W := velocity a b m h k d da db dm dh dk dd
    (∑ i, weights X W i) = massF a b h k da db dh dk ∧
    (∑ i, weights X W i*knots X i) = momentF a b m h k d da db dm dh dk dd := by
  have vr := vel _ _ (-da) dh hr
  have vu := vel _ _ (db+dd) (dm-dk) hu
  have vv := vel _ _ (db-dd) (-dm-dk) hv
  have sr := Real.sq_sqrt hr.le
  have su := Real.sq_sqrt hu.le
  have sv := Real.sq_sqrt hv.le
  dsimp only
  simp [Fin.sum_univ_succ,weights,knots,edges,mult,edgeD,oneFixed,velocity,ip,
    pairPoint,pairBack,upperV,lowerV,xyz]
  simp only [neg_sq] at sr vr
  generalize Real.sqrt (1-a^2-h^2) = r at *
  generalize Real.sqrt (1-(b+d)^2-(m-k)^2) = u at *
  generalize Real.sqrt (1-(b-d)^2-(-m-k)^2) = v at *
  generalize radialSpeed (-a) h (-da) dh = dr at *
  generalize radialSpeed (b+d) (m-k) (db+dd) (dm-dk) = du at *
  generalize radialSpeed (b-d) (-m-k) (db-dd) (-dm-dk) = dv at *
  constructor
  · unfold massF
    linear_combination -2*vr-2*vu-2*vv
  · unfold momentF
    let Q := a*da+h*dh+2*(b*db+d*dd+m*dm+k*dk)
    let ZZ := 2*(r^2+u^2+v^2)
    let R := a^2+h^2+r^2
    let U := (b+d)^2+(m-k)^2+u^2
    let V := (b-d)^2+(-m-k)^2+v^2
    linear_combination (2*ZZ-2*R)*vr+(2*ZZ-2*U)*vu+(2*ZZ-2*V)*vv-4*Q*(sr+su+sv)

end Sphere.M715

