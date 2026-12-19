import SphereWork.M715.Boxed
noncomputable section
namespace Sphere.M715
open Sphere.Tasks

def B0F (K w z dk : ℝ) := 8*K*(1-w)*(2*dk-z)

def B1F (a b m H R w B L z dk e : ℝ) :=
  let K := 1-R
  let A := 2*w*K
  let h := A*H
  let k := K*H
  let d := R*H
  let xx := 1+2*a^2+4*(b^2+d^2)
  let yy := 2*h^2+4*(m^2+k^2)
  let zz := 7-xx-yy
  let xy := 2*(2*m*R-a*A-2*b*K)
  4*(xx-zz)*(R*e-(a+b)*B)+2*(yy-zz)*(A*z-2*m*L+2*K*dk)+
   xy*(4*(e*m-b*dk-d*L*H+B*H*(h+k))-2*a*z)

set_option maxHeartbeats 1800000 in
theorem balance (x : Params) (B L z dk e : ℝ) (sp sy : Bool)
    (hx : 0 < x 3) (hr : radii x) :
    let p := packetFor x B (-x 3*L) z dk e sp sy
    (∑ j, p.g j) = x 3 * B0F (1-x 4) (x 5) z dk ∧
    (∑ j, p.g j*p.t j) = x 3 * B1F (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) B L z dk e := by
  obtain ⟨pr,pu,pv⟩ := hr
  let k := (1-x 4)*x 3
  let d := x 4*x 3
  let h := 2*x 5*k
  let v := ordinaryShift (x 3) B (-x 3*L) z dk e
  let p := packetFor x B (-x 3*L) z dk e sp sy
  obtain ⟨g,t⟩ := packetFor_labels x B (-x 3*L) z dk e sp sy hx
  obtain ⟨s,u⟩ := mass_moment (x 0) (x 1) (x 2) h k d v.da v.db v.dm z dk e
    (by rw [neg_sq]; exact pr) pu (by rw [show (-(x 2)-k)^2=(x 2+k)^2 by ring]; exact pv)
  constructor
  · calc
      _ = ∑ i, weights (point x) (variation x v) i :=
        Fintype.sum_equiv (ordering sp sy) _ _ (congrFun g)
      _ = massF (x 0) (x 1) h k v.da v.db z dk := s
      _ = _ := by simp only [massF,B0F,v,ordinaryShift,h,k]; ring
  · calc
      _ = ∑ i, weights (point x) (variation x v) i * knots (point x) i :=
        Fintype.sum_equiv (ordering sp sy) _ _ fun i => congrArg₂ (· * ·) (congrFun g i) (congrFun t i)
      _ = momentF (x 0) (x 1) (x 2) h k d v.da v.db v.dm z dk e := u
      _ = _ := by simp only [momentF,B1F,v,ordinaryShift,h,k,d]; ring

end Sphere.M715
