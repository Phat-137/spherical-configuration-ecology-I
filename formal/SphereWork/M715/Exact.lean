import SphereWork.M715.Moments
noncomputable section
namespace Sphere.M715
open Sphere.Tasks
open scoped RealInnerProductSpace

def Tvec (a b m h k d r u v : ℝ) : Fin 12 → ℝ :=
  let A := -a*b-h*k
  let B := h*m-a*d
  let ell := (u+v)/2
  let q := (u-v)/2
  ![-a,b+d,b-d,1-2*r^2,1-2*v^2,1-2*u^2,
    1-2*(d^2+m^2+q^2),-1+2*(b^2+k^2+q^2),
    A+r*ell+(B+r*q),A+r*ell-(B+r*q),A-r*ell+(B-r*q),A-r*ell-(B-r*q)]

def Gvec (a b m h k d r u v da db dm dr du dv : ℝ) : Fin 12 → ℝ :=
  let gx := -da*(b+d)-a*db+h*dm
  let gy := -da*(b-d)-a*db-h*dm
  let gu := dr*u+r*du
  let gv := dr*v+r*dv
  let dz := 4*((u-v)/2)*(dv-du)
  ![-2*da,2*db,2*db,4*a*da,4*((b-d)*db+(m+k)*dm),4*((b+d)*db+(m-k)*dm),
    -8*m*dm+dz,8*b*db-dz,2*(gx+gu),2*(gy+gv),2*(gx-gu),2*(gy-gv)]

private lemma ip (x y : E) : ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [RCLike.inner_apply,conj_trivial,mul_comm]

set_option maxHeartbeats 2500000 in
theorem knots_vec (a b m h k d : ℝ) (hr : 0 < 1-a^2-h^2) (hu : 0 < 1-(b+d)^2-(m-k)^2)
    (hv : 0 < 1-(b-d)^2-(m+k)^2) :
    knots (oneFixed a b m h k d) = Tvec a b m h k d (F a h) (F (b+d) (m-k)) (F (b-d) (m+k)) := by
  have sr := Real.sq_sqrt hr.le
  have su := Real.sq_sqrt hu.le
  have sv := Real.sq_sqrt hv.le
  funext i
  fin_cases i <;> simp [knots,edges,oneFixed,ip,pairPoint,pairBack,xyz,Tvec,F,
    show (-m-k)^2 = (m+k)^2 by ring] <;>
    first | ring1 | linear_combination sr | linear_combination sv | linear_combination su |
      linear_combination su/2+sv/2 | linear_combination -su/2-sv/2

set_option maxHeartbeats 2500000 in
theorem weights_vec (a b m h k d da db dm : ℝ) (hr : 0 < 1-a^2-h^2)
    (hu : 0 < 1-(b+d)^2-(m-k)^2) (hv : 0 < 1-(b-d)^2-(m+k)^2) :
    let r := F a h
    let u := F (b+d) (m-k)
    let v := F (b-d) (m+k)
    weights (oneFixed a b m h k d) (velocity a b m h k d da db dm 0 0 0) =
      Gvec a b m h k d r u v da db dm (-a*da/r) (-((b+d)*db+(m-k)*dm)/u)
        (-((b-d)*db+(m+k)*dm)/v) := by
  have e1 : radialSpeed (-a) h (-da) 0 = -a*da / F a h := by
    simp [radialSpeed,F,neg_div]
  have e2 : radialSpeed (b+d) (m-k) db dm = -((b+d)*db+(m-k)*dm)/F (b+d) (m-k) := rfl
  have e3 : radialSpeed (b-d) (-m-k) db (-dm) = -((b-d)*db+(m+k)*dm)/F (b-d) (m+k) := by
    unfold radialSpeed F
    rw [show (-m-k)^2=(m+k)^2 by ring,show (-m-k)*(-dm)=(m+k)*dm by ring]
  have hr' : 0 < F a h := Real.sqrt_pos.mpr hr
  have hu' : 0 < F (b+d) (m-k) := Real.sqrt_pos.mpr hu
  have hv' : 0 < F (b-d) (m+k) := Real.sqrt_pos.mpr hv
  have er := mul_div_cancel₀ (-a*da) hr'.ne'
  have eu := mul_div_cancel₀ (-((b+d)*db+(m-k)*dm)) hu'.ne'
  have ev := mul_div_cancel₀ (-((b-d)*db+(m+k)*dm)) hv'.ne'
  funext i
  fin_cases i <;>
    simp [weights,edges,mult,velocity,oneFixed,upperV,lowerV,ip,pairPoint,pairBack,xyz,edgeD,Gvec,
      e1,e2,e3,show Real.sqrt (1-(b-d)^2-(-m-k)^2) = F (b-d) (m+k) by
        rw [show -m-k = -(m+k) by ring,neg_sq]; rfl,
      show Real.sqrt (1-a^2-h^2) = F a h from rfl,
      show Real.sqrt (1-(b+d)^2-(m-k)^2) = F (b+d) (m-k) from rfl] <;>
    first | ring1 | linear_combination -2*er | linear_combination -2*eu | linear_combination -2*ev |
      linear_combination 2*eu+2*ev | linear_combination -2*eu-2*ev

end Sphere.M715
