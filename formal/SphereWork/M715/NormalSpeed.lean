import SphereWork.M715.NPChecks
noncomputable section
namespace Sphere.M715
open Sphere.Tasks
open scoped RealInnerProductSpace

def normU (b m R B L e x : ℝ) := 2*(B*b+m*L-R*e-(1-R)*x)
def normJ (b m H R B L e x : ℝ) := 2*(m*x-b*e-L*H*((1-R)*H)+R*H*B*H)
def normW (a A B z : ℝ) := 4*(A*z-2*a*B)
def mean1 (U J ell delta u v : ℝ) := (U*ell-J*delta)/(2*u*v)
def diff1 (U J H ell delta u v : ℝ) := (J*ell-U*H^2*delta)/(2*u*v)

set_option maxHeartbeats 1500000 in
theorem normalized_speeds (a b m H R A B L e x z delta : ℝ)
    (hr : 0 < 1-a^2-(A*H)^2)
    (hu : 0 < 1-(b+R*H)^2-(m-(1-R)*H)^2)
    (hv : 0 < 1-(b-R*H)^2-(m+(1-R)*H)^2)
    (hd : H*delta = (F (b+R*H) (m-(1-R)*H) - F (b-R*H) (m+(1-R)*H))/2) :
    let k := (1-R)*H
    let d := R*H
    let r := F a (A*H)
    let u := F (b+d) (m-k)
    let v := F (b-d) (m+k)
    let ell := (u+v)/2
    let U := normU b m R B L e x
    let J := normJ b m H R B L e x
    let l := mean1 U J ell delta u v
    let g := diff1 U J H ell delta u v
    radialSpeed (-a) (A*H) (-(-2*H*B)) z = H*(-normW a A B z/(4*r)) ∧
    radialSpeed (b+d) (m-k) (-H*B+e) (-H*L-x) = H*l+g ∧
    radialSpeed (b-d) (-m-k) (-H*B-e) (-(-H*L)-x) = H*l-g := by
  let k := (1-R)*H
  let d := R*H
  let r := F a (A*H)
  let u := F (b+d) (m-k)
  let v := F (b-d) (m+k)
  let ell := (u+v)/2
  let U := normU b m R B L e x
  let J := normJ b m H R B L e x
  have pr : 0 < r := Real.sqrt_pos.mpr hr
  have pu : 0 < u := Real.sqrt_pos.mpr hu
  have pv : 0 < v := Real.sqrt_pos.mpr hv
  change H*delta=(u-v)/2 at hd
  refine ⟨?_,?_,?_⟩
  · unfold radialSpeed
    rw [neg_sq]
    change _ / r = H*(-normW a A B z/(4*r))
    unfold normW
    field_simp
    ring
  · have eq : radialSpeed (b+d) (m-k) (-H*B+e) (-H*L-x) = (H*U+J)/(2*u) := by
      change _ / u = _
      field_simp
      unfold U J normU normJ d k
      ring
    rw [eq]
    change _ = H*mean1 U J ell delta u v+diff1 U J H ell delta u v
    unfold mean1 diff1 ell
    field_simp
    linear_combination 2*(J+H*U)*hd
  · have eq : radialSpeed (b-d) (-m-k) (-H*B-e) (-(-H*L)-x) = (H*U-J)/(2*v) := by
      unfold radialSpeed
      rw [show (-m-k)^2 = (m+k)^2 by ring]
      change _ / v = _
      field_simp
      unfold U J normU normJ d k
      ring
    rw [eq]
    change _ = H*mean1 U J ell delta u v-diff1 U J H ell delta u v
    unfold mean1 diff1 ell
    field_simp
    linear_combination 2*(J-H*U)*hd

end Sphere.M715
