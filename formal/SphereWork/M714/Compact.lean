import SphereWork.M714.Normal
namespace Sphere.M714Work.Moving
open Sphere.Tasks Sphere.M715
set_option maxHeartbeats 2700000

noncomputable def weightsP (a b m H G L r u v D η : ℝ) : Fin 12 → ℝ :=
  let ell := (u+v)/2
  let B := η*G/(2*m)
  let e := η*(a+b)/(2*m)
  let U := L-2*a*B
  let J := m-2*b*e-H*((1-L)*H)/m+2*(G*H)*B*H
  let r1 := -U/r
  let l := mean1 U J ell D u v
  let g := diff1 U J H ell D u v
  let adj := 4*D*g
  let Z := 2*(U+(1-L))-4*b*B-adj
  let Y := 2*(1-L)-4*b*B+adj
  let p := -1+L/2+(a+2*b)*B
  let j := m-L*H*H/(2*m)+2*B*H*(G*H)-e*a
  let pi := p+r1*ell+r*l
  let pj := j+r1*H^2*D+r*g
  let ni := p-r1*ell-r*l
  let nj := -j+r1*H^2*D+r*g
  ![4*H*B,2*(e-H*B),2*(-e-H*B),H*(4*U),
    -2*H*U+2*J,-2*H*U-2*J,2*H*Z,2*H*Y,
    2*(H*pi+pj),2*(H*pi-pj),2*(H*ni-nj),2*(H*ni+nj)]

theorem weightsP_eq {a b m H G L r u v D η : ℝ} (hm : 0 < m) (hu : 0 < u) (hv : 0 < v)
    (hd : H*D=(u-v)/2) :
    principalG a b m H G L r u v D η = weightsP a b m H G L r u v D η := by
  let B := η*G/(2*m)
  let e := η*(a+b)/(2*m)
  let U := L-2*a*B
  let J := m-2*b*e-H*((1-L)*H)/m+2*(G*H)*B*H
  let ell := (u+v)/2
  have uv : ell^2-H^2*D^2 = u*v := by
    rw [← mul_pow,hd]; unfold ell; ring
  have eqU : normU b m G L B (1/(2*m)) e (1/2) = U := by
    unfold normU U B e; field_simp; ring
  have eqJ : normJ b m H G L B (1/(2*m)) e (1/2) = J := by
    unfold normJ J; ring
  have eqW : normW a L B 1 = 4*U := by unfold normW U; ring
  have ev : 2*(ell*mean1 U J ell D u v-D*diff1 U J H ell D u v) =
      U-4*D*diff1 U J H ell D u v := by
    unfold mean1 diff1
    field_simp
    linear_combination 2*U*uv
  have ep : (a+2*b)*B-(1-L)*1-L*(1/2) = -1+L/2+(a+2*b)*B := by ring
  have ej : m*1-L*H*(1/(2*m))*H+2*B*H*(G*H)-e*a = m-L*H*H/(2*m)+2*B*H*(G*H)-e*a := by ring
  simp only [principalG,normalWeights,weightsP]
  rw [eqU,eqJ,eqW,ev,ep,ej]
  have ez (x : ℝ) : U+4*((1-L)*(1/2)-b*B)+(U-x) = 2*(U+(1-L))-4*b*B-x := by ring
  have ey (x : ℝ) : U+4*((1-L)*(1/2)-b*B)-(U-x) = 2*(1-L)-4*b*B+x := by ring
  rw [ez,ey]
end Sphere.M714Work.Moving
