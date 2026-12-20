import SphereWork.M715.NormalSpeed
noncomputable section
namespace Sphere.M715
open Sphere.Tasks
open scoped RealInnerProductSpace

def normalWeights (a b m H R A B L e x z r ell delta r1 l g : ℝ) : Fin 12 → ℝ :=
  let K := 1-R
  let U := normU b m R B L e x
  let J := normJ b m H R B L e x
  let V := 2*(ell*l-delta*g)
  let Z := U+4*(K*x-b*B)+V
  let D := U+4*(K*x-b*B)-V
  let p := (a+2*b)*B-K*z-A*x
  let j := m*z-A*H*L*H+2*B*H*(R*H)-e*a
  let pi := p+r1*ell+r*l
  let pj := j+r1*H^2*delta+r*g
  let ni := p-r1*ell-r*l
  let nj := -j+r1*H^2*delta+r*g
  ![4*H*B,2*(e-H*B),2*(-e-H*B),H*normW a A B z,
    -2*H*U+2*J,-2*H*U-2*J,2*H*Z,2*H*D,
    2*(H*pi+pj),2*(H*pi-pj),2*(H*ni-nj),2*(H*ni+nj)]

private lemma ip (x y : E) : ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [RCLike.inner_apply,conj_trivial,mul_comm]

private theorem vel (x y dx dy : ℝ) (h : 0 < 1-x^2-y^2) :
    Real.sqrt (1-x^2-y^2)*radialSpeed x y dx dy = -(x*dx+y*dy) := by
  unfold radialSpeed
  rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr h).ne']

set_option maxHeartbeats 3500000 in
theorem weights_normal (a b m H R A B L e x z r ell delta r1 l g : ℝ)
    (hr : 0 < 1-a^2-(A*H)^2)
    (hu : 0 < 1-(b+R*H)^2-(m-(1-R)*H)^2)
    (hv : 0 < 1-(b-R*H)^2-(m+(1-R)*H)^2)
    (er : F a (A*H) = r)
    (eu : F (b+R*H) (m-(1-R)*H) = ell+H*delta)
    (ev : F (b-R*H) (m+(1-R)*H) = ell-H*delta)
    (dr : radialSpeed (-a) (A*H) (-(-2*H*B)) z = H*r1)
    (du : radialSpeed (b+R*H) (m-(1-R)*H) (-H*B+e) (-H*L-x) = H*l+g)
    (dv : radialSpeed (b-R*H) (-m-(1-R)*H) (-H*B-e) (-(-H*L)-x) = H*l-g) :
    let k := (1-R)*H
    let d := R*H
    let h := A*H
    weights (oneFixed a b m h k d) (velocity a b m h k d (-2*H*B) (-H*B) (-H*L) z x e) =
      normalWeights a b m H R A B L e x z r ell delta r1 l g := by
  have nr := vel (-a) (A*H) (-(-2*H*B)) z (by rw [neg_sq]; exact hr)
  have nu := vel (b+R*H) (m-(1-R)*H) (-H*B+e) (-H*L-x) hu
  have ns : (-m-(1-R)*H)^2 = (m+(1-R)*H)^2 := by ring
  have nv := vel (b-R*H) (-m-(1-R)*H) (-H*B-e) (-(-H*L)-x) (by rw [ns]; exact hv)
  unfold F at er eu ev
  rw [neg_sq,er,dr] at nr
  rw [eu,du] at nu
  rw [ns,ev,dv] at nv
  simp only [neg_mul,neg_neg] at dr du dv
  funext i
  fin_cases i <;> simp [weights,edges,mult,edgeD,oneFixed,velocity,ip,pairPoint,pairBack,upperV,
      lowerV,xyz,normalWeights,normU,normW,normJ,ns,er,eu,ev,dr,du,dv] <;>
    first | ring1 | linear_combination -2*nr | linear_combination -2*nu | linear_combination -2*nv

end Sphere.M715
