import SphereWork.M715.Grid
noncomputable section
namespace Sphere.M715

def signed (b : Bool) (x : ℝ) := if b then x else -x

structure Terms (T : Type) where
  H : T
  a : T
  B : T
  W : T
  W1 : T
  Z : T
  Z1 : T
  D : T
  D1 : T
  b : T
  R0 : T
  e : T
  yp : T
  yc : T
  yi : T
  yj : T
  pp : T
  pc : T
  pi : T
  pj : T
  np : T
  nc : T
  ni : T
  nj : T
  B0 : T
  B1 : T

def realPack (t : Terms ℝ) (sp sy : Bool) : Packet :=
  let H := t.H
  ⟨H,t.a,t.B,t.W,t.W1,t.Z,t.Z1,t.D,t.D1,t.b+H*t.R0,t.b-H*t.R0,t.e,
    t.yp+H*signed sy t.yc,t.yp-H*signed sy t.yc,H*t.yi+signed sy t.yj,H*t.yi-signed sy t.yj,
    t.pp+H*signed sp t.pc,t.pp-H*signed sp t.pc,H*t.pi+signed sp t.pj,H*t.pi-signed sp t.pj,
    t.np+H*t.nc,t.np-H*t.nc,H*t.ni+t.nj,H*t.ni-t.nj,t.nc⟩

def rowsG (t : Terms ℝ) : Fin 12 → ℝ :=
  let H := t.H
  ![4*H*t.B,2*(t.e-H*t.B),2*(-t.e-H*t.B),H*t.W1,
    H*t.yi+t.yj,H*t.yi-t.yj,2*H*t.Z1,2*H*t.D1,2*(H*t.pi+t.pj),2*(H*t.pi-t.pj),
    2*(H*t.ni-t.nj),2*(H*t.ni+t.nj)]

def rowsT (t : Terms ℝ) : Fin 12 → ℝ :=
  let H := t.H
  ![-t.a,t.b+H*t.R0,t.b-H*t.R0,t.W,t.yp+H*t.yc,t.yp-H*t.yc,t.Z,t.D,
    t.pp+H*t.pc,t.pp-H*t.pc,t.np-H*t.nc,t.np+H*t.nc]

set_option maxHeartbeats 1800000 in
theorem pack_rows (t : Terms ℝ) (sp sy : Bool) (hh : 0 < t.H) :
    collect t.H t.a t.B t.e (rowsG t ∘ ordering sp sy) (rowsT t ∘ ordering sp sy) =
      realPack t sp sy := by
  cases sp <;> cases sy <;>
    simp [collect,realPack,rowsG,rowsT,ordering,Equiv.swap_apply_def,signed] <;>
    repeat' first | constructor | field_simp | ring1

def termsF (a b m H R w r u v δ B L z x e : ℝ) : Terms ℝ :=
  let K := 1-R
  let A := 2*w*K
  let h := A*H
  let k := K*H
  let d := R*H
  let ell := (u+v)/2
  let C := 2*(m*K-b*R)
  let U := normU b m R B L e x
  let J := normJ b m H R B L e x
  let l := mean1 U J ell δ u v
  let g := diff1 U J H ell δ u v
  let W1 := normW a A B z
  let r1 := -W1/(4*r)
  let s := 2*(ell*l-δ*g)
  let p := (a+2*b)*B-K*z-A*x
  let j := m*z-A*H*L*H+2*B*H*(R*H)-e*a
  ⟨H,a,B,1-2*r^2,W1,1-2*(d^2+m^2+(H*δ)^2),U+4*(K*x-b*B)+s,
   -1+2*(b^2+k^2+(H*δ)^2),U+4*(K*x-b*B)-s,b,R,e,
   1-u^2-v^2,2*C,-2*U,2*J,-a*b-h*k+r*ell,m*A-a*R+r*δ,p+r1*ell+r*l,j+r1*H^2*δ+r*g,
   -a*b-h*k-r*ell,-(m*A-a*R-r*δ),p-r1*ell-r*l,-j+r1*H^2*δ+r*g,
   B0F K w z x,B1F a b m H R w B L z x e⟩

end Sphere.M715
