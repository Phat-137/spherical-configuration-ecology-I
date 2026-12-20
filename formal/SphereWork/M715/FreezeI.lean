import SphereWork.M715.Freeze
namespace Sphere.M715

structure Frozen (T : Type) where
  D0 : T
  D1 : T
  H : T
  A0 : T
  A1 : T

def Frozen.det (y : Frozen R) := y.D0.square.sub (y.H.square.mul y.D1.square)
def Frozen.x (y : Frozen R) :=
  ((y.A0.mul y.D0).sub ((y.H.square.mul y.A1).mul y.D1)).div y.det
def Frozen.L (y : Frozen R) :=
  ((y.A1.mul y.D0).sub (y.A0.mul y.D1)).div y.det

def freezeI (a b m H r ell delta A K R0 : R) : Frozen R :=
  ⟨(r.mul m).sub (((A.mul H).mul H).mul delta),((r.mul K).add (A.mul ell)).neg,H,
    (a.mul ell).add (r.mul b),(a.mul delta).add (r.mul R0)⟩

set_option maxHeartbeats 1100000 in
theorem freezeI_ok {a b m H r ell delta A K R0 : R} {a' b' m' H' r' ell' delta' A' R' : ℝ}
    (ha : a.Has a') (hb : b.Has b') (hm : m.Has m') (hH : H.Has H') (hr : r.Has r')
    (he : ell.Has ell') (hd : delta.Has delta') (hA : A.Has A') (hk : K.Has (1-R'))
    (hR : R0.Has R') (safe : 0 < (freezeI a b m H r ell delta A K R0).det.lo) :
    let y := freezeI a b m H r ell delta A K R0
    let D0 := r'*m'-A'*H'*H'*delta'
    let D1 := -(r'*(1-R')+A'*ell')
    let A0 := a'*ell'+r'*b'
    let A1 := a'*delta'+r'*R'
    0 < det0 D0 D1 H' ∧
    y.x.Has (freezeX D0 D1 H' A0 A1) ∧ y.L.Has (freezeL D0 D1 H' A0 A1) := by
  have d0 := (hr.mul hm).sub (((hA.mul hH).mul hH).mul hd)
  have d1 := ((hr.mul hk).add (hA.mul he)).neg
  have e0 := (ha.mul he).add (hr.mul hb)
  have e1 := (ha.mul hd).add (hr.mul hR)
  have den := d0.square.sub (hH.square.mul d1.square)
  exact ⟨den.strict safe,
    ((e0.mul d0).sub ((hH.square.mul e1).mul d1)).div den safe,
    ((e1.mul d0).sub (e0.mul d1)).div den safe⟩

theorem diagonal (a b m H R w B L z dk e : ℝ)
    (hb : (a+b)*B = R*e) (hl : m*L=(1-R)*dk+2*w*(1-R)*z/2) :
    let k := (1-R)*H
    let d := R*H
    let h := 2*w*(1-R)*H
    let xy := 2*(2*m*R-a*(2*w*(1-R))-2*b*(1-R))
    B1F a b m H R w B L z dk e =
      xy*(4*(e*m-b*dk-d*L*H+B*H*(h+k))-2*a*z) ∧
    normU b m R B L e dk = 2*(B*b+2*w*(1-R)*z/2-R*e) := by
  simp only [B1F,normU,mul_assoc 2 m L,hb,hl,sub_self,mul_zero,zero_add]
  constructor <;> ring

end Sphere.M715
