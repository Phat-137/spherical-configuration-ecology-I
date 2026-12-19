import SphereWork.M715.Diagonal
namespace Sphere.M715

def frozenM (m : R) (y : Frozen R) :=
  (m.mul ((y.A1.mul y.D0).sub (y.A0.mul y.D1))).div y.det

def pencil (c : Chart) (H R0 w δ : R) :=
  let K := R.one.sub R0
  freezeI c.a c.b c.m H c.r c.ell δ ((R.two.mul w).mul K) K R0

def frozenMove (c : Chart) (H R0 w δ : R) :=
  let y := pencil c H R0 w δ
  let M := frozenM c.m y
  plain c H R0 w R.one y.x M (R.two.mul ((M.sub ((R.one.sub R0).mul y.x)).sub R0))

def frozenCross (c : Chart) (H R0 w δ : R) : Cross R :=
  let K := R.one.sub R0
  let A := (R.two.mul w).mul K
  let y := pencil c H R0 w δ
  let M := frozenM c.m y
  ⟨zero,zero,(R.two.neg.mul A).mul y.x,
    R.two.mul (c.a.add (((c.h.mul H).mul M).div c.m))⟩

set_option maxHeartbeats 1600000 in
theorem frozen_ok {c : Chart} {I R1 W D : R} {a b m H R0 w δ r u v : ℝ}
    (hc : c.Has a b m (2*w*(1-R0)*H) ((1-R0)*H) (R0*H) r u v)
    (hi : I.Has H) (hr : R1.Has R0) (hw : W.Has w) (hd : D.Has δ)
    (hxy : 0 < 2*m*R0-a*(2*w*(1-R0))-2*b*(1-R0)) (safe : 0 < c.m.lo)
    (hden : 0 < (pencil c I R1 W D).det.lo)
    (pu : 0 < u) (pv : 0 < v) (hq : H*δ=(u-v)/2) :
    ∃ L x, (frozenMove c I R1 W D).Has a b m H R0 w 0 L 0 x 1 ∧
      (frozenCross c I R1 W D).Has (crossF a b m H R0 w r u v δ 0 L 0 x 1) := by
  let K := 1-R0
  let A := 2*w*K
  let ell := (u+v)/2
  let D0 := r*m-A*H*H*δ
  let D1 := -(r*K+A*ell)
  let A0 := a*ell+r*b
  let A1 := a*δ+r*R0
  let x := freezeX D0 D1 H A0 A1
  let L := freezeL D0 D1 H A0 A1
  have hK := R.one_ok.sub hr
  have hA := (R.two_ok.mul hw).mul hK
  have d0 := (hc.hr.mul hc.hm).sub (((hA.mul hi).mul hi).mul hd)
  have d1 := ((hc.hr.mul hK).add (hA.mul hc.he)).neg
  have e0 := (hc.ha.mul hc.he).add (hc.hr.mul hc.hb)
  have e1 := (hc.ha.mul hd).add (hc.hr.mul hr)
  have den := d0.square.sub (hi.square.mul d1.square)
  have M := (hc.hm.mul ((e1.mul d0).sub (e0.mul d1))).div den hden
  rw [mul_div_assoc] at M
  obtain ⟨pos,hx,_⟩ := freezeI_ok hc.ha hc.hb hc.hm hi hc.hr hc.he hd hA hK hr hden
  have V : u*v = ell^2-H^2*δ^2 := by rw [←mul_pow,hq]; unfold ell; ring
  obtain ⟨p1,n1,p2,n2⟩ := freeze_same_side a b m H R0 A r ell δ u v pu pv V pos
  refine ⟨L,x,plain_ok hc hi hr hw R.one_ok hx M ?_ hxy safe,?_⟩
  · unfold normU
    simp only [zero_mul,zero_add,mul_one]
    rw [show m*L-R0-K*x=m*L-K*x-R0 by ring]
    exact R.two_ok.mul ((M.sub (hK.mul hx)).sub hr)
  · let U := normU b m R0 0 L 1 x
    let J := normJ b m H R0 0 L 1 x
    let l := mean1 U J ell δ u v
    let g := diff1 U J H ell δ u v
    let y := m*0-A*H*L*H+2*0*H*(R0*H)-1*a
    let t := (a+2*b)*0-K*0-A*x
    let s := -normW a A 0 0/(4*r)
    have hs : s=0 := by simp [s,normW]
    have ht : t = -A*x := by simp [t]
    have hy : y = -A*H*L*H-a := by simp [y]
    have en : (crossF a b m H R0 w r u v δ 0 L 0 x 1) =
        ⟨0,0,-2*A*x,2*(a+A*H*L*H)⟩ := by
      change Cross.mk (t+s*ell+r*l) (y+s*H^2*δ+r*g) (t-s*ell-r*l) (-y+s*H^2*δ+r*g) = _
      rw [ht,hy,hs]
      simp only [zero_mul,sub_zero,add_zero]
      rw [p1,p2,n1,n2]
    rw [en]
    have n := ((hc.hh.mul hi).mul M).div hc.hm safe
    change R.Has _ (A*H*H*(m*L)/m) at n
    rw [show A*H*H*(m*L)/m=A*H*L*H by have := hc.hm.strict safe; field_simp <;> ring] at n
    exact ⟨zero_ok,zero_ok,(R.two_ok.neg.mul hA).mul hx,R.two_ok.mul (hc.ha.add n)⟩

end Sphere.M715
