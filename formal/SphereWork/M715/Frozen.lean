import SphereWork.M715.WallMath
import SphereWork.M715.Diagonal
namespace Sphere.M715

def frozenM (m : R) (y : Frozen R) :=
  (m.mul ((y.A1.mul y.D0).sub (y.A0.mul y.D1))).div y.det

def pencil (c : Chart) (H R0 w δ : R) :=
  let K := R.one.sub R0
  freezeI c.a c.b c.m H c.r c.ell δ ((R.two.mul w).mul K) K R0

def endpointX (c : Chart) (x : R) :=
  let dp := (c.r.mul (c.m.sub c.k)).sub (c.h.mul c.u)
  let dm := (c.r.mul (c.m.add c.k)).add (c.h.mul c.v)
  if R.S/100 < dp.lo ∧ R.S/100 < dm.lo then
    let xp := ((c.a.mul c.u).add (c.r.mul (c.b.add c.d))).div dp
    let xm := ((c.a.mul c.v).add (c.r.mul (c.b.sub c.d))).div dm
    x.cut ((xp.add xm).div R.two)
  else x

set_option maxHeartbeats 1400000 in
theorem endpointX_ok {c : Chart} {X : R} {a b m H R0 A δ r u v x L : ℝ}
    (hc : c.Has a b m (A*H) ((1-R0)*H) (R0*H) r u v)
    (hq : H*δ=(u-v)/2) (hx : X.Has x)
    (f : (r*m-A*H*H*δ)*x+H^2*(-(r*(1-R0)+A*((u+v)/2)))*L=a*((u+v)/2)+r*b)
    (g : (-(r*(1-R0)+A*((u+v)/2)))*x+(r*m-A*H*H*δ)*L=a*δ+r*R0) :
    (endpointX c X).Has x := by
  unfold endpointX
  dsimp only
  split
  · rename_i h
    have h := And.intro (lt_trans (by decide : (0:ℤ) < R.S/100) h.1) (lt_trans (by decide : (0:ℤ) < R.S/100) h.2)
    have dp := (hc.hr.mul (hc.hm.sub hc.hk)).sub (hc.hh.mul hc.hu)
    have dm := (hc.hr.mul (hc.hm.add hc.hk)).add (hc.hh.mul hc.hv)
    have xp := ((hc.ha.mul hc.hu).add (hc.hr.mul (hc.hb.add hc.hd))).div dp h.1
    have xm := ((hc.ha.mul hc.hv).add (hc.hr.mul (hc.hb.sub hc.hd))).div dm h.2
    have ep : (a*u+r*(b+R0*H))/(r*(m-(1-R0)*H)-A*H*u)=x+H*L := by
      apply (div_eq_iff (dp.strict h.1).ne').2
      linear_combination -f - H*g + (-a-A*H*x-A*H^2*L)*hq
    have em : (a*v+r*(b-R0*H))/(r*(m+(1-R0)*H)+A*H*v)=x-H*L := by
      apply (div_eq_iff (dm.strict h.2).ne').2
      linear_combination -f + H*g + (a-A*H*x+A*H^2*L)*hq
    rw [ep] at xp
    rw [em] at xm
    have hmean := (xp.add xm).div R.two_ok (by decide)
    rw [show (x+H*L+(x-H*L))/2=x by ring] at hmean
    exact hx.cut hmean
  · exact hx

def wallU (c : Chart) (H A δ X M : R) :=
  let tx := (A.mul X).div c.r
  let ty := (c.a.add ((((H.square.mul A).mul M).div c.m))).div c.r
  R.two.mul ((c.ell.mul tx).add (δ.mul ty))

theorem wallU_ok {c : Chart} {I T D X M : R} {a b m H A δ r u v x L R0 : ℝ}
    (hc : c.Has a b m (A*H) ((1-R0)*H) (R0*H) r u v)
    (hi : I.Has H) (ht : T.Has A) (hd : D.Has δ) (hx : X.Has x) (hm : M.Has (m*L))
    (sm : 0 < c.m.lo) (sr : 0 < c.r.lo) :
    (wallU c I T D X M).Has (2*(((u+v)/2)*(A*x/r)+δ*((a+H^2*A*L)/r))) := by
  have t := (((hi.square.mul ht).mul hm).div hc.hm sm)
  rw [show H^2*A*(m*L)/m=H^2*A*L by have := hc.hm.strict sm; field_simp] at t
  exact R.two_ok.mul ((hc.he.mul ((ht.mul hx).div hc.hr sr)).add
    (hd.mul ((hc.ha.add t).div hc.hr sr)))

def frozenMove (c : Chart) (H R0 w δ : R) :=
  let y := pencil c H R0 w δ
  let M := frozenM c.m y
  let K := R.one.sub R0
  let X := endpointX c y.x
  let U := R.two.mul ((M.sub (K.mul y.x)).sub R0)
  let A := (R.two.mul w).mul K
  if 0 < c.r.lo then
    let U' := U.cut (wallU c H A δ X M)
    let M' := M.cut (((U'.div R.two).add (K.mul X)).add R0)
    plain c H R0 w R.one X M' (U'.cut (wallU c H A δ X M'))
  else plain c H R0 w R.one X M U

def frozenCross (c : Chart) (H R0 w δ : R) : Cross R :=
  let K := R.one.sub R0
  let A := (R.two.mul w).mul K
  let y := frozenMove c H R0 w δ
  let M := y.M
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
      (frozenCross c I R1 W D).Has (crossF a b m H R0 w r u v δ 0 L 0 x 1) ∧
      (0 < r →
       let X := 2*w*(1-R0)*x/r
       let Y := (a+H^2*(2*w*(1-R0))*L)/r
       normU b m R0 0 L 1 x = 2*((u+v)/2*X+δ*Y) ∧
       normJ b m H R0 0 L 1 x = 2*((u+v)/2*Y+H^2*δ*X)) := by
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
  obtain ⟨f,g⟩ := freeze_line D0 D1 H A0 A1 pos
  have hx2 := endpointX_ok hc hq hx f g
  have V : u*v = ell^2-H^2*δ^2 := by rw [←mul_pow,hq]; unfold ell; ring
  obtain ⟨p1,n1,p2,n2⟩ := freeze_same_side a b m H R0 A r ell δ u v pu pv V pos
  have move : (frozenMove c I R1 W D).Has a b m H R0 w 0 L 0 x 1 := by
    have ub := R.two_ok.mul ((M.sub (hK.mul hx)).sub hr)
    have eq : 2*(m*L-K*x-R0) = normU b m R0 0 L 1 x := by unfold normU K; ring
    change R.Has _ (2*(m*L-K*x-R0)) at ub
    rw [eq] at ub
    unfold frozenMove
    dsimp only
    split
    · rename_i sr
      have ueq := (Folded.fromFreeze a b m H R0 A r ell δ (hc.hr.strict sr) pos).1
      have wu := wallU_ok hc hi hA hd hx2 M safe sr
      have tighten : ∀ {p : R}, p.Has (2*(ell*(A*x/r)+δ*((a+H^2*A*L)/r))) →
          p.Has (normU b m R0 0 L 1 x) := by
        intro p hp
        have eq' : normU b m R0 0 L 1 x = 2*(ell*(A*x/r)+δ*((a+H^2*A*L)/r)) := ueq
        rw [eq']
        exact hp
      have u1 := ub.cut (tighten wu)
      have mb := (((u1.div R.two_ok (by decide)).add (hK.mul hx2)).add hr)
      change R.Has _ (normU b m R0 0 L 1 x / 2+K*x+R0) at mb
      rw [← eq,show 2*(m*L-K*x-R0)/2+K*x+R0=m*L by ring] at mb
      have mm := M.cut mb
      have wu' := wallU_ok hc hi hA hd hx2 mm safe sr
      exact plain_ok hc hi hr hw R.one_ok hx2 mm (u1.cut (tighten wu')) hxy safe
    · exact plain_ok hc hi hr hw R.one_ok hx2 M ub hxy safe
  refine ⟨L,x,move,?_,fun sr => Folded.fromFreeze a b m H R0 A r ell δ sr pos⟩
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
    have n := ((hc.hh.mul hi).mul move.M).div hc.hm safe
    change R.Has _ (A*H*H*(m*L)/m) at n
    rw [show A*H*H*(m*L)/m=A*H*L*H by have := hc.hm.strict safe; field_simp <;> ring] at n
    exact ⟨zero_ok,zero_ok,(R.two_ok.neg.mul hA).mul move.hx,R.two_ok.mul (hc.ha.add n)⟩

end Sphere.M715
