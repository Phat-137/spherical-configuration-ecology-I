import SphereWork.M715.Frozen
namespace Sphere.M715

def wallB1 (t : Move) (c : Chart) (H R0 w : R) :=
  let xx := (R.one.add (R.two.mul c.a.square)).add ((RV 4).mul (c.b.square.add c.d.square))
  let yy := (R.two.mul c.h.square).add ((RV 4).mul (c.m.square.add c.k.square))
  let zz := ((RV 7).sub xx).sub yy
  let trace := ((R.one.add (R.two.mul c.a.square)).add
    ((RV 4).mul ((c.b.square.sub c.m.square).add (H.square.mul ((R.two.mul R0).sub R.one))))).sub
    (R.two.mul c.h.square)
  let d := (c.m.sub (c.b.mul t.x)).sub (((c.d.mul t.M).mul H).div c.m)
  (RV 4).mul (((R0.mul trace).sub ((t.U.mul (yy.sub zz)).div R.two)).add ((xyI c R0 w).mul d))

set_option maxHeartbeats 1600000 in
theorem wallB1_ok {t : Move} {c : Chart} {I R1 W : R} {a b m H R0 w L x r u v : ℝ}
    (h : t.Has a b m H R0 w 0 L 0 x 1) (hi : I.Has H) (hr : R1.Has R0) (hw : W.Has w)
    (hc : c.Has a b m (2*w*(1-R0)*H) ((1-R0)*H) (R0*H) r u v)
    (hxy : 0 < 2*m*R0-a*(2*w*(1-R0))-2*b*(1-R0)) (safe : 0 < c.m.lo) :
    (wallB1 t c I R1 W).Has (B1F a b m H R0 w 0 L 0 x 1) := by
  have K := R.one_ok.sub hr
  have A := (R.two_ok.mul hw).mul K
  have four : (RV 4).Has 4 := by simpa using rv_ok 4
  have seven : (RV 7).Has 7 := by simpa using rv_ok 7
  have xx := (R.one_ok.add (R.two_ok.mul hc.ha.square)).add (four.mul (hc.hb.square.add hc.hd.square))
  have yy := (R.two_ok.mul hc.hh.square).add (four.mul (hc.hm.square.add hc.hk.square))
  have zz := (seven.sub xx).sub yy
  have xy := R.two_ok.mul (((((R.two_ok.mul hc.hm).mul hr).sub (hc.ha.mul A)).sub
    ((R.two_ok.mul hc.hb).mul K)).pos)
  rw [max_eq_right hxy.le] at xy
  have d := ((hc.hd.mul h.M).mul hi).div hc.hm safe
  rw [show R0*H*(m*L)*H/m=R0*H*L*H by have := hc.hm.strict safe; field_simp] at d
  have tr := ((R.one_ok.add (R.two_ok.mul hc.ha.square)).add
    (four.mul ((hc.hb.square.sub hc.hm.square).add (hi.square.mul ((R.two_ok.mul hr).sub R.one_ok))))).sub
    (R.two_ok.mul hc.hh.square)
  have res := four.mul (((hr.mul tr).sub ((h.U.mul (yy.sub zz)).div R.two_ok (by decide))).add
    (xy.mul ((hc.hm.sub (hc.hb.mul h.hx)).sub d)))
  refine (show ∀ {i : R} {u v : ℝ}, i.Has u → u = v → i.Has v from fun hi eq => eq ▸ hi) res ?_
  unfold B1F normU
  ring

def wallTerms (t : Move) (cr : Cross R) (c : Chart) (H R0 w δ : R) (sy : Bool) : Terms R :=
  let K := R.one.sub R0
  let A := (R.two.mul w).mul K
  let C := codeC c R0
  let cs := sg sy (sg sy C).pos
  let X := (A.mul t.x).div c.r
  let Y := (c.a.add (((H.square.mul A).mul t.M).div c.m)).div c.r
  let J := (JJ t c H).cut (R.two.mul ((c.ell.mul Y).add ((H.square.mul δ).mul X)))
  let s := firstI t.U J H cs c.ell δ c.u c.v
  let adj := adjI t.U J H cs c.ell δ c.u c.v
  let a := (RV 4).mul ((K.mul t.x).sub (c.b.mul t.B))
  let Z1 := ((t.U.add a).add s).cut (((R.two.mul t.U).add a).sub adj)
  let D1 := ((t.U.add a).sub s).cut (a.add adj)
  let d := (c.a.neg.mul c.b).sub (c.h.mul c.k)
  let e := c.r.mul c.ell
  let j := (c.m.mul A).sub (c.a.mul R0)
  ⟨H,c.a,t.B,c.t 3,t.W1,c.t 6,Z1.cut ((RV 4).mul ((c.ell.mul X).add (K.mul t.x))),
   c.t 7,D1.cut ((RV 4).mul ((K.mul t.x).add (δ.mul Y))),c.b,R0,t.e,
   (R.one.sub c.u.square).sub c.v.square,R.two.mul C,R.two.neg.mul t.U,R.two.mul J,
   d.add e,j.add (c.r.mul δ),cr.pi,cr.pj,d.sub e,(j.sub (c.r.mul δ)).neg,cr.ni,cr.nj,
   t.B0,t.B1.cut (wallB1 t c H R0 w)⟩

set_option maxHeartbeats 2000000 in
theorem wallTerms_ok {t : Move} {cr : Cross R} {c : Chart} {I R1 W D : R}
    {a b m H R0 w L x r u v δ : ℝ} {sy : Bool}
    (h : t.Has a b m H R0 w 0 L 0 x 1) (hi : I.Has H) (hr : R1.Has R0) (hw : W.Has w)
    (hd : D.Has δ) (hc : c.Has a b m (2*w*(1-R0)*H) ((1-R0)*H) (R0*H) r u v)
    (safe : safeTerms c) (pu : 0 < u) (pv : 0 < v)
    (hD : 2*(m*(1-R0)-b*R0)=2*((u+v)/2)*δ) (hq : H*δ=(u-v)/2)
    (hy : 0 ≤ signed sy (2*(2*(m*(1-R0)-b*R0))))
    (sr : 0 < c.r.lo) (hxy : 0 < 2*m*R0-a*(2*w*(1-R0))-2*b*(1-R0))
    (eqs :
       let X := 2*w*(1-R0)*x/r
       let Y := (a+H^2*(2*w*(1-R0))*L)/r
       normU b m R0 0 L 1 x = 2*((u+v)/2*X+δ*Y) ∧
       normJ b m H R0 0 L 1 x = 2*((u+v)/2*Y+H^2*δ*X))
    (hcr : cr.Has (crossF a b m H R0 w r u v δ 0 L 0 x 1)) :
    (wallTerms t cr c I R1 W D sy).Has (termsF a b m H R0 w r u v δ 0 L 0 x 1) := by
  have K := R.one_ok.sub hr
  have A := (R.two_ok.mul hw).mul K
  have C := R.two_ok.mul ((hc.hm.mul K).sub (hc.hb.mul hr))
  have X := (A.mul h.hx).div hc.hr sr
  have M := (((hi.square.mul A).mul h.M).div hc.hm safe.1.1)
  rw [show H^2*(2*w*(1-R0))*(m*L)/m=H^2*(2*w*(1-R0))*L by have := hc.hm.strict safe.1.1; field_simp] at M
  have Y := (hc.ha.add M).div hc.hr sr
  have J2 := R.two_ok.mul ((hc.he.mul Y).add ((hi.square.mul hd).mul X))
  rw [← eqs.2] at J2
  have J := (JJ_ok h hi hc safe.1.1).cut J2
  have ell : 0 < (u+v)/2 := by positivity
  have V : u*v = ((u+v)/2)^2-H^2*δ^2 := by rw [←mul_pow,hq]; ring
  obtain ⟨s,adj⟩ := adjI_ok h.U J hi (signed_cc C hy) hc.he hd hc.hu hc.hv pu pv ell hD V safe.2
  have four : (RV 4).Has 4 := by simpa using rv_ok 4
  have d := four.mul ((K.mul h.hx).sub (hc.hb.mul h.hB))
  have z1 := ((R.two_ok.mul h.U).add d).sub adj
  have d1 := d.add adj
  rw [show ∀ a b c : ℝ, 2*a+b-(a-c)=a+b+c by intros; ring] at z1
  rw [show ∀ a b c : ℝ, b+(a-c)=a+b-c by intros; ring] at d1
  have j := (hc.hm.mul A).sub (hc.ha.mul hr)
  have y := (hc.ha.neg.mul hc.hb).sub (hc.hh.mul hc.hk)
  have e1 := hc.hr.mul hc.he
  have zt' : (c.t 6).Has (1-2*((R0*H)^2+m^2+(H*δ)^2)) := by rw [hq]; exact hc.t 6
  have dt' : (c.t 7).Has (-1+2*(b^2+((1-R0)*H)^2+(H*δ)^2)) := by rw [hq]; exact hc.t 7
  let U := normU b m R0 0 L 1 x
  let JJ' := normJ b m H R0 0 L 1 x
  let l := (u+v)/2
  let C' := 2*(m*(1-R0)-b*R0)
  have ca := Folded.cancellation l δ H (u*v) _ _ U JJ' C' ell (mul_pos pu pv) V hD eqs.1 eqs.2
  have ad := (adjustment U JJ' H C' l δ u v pu pv ell hD V).2.trans ca
  have dz := four.mul ((K.mul h.hx).add (hd.mul Y))
  have zz := four.mul ((hc.he.mul X).add (K.mul h.hx))
  obtain ⟨ed,ez⟩ := Folded.endpointDerivatives (1-R0) x l δ _ _ U _ eqs.1 ad
  rw [← ed] at dz
  rw [← ez] at zz
  have dz' := ((h.U.add d).sub s).cut d1
  have zz' := ((h.U.add d).add s).cut z1
  rw [show ∀ a t c : ℝ, 4*a*x+(t-c)=t+4*(a*x-b*0)-c by intros; ring] at dz
  rw [show ∀ a t c : ℝ, 2*t+4*a*x-(t-c)=t+4*(a*x-b*0)+c by intros; ring] at zz
  exact ⟨hi,hc.ha,h.hB,hc.t 3,h.W1,zt',zz'.cut zz,dt',
    dz'.cut dz,hc.hb,hr,h.he,(R.one_ok.sub hc.hu.square).sub hc.hv.square,
    R.two_ok.mul C,R.two_ok.neg.mul h.U,R.two_ok.mul J,y.add e1,j.add (hc.hr.mul hd),hcr.pi,hcr.pj,
    y.sub e1,(j.sub (hc.hr.mul hd)).neg,hcr.ni,hcr.nj,h.B0,h.B1.cut (wallB1_ok h hi hr hw hc hxy safe.1.1)⟩

end Sphere.M715
