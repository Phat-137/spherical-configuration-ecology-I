import SphereWork.M715.TermsI
namespace Sphere.M715

def xyI (c : Chart) (R0 w : R) :=
  let K := R.one.sub R0
  let A := (R.two.mul w).mul K
  R.two.mul (((((R.two.mul c.m).mul R0).sub (c.a.mul A)).sub ((R.two.mul c.b).mul K)).pos)

def plain (c : Chart) (H R0 w e x M U : R) : Move :=
  let K := R.one.sub R0
  let xx := (R.one.add (R.two.mul c.a.square)).add ((RV 4).mul (c.b.square.add c.d.square))
  let yy := (R.two.mul c.h.square).add ((RV 4).mul (c.m.square.add c.k.square))
  let zz := ((RV 7).sub xx).sub yy
  let a := (R0.mul e).mul (xx.sub zz)
  let b := ((K.mul x).sub M).mul (yy.sub zz)
  let d := ((e.mul c.m).sub (c.b.mul x)).sub (((c.d.mul M).mul H).div c.m)
  let B1 := (RV 4).mul ((a.add b).add ((xyI c R0 w).mul d))
  let B0 := (((RV 16).mul K).mul (R.one.sub w)).mul x
  ⟨zero,M,x,e,zero,U,zero,B0,B1⟩

set_option maxHeartbeats 1200000 in
theorem plain_ok {c : Chart} {I R1 W E X M U : R} {a b m H R0 w L x e r u v : ℝ}
    (hc : c.Has a b m (2*w*(1-R0)*H) ((1-R0)*H) (R0*H) r u v)
    (hi : I.Has H) (hr : R1.Has R0) (hw : W.Has w)
    (he : E.Has e) (hx : X.Has x) (hm : M.Has (m*L)) (hu : U.Has (normU b m R0 0 L e x))
    (hxy : 0 < 2*m*R0-a*(2*w*(1-R0))-2*b*(1-R0)) (safe : 0 < c.m.lo) :
    (plain c I R1 W E X M U).Has a b m H R0 w 0 L 0 x e := by
  have K := R.one_ok.sub hr
  have A := (R.two_ok.mul hw).mul K
  have four : (RV 4).Has 4 := by simpa using rv_ok 4
  have seven : (RV 7).Has 7 := by simpa using rv_ok 7
  have sixteen : (RV 16).Has 16 := by simpa using rv_ok 16
  have xx := (R.one_ok.add (R.two_ok.mul hc.ha.square)).add (four.mul (hc.hb.square.add hc.hd.square))
  have yy := (R.two_ok.mul hc.hh.square).add (four.mul (hc.hm.square.add hc.hk.square))
  have zz := (seven.sub xx).sub yy
  have xy := R.two_ok.mul (((((R.two_ok.mul hc.hm).mul hr).sub (hc.ha.mul A)).sub
    ((R.two_ok.mul hc.hb).mul K)).pos)
  rw [max_eq_right hxy.le] at xy
  have d := ((hc.hd.mul hm).mul hi).div hc.hm safe
  rw [show R0*H*(m*L)*H/m=R0*H*L*H by have := hc.hm.strict safe; field_simp] at d
  have B1 := four.mul ((((hr.mul he).mul (xx.sub zz)).add (((K.mul hx).sub hm).mul (yy.sub zz))).add
    (xy.mul (((he.mul hc.hm).sub (hc.hb.mul hx)).sub d)))
  have B0 := ((sixteen.mul K).mul (R.one_ok.sub hw)).mul hx
  refine ⟨zero_ok,hm,hx,he,zero_ok,hu,?_,?_,?_⟩
  · simp only [normW,mul_zero,sub_zero]; exact zero_ok
  · rw [show B0F (1-R0) w 0 x = 16*(1-R0)*(1-w)*x by unfold B0F; ring]
    exact B0
  · refine (show ∀ {i : R} {u v : ℝ}, i.Has u → u = v → i.Has v from fun hi eq => eq ▸ hi) B1 ?_
    unfold B1F
    ring

def plainT (c : Chart) (H R0 w e x t : R) :=
  let Y := (R0.mul e).add ((R.one.sub R0).mul x)
  plain c H R0 w e x (Y.mul t) ((R.two.mul (t.sub R.one)).mul Y)

theorem plainT_ok {c : Chart} {I R1 W E X T : R} {a b m H R0 w x e r u v t : ℝ}
    (hc : c.Has a b m (2*w*(1-R0)*H) ((1-R0)*H) (R0*H) r u v)
    (hi : I.Has H) (hr : R1.Has R0) (hw : W.Has w)
    (he : E.Has e) (hx : X.Has x) (ht : T.Has t)
    (hxy : 0 < 2*m*R0-a*(2*w*(1-R0))-2*b*(1-R0)) (safe : 0 < c.m.lo) :
    (plainT c I R1 W E X T).Has a b m H R0 w 0 (((R0*e+(1-R0)*x)*t)/m) 0 x e := by
  have y := (hr.mul he).add ((R.one_ok.sub hr).mul hx)
  apply plain_ok hc hi hr hw he hx _ _ hxy safe
  · rw [mul_div_cancel₀ _ (hc.hm.strict safe).ne']
    exact y.mul ht
  · unfold normU
    rw [mul_div_cancel₀ _ (hc.hm.strict safe).ne']
    have z := (R.two_ok.mul (ht.sub R.one_ok)).mul y
    refine (show ∀ {i : R} {u v : ℝ}, i.Has u → u = v → i.Has v from fun hi eq => eq ▸ hi) z ?_
    ring

end Sphere.M715
