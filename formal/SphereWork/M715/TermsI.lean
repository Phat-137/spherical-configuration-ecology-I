import SphereWork.M715.Common
namespace Sphere.M715

def codeC (c : Chart) (R0 : R) :=
  R.two.mul ((c.m.mul (R.one.sub R0)).sub (c.b.mul R0))

def codeP (c : Chart) (R0 w δ : R) :=
  (c.m.mul ((R.two.mul w).mul (R.one.sub R0))).sub (c.a.mul R0) |>.add (c.r.mul δ)

def termsI (t : Move) (cr : Cross R) (c : Chart) (H R0 w δ : R) (sy : Bool) : Terms R :=
  let K := R.one.sub R0
  let A := (R.two.mul w).mul K
  let C := codeC c R0
  let cs := sg sy (sg sy C).pos
  let J := JJ t c H
  let s := firstI t.U J H cs c.ell δ c.u c.v
  let adj := adjI t.U J H cs c.ell δ c.u c.v
  let a := (RV 4).mul ((K.mul t.x).sub (c.b.mul t.B))
  let Z1 := ((t.U.add a).add s).cut (((R.two.mul t.U).add a).sub adj)
  let D1 := ((t.U.add a).sub s).cut (a.add adj)
  let d := (c.a.neg.mul c.b).sub (c.h.mul c.k)
  let e := c.r.mul c.ell
  let j := (c.m.mul A).sub (c.a.mul R0)
  ⟨H,c.a,t.B,c.t 3,t.W1,c.t 6,Z1,c.t 7,D1,c.b,R0,t.e,
   (R.one.sub c.u.square).sub c.v.square,R.two.mul C,R.two.neg.mul t.U,R.two.mul J,
   d.add e,j.add (c.r.mul δ),cr.pi,cr.pj,d.sub e,(j.sub (c.r.mul δ)).neg,cr.ni,cr.nj,
   t.B0,t.B1⟩

def safeTerms (c : Chart) :=
  safeCross c ∧ 0 < (c.u.mul c.v).lo ∧ 0 < (R.two.mul c.ell.square).lo
instance (c : Chart) : Decidable (safeTerms c) := by unfold safeTerms; infer_instance

theorem signed_cc {sy : Bool} {C : R} {y : ℝ} (hc : C.Has y)
    (hy : 0 ≤ signed sy (2*y)) : (sg sy (sg sy C).pos).Has y := by
  cases sy
  · have h := hc.neg.pos.neg
    simp only [signed,Bool.false_eq_true,ite_false] at hy
    rw [max_eq_right (by linarith : 0 ≤ -y),neg_neg] at h
    exact h
  · have h := hc.pos
    simp only [signed,ite_true] at hy
    rw [max_eq_right (by linarith : 0 ≤ y)] at h
    exact h

set_option maxHeartbeats 2000000 in
theorem termsI_ok {t : Move} {cr : Cross R} {c : Chart} {I R1 W D : R}
    {a b m H R0 w B L z x e r u v δ : ℝ} {sy : Bool}
    (h : t.Has a b m H R0 w B L z x e) (hi : I.Has H) (hr : R1.Has R0) (hw : W.Has w)
    (hd : D.Has δ) (hc : c.Has a b m (2*w*(1-R0)*H) ((1-R0)*H) (R0*H) r u v)
    (safe : safeTerms c) (pu : 0 < u) (pv : 0 < v)
    (hD : 2*(m*(1-R0)-b*R0)=2*((u+v)/2)*δ) (hq : H*δ=(u-v)/2)
    (hy : 0 ≤ signed sy (2*(2*(m*(1-R0)-b*R0))))
    (hcr : cr.Has (crossF a b m H R0 w r u v δ B L z x e)) :
    (termsI t cr c I R1 W D sy).Has (termsF a b m H R0 w r u v δ B L z x e) := by
  have K := R.one_ok.sub hr
  have A := (R.two_ok.mul hw).mul K
  have C := R.two_ok.mul ((hc.hm.mul K).sub (hc.hb.mul hr))
  have J := JJ_ok h hi hc safe.1.1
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
  exact ⟨hi,hc.ha,h.hB,hc.t 3,h.W1,zt',((h.U.add d).add s).cut z1,dt',
    ((h.U.add d).sub s).cut d1,hc.hb,hr,h.he,(R.one_ok.sub hc.hu.square).sub hc.hv.square,
    R.two_ok.mul C,R.two_ok.neg.mul h.U,R.two_ok.mul J,y.add e1,j.add (hc.hr.mul hd),hcr.pi,hcr.pj,
    y.sub e1,(j.sub (hc.hr.mul hd)).neg,hcr.ni,hcr.nj,h.B0,h.B1⟩

end Sphere.M715
