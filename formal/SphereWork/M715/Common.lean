import SphereWork.M715.Adj
namespace Sphere.M715

structure Move where
  B : R
  M : R
  x : R
  e : R
  z : R
  U : R
  W1 : R
  B0 : R
  B1 : R

structure Move.Has (t : Move) (a b m H R0 w B L z x e : ℝ) : Prop where
  hB : t.B.Has B
  M : t.M.Has (m*L)
  hx : t.x.Has x
  he : t.e.Has e
  hz : t.z.Has z
  U : t.U.Has (normU b m R0 B L e x)
  W1 : t.W1.Has (normW a (2*w*(1-R0)) B z)
  B0 : t.B0.Has (B0F (1-R0) w z x)
  B1 : t.B1.Has (B1F a b m H R0 w B L z x e)

structure Cross (T : Type) where
  pi : T
  pj : T
  ni : T
  nj : T

structure Cross.Has (t : Cross R) (c : Cross ℝ) : Prop where
  pi : t.pi.Has c.pi
  pj : t.pj.Has c.pj
  ni : t.ni.Has c.ni
  nj : t.nj.Has c.nj

def JJ (t : Move) (c : Chart) (H : R) :=
  R.two.mul ((((c.m.mul t.x).sub (c.b.mul t.e)).sub (((t.M.mul H).mul c.k).div c.m)).add
    ((c.d.mul t.B).mul H))

theorem JJ_ok {t : Move} {c : Chart} {I : R}
    {a b m H R0 w B L z x e r u v : ℝ}
    (h : t.Has a b m H R0 w B L z x e) (hi : I.Has H)
    (hc : c.Has a b m (2*w*(1-R0)*H) ((1-R0)*H) (R0*H) r u v)
    (hm : 0 < c.m.lo) : (JJ t c I).Has (normJ b m H R0 B L e x) := by
  have y := ((h.M.mul hi).mul hc.hk).div hc.hm hm
  rw [show m*L*H*((1-R0)*H)/m=L*H*((1-R0)*H) by
        have := hc.hm.strict hm
        field_simp] at y
  exact R.two_ok.mul ((((hc.hm.mul h.hx).sub (hc.hb.mul h.he)).sub y).add ((hc.hd.mul h.hB).mul hi))

def commonCross (t : Move) (c : Chart) (H R0 w δ : R) : Cross R :=
  let K := R.one.sub R0
  let A := (R.two.mul w).mul K
  let r1 := t.W1.neg.div ((RV 4).mul c.r)
  let V2 := R.two.mul (c.u.mul c.v)
  let J := JJ t c H
  let l := ((t.U.mul c.ell).sub (J.mul δ)).div V2
  let g := ((J.mul c.ell).sub ((t.U.mul H.square).mul δ)).div V2
  let p := (((c.a.add (R.two.mul c.b)).mul t.B).sub (K.mul t.z)).sub (A.mul t.x)
  let j := (((c.m.mul t.z).sub (((c.h.mul t.M).mul H).div c.m)).add
           (((R.two.mul t.B).mul H).mul c.d)).sub (t.e.mul c.a)
  let r0 := r1.mul c.ell
  let r2 := (r1.mul H.square).mul δ
  ⟨(p.add r0).add (c.r.mul l),(j.add r2).add (c.r.mul g),
    (p.sub r0).sub (c.r.mul l),(j.neg.add r2).add (c.r.mul g)⟩

noncomputable def crossF (a b m H R w r u v δ B L z x e : ℝ) : Cross ℝ :=
  let t := termsF a b m H R w r u v δ B L z x e
  ⟨t.pi,t.pj,t.ni,t.nj⟩

def safeCross (c : Chart) :=
  0 < c.m.lo ∧ 0 < ((RV 4).mul c.r).lo ∧ 0 < (R.two.mul (c.u.mul c.v)).lo
instance (c : Chart) : Decidable (safeCross c) := by unfold safeCross; infer_instance

set_option maxHeartbeats 1400000 in
theorem commonCross_ok {t : Move} {c : Chart} {I R1 W D : R}
    {a b m H R0 w B L z x e r u v δ : ℝ}
    (h : t.Has a b m H R0 w B L z x e) (hi : I.Has H) (hr : R1.Has R0) (hw : W.Has w)
    (hd : D.Has δ) (hc : c.Has a b m (2*w*(1-R0)*H) ((1-R0)*H) (R0*H) r u v)
    (safe : safeCross c) :
    (commonCross t c I R1 W D).Has (crossF a b m H R0 w r u v δ B L z x e) := by
  have K := R.one_ok.sub hr
  have A := (R.two_ok.mul hw).mul K
  have four : (RV 4).Has 4 := by simpa using rv_ok 4
  have r1 := h.W1.neg.div (four.mul hc.hr) safe.2.1
  have V2 := R.two_ok.mul (hc.hu.mul hc.hv)
  have J := JJ_ok h hi hc safe.1
  have l := ((h.U.mul hc.he).sub (J.mul hd)).div V2 safe.2.2
  have g := ((J.mul hc.he).sub ((h.U.mul hi.square).mul hd)).div V2 safe.2.2
  rw [←mul_assoc (2:ℝ) u v] at l g
  have p := (((hc.ha.add (R.two_ok.mul hc.hb)).mul h.hB).sub (K.mul h.hz)).sub (A.mul h.hx)
  have y := ((hc.hh.mul h.M).mul hi).div hc.hm safe.1
  rw [show 2*w*(1-R0)*H*(m*L)*H/m=2*w*(1-R0)*H*L*H by
        have := hc.hm.strict safe.1
        field_simp] at y
  have j := (((hc.hm.mul h.hz).sub y).add (((R.two_ok.mul h.hB).mul hi).mul hc.hd)).sub (h.he.mul hc.ha)
  have r0 := r1.mul hc.he
  have r2 := (r1.mul hi.square).mul hd
  exact ⟨(p.add r0).add (hc.hr.mul l),(j.add r2).add (hc.hr.mul g),
    (p.sub r0).sub (hc.hr.mul l),(j.neg.add r2).add (hc.hr.mul g)⟩

end Sphere.M715
