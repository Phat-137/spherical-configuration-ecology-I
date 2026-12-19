import SphereWork.M715.TermsEq
namespace Sphere.M715

structure Terms.Has (i : Terms R) (q : Terms ℝ) : Prop where
  H : i.H.Has q.H
  a : i.a.Has q.a
  B : i.B.Has q.B
  W : i.W.Has q.W
  W1 : i.W1.Has q.W1
  Z : i.Z.Has q.Z
  Z1 : i.Z1.Has q.Z1
  D : i.D.Has q.D
  D1 : i.D1.Has q.D1
  b : i.b.Has q.b
  R0 : i.R0.Has q.R0
  e : i.e.Has q.e
  yp : i.yp.Has q.yp
  yc : i.yc.Has q.yc
  yi : i.yi.Has q.yi
  yj : i.yj.Has q.yj
  pp : i.pp.Has q.pp
  pc : i.pc.Has q.pc
  pi : i.pi.Has q.pi
  pj : i.pj.Has q.pj
  np : i.np.Has q.np
  nc : i.nc.Has q.nc
  ni : i.ni.Has q.ni
  nj : i.nj.Has q.nj
  B0 : i.B0.Has q.B0
  B1 : i.B1.Has q.B1

def sg (sp : Bool) (a : R) := if sp then a else a.neg

theorem sg_ok {r : R} {x : ℝ} (h : r.Has x) (sp : Bool) :
    (sg sp r).Has (signed sp x) := by cases sp; exact h.neg; exact h

def pairP (t : Terms R) (sp : Bool) : PairData := ⟨t.pp,(sg sp t.pc).pos,t.pi,sg sp t.pj⟩
def pairY (t : Terms R) (sy : Bool) : PairData := ⟨t.yp,(sg sy t.yc).pos,t.yi,sg sy t.yj⟩
def pairX (t : Terms R) : PairData := ⟨t.b,t.R0,t.B.neg,t.e⟩
def pairN (t : Terms R) : PairData := ⟨t.np,t.nc,t.ni,t.nj⟩

def PairData.up (t : PairData) (h : R) := t.p.add (h.mul t.c)
def PairData.down (t : PairData) (h : R) := t.p.sub (h.mul t.c)
def PairData.db (t : PairData) (h : R) := (h.mul t.i).sub t.j

def orderBox (t : Terms R) (sp sy diag : Bool) : OrderI :=
  let h := t.H
  let n := pairN t
  let u := pairX t
  let y := pairY t sy
  let p := pairP t sp
  ⟨⟨h,t.B,t.B0,t.B1,n.up h,n.down h,t.nc,n.db h,t.D1,t.D,t.a,u.down h,y.down h,p.down h⟩,
    t.e,u.up h,y.up h,p.up h,t.Z,t.W,t.W1,y.db h,p.db h,diag⟩

def atBox (t : Terms R) (sp sy : Bool) : AtData :=
  ⟨t.H,pairX t,pairY t sy,pairP t sp,t.Z,t.Z1,t.W,t.W1⟩

set_option maxHeartbeats 1200000 in
theorem liftTerms {t : Terms R} {q : Terms ℝ} {sp sy diag : Bool}
    (h : t.Has q) (p : 0 ≤ signed sp q.pc) (y : 0 ≤ signed sy q.yc)
    (factor : diag = true → 0 < q.B1) :
    (orderBox t sp sy diag).Has (realPack q sp sy) q.B0 q.B1 ∧
    (atBox t sp sy).Has (realPack q sp sy) := by
  have cp := (sg_ok h.pc sp).pos
  have cy := (sg_ok h.yc sy).pos
  rw [max_eq_right p] at cp
  rw [max_eq_right y] at cy
  have jp := sg_ok h.pj sp
  have jy := sg_ok h.yj sy
  refine ⟨⟨⟨h.H,h.B,h.B0,h.B1,h.np.add (h.H.mul h.nc),h.np.sub (h.H.mul h.nc),h.nc,
    (h.H.mul h.ni).sub h.nj,h.D1,h.D,h.a,h.b.sub (h.H.mul h.R0),h.yp.sub (h.H.mul cy),
    h.pp.sub (h.H.mul cp)⟩,h.e,h.b.add (h.H.mul h.R0),h.yp.add (h.H.mul cy),
    h.pp.add (h.H.mul cp),h.Z,h.W,h.W1,(h.H.mul h.yi).sub jy,(h.H.mul h.pi).sub jp,factor⟩,
    ⟨h.H,?_,?_,?_,h.Z,h.Z1,h.W,h.W1⟩⟩
  · refine ⟨⟨_,_,_,_,h.b,h.R0,h.B.neg,h.e,rfl,rfl,?_,?_⟩⟩ <;> simp only [realPack] <;> ring
  · exact ⟨⟨_,_,_,_,h.yp,cy,h.yi,jy,rfl,rfl,rfl,rfl⟩⟩
  · exact ⟨⟨_,_,_,_,h.pp,cp,h.pi,jp,rfl,rfl,rfl,rfl⟩⟩

end Sphere.M715
