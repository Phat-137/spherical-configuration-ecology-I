import SphereWork.M715.Exact

namespace Sphere.M715

def RV (i : ℤ) : R := ⟨i*R.S,i*R.S⟩
theorem rv_ok (i : ℤ) : (RV i).Has i := by simp [RV,R.Has,R.S]

structure Chart where
  a : R
  b : R
  m : R
  h : R
  k : R
  d : R
  r : R
  u : R
  v : R
  q : R
  ell : R
  PC : R
  NC : R

structure Chart.Has (p : Chart) (a b m h k d r u v : ℝ) : Prop where
  ha : p.a.Has a
  hb : p.b.Has b
  hm : p.m.Has m
  hh : p.h.Has h
  hk : p.k.Has k
  hd : p.d.Has d
  hr : p.r.Has r
  hu : p.u.Has u
  hv : p.v.Has v
  hq : p.q.Has ((u-v)/2)
  he : p.ell.Has ((u+v)/2)
  hp : p.PC.Has (h*m-a*d+r*((u-v)/2))
  hn : p.NC.Has (h*m-a*d-r*((u-v)/2))

def Chart.t (p : Chart) : Fin 12 → R :=
  let A := (p.a.neg.mul p.b).sub (p.h.mul p.k)
  let pp := A.add (p.r.mul p.ell)
  let np := A.sub (p.r.mul p.ell)
  ![p.a.neg,p.b.add p.d,p.b.sub p.d,R.one.sub (R.two.mul p.r.square),
    R.one.sub (R.two.mul p.v.square),R.one.sub (R.two.mul p.u.square),
    R.one.sub (R.two.mul ((p.d.square.add p.m.square).add p.q.square)),
    R.one.neg.add (R.two.mul ((p.b.square.add p.k.square).add p.q.square)),
    pp.add p.PC,pp.sub p.PC,np.add p.NC,np.sub p.NC]

variable {p : Chart} {a b m h k d r u v : ℝ}

theorem Chart.Has.t (f : p.Has a b m h k d r u v) (i : Fin 12) :
    (p.t i).Has (Tvec a b m h k d r u v i) := by
  have A := (f.ha.neg.mul f.hb).sub (f.hh.mul f.hk)
  have pp := A.add (f.hr.mul f.he)
  have np := A.sub (f.hr.mul f.he)
  fin_cases i
  · exact f.ha.neg
  · exact f.hb.add f.hd
  · exact f.hb.sub f.hd
  · exact R.one_ok.sub (R.two_ok.mul f.hr.square)
  · exact R.one_ok.sub (R.two_ok.mul f.hv.square)
  · exact R.one_ok.sub (R.two_ok.mul f.hu.square)
  · exact R.one_ok.sub (R.two_ok.mul ((f.hd.square.add f.hm.square).add f.hq.square))
  · exact R.one_ok.neg.add (R.two_ok.mul ((f.hb.square.add f.hk.square).add f.hq.square))
  · exact pp.add f.hp
  · exact pp.sub f.hp
  · exact np.add f.hn
  · exact np.sub f.hn

def Chart.g (p : Chart) (A B M : R) : Fin 12 → R :=
  let X := p.b.add p.d
  let Y := p.b.sub p.d
  let dr := (p.a.neg.mul A).div p.r
  let du := ((X.mul B).add ((p.m.sub p.k).mul M)).neg.div p.u
  let dv := ((Y.mul B).add ((p.m.add p.k).mul M)).neg.div p.v
  let gx := ((A.neg.mul X).sub (p.a.mul B)).add (p.h.mul M)
  let gy := ((A.neg.mul Y).sub (p.a.mul B)).sub (p.h.mul M)
  let gu := (dr.mul p.u).add (p.r.mul du)
  let gv := (dr.mul p.v).add (p.r.mul dv)
  let dz := ((RV 4).mul p.q).mul (dv.sub du)
  ![R.two.neg.mul A,R.two.mul B,R.two.mul B,((RV 4).mul p.a).mul A,
    (RV 4).mul ((Y.mul B).add ((p.m.add p.k).mul M)),
    (RV 4).mul ((X.mul B).add ((p.m.sub p.k).mul M)),
    (((RV 8).neg.mul p.m).mul M).add dz,(((RV 8).mul p.b).mul B).sub dz,
    R.two.mul (gx.add gu),R.two.mul (gy.add gv),R.two.mul (gx.sub gu),R.two.mul (gy.sub gv)]

def Chart.safe (p : Chart) : Prop := 0 < p.r.lo ∧ 0 < p.u.lo ∧ 0 < p.v.lo
instance (p : Chart) : Decidable p.safe := by unfold Chart.safe; infer_instance

theorem Chart.Has.g (f : p.Has a b m h k d r u v) (hs : p.safe)
    {A B M : R} {da db dm : ℝ} (ha : A.Has da) (hb : B.Has db) (hm : M.Has dm)
    (i : Fin 12) :
    (p.g A B M i).Has (Gvec a b m h k d r u v da db dm (-a*da/r) (-((b+d)*db+(m-k)*dm)/u)
      (-((b-d)*db+(m+k)*dm)/v) i) := by
  have four : (RV 4).Has 4 := by simpa using rv_ok 4
  have eight : (RV 8).Has 8 := by simpa using rv_ok 8
  have X := f.hb.add f.hd
  have Y := f.hb.sub f.hd
  have dr := (f.ha.neg.mul ha).div f.hr hs.1
  have du := ((X.mul hb).add ((f.hm.sub f.hk).mul hm)).neg.div f.hu hs.2.1
  have dv := ((Y.mul hb).add ((f.hm.add f.hk).mul hm)).neg.div f.hv hs.2.2
  have gx := ((ha.neg.mul X).sub (f.ha.mul hb)).add (f.hh.mul hm)
  have gy := ((ha.neg.mul Y).sub (f.ha.mul hb)).sub (f.hh.mul hm)
  have gu := (dr.mul f.hu).add (f.hr.mul du)
  have gv := (dr.mul f.hv).add (f.hr.mul dv)
  have dz := (four.mul f.hq).mul (dv.sub du)
  fin_cases i
  · exact R.two_ok.neg.mul ha
  · exact R.two_ok.mul hb
  · exact R.two_ok.mul hb
  · exact (four.mul f.ha).mul ha
  · exact four.mul ((Y.mul hb).add ((f.hm.add f.hk).mul hm))
  · exact four.mul ((X.mul hb).add ((f.hm.sub f.hk).mul hm))
  · exact ((eight.neg.mul f.hm).mul hm).add dz
  · exact ((eight.mul f.hb).mul hb).sub dz
  · exact R.two_ok.mul (gx.add gu)
  · exact R.two_ok.mul (gy.add gv)
  · exact R.two_ok.mul (gx.sub gu)
  · exact R.two_ok.mul (gy.sub gv)

end Sphere.M715
