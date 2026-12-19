import SphereWork.M715.PruneAll
namespace Sphere.M715

def deltaI (p : Box36) (z : Chart) :=
  let C := R.two.mul (((p 2).mul (R.one.sub (p 4))).sub ((p 1).mul (p 4)))
  C.div (R.two.mul z.ell)

def q4I (p : Box36) (z : Chart) :=
  ((RV 4).mul (p 3)).mul (deltaI p z)

theorem q4I_ok {p : Box36} {large : Bool} {x : Params} (hp : holds p x) (hv : viable large x)
    (he : 0 < (R.two.mul (initial p large).ell).lo) :
    let k := (1-x 4)*x 3
    let d := x 4*x 3
    let u := F (x 1+d) (x 2-k)
    let v := F (x 1-d) (x 2+k)
    (q4I p (initial p large)).Has (4*((u-v)/2)) := by
  let k := (1-x 4)*x 3
  let d := x 4*x 3
  let u := F (x 1+d) (x 2-k)
  let v := F (x 1-d) (x 2+k)
  have z := initial_ok hp hv he
  have C := R.two_ok.mul (((hp 2).mul (R.one_ok.sub (hp 4))).sub ((hp 1).mul (hp 4)))
  have delta := C.div (R.two_ok.mul z.he) he
  let y := 2*(x 2*(1-x 4)-x 1*x 4)/(2*((u+v)/2))
  have e : x 3*y = (u-v)/2 := by
    obtain ⟨_,pu,pv⟩ := radii_ok hv
    have pos : 0 < u+v := add_pos (Real.sqrt_pos.mpr pu) (Real.sqrt_pos.mpr pv)
    have su : u^2 = 1-(x 1+d)^2-(x 2-k)^2 := Real.sq_sqrt pu.le
    have sv : v^2 = 1-(x 1-d)^2-(x 2+k)^2 := Real.sq_sqrt pv.le
    unfold y
    rw [show 2*((u+v)/2) = u+v by ring,← mul_div_assoc,div_eq_iff pos.ne']
    unfold k d at su sv
    linarith only [su,sv]
  have four : (RV 4).Has 4 := by simpa using rv_ok 4
  dsimp only
  rw [← e,← mul_assoc]
  exact (four.mul (hp 3)).mul delta

variable {p : Chart} {a b m h k d r u v : ℝ}

def Chart.basis (p : Chart) (q4 A B M : R) : Fin 12 → R :=
  let X := p.b.add p.d
  let Y := p.b.sub p.d
  let dr := (p.a.neg.mul A).div p.r
  let du := ((X.mul B).add ((p.m.sub p.k).mul M)).neg.div p.u
  let dv := ((Y.mul B).add ((p.m.add p.k).mul M)).neg.div p.v
  let gx := ((A.neg.mul X).sub (p.a.mul B)).add (p.h.mul M)
  let gy := ((A.neg.mul Y).sub (p.a.mul B)).sub (p.h.mul M)
  let gu := (dr.mul p.u).add (p.r.mul du)
  let gv := (dr.mul p.v).add (p.r.mul dv)
  let dz := q4.mul (dv.sub du)
  ![R.two.neg.mul A,R.two.mul B,R.two.mul B,((RV 4).mul p.a).mul A,
    (RV 4).mul ((Y.mul B).add ((p.m.add p.k).mul M)),
    (RV 4).mul ((X.mul B).add ((p.m.sub p.k).mul M)),
    (((RV 8).neg.mul p.m).mul M).add dz,(((RV 8).mul p.b).mul B).sub dz,
    R.two.mul (gx.add gu),R.two.mul (gy.add gv),R.two.mul (gx.sub gu),R.two.mul (gy.sub gv)]


theorem Chart.Has.basis (f : p.Has a b m h k d r u v) (hs : p.safe)
    {A B M q4 : R} (hq : q4.Has (4*((u-v)/2))) {da db dm : ℝ} (ha : A.Has da) (hb : B.Has db) (hm : M.Has dm)
    (i : Fin 12) :
    (p.basis q4 A B M i).Has (Gvec a b m h k d r u v da db dm (-a*da/r) (-((b+d)*db+(m-k)*dm)/u)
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
  have dz := hq.mul (dv.sub du)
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


