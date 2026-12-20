import SphereWork.M715.Plain
namespace Sphere.M715

/-- C++ checks the second factor separately. On a viable point the first
    factor Fxy is strictly positive, even if its interval starts at zero. -/
def diagonalFactor (c : Chart) (H e x z B M : R) : R :=
  let d := (((e.mul c.m).sub (c.b.mul x)).sub (((c.d.mul M).mul H).div c.m)).add
    ((B.mul H).mul (c.h.add c.k))
  ((RV 4).mul d).sub ((R.two.mul c.a).mul z)

def diagonalI (c : Chart) (H R0 w e x z : R) : Move :=
  let K := R.one.sub R0
  let A := (R.two.mul w).mul K
  let B := (e.mul R0).div (c.a.add c.b)
  let M := (K.mul x).add ((A.mul z).div R.two)
  let U := R.two.mul (((B.mul c.b).add ((A.mul z).div R.two)).sub (R0.mul e))
  let W1 := (RV 4).mul ((A.mul z).sub ((R.two.mul c.a).mul B))
  let B0 := (((RV 8).mul K).mul (R.one.sub w)).mul ((R.two.mul x).sub z)
  let B1 := (xyI c R0 w).mul (diagonalFactor c H e x z B M)
  ⟨B,M,x,e,z,U,W1,B0,B1⟩

def diagonalValid (c : Chart) (I R1 W E X Z : R) : Bool :=
  let t := diagonalI c I R1 W E X Z
  decide (0 < (c.a.add c.b).lo ∧ 0 ≤ t.W1.lo ∧
    0 < (diagonalFactor c I E X Z t.B t.M).lo)

set_option maxHeartbeats 1600000 in
theorem diagonalI_ok {c : Chart} {I R1 W E X Z : R} {a b m H R0 w x z e r u v : ℝ}
    (hc : c.Has a b m (2*w*(1-R0)*H) ((1-R0)*H) (R0*H) r u v)
    (hi : I.Has H) (hr : R1.Has R0) (hw : W.Has w)
    (he : E.Has e) (hx : X.Has x) (hz : Z.Has z)
    (hxy : 0 < 2*m*R0-a*(2*w*(1-R0))-2*b*(1-R0)) (safe : 0 < c.m.lo)
    (ok : diagonalValid c I R1 W E X Z = true) :
    (diagonalI c I R1 W E X Z).Has a b m H R0 w (e*R0/(a+b))
      (((1-R0)*x+2*w*(1-R0)*z/2)/m) z x e ∧
    0 < B1F a b m H R0 w (e*R0/(a+b)) (((1-R0)*x+2*w*(1-R0)*z/2)/m) z x e := by
  simp only [diagonalValid,decide_eq_true_eq] at ok
  obtain ⟨hden,_,hf⟩ := ok
  have K := R.one_ok.sub hr
  have A := (R.two_ok.mul hw).mul K
  have four : (RV 4).Has 4 := by simpa using rv_ok 4
  have eight : (RV 8).Has 8 := by simpa using rv_ok 8
  have B := (he.mul hr).div (hc.ha.add hc.hb) hden
  have az := (A.mul hz).div R.two_ok (by decide)
  have M := (K.mul hx).add az
  have xy := R.two_ok.mul (((((R.two_ok.mul hc.hm).mul hr).sub (hc.ha.mul A)).sub
    ((R.two_ok.mul hc.hb).mul K)).pos)
  rw [max_eq_right hxy.le] at xy
  let u0 := (1-R0)*x+2*w*(1-R0)*z/2
  have pm := hc.hm.strict safe
  have d := ((hc.hd.mul M).mul hi).div hc.hm safe
  rw [show R0*H*u0*H/m=R0*H*(u0/m)*H by ring] at d
  obtain ⟨p,q⟩ := diagonal a b m H R0 w (e*R0/(a+b)) (u0/m) z x e
    (by rw [mul_div_cancel₀ _ ((hc.ha.add hc.hb).strict hden).ne',mul_comm e])
    (mul_div_cancel₀ _ pm.ne')
  have fac := (four.mul ((((he.mul hc.hm).sub (hc.hb.mul hx)).sub d).add
    ((B.mul hi).mul (hc.hh.add hc.hk)))).sub ((R.two_ok.mul hc.ha).mul hz)
  constructor
  · refine ⟨B,?_,hx,he,hz,?_,four.mul ((A.mul hz).sub ((R.two_ok.mul hc.ha).mul B)),
      ((eight.mul K).mul (R.one_ok.sub hw)).mul ((R.two_ok.mul hx).sub hz),?_⟩
    · rw [mul_div_cancel₀ _ pm.ne']; exact M
    · rw [q]; exact R.two_ok.mul (((B.mul hc.hb).add az).sub (hr.mul he))
    · rw [p]; exact xy.mul fac
  · rw [p]
    exact mul_pos (mul_pos (by norm_num) hxy) (fac.strict hf)

end Sphere.M715
