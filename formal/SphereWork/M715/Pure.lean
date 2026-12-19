import SphereWork.M715.Initial
namespace Sphere.M715
open Sphere.Tasks Sphere.Numerics

def massI (z : Chart) (A B : R) :=
  ((R.one.sub (R.two.mul z.a)).add ((RV 4).mul z.b)).mul (((RV 4).mul B).sub (R.two.mul A))

def momentI (p : Box36) (z : Chart) (A B M : R) :=
  let xx := (R.one.add (R.two.mul z.a.square)).add ((RV 4).mul (z.b.square.add z.d.square))
  let yy := (R.two.mul z.h.square).add ((RV 4).mul (z.m.square.add z.k.square))
  let zz := ((RV 7).sub xx).sub yy
  let K := R.one.sub (p 4)
  let xy := (((R.two.mul z.m).mul (p 4)).sub (z.a.mul ((R.two.mul (p 5)).mul K))).sub ((R.two.mul z.b).mul K)
  let dx := (R.two.mul (xx.sub zz)).mul ((z.a.mul A).add ((R.two.mul z.b).mul B))
  let dy := (((RV 4).mul (yy.sub zz)).mul z.m).mul M
  let dz := ((p 3).mul (R.two.mul xy.pos)).mul (((RV 4).mul ((z.d.mul M).sub (z.k.mul B))).sub ((R.two.mul z.h).mul A))
  (dx.add dy).add dz

def pureOK (p : Box36) (large : Bool) (α β μ : ℤ) (r : Raw) :=
  let z := initial p large
  let A := RV α
  let B := RV β
  let M := RV μ
  decide (0 < (R.two.mul z.ell).lo ∧ z.safe) &&
    below (z.g A B M) z.t (massI z A B) (momentI p z A B M) r

set_option maxHeartbeats 3000000 in
theorem pureOK_sound {p : Box36} {large : Bool} {α β μ : ℤ} {r : Raw} {x : Params}
    (hp : holds p x) (hv : viable large x) (ok : pureOK p large α β μ r = true) :
    AngularBounds x ⟨α,β,μ,0,0,0⟩ r := by
  simp only [pureOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  have z := initial_ok hp hv ok.1.1
  have A := rv_ok α
  have B := rv_ok β
  have M := rv_ok μ
  have four : (RV 4).Has 4 := by simpa using rv_ok 4
  have seven : (RV 7).Has 7 := by simpa using rv_ok 7
  let a := x 0
  let b := x 1
  let m := x 2
  let k := (1-x 4)*x 3
  let d := x 4*x 3
  let h := 2*x 5*k
  obtain ⟨pr,pu,pv⟩ := radii_ok hv
  obtain ⟨s,t⟩ := mass_moment a b m h k d α β μ 0 0 0 (by rw [neg_sq]; exact pr) pu
    (by rw [show (-m-k)^2=(m+k)^2 by ring]; exact pv)
  refine below_ok ?_ ?_ ?_ ?_ ok.2
  · intro i
    simp only [point,variation]
    rw [weights_vec a b m h k d α β μ pr pu pv]
    exact z.g ok.1.2 A B M i
  · intro i
    unfold point
    rw [knots_vec a b m h k d pr pu pv]
    exact z.t i
  · simp only [point,variation]
    rw [s]
    simp only [massF,mul_zero,sub_zero,add_zero]
    exact ((R.one_ok.sub (R.two_ok.mul z.ha)).add (four.mul z.hb)).mul ((four.mul B).sub (R.two_ok.mul A))
  · simp only [point,variation]
    rw [t]
    have xx := (R.one_ok.add (R.two_ok.mul z.ha.square)).add (four.mul (z.hb.square.add z.hd.square))
    have yy := (R.two_ok.mul z.hh.square).add (four.mul (z.hm.square.add z.hk.square))
    have zz := (seven.sub xx).sub yy
    have K := R.one_ok.sub (hp 4)
    have xy := ((((R.two_ok.mul z.hm).mul (hp 4)).sub (z.ha.mul ((R.two_ok.mul (hp 5)).mul K))).sub ((R.two_ok.mul z.hb).mul K)).pos
    rw [max_eq_right hv.1.le] at xy
    have dx := (R.two_ok.mul (xx.sub zz)).mul ((z.ha.mul A).add ((R.two_ok.mul z.hb).mul B))
    have dy := ((four.mul (yy.sub zz)).mul z.hm).mul M
    have dz := ((hp 3).mul (R.two_ok.mul xy)).mul ((four.mul ((z.hd.mul M).sub (z.hk.mul B))).sub ((R.two_ok.mul z.hh).mul A))
    have e := (dx.add dy).add dz
    refine (show ∀ {i : R} {u v : ℝ}, i.Has u → u = v → i.Has v from fun hi eq => eq ▸ hi) e ?_
    unfold momentF a b m h k d
    ring

end Sphere.M715

