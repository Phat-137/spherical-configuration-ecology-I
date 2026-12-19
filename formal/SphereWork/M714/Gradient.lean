import SphereWork.M714.Gate
namespace Sphere.M714Work
open Sphere.Tasks M715
set_option maxHeartbeats 2500000

def secondI (z : Chart) (A B M : Q) :=
  let xx := (M715.R.one.add (M715.R.two.mul z.a.square)).add ((RV 4).mul (z.b.square.add z.d.square))
  let yy := (M715.R.two.mul z.h.square).add ((RV 4).mul (z.m.square.add z.k.square))
  let zz := ((RV 7).sub xx).sub yy
  let xy := ((M715.R.two.mul z.a).mul z.h).neg.add ((RV 4).mul ((z.d.mul z.m).sub (z.b.mul z.k)))
  let dx := (M715.R.two.mul (xx.sub zz)).mul ((z.a.mul A).add ((M715.R.two.mul z.b).mul B))
  let dy := (((RV 4).mul (yy.sub zz)).mul z.m).mul M
  let dz := xy.mul (((RV 4).mul ((z.d.mul M).sub (z.k.mul B))).sub ((M715.R.two.mul z.h).mul A))
  (dx.add dy).add dz

def axisOK (l u : Grid) (large : Bool) (α β μ : ℤ) :=
  let c := refineBox (cell l u) large
  let e := (clip c large).trim large
  let z := toChart c e
  let A := RV α
  let B := RV β
  let M := RV μ
  decide (0 ≤ l 3 ∧ 0 ≤ l 4 ∧ 0 < (rough e).lo ∧ 0 < (mean c e).lo ∧ z.safe) &&
    gate (z.g A B M) z.t (massI z A B) (secondI z A B M)

theorem radial_pos {x : Params} {large : Bool} (hf : Feasible (cap large) x) :
    0 < 1-(x 0)^2-(x 5*x 3)^2 ∧ 0 < 1-(x 1+x 4*x 3)^2-(x 2-(1-x 5)*x 3)^2 ∧
    0 < 1-(x 1-x 4*x 3)^2-(x 2+(1-x 5)*x 3)^2 := by
  cases large <;> simp only [Feasible,cap,capsA,capsB,Bounds,Bool.false_eq_true,ite_false,ite_true] at hf <;>
    obtain ⟨⟨_,_,_,_,_,_,r,u,v,_⟩,_⟩ := hf <;> exact ⟨by linarith,by linarith,by linarith⟩

theorem axis_closed {l u : Grid} {large : Bool} {α β μ : ℤ} (old : M404)
    (ok : axisOK l u large α β μ = true) : Closed large l u := by
  intro x hx
  by_cases hf : Feasible (cap large) x
  swap
  · exact geometric hf
  simp only [axisOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨p,q,y,w,safe⟩,good⟩ := ok
  have cx := refineBox_ok (cell_ok hx) (large := large) hf ((cell_ok hx 3).nonneg p) ((cell_ok hx 4).nonneg q)
  have z := toChart_ok (data_of cx (large := large) hf) y w
  have A := rv_ok α
  have B := rv_ok β
  have M := rv_ok μ
  have four : (RV 4).Has 4 := by simpa using rv_ok 4
  have seven : (RV 7).Has 7 := by simpa using rv_ok 7
  let a := x 0
  let b := x 1
  let m := x 2
  let k := (1-x 5)*x 3
  let d := x 4*x 3
  let h := x 5*x 3
  obtain ⟨pr,pu,pv⟩ := radial_pos (large := large) hf
  obtain ⟨s,t⟩ := mass_moment a b m h k d α β μ 0 0 0 (by rw [neg_sq]; exact pr) pu
    (by rw [show (-m-k)^2=(m+k)^2 by ring]; exact pv)
  have j : jumps (oneFixed a b m h k d) (velocity a b m h k d α β μ 0 0 0) := by
    refine gate_ok ?_ ?_ ?_ ?_ good
    · intro i
      rw [weights_vec a b m h k d α β μ pr pu pv]
      exact z.g safe A B M i
    · intro i
      rw [knots_vec a b m h k d pr pu pv]
      exact z.t i
    · rw [s]
      simp only [massF,mul_zero,sub_zero,add_zero]
      exact ((M715.R.one_ok.sub (M715.R.two_ok.mul z.ha)).add (four.mul z.hb)).mul ((four.mul B).sub (M715.R.two_ok.mul A))
    · rw [t]
      have xx := (M715.R.one_ok.add (M715.R.two_ok.mul z.ha.square)).add (four.mul (z.hb.square.add z.hd.square))
      have yy := (M715.R.two_ok.mul z.hh.square).add (four.mul (z.hm.square.add z.hk.square))
      have zz := (seven.sub xx).sub yy
      have xy := ((M715.R.two_ok.mul z.ha).mul z.hh).neg.add (four.mul ((z.hd.mul z.hm).sub (z.hb.mul z.hk)))
      have dx := (M715.R.two_ok.mul (xx.sub zz)).mul ((z.ha.mul A).add ((M715.R.two_ok.mul z.hb).mul B))
      have dy := ((four.mul (yy.sub zz)).mul z.hm).mul M
      have dz := xy.mul ((four.mul ((z.hd.mul M).sub (z.hk.mul B))).sub ((M715.R.two_ok.mul z.hh).mul A))
      have e := (dx.add dy).add dz
      refine (show ∀ {i : Q} {u v : ℝ}, i.Has u → u = v → i.Has v from fun hi eq => eq ▸ hi) e ?_
      unfold momentF a b m h k d
      ring
  exact ready_good old ⟨α,β,μ,0,0,0,j.1,j.2.1,knots_of_terms j.2.2⟩
end Sphere.M714Work
