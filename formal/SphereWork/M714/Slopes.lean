import SphereWork.M714.Tilt
namespace Sphere.M714Work.Moving
open Sphere.Tasks Sphere.M715
set_option maxHeartbeats 1800000

def test (l u : Grid) (large : Bool) (n : Nat) :=
  let c := refineBox (cell l u) large
  let e := (clip c large).trim large
  let z := toChart c e
  let T := (c 3).lift
  let U := (c 4).lift
  let L := (c 5).lift
  let f := frame z (speeds n z T U)
  decide (0 ≤ l 3 ∧ 0 ≤ l 4 ∧ 0 < (rough e).lo ∧ 0 < (mean c e).lo ∧
    0 < z.m.lo ∧ 0 < (M715.R.two.mul z.m).lo) &&
    f.positive && gate f.g z.t (mass n z) (moment n z T U L)

theorem closed {l u : Grid} {large : Bool} {n : Nat} (old : M404)
    (ok : test l u large n = true) : Closed large l u := by
  intro x hx
  by_cases hf : Feasible (cap large) x
  swap
  · exact geometric hf
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨p,q,y,w,mpos,safe⟩,fpos⟩,good⟩ := ok
  have cx := refineBox_ok (cell_ok hx) (large := large) hf ((cell_ok hx 3).nonneg p) ((cell_ok hx 4).nonneg q)
  have z := toChart_ok (data_of cx (large := large) hf) y w
  have sp := speeds_ok n z (cx 3).lift (cx 4).lift safe
  have gm := rows_ok z sp fpos
  have moments := moments_ok n z (cx 3).lift (cx 4).lift (cx 5).lift mpos hf.2.2.2 ((cell_ok hx 3).nonneg p)
  let a := x 0
  let b := x 1
  let m := x 2
  let k := (1-x 5)*x 3
  let d := x 4*x 3
  let h := x 5*x 3
  let v := move n a b m (x 3) (x 4)
  obtain ⟨pr,pu,pv⟩ := radial_pos (large := large) hf
  obtain ⟨s,t⟩ := mass_moment a b m h k d v.da v.db v.dm v.dh v.dk v.dd (by rw [neg_sq]; exact pr) pu
    (by rw [show (-m-k)^2=(m+k)^2 by ring]; exact pv)
  have j : jumps (oneFixed a b m h k d) (velocity a b m h k d v.da v.db v.dm v.dh v.dk v.dd) := by
    refine gate_ok gm ?_ ?_ ?_ good
    · intro i
      rw [knots_vec a b m h k d pr pu pv]
      exact z.t i
    · rw [s]
      exact moments.1
    · rw [t]
      exact moments.2
  exact ready_good old ⟨v.da,v.db,v.dm,v.dh,v.dk,v.dd,j.1,j.2.1,knots_of_terms j.2.2⟩
end Sphere.M714Work.Moving
