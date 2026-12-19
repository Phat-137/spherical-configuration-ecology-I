import SphereWork.M714.Centred
import SphereWork.M714.Sixteen
namespace Sphere.M714Work.Moving
open Sphere.Tasks Sphere.M715
set_option maxHeartbeats 1800000

def Lower (large : Bool) (l u : Grid) : Prop :=
  ∀ x ∈ domain l u, x 5 ≤ 2/3 → Good (cap large) x

def down (l u : Grid) (large : Bool) :=
  let c := refineBox (cell l u) large
  let e := (clip c large).trim large
  let z := toChart c e
  let T := (c 3).lift
  let U := (c 4).lift
  let L := (c 5).lift
  decide (0 ≤ l 3 ∧ 0 ≤ l 4 ∧ 0 < (rough e).lo ∧ 0 < (mean c e).lo ∧
    0 < z.m.lo ∧ 0 < z.u.lo) &&
    gate (downI z) (fun i => (centredT c e i).lift) (mass 16 z).pos (moment 16 z T U L)

theorem down_closed {l u : Grid} {large : Bool} (old : M404)
    (ok : down l u large = true) : Lower large l u := by
  intro x hx side
  by_cases hf : Feasible (cap large) x
  swap
  · exact geometric hf
  simp only [down,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨p,q,y,w,mpos,safe⟩,good⟩ := ok
  have cx := refineBox_ok (cell_ok hx) (large := large) hf ((cell_ok hx 3).nonneg p) ((cell_ok hx 4).nonneg q)
  have z := toChart_ok (data_of cx (large := large) hf) y w
  have moments := moments_ok 16 z (cx 3).lift (cx 4).lift (cx 5).lift mpos hf.2.2.2 ((cell_ok hx 3).nonneg p)
  let a := x 0
  let b := x 1
  let m := x 2
  let k := (1-x 5)*x 3
  let d := x 4*x 3
  let h := x 5*x 3
  let v := move 16 a b m (x 3) (x 4)
  obtain ⟨pr,pu,pv⟩ := radial_pos (large := large) hf
  obtain ⟨s,t⟩ := mass_moment a b m h k d v.da v.db v.dm v.dh v.dk v.dd (by rw [neg_sq]; exact pr) pu
    (by rw [show (-m-k)^2=(m+k)^2 by ring]; exact pv)
  have j : jumps (oneFixed a b m h k d) (velocity a b m h k d v.da v.db v.dm v.dh v.dk v.dd) := by
    refine gate_ok ?_ ?_ ?_ ?_ good
    · intro i
      change _root_.Sphere.M715.R.Has _ (weights (oneFixed a b m h k d) (velocity a b m h k d 0 0 (-1/2) 0 (1/2) 0) i)
      rw [exact_down a b m h k d pu]
      exact downI_ok z safe i
    · intro i
      rw [knots_vec a b m h k d pr pu pv]
      exact (centredT_ok (data_of cx (large := large) hf) y w (Real.sq_sqrt pr.le) i).lift
    · rw [s]
      have hh := (cell_ok hx 3).nonneg p
      have e0 : 0 ≤ massF a b h k v.da v.db v.dh v.dk := by
        simp only [massF,v,move,ite_true,h,k]
        nlinarith only [mul_nonneg (sub_nonneg.mpr side) hh]
      have e := moments.1.pos
      rw [max_eq_right e0] at e
      exact e
    · rw [t]
      exact moments.2
  exact ready_good old ⟨v.da,v.db,v.dm,v.dh,v.dk,v.dd,j.1,j.2.1,knots_of_terms j.2.2⟩
end Sphere.M714Work.Moving
