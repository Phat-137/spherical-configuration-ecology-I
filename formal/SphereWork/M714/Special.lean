import SphereWork.M714.SecondGate
namespace Sphere.M714Work.Moving
open Sphere.Tasks Sphere.M715
set_option maxHeartbeats 1800000

def special (l u : Grid) (large : Bool) :=
  let c := refineBox (cell l u) large
  let e := (clip c large).trim large
  let z := toChart c e
  let T := (c 3).lift
  let U := (c 4).lift
  let f := frame z (speeds 2 z T U)
  decide (0 ≤ l 3 ∧ 0 ≤ l 4 ∧ 0 < (rough e).lo ∧ 0 < (mean c e).lo ∧
    0 < z.m.lo ∧ 0 < (M715.R.two.mul z.m).lo) &&
    f.positive && gate2 f.g z.t

theorem from_second {x : Params} {large : Bool}
    (fwd : let h := x 5*x 3
           let k := (1-x 5)*x 3
           let d := x 4*x 3
           sevenRegion (x 0) (x 1) (x 2) h k d 0.28 →
             SecondAscent.SecondDirection (oneFixed (x 0) (x 1) (x 2) h k d)) :
    Good (if large then capsB else capsA) x := by
  intro f a b m h k d _ eq hf hr _ _ hH _ _ _ _ crit
  subst x
  change sevenRegion a b m (h/(h+k)*(h+k)) ((1-h/(h+k))*(h+k)) (d/(h+k)*(h+k)) 0.28 →
    SecondAscent.SecondDirection (oneFixed a b m (h/(h+k)*(h+k)) ((1-h/(h+k))*(h+k)) (d/(h+k)*(h+k))) at fwd
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hH.ne',div_mul_cancel₀ _ hH.ne',add_sub_cancel_left] at fwd
  obtain ⟨σ,hp,st⟩ := crit
  obtain ⟨γ,r,he,hg,hv,pos,der⟩ := SecondAscent.wins_of_second hr.1 (fwd hr) f hf σ hp
  exact pos.ne' (der.unique (st γ he hg hv))

theorem special_closed {l u : Grid} {large : Bool} (old : M404)
    (ok : special l u large = true) : Closed large l u := by
  intro x hx
  by_cases hf : Feasible (cap large) x
  swap
  · exact geometric hf
  simp only [special,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨p,q,y,w,mpos,safe⟩,fpos⟩,good⟩ := ok
  have cx := refineBox_ok (cell_ok hx) (large := large) hf ((cell_ok hx 3).nonneg p) ((cell_ok hx 4).nonneg q)
  have z := toChart_ok (data_of cx (large := large) hf) y w
  have sp := speeds_ok 2 z (cx 3).lift (cx 4).lift safe
  have gm := rows_ok z sp fpos
  let a := x 0
  let b := x 1
  let m := x 2
  let k := (1-x 5)*x 3
  let d := x 4*x 3
  let h := x 5*x 3
  let v := move 2 a b m (x 3) (x 4)
  obtain ⟨pr,pu,pv⟩ := radial_pos (large := large) hf
  obtain ⟨s,t⟩ := mass_moment a b m h k d v.da v.db v.dm v.dh v.dk v.dd (by rw [neg_sq]; exact pr) pu
    (by rw [show (-m-k)^2=(m+k)^2 by ring]; exact pv)
  have pp : (0:ℝ) < _ := Int.cast_pos.mpr mpos
  have hm : 0 < m := by unfold m; linarith only [pp,z.hm.1]
  have eq1 : massF a b h k v.da v.db v.dh v.dk = 0 := by
    simp only [massF,v,move,show (2:Nat) ≠ 16 by decide,ite_false]
    ring
  have eq2 : momentF a b m h k d v.da v.db v.dm v.dh v.dk v.dd = 0 := by
    simp only [momentF,v,move,h,k,d,show (2:Nat) ≠ 16 by decide,ite_false,Nat.cast_ofNat]
    field_simp [hm.ne']
    ring
  have ht : ∀ i, ((toChart (refineBox (cell l u) large) ((clip (refineBox (cell l u) large) large).trim large)).t i).Has (knots (oneFixed a b m h k d) i) := by
    rw [knots_vec a b m h k d pr pu pv]
    exact z.t
  apply from_second
  dsimp only
  intro region
  exact second_direction region.1 (twins _ _ _ _ _ _)
    (twinV a b m h k d v.da v.db v.dm v.dh v.dk v.dd)
    (tangentV pr pu pv _ _ _ _ _ _) (test2 gm ht (s.trans eq1) (t.trans eq2) good old)
end Sphere.M714Work.Moving
