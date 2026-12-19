import SphereWork.M714.MomentP
namespace Sphere.M714Work.Moving
open Sphere.Tasks Sphere.M715
set_option maxHeartbeats 3800000

variable {c : Fin 6 → M714Work.R} {e : Enclosure} {x : Params} {r u v : ℝ}

theorem slopes_ok (d : Data c e x r u v) (p : 0 < (rough e).lo) (pm : 0 < (mean c e).lo) :
    let D := 2*(x 2*(1-x 5)-x 1*x 4)/(2*((u+v)/2))
    (slopePlus c e).Has (x 2*x 5-x 0*x 4+r*D) ∧
    (slopeMinus c e).Has (x 2*x 5-x 0*x 4-r*D) := by
  let ell := (u+v)/2
  let D := 2*(x 2*(1-x 5)-x 1*x 4)/(2*ell)
  have hell : 0 < ell := by unfold ell; linarith only [d.up,d.vp]
  have ee : x 3*D = (u-v)/2 := (height_identities d.up d.vp d.usq d.vsq).1
  have ht := d.mean_ok p
  have hD : (delta c (mean c e)).Has D := delta_ok d.cx d.hb pm ht
  have ratio : (e.r2.sqrt.div (mean c e)).Has (r/ell) := d.rr.div ht pm
  have a := d.cx 0
  have b := d.cx 1
  have m := d.cx 2
  have G := d.cx 4
  have L := d.cx 5
  have t := (m.mul L).sub (a.mul G)
  have y := (m.sub (G.mul (a.add (b.mul ratio)))).add
    ((m.mul (one_ok.sub L)).mul (ratio.sub one_ok))
  have z := (m.sub (G.mul (a.sub (b.mul ratio)))).sub
    ((m.mul (one_ok.sub L)).mul (one_ok.add ratio))
  rw [show x 2 - x 4 * (x 0 + x 1*(r/ell)) + x 2*(1-x 5)*(r/ell-1) =
      x 2*x 5-x 0*x 4+r*D by unfold D; field_simp; ring] at y
  rw [show x 2 - x 4 * (x 0 - x 1*(r/ell)) - x 2*(1-x 5)*(1+r/ell) =
      x 2*x 5-x 0*x 4-r*D by unfold D; field_simp; ring] at z
  exact ⟨(t.add (d.rr.mul hD)).cut y,(t.sub (d.rr.mul hD)).cut z⟩

def full (l u : Grid) (large : Bool) (n : Nat) :=
  let c := refineBox (cell l u) large
  let e := (clip c large).trim large
  let z := toChart c e
  let T := (c 3).lift
  let U := (c 4).lift
  let L := (c 5).lift
  let η := M715.R.rat n 2
  let D := (delta c (mean c e)).lift
  let b := gather z T U L D η (slopePlus c e).lift (slopeMinus c e).lift (C c).lift (fun i => (centredT c e i).lift)
  decide (n ≠ 16 ∧ 0 ≤ l 3 ∧ 0 ≤ l 4 ∧ 0 < (rough e).lo ∧ 0 < (mean c e).lo ∧
    0 < z.m.lo ∧ 0 < (M715.R.two.mul z.m).lo ∧ 0 < z.r.lo ∧ 0 < (M715.R.two.mul (uvI z)).lo ∧
    0 < (M715.R.two.mul z.ell.square).lo ∧ 0 < (uvI z).lo) &&
    b.passes (B1I z T U L η)

theorem full_closed {l u : Grid} {large : Bool} {n : Nat} (old : M404)
    (ok : full l u large n = true) : Closed large l u := by
  intro x hx
  by_cases hf : Feasible (cap large) x
  swap
  · exact geometric hf
  apply withH
  intro Hpos
  simp only [full,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hn,p,q,y,w,mpos,safe,rpos,uvpos,hE,hV⟩,good⟩ := ok
  have cx := refineBox_ok (cell_ok hx) (large := large) hf ((cell_ok hx 3).nonneg p) ((cell_ok hx 4).nonneg q)
  have dt := data_of cx (large := large) hf
  have z := toChart_ok dt y w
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
  have pp : (0:ℝ) < _ := Int.cast_pos.mpr mpos
  have hm : 0 < m := by unfold m; linarith only [pp,z.hm.1]
  have η : (M715.R.rat n 2).Has ((n:ℝ)/2) := by simpa using (M715.R.rat_ok (a := n) (b := 2) (by decide))
  have δ := delta_ok cx dt.hb w (dt.mean_ok y)
  have hd := (height_identities dt.up dt.vp dt.usq dt.vsq).1
  obtain ⟨cp,cn⟩ := slopes_ok dt y w
  have dep := gather_ok z (cx 3).lift (cx 4).lift (cx 5).lift δ.lift η mpos safe rpos uvpos Hpos
    dt.usq dt.vsq cp.lift cn.lift (C_ok cx dt.hb).lift rfl hE (by linarith only [dt.up,dt.vp]) hV hd (fun i => (centredT_ok dt y w (Real.sq_sqrt pr.le) i).lift)
  have ee := exact_B1 a b m (x 3) (x 4) (x 5) n hn hm
  have bf := B1_ok z (cx 3).lift (cx 4).lift (cx 5).lift η mpos hf.2.2.2
  apply from_second
  dsimp only
  intro region
  refine second_direction region.1 (twins _ _ _ _ _ _)
    (twinV a b m h k d v.da v.db v.dm v.dh v.dk v.dd)
    (tangentV pr pu pv _ _ _ _ _ _) ?_
  apply Bundle.Has.powers _ Hpos old (s.trans ee.1) (t.trans ee.2) bf good
  rw [knots_vec a b m h k d pr pu pv,normal a b m (x 3) (x 4) (x 5) _ n hn hm pr pu pv hd]
  erw [weightsP_eq hm dt.up dt.vp hd]
  exact dep
end Sphere.M714Work.Moving
#print axioms Sphere.M714Work.Moving.full_closed
