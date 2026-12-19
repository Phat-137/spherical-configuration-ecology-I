import SphereWork.M714.Projection
namespace Sphere.M714Work
set_option maxHeartbeats 1500000

def fail4 (c : Fin 6 → R) (e : Enclosure) (large : Bool) : Bool :=
  let r := e.r2.sqrt
  let u := e.u2.sqrt
  let v := e.v2.sqrt
  let a := (c 0).neg
  let b := c 1
  let m := c 2
  let y := (((b.square.sub e.d.square).sub m.square).add e.k.square).add (u.mul v)
  let p := ((a.mul (b.add e.d)).add (e.h.mul (m.sub e.k))).add (r.mul u)
  let n := ((a.mul (b.sub e.d)).sub (e.h.mul (m.add e.k))).add (r.mul v)
  decide (qTop large < y.lo ∨ qTop large < p.lo ∨ qTop large < n.lo)

theorem leQ {large : Bool} {x : Params} (hf : Feasible (cap large) x) :
    let a := x 0
    let b := x 1
    let m := x 2
    let h := x 5*x 3
    let k := (1-x 5)*x 3
    let d := x 4*x 3
    let r := Real.sqrt (1-a^2-h^2)
    let u := Real.sqrt (1-(b+d)^2-(m-k)^2)
    let v := Real.sqrt (1-(b-d)^2-(m+k)^2)
    (b^2-d^2-m^2+k^2+u*v)*33554432 ≤ (qTop large:ℝ) ∧
    (-a*(b+d)+h*(m-k)+r*u)*33554432 ≤ (qTop large:ℝ) ∧
    (-a*(b-d)-h*(m+k)+r*v)*33554432 ≤ (qTop large:ℝ) := by
  cases large <;> simp only [Feasible,cap,capsA,capsB,Bounds,Bool.false_eq_true,ite_true,ite_false] at hf <;>
    obtain ⟨⟨_,_,_,_,_,_,_,_,_,a,b,c⟩,_⟩ := hf <;>
    norm_num [qTop] <;> exact ⟨by linarith only [a],by linarith only [b],by linarith only [c]⟩

theorem R.Has.low {a : R} {t : ℝ} {n : Int} (h : a.Has t)
    (u : t*33554432 ≤ (n:ℝ)) : a.lo ≤ n := by exact_mod_cast h.1.trans u

theorem edgeBound {c : Fin 6 → R} {e : Enclosure} {x : Params} {large : Bool}
    (cx : ∀ i, (c i).Has (x i)) (he : e.valid x) (hf : Feasible (cap large) x)
    (hr : 0 ≤ e.r2.lo) (hu : 0 ≤ e.u2.lo) (hv : 0 ≤ e.v2.lo) :
    fail4 c e large = false := by
  obtain ⟨h,k,d,rr,uu,vv⟩ := he
  have r := rr.sqrt hr
  have u := uu.sqrt hu
  have v := vv.sqrt hv
  obtain ⟨yq,pq,nq⟩ := leQ hf
  have a := (cx 0).neg
  have b := cx 1
  have m := cx 2
  have y := ((((b.square.sub d.square).sub m.square).add k.square).add (u.mul v)).low yq
  have p := (((a.mul (b.add d)).add (h.mul (m.sub k))).add (r.mul u)).low pq
  have n := (((a.mul (b.sub d)).sub (h.mul (m.add k))).add (r.mul v)).low nq
  unfold fail4
  exact decide_eq_false (fun h => h.elim (not_lt.mpr y)
    (fun t => t.elim (not_lt.mpr p) (not_lt.mpr n)))

theorem edge_closed {l u : Grid} {large : Bool}
    (ok : fail4 (cell l u) (narrow l u large) large = true) :
    Closed large l u := by
  intro x hx
  apply geometric
  intro hf
  have pf : 0 ≤ rFloor large := by cases large <;> decide
  have pg : 0 ≤ zFloor large := by cases large <;> decide
  have he := (project_ok hx).trim (large := large) hf
  have bad := edgeBound (cell_ok hx) he (large := large) hf
    (pf.trans (le_max_right _ _)) (pg.trans (le_max_right _ _)) (pg.trans (le_max_right _ _))
  exact Bool.noConfusion (ok.symm.trans bad)
end Sphere.M714Work
