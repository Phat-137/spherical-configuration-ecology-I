import SphereWork.M714.Centred
namespace Sphere.M714Work
open Sphere.Tasks
set_option maxHeartbeats 1800000

/-- Code 6, the endpoint F.x = 1 − 2 v², after intersection. -/
def checkFx (l u : Grid) (large : Bool) :=
  let c := refineBox (cell l u) large
  let e := (clip c large).trim large
  let t := centredT c e 4
  decide (0 ≤ l 3 ∧ 0 ≤ l 4 ∧ 0 < (rough e).lo ∧ 0 < (mean c e).lo ∧
    (t.hi < t.lo ∨ qTop large < t.lo))

theorem checkFx_closed {l u : Grid} {large : Bool}
    (ok : checkFx l u large = true) : Closed large l u := by
  intro x hx
  apply geometric
  intro hf
  simp only [checkFx,decide_eq_true_eq] at ok
  obtain ⟨a,b,p,m,q⟩ := ok
  have cx := refineBox_ok (cell_ok hx) (large := large) hf ((cell_ok hx 3).nonneg a) ((cell_ok hx 4).nonneg b)
  have dt := data_of cx (large := large) hf
  have pr : 0 ≤ 1-(x 0)^2-(x 5*x 3)^2 := by
    cases large <;> simp only [Feasible,cap,capsA,capsB,Bounds,Bool.false_eq_true,ite_true,ite_false] at hf <;>
      obtain ⟨⟨_,_,_,_,_,_,hh,_⟩,_⟩ := hf <;> linarith only [hh]
  have ht := centredT_ok dt p m (Real.sq_sqrt pr) 4
  rcases q with q | q
  · exact (not_lt.mpr ht.ordered) q
  · apply (not_lt.mpr (ht.low ?_)) q
    simp only [M715.Tvec,Matrix.cons_val_succ,Matrix.cons_val_zero]
    rw [dt.vsq]
    cases large <;> simp only [Feasible,cap,capsA,capsB,Bounds,Bool.false_eq_true,ite_true,ite_false] at hf <;>
      obtain ⟨⟨_,_,_,_,_,_,_,_,hh,_⟩,_⟩ := hf <;> norm_num [qTop] <;> linarith only [hh]

end Sphere.M714Work
