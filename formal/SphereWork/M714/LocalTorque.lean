import SphereWork.M714.LocalEdges
namespace Sphere.M714Work
open Sphere.Tasks Variation
set_option maxHeartbeats 1200000

def fail5 (c : Fin 6 → R) (e : Enclosure) : Bool :=
  let b := one.sub (c 5)
  let y := e.u2.sqrt.add e.v2.sqrt
  let r := e.r2.sqrt
  let a := ((c 2).mul (c 5)).sub ((c 0).mul (c 4))
  let t := ((c 2).mul b).sub ((c 1).mul (c 4))
  let d := (two.mul r).mul t
  let w := ((c 5).mul (c 1)).sub ((c 0).mul b)
  decide (0 ≤ w.lo ∧ 0 ≤ t.lo ∧ d.hi ≤ (a.mul y).lo)

theorem R.Has.nonneg {a : R} {x : ℝ} (h : a.Has x) (p : 0 ≤ a.lo) : 0 ≤ x := by
  have t : (0:ℝ) ≤ (a.lo:ℝ) := by exact_mod_cast p
  linarith only [t,h.1]

theorem R.Has.order {a b : R} {x y : ℝ} (h : a.Has x) (g : b.Has y)
    (p : a.hi ≤ b.lo) : x ≤ y := by
  have t : (a.hi:ℝ) ≤ (b.lo:ℝ) := by exact_mod_cast p
  linarith only [t,h.2,g.1]

theorem turn_project {c : Fin 6 → R} {e : Enclosure} {x : Params}
    (cx : ∀ i, (c i).Has (x i)) (he : e.valid x)
    (hr : 0 ≤ e.r2.lo) (hu : 0 ≤ e.u2.lo) (hv : 0 ≤ e.v2.lo)
    (ok : fail5 c e = true) : turnLeaf x := by
  obtain ⟨_,_,_,rr,uu,vv⟩ := he
  have r := rr.sqrt hr
  have u := uu.sqrt hu
  have v := vv.sqrt hv
  have b := one_ok.sub (cx 5)
  have a := ((cx 2).mul (cx 5)).sub ((cx 0).mul (cx 4))
  have t := ((cx 2).mul b).sub ((cx 1).mul (cx 4))
  have w := ((cx 5).mul (cx 1)).sub ((cx 0).mul b)
  unfold fail5 at ok
  obtain ⟨p,q,z⟩ := of_decide_eq_true ok
  refine ⟨sub_nonneg.mp (w.nonneg p),sub_nonneg.mp (t.nonneg q),?_⟩
  have ord := ((two_ok.mul r).mul t).order (a.mul (u.add v)) z
  dsimp only [chart713]
  rw [neg_sq,show -x 2-(1-x 5)*x 3 = -(x 2+(1-x 5)*x 3) by ring,neg_sq,
    mul_comm (x 5) (x 2)]
  exact ord

theorem torque_closed {l u : Grid} {large : Bool} (bal : M711)
    (ok : fail5 (cell l u) (narrow l u large) = true) :
    Closed large l u := by
  intro x hx
  by_cases hf : Feasible (cap large) x
  · have pf : 0 ≤ rFloor large := by cases large <;> decide
    have pg : 0 ≤ zFloor large := by cases large <;> decide
    have he := (project_ok hx).trim (large := large) hf
    exact turnLeaf_sound bal (turn_project (cell_ok hx) he
      (pf.trans (le_max_right _ _)) (pg.trans (le_max_right _ _)) (pg.trans (le_max_right _ _)) ok)
  · exact geometric hf
end Sphere.M714Work
