import SphereWork.M714.Tight

namespace Sphere.M714Work
open Sphere.Tasks
set_option maxHeartbeats 1200000

def radialCut (c : Fin 6 → R) (large : Bool) : Fin 6 → R :=
  let e := clip c large
  let a := (c 0).restrict (roof e.h (rFloor large))
  let Y := (c 1).sub e.d
  let m := (c 2).restrict (roof Y (zFloor large)-e.k.lo)
  ![a,c 1,m,c 3,c 4,c 5]

theorem radialCut_ok {c : Fin 6 → R} {x : Params} {large : Bool}
    (cx : ∀ i, (c i).Has (x i)) (hf : Feasible (cap large) x) :
    ∀ i, (radialCut c large i).Has (x i) := by
  obtain ⟨h,k,d,r,_,v⟩ := (clip_ok cx hf).trim hf
  have ar := r.1
  have av := v.1
  simp only [Enclosure.trim,R.raise,Int.cast_max] at ar av
  have a := (cx 0).restrict (roof_sound h ((le_max_right _ _).trans ar))
  change (clip c large).k.Has _ at k
  change (clip c large).d.Has _ at d
  have y := (cx 1).sub d
  have t := roof_sound (x := x 2 + (1-x 5)*x 3) (n := zFloor large) y
    (by linarith only [(le_max_right _ _).trans av])
  have m := (cx 2).restrict (n := roof ((c 1).sub (clip c large).d) (zFloor large)-(clip c large).k.lo)
    (by rw [Int.cast_sub];linarith only [t,k.1])
  intro i
  fin_cases i
  · exact a
  · exact cx 1
  · exact m
  · exact cx 3
  · exact cx 4
  · exact cx 5

def refineBox (c : Fin 6 → R) (large : Bool) : Fin 6 → R :=
  contract (radialCut (contract c large) large) large

theorem refineBox_ok {c : Fin 6 → R} {x : Params} {large : Bool}
    (cx : ∀ i, (c i).Has (x i)) (hf : Feasible (cap large) x)
    (p : 0 ≤ x 3) (q : 0 ≤ x 4) :
    ∀ i, (refineBox c large i).Has (x i) :=
  contract_ok (radialCut_ok (contract_ok cx hf p q) hf) hf p q

def strong (l u : Grid) (large : Bool) : Bool :=
  let c := refineBox (cell l u) large
  decide (0 ≤ l 3 ∧ 0 ≤ l 4) &&
    (decide (∃ i, (c i).hi < (c i).lo) ||
      fails c ((clip c large).trim large) large)

theorem strong_closed {l u : Grid} {large : Bool} (bal : M711)
    (ok : strong l u large = true) : Closed large l u := by
  intro x hx
  by_cases hf : Feasible (cap large) x
  · unfold strong at ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨p,q⟩ := of_decide_eq_true a
    have cx := refineBox_ok (cell_ok hx) hf ((cell_ok hx 3).nonneg p) ((cell_ok hx 4).nonneg q)
    rcases Bool.or_eq_true_iff.mp b with e|e
    · obtain ⟨i,h⟩ := of_decide_eq_true e
      exact False.elim ((not_lt.mpr (cx i).ordered) h)
    · exact fails_sound bal cx hf (clip_ok cx hf) e
  · exact geometric hf
end Sphere.M714Work
