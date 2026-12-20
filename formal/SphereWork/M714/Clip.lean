import SphereWork.M714.LocalTorque
namespace Sphere.M714Work
open Sphere.Tasks
set_option maxHeartbeats 850000

def maxH (large : Bool) : Int := if large then 5368710 else 8724153
def maxK (large : Bool) : Int := if large then 4026532 else 6710887
def maxM (large : Bool) : Int := if large then 28286387 else 27078427

def R.restrict (a : R) (n : Int) : R := ⟨a.lo,min a.hi n⟩
theorem R.Has.restrict {a : R} {x : ℝ} {n : Int} (h : a.Has x) (u : x*33554432 ≤ (n:ℝ)) :
    (a.restrict n).Has x := by
  simp only [R.Has,R.restrict,Int.cast_min] at *
  exact ⟨h.1,le_min h.2 u⟩

def rawClip (c : Fin 6 → R) (large : Bool) : Enclosure :=
  let h := ((c 5).mul (c 3)).restrict (maxH large)
  let k := ((one.sub (c 5)).mul (c 3)).restrict (min (maxK large) (maxM large-(c 2).lo))
  let d := ((c 4).mul (c 3)).restrict (min (maxK large) (qTop large-(c 1).lo))
  ⟨h,k,d,(one.sub (c 0).square).sub h.square,
    (one.sub ((c 1).add d).square).sub ((c 2).sub k).square,
    (one.sub ((c 1).sub d).square).sub ((c 2).add k).square⟩

theorem rawClip_ok {c : Fin 6 → R} {x : Params} {large : Bool}
    (cx : ∀ i, (c i).Has (x i)) (hf : Feasible (cap large) x) :
    (rawClip c large).valid x := by
  have hh : (x 5*x 3)*33554432 ≤ (maxH large:ℝ) ∧
      ((1-x 5)*x 3)*33554432 ≤ (min (maxK large) (maxM large-(c 2).lo):Int) ∧
      (x 4*x 3)*33554432 ≤ (min (maxK large) (qTop large-(c 1).lo):Int) := by
    have b := (cx 1).1
    have m := (cx 2).1
    cases large <;> simp only [Feasible,cap,capsA,capsB,Bounds,ite_true,ite_false,Bool.false_eq_true] at hf <;>
      obtain ⟨⟨h,k,d,q,_,w,_⟩,_⟩ := hf <;>
      norm_num [maxH,maxK,maxM,qTop,le_min_iff] <;>
      refine ⟨?_,⟨?_,?_⟩,?_,?_⟩ <;> linarith only [h,k,d,q,w,b,m]
  have h := ((cx 5).mul (cx 3)).restrict hh.1
  have k := ((one_ok.sub (cx 5)).mul (cx 3)).restrict hh.2.1
  have d := ((cx 4).mul (cx 3)).restrict hh.2.2
  exact ⟨h,k,d,(one_ok.sub (cx 0).square).sub h.square,
    (one_ok.sub ((cx 1).add d).square).sub ((cx 2).sub k).square,
    (one_ok.sub ((cx 1).sub d).square).sub ((cx 2).add k).square⟩

def roof (a : R) (floor : Int) : Int :=
  R.root (R.S-floor-a.square.lo)+1

theorem roof_sound {x y : ℝ} {a : R} {n : Int}
    (h : a.Has y) (p : (n:ℝ) ≤ (1-x^2-y^2)*33554432) : x*33554432 ≤ (roof a n:ℝ) := by
  let d : R := ⟨0, R.S-n-a.square.lo⟩
  have hx : d.Has (x^2) := by
    unfold d R.Has
    norm_num only [Int.cast_zero,Int.cast_sub,R.S,Int.cast_ofNat]
    exact ⟨by positivity, by linarith only [p,h.square.1]⟩
  have g := (hx.sqrt (by exact le_rfl)).2
  rw [Real.sqrt_sq_eq_abs] at g
  exact (mul_le_mul_of_nonneg_right (le_abs_self x) (by norm_num : (0:ℝ) ≤ 33554432)).trans g


def clip (c : Fin 6 → R) (large : Bool) : Enclosure :=
  let e := rawClip c large
  let d := e.d
  let h := e.h.restrict (roof (c 0) (rFloor large))
  let k := e.k.restrict (roof ((c 1).sub d) (zFloor large)-(c 2).lo)
  ⟨h,k,d,(one.sub (c 0).square).sub h.square,
    (one.sub ((c 1).add d).square).sub ((c 2).sub k).square,
    (one.sub ((c 1).sub d).square).sub ((c 2).add k).square⟩

theorem clip_ok {c : Fin 6 → R} {x : Params} {large : Bool}
    (cx : ∀ i, (c i).Has (x i)) (hf : Feasible (cap large) x) :
    (clip c large).valid x := by
  obtain ⟨h,k,d,r,_,v⟩ := (rawClip_ok cx hf).trim hf
  have ar := r.1
  have av := v.1
  simp only [Enclosure.trim,R.raise,Int.cast_max] at ar av
  change (rawClip c large).h.Has _ at h
  change (rawClip c large).k.Has _ at k
  change (rawClip c large).d.Has _ at d
  have h' := h.restrict (roof_sound (x := x 5*x 3) (n := rFloor large) (cx 0)
    (by linarith only [(le_max_right _ _).trans ar]))
  have t := roof_sound (x := x 2 + (1-x 5)*x 3) (n := zFloor large) ((cx 1).sub d)
    (by linarith only [(le_max_right _ _).trans av])
  have k' := k.restrict (n := roof ((c 1).sub (rawClip c large).d) (zFloor large)-(c 2).lo)
    (by rw [Int.cast_sub];linarith only [t,(cx 2).1])
  exact ⟨h',k',d,(one_ok.sub (cx 0).square).sub h'.square,
    (one_ok.sub ((cx 1).add d).square).sub ((cx 2).sub k').square,
    (one_ok.sub ((cx 1).sub d).square).sub ((cx 2).add k').square⟩

def fails (c : Fin 6 → R) (e : Enclosure) (large : Bool) : Bool :=
  decide (e.h.hi < e.h.lo ∨ e.k.hi < e.k.lo ∨ e.d.hi < e.d.lo) ||
  heightFails e || fail4 c e large || fail5 c e

theorem fails_sound {c : Fin 6 → R} {x : Params} {large : Bool} {e : Enclosure}
    (bal : M711) (cx : ∀ i, (c i).Has (x i)) (hf : Feasible (cap large) x)
    (he : e.valid x) (ok : fails c (e.trim large) large = true) :
    Good (cap large) x := by
  have pf : 0 ≤ rFloor large := by cases large <;> decide
  have pg : 0 ≤ zFloor large := by cases large <;> decide
  have hr : 0 ≤ (e.trim large).r2.lo := pf.trans (le_max_right _ _)
  have hu : 0 ≤ (e.trim large).u2.lo := pg.trans (le_max_right _ _)
  have hv : 0 ≤ (e.trim large).v2.lo := pg.trans (le_max_right _ _)
  have ht := he.trim hf
  simp only [fails,Bool.or_eq_true] at ok
  rcases ok with ((h|h)|h)|h
  · obtain ⟨a,b,d,_⟩ := ht
    exact False.elim ((of_decide_eq_true h).elim (not_lt.mpr a.ordered)
      (fun w => w.elim (not_lt.mpr b.ordered) (not_lt.mpr d.ordered)))
  · obtain ⟨_,_,_,a,b,d⟩ := ht
    exact False.elim ((of_decide_eq_true h).elim (not_lt.mpr a.ordered)
      (fun w => w.elim (not_lt.mpr b.ordered) (not_lt.mpr d.ordered)))
  · exact False.elim (Bool.noConfusion (h.symm.trans (edgeBound cx ht hf hr hu hv)))
  · exact turnLeaf_sound bal (turn_project cx ht hr hu hv h)

def checkClip (l u : Grid) (large : Bool) :=
  fails (cell l u) ((clip (cell l u) large).trim large) large

theorem clip_closed {l u : Grid} {large : Bool} (bal : M711)
    (ok : checkClip l u large = true) : Closed large l u := by
  intro x hx
  by_cases hf : Feasible (cap large) x
  · exact fails_sound bal (cell_ok hx) hf (clip_ok (cell_ok hx) hf) ok
  · exact geometric hf
end Sphere.M714Work
