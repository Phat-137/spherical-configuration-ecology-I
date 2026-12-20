import SphereWork.M714.Interval
import SphereWork.M714.Combine

namespace Sphere.M714Work
open Sphere.Tasks
set_option maxHeartbeats 300000

def cell (l u : Grid) (i : Fin 6) : R := ⟨l i,u i⟩
def one : R := ⟨R.S,R.S⟩
def two : R := ⟨2*R.S,2*R.S⟩

theorem cell_ok {l u : Grid} {x : Params} (hx : x ∈ domain l u) (i : Fin 6) :
    (cell l u i).Has (x i) :=
  by
    have h : (l i:ℝ) / 33554432 ≤ x i := hx.1 i
    have k : x i ≤ (u i:ℝ) / 33554432 := hx.2 i
    rw [div_le_iff₀ (by norm_num)] at h
    rw [le_div_iff₀ (by norm_num)] at k
    exact ⟨h,k⟩

theorem one_ok : one.Has 1 := by norm_num [one,R.Has,R.S]
theorem two_ok : two.Has 2 := by norm_num [two,R.Has,R.S]

structure Enclosure where
  h : R
  k : R
  d : R
  r2 : R
  u2 : R
  v2 : R

def project (l u : Grid) : Enclosure :=
  let c := cell l u
  let h := (c 5).mul (c 3)
  let k := (one.sub (c 5)).mul (c 3)
  let d := (c 4).mul (c 3)
  ⟨h,k,d,(one.sub (c 0).square).sub h.square,
    (one.sub ((c 1).add d).square).sub ((c 2).sub k).square,
    (one.sub ((c 1).sub d).square).sub ((c 2).add k).square⟩

def Enclosure.valid (e : Enclosure) (x : Params) : Prop :=
  let h := x 5*x 3
  let k := (1-x 5)*x 3
  let d := x 4*x 3
  e.h.Has h ∧ e.k.Has k ∧ e.d.Has d ∧
  e.r2.Has (1-(x 0)^2-h^2) ∧
  e.u2.Has (1-(x 1+d)^2-(x 2-k)^2) ∧
  e.v2.Has (1-(x 1-d)^2-(x 2+k)^2)

theorem project_ok {l u : Grid} {x : Params} (hx : x ∈ domain l u) :
    (project l u).valid x := by
  have c := cell_ok hx
  have h := (c 5).mul (c 3)
  have k := (one_ok.sub (c 5)).mul (c 3)
  have d := (c 4).mul (c 3)
  exact ⟨h,k,d,(one_ok.sub (c 0).square).sub h.square,
    (one_ok.sub ((c 1).add d).square).sub ((c 2).sub k).square,
    (one_ok.sub ((c 1).sub d).square).sub ((c 2).add k).square⟩

def rFloor (large : Bool) : Int := if large then 8053063 else 11744051
def zFloor (large : Bool) : Int := if large then 9730785 else 11744051
def qTop (large : Bool) : Int := if large then 14092862 else 10066330
def cap (large : Bool) := if large then capsB else capsA

def R.raise (a : R) (n : Int) : R := ⟨max a.lo n,a.hi⟩
theorem R.Has.raise {a : R} {t : ℝ} {n : Int}
    (h : a.Has t) (p : (n:ℝ) ≤ t*33554432) : (a.raise n).Has t := by
  simp only [R.Has,R.raise,Int.cast_max] at *
  exact ⟨max_le h.1 p,h.2⟩

def Enclosure.trim (e : Enclosure) (large : Bool) : Enclosure :=
  {e with r2 := e.r2.raise (rFloor large), u2 := e.u2.raise (zFloor large), v2 := e.v2.raise (zFloor large)}

theorem Enclosure.valid.trim {e : Enclosure} {x : Params} {large : Bool}
    (he : e.valid x) (hf : Feasible (cap large) x) : (e.trim large).valid x := by
  obtain ⟨h,k,d,r,u,v⟩ := he
  refine ⟨h,k,d,r.raise (n := rFloor large) ?_,u.raise (n := zFloor large) ?_,v.raise (n := zFloor large) ?_⟩
  all_goals
    cases large <;> norm_num [Feasible,cap,capsA,capsB,Bounds,rFloor,zFloor] at hf ⊢ <;>
      obtain ⟨⟨_,_,_,_,_,_,hr,hu,hv,_⟩,_⟩ := hf <;> linarith only [hr,hu,hv]

def narrow (l u : Grid) (large : Bool) : Enclosure := (project l u).trim large

def heightFails (e : Enclosure) : Bool :=
  decide (e.r2.hi < e.r2.lo ∨ e.u2.hi < e.u2.lo ∨ e.v2.hi < e.v2.lo)

theorem height_sound {large : Bool} {l u : Grid} (ok : heightFails (narrow l u large) = true) :
    Closed large l u := by
  intro x hx
  apply geometric
  intro hf
  obtain ⟨_,_,_,r,u,v⟩ := (project_ok hx).trim (large := large) hf
  have ok := of_decide_eq_true ok
  exact ok.elim (not_lt.mpr r.ordered) (fun a => a.elim (not_lt.mpr u.ordered) (not_lt.mpr v.ordered))

end Sphere.M714Work
