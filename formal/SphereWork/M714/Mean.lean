import SphereWork.M714.Radial
import SphereWork.M714.Intersections
namespace Sphere.M714Work
open Sphere.Tasks
set_option maxHeartbeats 1200000

def rawC (c : Fin 6 → R) : R := two.mul (((c 2).mul (one.sub (c 5))).sub ((c 1).mul (c 4)))
def C (c : Fin 6 → R) : R :=
  let lower := two.mul ((one.sub (c 5)).mul ((c 2).sub (((c 1).mul ((c 0).add (c 1))).div (c 2))))
  if 0 < (c 2).lo ∧ 0 ≤ (c 1).lo then (rawC c).raise lower.lo else rawC c

def rough (e : Enclosure) := (e.u2.sqrt.add e.v2.sqrt).div two
def delta (c : Fin 6 → R) (ell : R) := (C c).div (two.mul ell)
def mean (c : Fin 6 → R) (e : Enclosure) : R :=
  let t := ((one.sub (c 1).square).sub e.d.square).sub (c 2).square
  let y := (t.sub e.k.square).sub ((c 3).mul (delta c (rough e))).square
  (rough e).cut (y.raise 0).sqrt

structure Data (c : Fin 6 → R) (e : Enclosure) (x : Params) (r u v : ℝ) : Prop where
  cx : ∀ i, (c i).Has (x i)
  hb : x 2*x 4 ≤ (x 0+x 1)*(1-x 5)
  he : e.valid x
  rr : e.r2.sqrt.Has r
  uu : e.u2.sqrt.Has u
  vv : e.v2.sqrt.Has v
  up : 0 < u
  vp : 0 < v
  usq : u^2 = 1-(x 1+x 4*x 3)^2-(x 2-(1-x 5)*x 3)^2
  vsq : v^2 = 1-(x 1-x 4*x 3)^2-(x 2+(1-x 5)*x 3)^2

variable {c : Fin 6 → R} {e : Enclosure} {x : Params} {r u v : ℝ}

theorem data_of {large : Bool} (cx : ∀ i, (c i).Has (x i)) (hf : Feasible (cap large) x) :
    Data c ((clip c large).trim large) x
      (Real.sqrt (1-(x 0)^2-(x 5*x 3)^2))
      (Real.sqrt (1-(x 1+x 4*x 3)^2-(x 2-(1-x 5)*x 3)^2))
      (Real.sqrt (1-(x 1-x 4*x 3)^2-(x 2+(1-x 5)*x 3)^2)) := by
  have he := (clip_ok cx hf).trim hf
  have r0 : 0 ≤ rFloor large := by cases large <;> decide
  have z0 : 0 < zFloor large := by cases large <;> decide
  obtain ⟨_,_,_,hr,hu,hv⟩ := he
  have pu : 0 < ((clip c large).trim large).u2.lo := z0.trans_le (le_max_right _ _)
  have pv : 0 < ((clip c large).trim large).v2.lo := z0.trans_le (le_max_right _ _)
  have aux {t : R} {y : ℝ} (pos : 0 < t.lo) (hy : t.Has y) : 0 < y := by
    have p : 0 < (t.lo:ℝ) := by exact_mod_cast pos
    linarith only [p,hy.1]
  exact ⟨cx,hf.2.2.1,(clip_ok cx hf).trim hf,hr.sqrt (r0.trans (le_max_right _ _)),hu.sqrt pu.le,hv.sqrt pv.le,
    Real.sqrt_pos_of_pos (aux pu hu),Real.sqrt_pos_of_pos (aux pv hv),
    Real.sq_sqrt (aux pu hu).le,Real.sq_sqrt (aux pv hv).le⟩

theorem C_ok (cx : ∀ i, (c i).Has (x i)) (hb : x 2*x 4 ≤ (x 0+x 1)*(1-x 5)) :
    (C c).Has (2*(x 2*(1-x 5)-x 1*x 4)) := by
  have hr : (rawC c).Has _ := two_ok.mul (((cx 2).mul (one_ok.sub (cx 5))).sub ((cx 1).mul (cx 4)))
  unfold C
  dsimp only
  split
  · next h =>
      have hm : 0 < x 2 := by
        have e : (0:ℝ) < ((c 2).lo:ℝ) := by exact_mod_cast h.1
        linarith only [e,(cx 2).1]
      have aux := two_ok.mul ((one_ok.sub (cx 5)).mul ((cx 2).sub
        (((cx 1).mul ((cx 0).add (cx 1))).div (cx 2) h.1)))
      apply hr.raise
      apply aux.1.trans
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      field_simp
      linarith only [mul_le_mul_of_nonneg_left hb ((cx 1).nonneg h.2)]
  · exact hr

theorem delta_ok {ell : R} (cx : ∀ i, (c i).Has (x i))
    (hb : x 2*x 4 ≤ (x 0+x 1)*(1-x 5)) (p : 0 < ell.lo) (h : ell.Has ((u+v)/2)) :
    (delta c ell).Has (2*(x 2*(1-x 5)-x 1*x 4)/(2*((u+v)/2))) := by
  have pe : 0 < (two.mul ell).lo := by
    simp [R.mul,two,R.S]
    have ord := h.ordered
    omega
  exact (C_ok cx hb).div
    (two_ok.mul h) pe

theorem Data.mean_ok (d : Data c e x r u v) (p : 0 < (rough e).lo) :
    (mean c e).Has ((u+v)/2) := by
  have h := (d.uu.add d.vv).div two_ok (by decide)
  have t := delta_ok d.cx d.hb p h
  obtain ⟨_,k,g,_⟩ := d.he
  have y := ((((one_ok.sub (d.cx 1).square).sub g.square).sub (d.cx 2).square).sub k.square).sub
    ((d.cx 3).mul t).square
  have eq := (height_identities d.up d.vp d.usq d.vsq).2.1
  rw [← eq] at y
  have aux {j : R} {s : ℝ} (h : j.Has (s^2)) : (j.raise 0).sqrt.Has (Real.sqrt (s^2)) :=
    (h.raise (n:=0) (by push_cast; positivity)).sqrt (le_max_right j.lo (0:Int))
  have yr := aux y
  rw [Real.sqrt_sq (by linarith only [d.up,d.vp])] at yr
  exact h.cut yr

end Sphere.M714Work
