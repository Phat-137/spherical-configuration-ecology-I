import SphereWork.M714.Mean
namespace Sphere.M714Work
open Sphere.Tasks
set_option maxHeartbeats 1600000

def slopePlus (c : Fin 6 → R) (e : Enclosure) : R :=
  let a := c 0
  let b := c 1
  let m := c 2
  let G := c 4
  let L := c 5
  let r := e.r2.sqrt
  let ell := mean c e
  let ratio := r.div ell
  let t := ((m.mul L).sub (a.mul G)).add (r.mul (delta c ell))
  let y := (m.sub (G.mul (a.add (b.mul ratio)))).add
    ((m.mul (one.sub L)).mul (ratio.sub one))
  t.cut y

def crossPlus (c : Fin 6 → R) (e : Enclosure) : R :=
  let p := (((c 0).neg.mul (c 1)).sub (e.h.mul e.k)).add (e.r2.sqrt.mul (mean c e))
  p.add ((c 3).mul (slopePlus c e))

theorem plus_ok {c : Fin 6 → R} {e : Enclosure} {x : Params} {r u v : ℝ}
    (d : Data c e x r u v) (p : 0 < (rough e).lo) (pm : 0 < (mean c e).lo) :
    (crossPlus c e).Has
      (-(x 0)*(x 1+x 4*x 3)+x 5*x 3*(x 2-(1-x 5)*x 3)+r*u) := by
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
  have t := ((m.mul L).sub (a.mul G)).add (d.rr.mul hD)
  have y := (m.sub (G.mul (a.add (b.mul ratio)))).add
    ((m.mul (one_ok.sub L)).mul (ratio.sub one_ok))
  have e₁ : x 2 - x 4 * (x 0 + x 1*(r/ell)) + x 2*(1-x 5)*(r/ell-1) =
      x 2*x 5-x 0*x 4+r*D := by
    unfold D
    field_simp
    ring
  rw [e₁] at y
  have slope : (slopePlus c e).Has (x 2*x 5-x 0*x 4+r*D) := t.cut y
  have base := ((a.neg.mul b).sub (d.he.1.mul d.he.2.1)).add (d.rr.mul ht)
  have result := base.add ((d.cx 3).mul slope)
  have e₂ : -x 0*x 1-x 5*x 3*((1-x 5)*x 3)+r*((u+v)/2)+x 3*(x 2*x 5-x 0*x 4+r*D) =
      -(x 0)*(x 1+x 4*x 3)+x 5*x 3*(x 2-(1-x 5)*x 3)+r*u := by
    linear_combination r*ee
  rw [e₂] at result
  exact result

def check6 (l u : Grid) (large : Bool) : Bool :=
  let c := refineBox (cell l u) large
  let e := (clip c large).trim large
  decide (0 ≤ l 3 ∧ 0 ≤ l 4 ∧ 0 < (rough e).lo ∧
    0 < (mean c e).lo ∧ qTop large < (crossPlus c e).lo)

theorem check6_closed {l u : Grid} {large : Bool}
    (ok : check6 l u large = true) : Closed large l u := by
  intro x hx
  apply geometric
  intro hf
  unfold check6 at ok
  obtain ⟨a,b,p,m,q⟩ := of_decide_eq_true ok
  have cx := refineBox_ok (cell_ok hx) (large := large) hf ((cell_ok hx 3).nonneg a) ((cell_ok hx 4).nonneg b)
  exact (not_lt.mpr ((plus_ok (data_of cx (large := large) hf) p m).low
    (leQ (large := large) hf).2.1)) q

end Sphere.M714Work
