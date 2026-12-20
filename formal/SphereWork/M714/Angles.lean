import SphereWork.M714.Centre
namespace Sphere.M714Work
open Sphere.Tasks Variation
set_option maxHeartbeats 1600000

def bothTilts (c : Fin 6 → R) (e : Enclosure) : Bool :=
  let a := c 0
  let b := c 1
  let m := c 2
  let G := c 4
  let L := c 5
  let t := (m.mul L).sub (a.mul G)
  let dr := e.r2.sqrt.mul (delta c (mean c e))
  let w := (L.mul b).sub (a.mul (one.sub L))
  decide (0 ≤ w.lo ∧ 0 ≤ (t.add dr).lo ∧ 0 ≤ (t.sub dr).lo)

theorem tilts_ok {c : Fin 6 → R} {e : Enclosure} {x : Params} {r u v : ℝ}
    (d : Data c e x r u v) (p : 0 < (rough e).lo) (pm : 0 < (mean c e).lo)
    (ok : bothTilts c e = true) (hx : 0 ≤ x 3) :
    x 0*((1-x 5)*x 3) ≤ x 5*x 3*x 1 ∧
    -x 0*(x 1-x 4*x 3)-x 5*x 3*(x 2+(1-x 5)*x 3)+r*v ≤
      -x 0*(x 1+x 4*x 3)+x 5*x 3*(x 2-(1-x 5)*x 3)+r*u ∧
    -x 0*(x 1-x 4*x 3)-x 5*x 3*(x 2+(1-x 5)*x 3)-r*v ≤
      -x 0*(x 1+x 4*x 3)+x 5*x 3*(x 2-(1-x 5)*x 3)-r*u := by
  let D := 2*(x 2*(1-x 5)-x 1*x 4)/(2*((u+v)/2))
  have ee : x 3*D = (u-v)/2 := (height_identities d.up d.vp d.usq d.vsq).1
  have hD : (delta c (mean c e)).Has D := delta_ok d.cx d.hb pm (d.mean_ok p)
  have t := ((d.cx 2).mul (d.cx 5)).sub ((d.cx 0).mul (d.cx 4))
  have w := ((d.cx 5).mul (d.cx 1)).sub ((d.cx 0).mul (one_ok.sub (d.cx 5)))
  unfold bothTilts at ok
  obtain ⟨ow,op,on⟩ := of_decide_eq_true ok
  have a := mul_nonneg hx (w.nonneg ow)
  have b := mul_nonneg hx ((t.add (d.rr.mul hD)).nonneg op)
  have z := mul_nonneg hx ((t.sub (d.rr.mul hD)).nonneg on)
  exact ⟨by linarith only [a],by linarith only [b,congrArg (fun t => r*t) ee],
    by linarith only [z,congrArg (fun t => r*t) ee]⟩

def checkAngle (l u : Grid) (large : Bool) : Bool :=
  let c := refineBox (cell l u) large
  let e := (clip c large).trim large
  decide (0 ≤ l 3 ∧ 0 ≤ l 4 ∧ 0 < (rough e).lo ∧ 0 < (mean c e).lo) &&
    bothTilts c e

theorem angle_closed {l u : Grid} {large : Bool} (bal : M711)
    (ok : checkAngle l u large = true) : Closed large l u := by
  intro x hx
  by_cases hf : Feasible (cap large) x
  · unfold checkAngle at ok
    obtain ⟨h,ok⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a,b,p,m⟩ := of_decide_eq_true h
    have px := (cell_ok hx 3).nonneg a
    have cx := refineBox_ok (cell_ok hx) hf px ((cell_ok hx 4).nonneg b)
    have ord := tilts_ok (data_of cx hf) p m ok px
    clear cx hf hx px
    intro f A B M h k d _ eq hF hr hd hk hH _ _ _ _
    subst x
    simp only [show (![A,B,M,h+k,d/(h+k),h/(h+k)] : Params) 0 = A from rfl,
      show (![A,B,M,h+k,d/(h+k),h/(h+k)] : Params) 1 = B from rfl,
      show (![A,B,M,h+k,d/(h+k),h/(h+k)] : Params) 2 = M from rfl,
      show (![A,B,M,h+k,d/(h+k),h/(h+k)] : Params) 3 = h+k from rfl,
      show (![A,B,M,h+k,d/(h+k),h/(h+k)] : Params) 4 = d/(h+k) from rfl,
      show (![A,B,M,h+k,d/(h+k),h/(h+k)] : Params) 5 = h/(h+k) from rfl,
      sub_mul (1:ℝ) (h/(h+k)) (h+k),one_mul,div_mul_cancel₀ _ hH.ne',add_sub_cancel_left] at ord
    apply torque bal hF hr hd hk hH ord.1
    · simp only [chart713,Frame.Pm,Frame.Pp,neg_sq,show -M-k = -(M+k) by ring]
      exact ord.2.1
    · simp only [chart713,Frame.Nm,Frame.Np,neg_sq,show -M-k = -(M+k) by ring]
      exact ord.2.2
  · exact geometric hf
end Sphere.M714Work
