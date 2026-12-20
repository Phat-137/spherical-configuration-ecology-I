import SphereWork.M715.Slot
namespace Sphere.M715
open Sphere.Tasks

structure Four where
  nn : Option Payload
  np : Option Payload
  pn : Option Payload
  pp : Option Payload

def Four.get (s : Four) (sp sy : Bool) : Option Payload :=
  if sp then (if sy then s.pp else s.pn) else (if sy then s.np else s.nn)

def Four.test (s : Four) (p : Box36) (large : Bool) :=
  let c := initial p large
  let δ := deltaI p c
  decide (0 < (R.two.mul c.ell).lo ∧ safeTerms c ∧
    ∀ sp sy, slot (s.get sp sy) c (p 3) (p 4) (p 5) δ sp sy = true)

set_option maxHeartbeats 2400000 in
theorem Four.sound (old : M404) {s : Four} {large : Bool} {p : Box36} {x : Params}
    (hp : holds p x) (hv : viable large x) (ok : s.test p large = true) : LeafDirection x := by
  intro ha
  simp only [test,decide_eq_true_eq] at ok
  let a := x 0
  let b := x 1
  let m := x 2
  let H := x 3
  let R := x 4
  let w := x 5
  let A := 2*w*(1-R)
  let k := (1-R)*H
  let d := R*H
  let r := F a (A*H)
  let u := F (b+d) (m-k)
  let v := F (b-d) (m+k)
  let δ := 2*(m*(1-R)-b*R)/(2*((u+v)/2))
  have hc := initial_ok hp hv ok.1
  dsimp only at hc
  rw [← mul_assoc (2*x 5) (1-x 4) (x 3)] at hc
  obtain ⟨_,pu,pv⟩ := radii_ok hv
  have su : u^2=1-(b+d)^2-(m-k)^2 := Real.sq_sqrt pu.le
  have sv : v^2=1-(b-d)^2-(m+k)^2 := Real.sq_sqrt pv.le
  have uu : 0 < u := Real.sqrt_pos.mpr pu
  have vv : 0 < v := Real.sqrt_pos.mpr pv
  have eq : H*δ=(u-v)/2 := by
    unfold δ
    rw [show 2*((u+v)/2) = u+v by ring,← mul_div_assoc,div_eq_iff (add_pos uu vv).ne']
    unfold k d at su sv
    linarith only [su,sv]
  have es : 2*(m*(1-R)-b*R)=2*((u+v)/2)*δ := (mul_div_cancel₀ _ (by positivity)).symm
  have C := Sphere.M715.R.two_ok.mul (((hp 2).mul (Sphere.M715.R.one_ok.sub (hp 4))).sub ((hp 1).mul (hp 4)))
  have hd := C.div (Sphere.M715.R.two_ok.mul hc.he) ok.1
  obtain ⟨sp,sy,ps,ys⟩ := signs (m*A-a*R+r*δ) (2*(m*(1-R)-b*R))
  obtain ⟨f,hf,B,L,z,dk,e,hg⟩ := slot_sound hc (hp 3) (hp 4) (hp 5) hd hv.1 ok.2.1
    uu vv es eq ps ys (ok.2.2 sp sy)
  have h : Enclosed f x B L z dk e sp sy := by
    constructor <;> rw [packetEq _ _ _ _ _ _ _ _ ha.2.1 (radii_ok hv)]
    · exact hg.1
    · exact hg.2
  have h0 := Witness.sound (B:=B) (L:=L) (z:=z) (dk:=dk) (e:=e) (sp:=sp) (sy:=sy)
    ha (radii_ok hv) hf ⟨h.order,h.pairs⟩
  exact ordinary_leaf old hv (packetFor_sound x B (-x 3*L) z dk e sp sy ha.2.1 h0) ha

theorem ordinary_node (old : M404) {p : Box36} {large : Bool} (s : Four)
    (ok : s.test (tighten p large) large = true) : NodeOK large p :=
  fun _ hr hp hv => Four.sound old (tighten_ok hp hv hr) hv ok

end Sphere.M715
