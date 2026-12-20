import SphereWork.M715.Redundant
namespace Sphere.M715

def emptyRadii (p : Box36) (large : Bool) :=
  let a := p 0
  let b := p 1
  let m := p 2
  let K := R.one.sub (p 4)
  let k := K.mul (p 3)
  let d := (p 4).mul (p 3)
  let h := ((R.two.mul (p 5)).mul K).mul (p 3)
  let r := (R.one.sub a.square).sub h.square
  let u := (R.one.sub (b.add d).square).sub (m.sub k).square
  let v := (R.one.sub (b.sub d).square).sub (m.add k).square
  decide (r.hi < (if large then 240 else 350)*R.S/1000 ∨
    min u.hi v.hi < (if large then 290 else 350)*R.S/1000)

theorem emptyRadii_sound {p : Box36} {large : Bool} {x : Params} (hp : holds p x)
    (ok : emptyRadii p large = true) : ¬viable large x := by
  intro hv
  simp only [emptyRadii,decide_eq_true_eq] at ok
  obtain ⟨mr,mu,mv⟩ := min2 hv
  have K := R.one_ok.sub (hp 4)
  have hk := K.mul (hp 3)
  have hd := (hp 4).mul (hp 3)
  have hh := ((R.two_ok.mul (hp 5)).mul K).mul (hp 3)
  rw [mul_assoc (2*x 5) (1-x 4) (x 3)] at hh
  have hr := ((R.one_ok.sub (hp 0).square).sub hh.square)
  have hu := ((R.one_ok.sub ((hp 1).add hd).square).sub ((hp 2).sub hk).square)
  have hz := ((R.one_ok.sub ((hp 1).sub hd).square).sub ((hp 2).add hk).square)
  rcases ok with h|h
  · have j := (liftMin_ok hr mr).ordered
    simp only [liftMin,max_le_iff] at j
    exact h.not_ge j.2
  have u := (liftMin_ok hu mu).ordered
  have v := (liftMin_ok hz mv).ordered
  simp only [liftMin,max_le_iff] at u v
  exact h.not_ge (le_min u.2 v.2)

def pruneOK (p : Box36) (large : Bool) :=
  let b := tighten p large
  check (fun i => (p i).lo) (fun i => (p i).hi) 1 large ||
  check (fun i => (b i).lo) (fun i => (b i).hi) 1 large ||
  emptyRadii b large || redundant b large || sideOK b large || pcOK b || angleOK b

theorem prune_sound (old : Sphere.Tasks.M404) {p : Box36} {large : Bool} {x : Params}
    (hp : holds p x) (hr : x ∈ rootSet large) (hv : viable large x)
    (ok : pruneOK p large = true) : LeafDirection x := by
  have ht := tighten_ok hp hv hr
  simp only [pruneOK,Bool.or_eq_true] at ok
  rcases ok with (((((a|b)|c)|d)|e)|f)|g
  · exact (check_sound a (by intro i; rw [mul_comm]; exact hp i) hv).elim
  · exact (check_sound b (by intro i; rw [mul_comm]; exact ht i) hv).elim
  · exact (emptyRadii_sound ht c hv).elim
  · exact (redundant_sound ht d hv).elim
  · exact (side_sound ht e hv).elim
  · exact pc_sound old hv hr ht f
  · exact angle_sound old hv hr ht g

end Sphere.M715
