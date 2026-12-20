import SphereWork.M715.Geometry

namespace Sphere.M715

def sideOK (p : Box36) (large : Bool) :=
  let q := sides p
  decide ((if large then 42 else 30)*R.S < 100*max q.Z.lo (max q.P.lo q.M.lo))

theorem side_sound {p : Box36} {x : Params} {large : Bool}
    (hp : holds p x) (ok : sideOK p large = true) : ¬viable large x := by
  intro hv
  have v := sides_ok hp
  have hP := v.P.1
  have hM := v.M.1
  have hZ := v.Z.1
  unfold centerP spanP F at hP
  unfold centerM spanM F at hM
  rw [neg_sq] at hP
  rw [neg_sq,show -(x 2)-(1-x 4)*x 3 = -(x 2+(1-x 4)*x 3) by ring,neg_sq] at hM
  simp only [sideOK,decide_eq_true_eq] at ok
  have e : (if large then (42:ℝ) else 30)*68719476736 <
      100*max ((sides p).Z.lo:ℝ) (max ((sides p).P.lo:ℝ) ((sides p).M.lo:ℝ)) := by
    unfold R.S at ok
    exact_mod_cast ok
  cases large <;> simp only [viable,Bool.false_eq_true,ite_false,ite_true] at hv e <;>
    obtain ⟨_,⟨_,_,_,_,hz,hp',hm⟩,_⟩ := hv <;>
    apply e.not_ge <;> rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 100),
      mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 100)] <;>
    exact max_le (by linarith only [hz,hZ]) (max_le (by linarith only [hp',hP]) (by linarith only [hm,hM]))

def pcData (p : Box36) : R × R :=
  let a := p 0
  let b := p 1
  let m := p 2
  let H := p 3
  let L := p 4
  let w := p 5
  let K := R.one.sub L
  let k := K.mul H
  let d := L.mul H
  let h := (R.two.mul w).mul k
  let X := b.add d
  let Y := b.sub d
  let r := ((R.one.sub a.square).sub h.square).rootPos
  let u := ((R.one.sub X.square).sub (m.sub k).square).rootPos
  let v := ((R.one.sub Y.square).sub (m.add k).square).rootPos
  let C := R.two.mul ((m.mul K).sub (b.mul L))
  (u.add v, (sides p).center.add (r.mul (C.div (u.add v))))

def pcOK (p : Box36) : Bool :=
  let q := sides p
  decide (0 < (pcData p).1.lo ∧ (pcData p).2.hi ≤ 0 ∧ q.center.hi ≤ 0 ∧
    0 < q.gap.lo ∧ 0 ≤ q.base.lo)

theorem pc_sound (old : Sphere.Tasks.M404) {x : Params} {large : Bool} {p : Box36}
    (hv : viable large x) (hr : x ∈ rootSet large) (hp : holds p x)
    (ok : pcOK p = true) : LeafDirection x := by
  simp only [pcOK,decide_eq_true_eq] at ok
  have z := sides_ok hp
  intro hx
  refine from_angles old hv hr ?_ (z.center.npos ok.2.2.1)
    (z.gap.strict ok.2.2.2.1) (z.base.nonneg ok.2.2.2.2) hx
  apply ordered_sides (a:=x 0) (b:=x 1) (m:=x 2) (H:=x 3) (R:=x 4) (w:=x 5) hx.2.1
  · cases large <;> simp only [viable,Bool.false_eq_true,ite_false,ite_true] at hv <;>
      obtain ⟨_,hf,_⟩ := hv <;> linarith only [hf.2.2.1]
  · cases large <;> simp only [viable,Bool.false_eq_true,ite_false,ite_true] at hv <;>
      obtain ⟨_,hf,_⟩ := hv <;> linarith only [hf.2.2.2.1]
  have K := R.one_ok.sub (hp 4)
  have k := K.mul (hp 3)
  have d := (hp 4).mul (hp 3)
  have h := (R.two_ok.mul (hp 5)).mul k
  have X := (hp 1).add d
  have Y := (hp 1).sub d
  have r := ((R.one_ok.sub (hp 0).square).sub h.square).rootPos
  have u := ((R.one_ok.sub X.square).sub ((hp 2).sub k).square).rootPos
  have v := ((R.one_ok.sub Y.square).sub ((hp 2).add k).square).rootPos
  have C := R.two_ok.mul (((hp 2).mul K).sub ((hp 1).mul (hp 4)))
  dsimp only [F]
  rw [neg_sq,show -(x 2)-(1-x 4)*x 3 = -(x 2+(1-x 4)*x 3) by ring,neg_sq]
  exact (z.center.add (r.mul (C.div (u.add v) ok.1))).npos ok.2.1

end Sphere.M715
