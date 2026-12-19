import SphereWork.M715.Interval
import SphereWork.M715.Angular

namespace Sphere.M715

namespace R

def rootPos (r : R) := r.pos.sqrt

theorem Has.rootPos {r : R} {x : ℝ} (h : r.Has x) :
    r.rootPos.Has (Real.sqrt x) := by
  have ht := h.pos.sqrt (le_max_left _ _)
  rcases le_total 0 x with hn|hn
  · rwa [max_eq_right hn] at ht
  · rw [max_eq_left hn, Real.sqrt_zero] at ht
    rwa [Real.sqrt_eq_zero_of_nonpos hn]

def one : R := ⟨S,S⟩
def two : R := ⟨2*S,2*S⟩
def quarter : R := ⟨S/4,S/4⟩

theorem one_ok : one.Has 1 := by norm_num [Has,one,S]
theorem two_ok : two.Has 2 := by norm_num [Has,two,S]
theorem quarter_ok : quarter.Has (1/4) := by norm_num [Has,quarter,S]

theorem Has.le {a b : R} {x y : ℝ} (ha : a.Has x) (hb : b.Has y)
    (h : a.hi ≤ b.lo) : x ≤ y := by
  have h' : (a.hi : ℝ) ≤ b.lo := by exact_mod_cast h
  linarith only [ha.2,hb.1,h']

theorem Has.npos {a : R} {x : ℝ} (ha : a.Has x)
    (h : a.hi ≤ 0) : x ≤ 0 := by
  have h' : (a.hi : ℝ) ≤ 0 := by exact_mod_cast h
  linarith only [ha.2,h']

theorem Has.nonneg {a : R} {x : ℝ} (ha : a.Has x)
    (h : 0 ≤ a.lo) : 0 ≤ x := by
  have h' : 0 ≤ (a.lo : ℝ) := by exact_mod_cast h
  linarith only [ha.1,h']

theorem Has.strict {a : R} {x : ℝ} (ha : a.Has x)
    (h : 0 < a.lo) : 0 < x := by
  have h' : 0 < (a.lo : ℝ) := by exact_mod_cast h
  linarith only [ha.1,h']

end R

abbrev Box36 := Fin 6 → R
def holds (p : Box36) (x : Params) : Prop := ∀ i, (p i).Has (x i)

structure Side where
  P : R
  M : R
  Z : R
  gap : R
  base : R
  center : R

def sides (p : Box36) : Side :=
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
  let P := (((a.neg.mul X).add (h.mul (m.sub k))).add (r.mul u))
  let M := (((a.neg.mul Y).sub (h.mul (m.add k))).add (r.mul v))
  let Z := (((b.square.sub d.square).sub m.square).add k.square).add (u.mul v)
  let center := (m.mul ((R.two.mul w).mul K)).sub (a.mul L)
  let gap := a.sub ((R.two.mul w).mul (b.add R.quarter))
  let base := ((a.sub (a.mul b)).sub (h.mul k)).add (H.mul center)
  ⟨P,M,Z,gap,base,center⟩

structure Contains (v : Side) (a b m H L w : ℝ) : Prop where
  P : v.P.Has (centerP a b m (2*w*((1-L)*H)) ((1-L)*H) (L*H) +
    spanP a b m (2*w*((1-L)*H)) ((1-L)*H) (L*H))
  M : v.M.Has (centerM a b m (2*w*((1-L)*H)) ((1-L)*H) (L*H) +
    spanM a b m (2*w*((1-L)*H)) ((1-L)*H) (L*H))
  Z : v.Z.Has (b^2-(L*H)^2-m^2+((1-L)*H)^2+
    Real.sqrt (1-(b+L*H)^2-(m-(1-L)*H)^2)*Real.sqrt (1-(b-L*H)^2-(m+(1-L)*H)^2))
  gap : v.gap.Has (a-2*w*(b+1/4))
  base : v.base.Has (a-a*b-(2*w*((1-L)*H))*((1-L)*H)+H*(m*(2*w*(1-L))-a*L))
  center : v.center.Has (m*(2*w*(1-L))-a*L)

theorem sides_ok {p : Box36} {x : Params} (hp : holds p x) :
    Contains (sides p) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  have K := R.one_ok.sub (hp 4)
  have k := K.mul (hp 3)
  have d := (hp 4).mul (hp 3)
  have h := (R.two_ok.mul (hp 5)).mul k
  have X := (hp 1).add d
  have Y := (hp 1).sub d
  have r := ((R.one_ok.sub (hp 0).square).sub h.square).rootPos
  have u := ((R.one_ok.sub X.square).sub ((hp 2).sub k).square).rootPos
  have v := ((R.one_ok.sub Y.square).sub ((hp 2).add k).square).rootPos
  have c := ((hp 2).mul ((R.two_ok.mul (hp 5)).mul K)).sub ((hp 0).mul (hp 4))
  refine ⟨?_,?_,?_,?_,?_,c⟩
  · unfold spanP F
    rw [neg_sq]
    exact (((hp 0).neg.mul X).add (h.mul ((hp 2).sub k))).add (r.mul u)
  · unfold spanM F
    rw [neg_sq,show -(x 2)-(1-x 4)*x 3 = -(x 2+(1-x 4)*x 3) by ring,neg_sq]
    exact (((hp 0).neg.mul Y).sub (h.mul ((hp 2).add k))).add (r.mul v)
  · exact ((((hp 1).square.sub d.square).sub (hp 2).square).add k.square).add (u.mul v)
  · exact (hp 0).sub ((R.two_ok.mul (hp 5)).mul ((hp 1).add R.quarter_ok))
  · exact (((hp 0).sub ((hp 0).mul (hp 1))).sub (h.mul k)).add ((hp 3).mul c)

def angleOK (p : Box36) : Bool :=
  let q := sides p
  decide (q.P.hi ≤ q.M.lo ∧ q.center.hi ≤ 0 ∧ 0 < q.gap.lo ∧ 0 ≤ q.base.lo)

theorem angle_sound (old : Sphere.Tasks.M404) {x : Params} {large : Bool} {p : Box36}
    (hv : viable large x) (hr : x ∈ rootSet large) (hp : holds p x)
    (ok : angleOK p = true) : LeafDirection x := by
  simp only [angleOK,decide_eq_true_eq] at ok
  have v := sides_ok hp
  exact from_angles old hv hr (v.P.le v.M ok.1) (v.center.npos ok.2.1)
    (v.gap.strict ok.2.2.1) (v.base.nonneg ok.2.2.2)

end Sphere.M715

