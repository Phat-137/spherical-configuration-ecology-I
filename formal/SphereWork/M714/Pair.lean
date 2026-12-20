import SphereWork.M714.NormI
import SphereWork.M715.Lower
namespace Sphere.M714Work.Moving
open Sphere.M715
set_option maxHeartbeats 1600000

structure Pair where
  p : Q
  c : Q
  i : Q
  j : Q

def Pair.Has (b : Pair) (H x y a d : ℝ) : Prop :=
  ∃ p c i j : ℝ, b.p.Has p ∧ b.c.Has c ∧ b.i.Has i ∧ b.j.Has j ∧
    x=p+H*c ∧ y=p-H*c ∧ a=H*i+j ∧ d=H*i-j

def Pair.bound (b : Pair) (h w : Q) : ℤ :=
  let low := b.p.sub (h.mul b.c)
  let high := b.p.add (h.mul b.c)
  let v := M715.R.two.mul ((b.i.mul (b.p.sub w)).add (b.j.mul b.c))
  let u := (h.mul b.i).add b.j
  let a := high.sub w
  let half := if 0 < a.lo ∧ 0 < h.hi then a.lo*u.lo/h.hi else 0
  if w.hi ≤ low.lo then v.lo else if high.hi ≤ w.lo then 0 else
    if low.hi ≤ w.lo then half else min half v.lo

def Pair.test (b : Pair) (h w : Q) :=
  pairOK b.p b.c b.i b.j h w (b.bound h w) ||
  decide (b.bound h w ≤ 0 ∧ (b.p.sub (h.mul b.c)).hi ≤ w.lo ∧ 0 ≤ ((h.mul b.i).add b.j).lo)
noncomputable def twin (x y a d w : ℝ) := a*max 0 (x-w)+d*max 0 (y-w)

theorem Pair.sound {b : Pair} {h z : Q} {H x y a d w : ℝ}
    (v : b.Has H x y a d) (he : h.Has H) (hw : z.Has w)
    (pos : 0 < H) (ok : b.test h z = true) :
    H*M715.decode (b.bound h z) ≤ twin x y a d w := by
  obtain ⟨p,c,i,j,hp,hc,hi,hj,rfl,rfl,rfl,rfl⟩ := v
  rcases Bool.or_eq_true_iff.mp ok with e|e
  · exact pairOK_sound hp hc hi hj he hw pos e
  · obtain ⟨q,r,s⟩ := of_decide_eq_true e
    have lo := (hp.sub (he.mul hc)).le hw r
    apply (mul_nonpos_of_nonneg_of_nonpos pos.le (nonpos_decode q)).trans
    unfold twin
    rw [max_eq_left (sub_nonpos.mpr lo),mul_zero,add_zero]
    exact mul_nonneg (((he.mul hi).add hj).nonneg s) (le_max_left _ _)

def Pair.flip (b : Pair) := Pair.mk b.p.neg b.c.neg b.i b.j

theorem Pair.Has.flip {b : Pair} {H x y a d : ℝ} (v : b.Has H x y a d) :
    b.flip.Has H (-x) (-y) a d := by
  obtain ⟨p,c,i,j,hp,hc,hi,hj,rfl,rfl,rfl,rfl⟩ := v
  exact ⟨-p,-c,i,j,hp.neg,hc.neg,hi,hj,by ring,by ring,rfl,rfl⟩

variable {h z hi lo a d : Q} {b : Pair} {H x y A D w : ℝ}

def pairLower (b : Pair) (h hi lo a d z : Q) (left right : Bool) : ℤ :=
  if left then (M715.R.two.mul (d.mul b.c.neg.pos)).lo
  else if right then (M715.R.two.mul (a.mul b.c.pos)).lo
  else if hi.hi ≤ z.lo ∧ lo.hi ≤ z.lo then 0
  else b.bound h z

def pairLegal (b : Pair) (h hi lo z : Q) (left right : Bool) : Bool :=
  left || right || decide (hi.hi ≤ z.lo ∧ lo.hi ≤ z.lo) || b.test h z

theorem pairLower_ok {left right : Bool}
    (hb : b.Has H x y A D) (he : h.Has H) (pos : 0 < H)
    (hx : hi.Has x) (hy : lo.Has y) (ha : a.Has A) (hd : d.Has D) (hw : z.Has w)
    (l : left = true → x = w) (r : right = true → y = w)
    (ok : pairLegal b h hi lo z left right = true) :
    H*M715.decode (pairLower b h hi lo a d z left right) ≤ twin x y A D w := by
  unfold pairLower
  split
  next hl =>
    obtain ⟨p,c,i,j,hp,hc,_,_,ex,ey,_⟩ := hb
    have t := lower_decode (M715.R.two_ok.mul (hd.mul hc.neg.pos)) le_rfl
    apply (mul_le_mul_of_nonneg_left t pos.le).trans
    unfold twin
    rw [← l hl,sub_self,max_self,mul_zero,zero_add,show y-x=H*2*(-c) by rw [ex,ey];ring,
      show ∀ s : ℝ, max 0 (H*2*s) = H*2*max 0 s by intro s; rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ H*2),mul_zero]]
    <;> try exact le_of_eq (by ring)
  next hl =>
    split
    next hr =>
      obtain ⟨p,c,i,j,hp,hc,_,_,ex,ey,_⟩ := hb
      have t := lower_decode (M715.R.two_ok.mul (ha.mul hc.pos)) le_rfl
      apply (mul_le_mul_of_nonneg_left t pos.le).trans
      unfold twin
      rw [← r hr,sub_self,max_self,mul_zero,add_zero,show x-y=H*2*c by rw [ex,ey];ring,
        show ∀ s : ℝ, max 0 (H*2*s) = H*2*max 0 s by intro s; rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ H*2),mul_zero]]
    <;> try exact le_of_eq (by ring)
    next hr =>
      split
      next hp =>
        unfold twin
        rw [max_eq_left (sub_nonpos.mpr (hx.le hw hp.1)), max_eq_left (sub_nonpos.mpr (hy.le hw hp.2))]
        simp [M715.decode]
      next hp =>
        simp only [pairLegal,Bool.or_eq_true,decide_eq_true_eq] at ok
        exact Pair.sound hb he hw pos (ok.resolve_left (by tauto))
end Sphere.M714Work.Moving
