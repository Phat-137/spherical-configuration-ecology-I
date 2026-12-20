import SphereWork.M715.Select
namespace Sphere.M715
open Sphere.Tasks

structure Payload where
  speed : Speed
  x : Row
  y : Row
  p : Row
  z : Row
  w : Row
  n : Row
  direct : ℤ
  other : ℤ
  order : ℤ
  alt : ℤ

def Payload.make (f : Payload) (t : Terms R) (sp sy : Bool) : Witness :=
  ⟨orderBox t sp sy f.speed.isDiagonal,atBox t sp sy,f.x,f.y,f.p,f.z,f.w,f.n,f.direct,f.other,f.order,f.alt⟩

def slot (s : Option Payload) (c : Chart) (H R0 w δ : R) (sp sy : Bool) :=
  match s with
  | none => decide ((sg sp (codeP c R0 w δ)).hi < 0 ∨ (sg sy (codeC c R0)).hi < 0)
  | some f => f.speed.valid c H R0 w δ &&
    (f.make (f.speed.terms c H R0 w δ sy) sp sy).test

theorem signs (p y : ℝ) : ∃ sp sy, 0 ≤ signed sp p ∧ 0 ≤ signed sy y := by
  have one (a : ℝ) : ∃ sp, 0 ≤ signed sp a := by
    rcases le_total 0 a with h|h
    · exact ⟨true,h⟩
    exact ⟨false,neg_nonneg.mpr h⟩
  obtain ⟨sp,hp⟩ := one p
  obtain ⟨sy,hy⟩ := one y
  exact ⟨sp,sy,hp,hy⟩

theorem slot_sound {c : Chart} {I R1 W D : R} {a b m H R0 w δ r u v : ℝ}
    {sp sy : Bool} {s : Option Payload}
    (hc : c.Has a b m (2*w*(1-R0)*H) ((1-R0)*H) (R0*H) r u v)
    (hi : I.Has H) (hr : R1.Has R0) (hw : W.Has w) (hd : D.Has δ)
    (hxy : 0 < 2*m*R0-a*(2*w*(1-R0))-2*b*(1-R0)) (safe : safeTerms c)
    (pu : 0 < u) (pv : 0 < v) (hD : 2*(m*(1-R0)-b*R0)=2*((u+v)/2)*δ)
    (hq : H*δ=(u-v)/2)
    (hp : 0 ≤ signed sp (m*(2*w*(1-R0))-a*R0+r*δ))
    (hy : 0 ≤ signed sy (2*(m*(1-R0)-b*R0)))
    (ok : slot s c I R1 W D sp sy = true) :
    ∃ f : Witness, f.test = true ∧ ∃ B L z x e,
      let q := termsF a b m H R0 w r u v δ B L z x e
      f.ord.Has (realPack q sp sy) q.B0 q.B1 ∧ f.atK.Has (realPack q sp sy) := by
  have h2 : 0 ≤ signed sy (2*(2*(m*(1-R0)-b*R0))) := by
    cases sy <;> simp [signed] at hy ⊢ <;> linarith
  cases s with
  | none =>
    have y := of_decide_eq_true (p:=(sg sp (codeP c R1 W D)).hi < 0 ∨ (sg sy (codeC c R1)).hi < 0) ok
    have K := R.one_ok.sub hr
    have A := (R.two_ok.mul hw).mul K
    have pc := sg_ok (((hc.hm.mul A).sub (hc.ha.mul hr)).add (hc.hr.mul hd)) sp
    have C := sg_ok (R.two_ok.mul ((hc.hm.mul K).sub (hc.hb.mul hr))) sy
    rcases y with j|j
    · exact ((pc.neg.strict (by simpa [R.neg,codeP,codeC] using j)).not_ge (neg_nonpos.mpr hp)).elim
    · exact ((C.neg.strict (by simpa [R.neg,codeP,codeC] using j)).not_ge (neg_nonpos.mpr hy)).elim
  | some f =>
    change (f.speed.valid c I R1 W D && (f.make (f.speed.terms c I R1 W D sy) sp sy).test) = true at ok
    obtain ⟨y,j⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨B,L,z,x,e,h,hpos⟩ := Speed.sound f.speed hc hi hr hw hd hxy safe pu pv hD hq h2 y
    exact ⟨_,j,B,L,z,x,e,liftTerms (sp:=sp) (sy:=sy) (diag:=f.speed.isDiagonal) h hp h2 hpos⟩

end Sphere.M715
