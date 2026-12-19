import SphereWork.M733.Plan
namespace Sphere.M733Proof.Mid.Input
open Sphere.Proofs.M732Work
set_option maxHeartbeats 1400000
lemma Data.passAt {x : Coord} {z : Trial} {a : Input} {u : Plan} {t : ℝ}
    (d : Data a x z t) (hc : Sphere.Configuration z.cloud) (cap : z.RateCap)
    (va : a.Valid u.a z) (c : a.Checks u x z) : Test z u.cutoff := by
  refine ⟨?_,?_,?_⟩
  · rw [← z.H1_eval]
    exact c.first _ (a.first_form d.hx d.ht d.f z.B z.C z.M)
  · intro n hn hi
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    exact d.finite_pos hc va k (c.small k (by omega))
  have h0 := (d.component0 hc).paidFace d.hx d.ht (u.s 0) u.g
  have h1 := (d.component1 hc).freeFace d.hx d.ht (u.s 1)
  have h2 := (d.component2 hc).freeFace d.hx d.ht (u.s 2)
  have h3 := (d.component3 hc).freeFace d.hx d.ht (u.s 3)
  have h4 := (d.component4 hc).freeFace d.hx d.ht (u.s 4)
  have p0 := h0.pos c.p0
  have p3 := h3.pos c.p3
  have p4 := h4.pos c.p4
  obtain ⟨v,b,e,hv,dest,opt1,opt2⟩ := c.chosen
  let g := 3*(u.g:ℝ)*z.norm2
  have pick : ∃ r, Faces x z b e r ∧ 0 < r ∧
      (((v:ℝ) ≤ z.p0.v ∧ r ≤ credit z.p0 (u.s 0) g) ∨
       ((v:ℝ) ≤ z.p3.v ∧ r ≤ credit z.p3 (u.s 3) 0) ∨
       ((v:ℝ) ≤ z.p4.v ∧ r ≤ credit z.p4 (u.s 4) 0)) := by
    rcases dest with ⟨k,rfl,rfl⟩|⟨k,rfl,rfl⟩|⟨k,rfl,rfl⟩
    · exact ⟨_,h0,p0,Or.inl ⟨(Rat.cast_le.mpr k).trans va.h0.lo,le_rfl⟩⟩
    · exact ⟨_,h3,p3,Or.inr (Or.inl ⟨(Rat.cast_le.mpr k).trans va.h3.lo,le_rfl⟩)⟩
    · exact ⟨_,h4,p4,Or.inr (Or.inr ⟨(Rat.cast_le.mpr k).trans va.h4.lo,le_rfl⟩)⟩
  obtain ⟨r,face,hr,choice⟩ := pick
  apply ReserveAt.tail (s := fun i => (u.s i:ℝ)) (w := fun i => (u.w i:ℝ)*z.totalSize^2)
    (g := g) (v := v) (r := r)
  exact ⟨
    va.h0.slope c.t0, Charge.sound u.cutoff c.f0 (d.component5 hc) va.h5 va.h0 d.hx d.ht cap,
    va.h1.slope c.t1, Charge.sound u.cutoff c.f1 (d.component6 hc) va.h6 va.h0 d.hx d.ht cap,
    va.h2.slope c.t2, Charge.sound u.cutoff c.f2 (d.component7 hc) va.h7 va.h0 d.hx d.ht cap,
    va.h3.slope c.t3, Charge.sound u.cutoff c.f3 (d.component8 hc) va.h8 va.h0 d.hx d.ht cap,
    va.h4.slope c.t4, Charge.sound u.cutoff c.f4 (d.component9 hc) va.h9 va.h0 d.hx d.ht cap,
    Plan.pay c.fee z, Rat.cast_pos.mpr hv, hr,choice,p0.le,p3.le,p4.le,
    Loan.get u opt1 va.h1 h1 face d.hx, Loan.get u opt2 va.h2 h2 face d.hx⟩
#print axioms Data.passAt
end Sphere.M733Proof.Mid.Input
