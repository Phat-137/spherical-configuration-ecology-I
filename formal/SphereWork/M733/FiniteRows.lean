import SphereWork.M733.Caps
namespace Sphere.M733Proof.Mid
open Sphere.Proofs.M732Work
def Span.mean (a : Span) (v : QJet) (k : ℕ) :=
  if k ≤ 6 then v.lowEven a.y k else a.even (k+2)
def Span.term (a : Span) (v : QJet) (l d w : QForm) (k : ℕ) :=
  ((l.times (a.mean v k)).plus (d.times (a.odd (k+2)))).plus
    (w.times (QJet.fixed (a.small (k+2))))
noncomputable def Span.value (a : Span) (p : Pulse) (n : ℕ) :=
  ((4/5:ℝ)^n*p.A n)*p.L + ((4/5:ℝ)^n*p.B n)*p.D + (a.small n:ℝ)*p.w^2
lemma Component.term {z : Trial} {x : Coord} {t : ℝ} {p : Pulse} {v w : QJet} {l d b : QForm}
    (h : Component z x t p v w l d b) (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1)
    {a : Span} (u : a.Bound p) (hc : 0 ≤ v.c) (k : ℕ) :
    Rep (a.term v l d b k) x z (a.value p (k+2)) := by
  have g : (a.mean v k).Fits x ((4/5:ℝ)^(k+2)*p.A (k+2)) := by
    unfold Span.mean
    split
    · exact h.vfit.lowEven hx h.sound hc u.width k
    · exact u.even x _
  refine Rep.eq (((h.lf.times g hx).plus (h.df.times (u.odd x (k+2) t ht) hx)).plus
    (h.wf.times (QJet.fixed_ok (a.small (k+2)) x) hx)) ?_
  unfold Span.value
  rcases ht with rfl|rfl <;> ring
namespace Input
def finiteRow (a : Input) (s : Fin 10 → Span) (k : ℕ) :=
  ((((((((((((s 0).term a.v0 a.l0 a.d0 a.w0R k).times (QJet.fixed 4)).plus
    (((s 1).term a.v1 a.l1 a.d1 a.w1R k).times (QJet.fixed 2))).plus
    (((s 2).term a.v2 a.l2 nilForm nilForm k).times (QJet.fixed 2))).plus
    (((s 3).term a.v3 a.l3 a.d3 a.w3R k).times (QJet.fixed 4))).plus
    (((s 4).term a.v4 a.l4 a.d4 a.w4R k).times (QJet.fixed 4))).plus
    (((s 5).term a.v5 a.l5 nilForm nilForm k).times (QJet.fixed 1))).plus
    (((s 6).term a.v6 a.l6 nilForm nilForm k).times (QJet.fixed 1))).plus
    (((s 7).term a.v7 a.l7 nilForm nilForm k).times (QJet.fixed 2))).plus
    (((s 8).term a.v8 a.l8 a.d8 a.w8R k).times (QJet.fixed 4))).plus
    (((s 9).term a.v9 a.l9 a.d9 a.w9R k).times (QJet.fixed 4)))
structure Valid (a : Input) (s : Fin 10 → Span) (z : Trial) : Prop where
  h0 : (s 0).Bound z.p0
  c0 : 0 ≤ a.v0.c
  h1 : (s 1).Bound z.p1
  c1 : 0 ≤ a.v1.c
  h2 : (s 2).Bound z.p2
  c2 : 0 ≤ a.v2.c
  h3 : (s 3).Bound z.p3
  c3 : 0 ≤ a.v3.c
  h4 : (s 4).Bound z.p4
  c4 : 0 ≤ a.v4.c
  h5 : (s 5).Bound z.p5
  c5 : 0 ≤ a.v5.c
  h6 : (s 6).Bound z.p6
  c6 : 0 ≤ a.v6.c
  h7 : (s 7).Bound z.p7
  c7 : 0 ≤ a.v7.c
  h8 : (s 8).Bound z.p8
  c8 : 0 ≤ a.v8.c
  h9 : (s 9).Bound z.p9
  c9 : 0 ≤ a.v9.c
def Positive (q : QForm) (x : Coord) (z : Trial) : Prop := ∀ w, q.Fits x w → 0 < z.eval w
set_option maxHeartbeats 2600000 in
lemma Data.finite_pos {a : Input} {x : Coord} {t : ℝ} {z : Trial} {s : Fin 10 → Span}
    (d : Data a x z t) (hc : Sphere.Configuration z.cloud) (u : a.Valid s z)
    (k : ℕ) (pos : Positive (a.finiteRow s k) x z) : 0 < z.moment (k+2) := by
  let e : Fin 10 → ℝ := ![(s 0).value z.p0 (k+2),(s 1).value z.p1 (k+2),(s 2).value z.p2 (k+2),(s 3).value z.p3 (k+2),(s 4).value z.p4 (k+2),(s 5).value z.p5 (k+2),(s 6).value z.p6 (k+2),(s 7).value z.p7 (k+2),(s 8).value z.p8 (k+2),(s 9).value z.p9 (k+2)]
  have h : Estimates z (k+2) e := by
    constructor
    · exact (u.h0.small (k+2)).lower
    · exact (u.h1.small (k+2)).lower
    · exact (u.h2.small (k+2)).lower
    · exact (u.h3.small (k+2)).lower
    · exact (u.h4.small (k+2)).lower
    · exact (u.h5.small (k+2)).lower
    · exact (u.h6.small (k+2)).lower
    · exact (u.h7.small (k+2)).lower
    · exact (u.h8.small (k+2)).lower
    · exact (u.h9.small (k+2)).lower
  have r0 := ((d.component0 hc).term d.hx d.ht u.h0 u.c0 k).times (QJet.fixed_ok 4 x) d.hx
  have r1 := ((d.component1 hc).term d.hx d.ht u.h1 u.c1 k).times (QJet.fixed_ok 2 x) d.hx
  have r2 := ((d.component2 hc).term d.hx d.ht u.h2 u.c2 k).times (QJet.fixed_ok 2 x) d.hx
  have r3 := ((d.component3 hc).term d.hx d.ht u.h3 u.c3 k).times (QJet.fixed_ok 4 x) d.hx
  have r4 := ((d.component4 hc).term d.hx d.ht u.h4 u.c4 k).times (QJet.fixed_ok 4 x) d.hx
  have r5 := ((d.component5 hc).term d.hx d.ht u.h5 u.c5 k).times (QJet.fixed_ok 1 x) d.hx
  have r6 := ((d.component6 hc).term d.hx d.ht u.h6 u.c6 k).times (QJet.fixed_ok 1 x) d.hx
  have r7 := ((d.component7 hc).term d.hx d.ht u.h7 u.c7 k).times (QJet.fixed_ok 2 x) d.hx
  have r8 := ((d.component8 hc).term d.hx d.ht u.h8 u.c8 k).times (QJet.fixed_ok 4 x) d.hx
  have r9 := ((d.component9 hc).term d.hx d.ht u.h9 u.c9 k).times (QJet.fixed_ok 4 x) d.hx
  obtain ⟨w,hw,eq⟩ := (((((((((r0.plus r1).plus r2).plus r3).plus r4).plus r5).plus r6).plus r7).plus r8).plus r9)
  have epos := pos w hw
  rw [eq] at epos
  simp only [Rat.cast_ofNat,Rat.cast_one,one_mul] at epos
  exact h.pos epos
#print axioms Data.finite_pos
end Input
end Sphere.M733Proof.Mid
