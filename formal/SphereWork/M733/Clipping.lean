import SphereWork.M733.System
namespace Sphere.M733Proof.Mid
open Sphere.Proofs.M732Work
def Span.check (s : Span) (a b : QJet) : Bool :=
  decide (0 ≤ a.c ∧ 0 ≤ s.l ∧ (s.l ≤ a.lo ∨ s.l = 0) ∧ a.hi ≤ s.h ∧
    (b.mag ≤ s.y ∨ 137/100-s.l ≤ s.y))
lemma Span.clip {s : Span} {a b : QJet} {x : Coord} {t : ℝ} {z : Trial} {p : Pulse}
    {L D W : QForm} (h : s.check a b = true) (f : Component z x t p a b L D W)
    (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (bound : p.v+|p.w| ≤ 1.37) :
    s.Bound p ∧ 0 ≤ a.c := by
  unfold check at h
  obtain ⟨hc,hl,l,r,w⟩ := of_decide_eq_true h
  have left : (s.l:ℝ) ≤ p.v := by
    rcases l with g|g
    · exact (Rat.cast_le.mpr g).trans (f.vfit.lo_le hx)
    · rw [g,Rat.cast_zero]; exact f.sound.v0
  refine ⟨⟨f.sound,hl,left,(f.vfit.hi_le hx).trans (Rat.cast_le.mpr r),?_⟩,hc⟩
  rcases w with e|e
  · have k := (f.wfit.mag hx).trans (Rat.cast_le.mpr e)
    rcases ht with rfl|rfl <;> simpa using k
  · have g : (137:ℝ)/100-s.l ≤ s.y := by
      have k := Rat.cast_le (K := ℝ) |>.mpr e
      push_cast at k
      exact k
    linarith
lemma Narrow.pair {z : Trial} {p : Pulse} {i j k l : Fin 8} (n : Narrow z.toPose)
    (a : z.Link i j p true) (b : z.Link k l p false) (ij : i < j) (kl : k < l) :
    p.v+|p.w| ≤ 1.37 := by
  have f := a.arg
  have g := b.arg
  simp only [ite_true,Bool.false_eq_true,ite_false] at f g
  rw [add_comm,← le_sub_iff_add_le,abs_le]
  constructor <;> linarith only [f,g,n.cap i j ij,n.cap k l kl]
lemma Narrow.one {z : Trial} {p : Pulse} {i j : Fin 8} (n : Narrow z.toPose)
    (a : z.Link i j p true) (hw : p.w = 0) (ij : i < j) : p.v+|p.w| ≤ 1.37 := by
  have f := a.arg
  simp [hw] at f
  rw [hw,abs_zero]
  linarith only [f,n.cap i j ij]
namespace Input
def clipAll (a : Input) (s : Fin 10 → Span) :=
  (s 0).check a.v0 a.w0 &&
  (s 1).check a.v1 (a.z.scale 4) &&
  (s 2).check a.v2 a.w2 &&
  (s 3).check a.v3 a.w3 &&
  (s 4).check a.v4 a.w4 &&
  (s 5).check a.v5 a.w5 &&
  (s 6).check a.v6 a.w6 &&
  (s 7).check a.v7 a.w7 &&
  (s 8).check a.v8 a.w8 &&
  (s 9).check a.v9 a.w9
lemma Data.clipped {a : Input} {s : Fin 10 → Span} {x : Coord} {t : ℝ} {z : Trial}
    (d : Data a x z t) (n : Narrow z.toPose) (hc : Sphere.Configuration z.cloud)
    (hz : a.z.Fits x (t*(z.b*z.d+z.m*z.k)))
    (ok : a.clipAll s = true) : a.Valid s z := by
  simp only [clipAll,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨k0,k1⟩,k2⟩,k3⟩,k4⟩,k5⟩,k6⟩,k7⟩,k8⟩,k9⟩ := ok
  obtain ⟨h0,c0⟩ := Span.clip k0 (d.component0 hc) d.hx d.ht (n.pair z.edge02 z.edge12 (by decide) (by decide))
  have tight : Component z x t z.p1 a.v1 (a.z.scale 4) a.l1 a.d1 a.w1R := by
    have e := d.component1 hc
    refine { e with wfit := ?_ }
    have w := hz.scale 4
    rw [show t*z.p1.w = ((4:ℚ):ℝ)*(t*(z.b*z.d+z.m*z.k)) by simp [Trial.p1,Trial.P]; ring]
    exact w
  obtain ⟨h1,c1⟩ := Span.clip k1 tight d.hx d.ht (n.pair z.edge67 z.edge45 (by decide) (by decide))
  obtain ⟨h2,c2⟩ := Span.clip k2 (d.component2 hc) d.hx d.ht (n.one z.edge46 rfl (by decide))
  obtain ⟨h3,c3⟩ := Span.clip k3 (d.component3 hc) d.hx d.ht (n.pair z.edge04 z.edge16 (by decide) (by decide))
  obtain ⟨h4,c4⟩ := Span.clip k4 (d.component4 hc) d.hx d.ht (n.pair z.edge24 z.edge26 (by decide) (by decide))
  obtain ⟨h5,c5⟩ := Span.clip k5 (d.component5 hc) d.hx d.ht (n.one z.edge01 rfl (by decide))
  obtain ⟨h6,c6⟩ := Span.clip k6 (d.component6 hc) d.hx d.ht (n.one z.edge23 rfl (by decide))
  obtain ⟨h7,c7⟩ := Span.clip k7 (d.component7 hc) d.hx d.ht (n.one z.edge47 rfl (by decide))
  obtain ⟨h8,c8⟩ := Span.clip k8 (d.component8 hc) d.hx d.ht (n.pair z.edge14 z.edge06 (by decide) (by decide))
  obtain ⟨h9,c9⟩ := Span.clip k9 (d.component9 hc) d.hx d.ht (n.pair z.edge25 z.edge27 (by decide) (by decide))
  exact ⟨h0,c0,h1,c1,h2,c2,h3,c3,h4,c4,h5,c5,h6,c6,h7,c7,h8,c8,h9,c9⟩
end Input
end Sphere.M733Proof.Mid
