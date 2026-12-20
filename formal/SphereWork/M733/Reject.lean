import SphereWork.M733.PulseBounds
namespace Sphere.M733Proof.Mid
open Sphere.Tasks Sphere.Proofs.M732Work
open scoped RealInnerProductSpace
def Low (a b : QJet) : Bool := decide (a.hi + max b.hi (-b.lo) ≤ 32/25)
lemma Low.sound {a b : QJet} {x : Coord} {t : ℝ} {p : Pulse}
    (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (ha : a.Fits x p.v) (hb : b.Fits x (t*p.w))
    (ok : Low a b = true) : p.v+p.w ≤ 1.28 ∧ p.v-p.w ≤ 1.28 := by
  have e : a.hi + max b.hi (-b.lo) ≤ 32/25 := of_decide_eq_true ok
  have l : (a.hi:ℝ)+b.hi ≤ 32/25 := by
    have v := Rat.cast_le (K := ℝ) |>.mpr ((add_le_add_right (le_max_left b.hi (-b.lo)) a.hi).trans e)
    push_cast at v
    exact v
  have r : (a.hi:ℝ)+ -(b.lo:ℝ) ≤ 32/25 := by
    have v := Rat.cast_le (K := ℝ) |>.mpr ((add_le_add_right (le_max_right b.hi (-b.lo)) a.hi).trans e)
    push_cast at v
    exact v
  have j := hb.hi_le hx
  have k := hb.lo_le hx
  rcases ht with rfl|rfl <;> constructor <;> linarith only [l,r,j,k,ha.hi_le hx]
lemma Trial.Link.small {t : Trial} {i j : Fin 8} {p : Pulse} {s : Bool}
    (h : t.Link i j p s) (e : p.v+p.w ≤ 1.28 ∧ p.v-p.w ≤ 1.28) :
    ⟪t.cloud i,t.cloud j⟫ ≤ 0.280 := by
  have a := h.arg
  split at a <;> linarith [e.1,e.2]
namespace Input
def low (a : Input) := Low a.v0 a.w0 &&
    Low a.v1 a.w1 &&
    Low a.v2 a.w2 &&
    Low a.v3 a.w3 &&
    Low a.v4 a.w4 &&
    Low a.v5 a.w5 &&
    Low a.v6 a.w6 &&
    Low a.v7 a.w7 &&
    Low a.v8 a.w8 &&
    Low a.v9 a.w9
set_option maxHeartbeats 1800000 in
lemma low_sound {a : Input} {x : Coord} {p : Pose} {t : ℝ} (hx : ∀ i, |x i| ≤ 1)
    (ht : t=1 ∨ t= -1) (f : a.Fits x p t) (ok : a.low = true) :
    maxDot p.cloud ≤ 0.280 := by
  simp only [low,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩ := ok
  let z : Trial := ⟨p,0,0,0⟩
  have e0 := Low.sound (p := z.p0) hx ht (a.v0_ok hx ht f 0 0 0) (a.w0_ok hx ht f 0 0 0) h0
  have e1 := Low.sound (p := z.p1) hx ht (a.v1_ok hx ht f 0 0 0) (a.w1_ok hx ht f 0 0 0) h1
  have e2 := Low.sound (p := z.p2) hx ht (a.v2_ok hx ht f 0 0 0) (a.w2_ok hx ht f 0 0 0) h2
  have e3 := Low.sound (p := z.p3) hx ht (a.v3_ok hx ht f 0 0 0) (a.w3_ok hx ht f 0 0 0) h3
  have e4 := Low.sound (p := z.p4) hx ht (a.v4_ok hx ht f 0 0 0) (a.w4_ok hx ht f 0 0 0) h4
  have e5 := Low.sound (p := z.p5) hx ht (a.v5_ok hx ht f 0 0 0) (a.w5_ok hx ht f 0 0 0) h5
  have e6 := Low.sound (p := z.p6) hx ht (a.v6_ok hx ht f 0 0 0) (a.w6_ok hx ht f 0 0 0) h6
  have e7 := Low.sound (p := z.p7) hx ht (a.v7_ok hx ht f 0 0 0) (a.w7_ok hx ht f 0 0 0) h7
  have e8 := Low.sound (p := z.p8) hx ht (a.v8_ok hx ht f 0 0 0) (a.w8_ok hx ht f 0 0 0) h8
  have e9 := Low.sound (p := z.p9) hx ht (a.v9_ok hx ht f 0 0 0) (a.w9_ok hx ht f 0 0 0) h9
  apply csSup_le
  · exact ⟨_,0,1,by decide,rfl⟩
  rintro _ ⟨i,j,hij,rfl⟩
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact z.edge01.small e5
  · exact z.edge02.small e0
  · exact z.edge03.small e0
  · exact z.edge04.small e3
  · exact z.edge05.small e3
  · exact z.edge06.small e8
  · exact z.edge07.small e8
  · exact z.edge12.small e0
  · exact z.edge13.small e0
  · exact z.edge14.small e8
  · exact z.edge15.small e8
  · exact z.edge16.small e3
  · exact z.edge17.small e3
  · exact z.edge23.small e6
  · exact z.edge24.small e4
  · exact z.edge25.small e9
  · exact z.edge26.small e4
  · exact z.edge27.small e9
  · exact z.edge34.small e9
  · exact z.edge35.small e4
  · exact z.edge36.small e9
  · exact z.edge37.small e4
  · exact z.edge45.small e1
  · exact z.edge46.small e2
  · exact z.edge47.small e7
  · exact z.edge56.small e7
  · exact z.edge57.small e2
  · exact z.edge67.small e1
end Input
end Sphere.M733Proof.Mid
