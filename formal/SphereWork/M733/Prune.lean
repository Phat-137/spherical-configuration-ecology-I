import SphereWork.M733.Reject
import SphereWork.M733.Narrow
namespace Sphere.M733Proof.Mid
open Sphere.Tasks Sphere.Proofs.M732Work
open scoped RealInnerProductSpace
def QJet.outside (a : QJet) (b : ℚ) : Bool := decide (b ≤ a.lo ∨ a.hi ≤ -b)
lemma QJet.inside {a : QJet} {b : ℚ} {x : Coord} {v : ℝ} (hx : ∀ i, |x i| ≤ 1)
    (f : a.Fits x v) (h : |v| < (b:ℝ)) : a.outside b = false := by
  rw [outside,decide_eq_false_iff_not]
  rintro (e|e)
  · exact (abs_lt.mp h).2.not_ge ((Rat.cast_le.mpr e).trans (f.lo_le hx))
  · have k : (a.hi:ℝ) ≤ -(b:ℝ) := by rw [← Rat.cast_neg];exact Rat.cast_le.mpr e
    exact (abs_lt.mp h).1.not_ge ((f.hi_le hx).trans k)

def high (a b : QJet) := decide (137/100 < (a.add b).lo ∨ 137/100 < (a.sub b).lo)
lemma high_false {a b : QJet} {x : Coord} {t : ℝ} {z : Trial} {p : Pulse} {i j k l : Fin 8}
    (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (ha : a.Fits x p.v) (hb : b.Fits x (t*p.w))
    (cap : MaxLe z.cloud 0.370) (u : z.Link i j p true) (w : z.Link k l p false)
    (ij : i < j) (kl : k < l) : high a b = false := by
  have r := cap i j ij
  have s := cap k l kl
  have g := u.arg
  have h := w.arg
  simp at g h
  rw [high,decide_eq_false_iff_not]
  rintro (e|e)
  · have v := (Rat.cast_lt (K := ℝ)).mpr e
    push_cast at v
    have m := (ha.add hb).lo_le hx
    rcases ht with rfl|rfl <;> linarith only [r,s,g,h,v,m]
  · have v := (Rat.cast_lt (K := ℝ)).mpr e
    push_cast at v
    have m := (ha.sub hb).lo_le hx
    rcases ht with rfl|rfl <;> linarith only [r,s,g,h,v,m]
namespace Input
def reject (a : Input) := (a.b.sub a.c).outside (8/100) || (a.b.sub a.baseA).outside (8/100) ||
    a.d.outside (3/100) || high a.v0 a.w0 || high a.v1 a.w1 ||
    decide (137/100 < a.v2.lo) || high a.v3 a.w3 || high a.v4 a.w4 || a.low
set_option maxHeartbeats 1600000 in
lemma prune {a : Input} {x : Coord} {p : Pose} {t : ℝ} (hx : ∀ i, |x i| ≤ 1)
    (ht : t=1 ∨ t= -1) (f : a.Fits x p t) (ok : a.reject = true) : Target p := by
  intro n _ _ hmax
  let z : Trial := ⟨p,0,0,0⟩
  have cap : MaxLe z.cloud 0.370 := n.cap
  have ec := QJet.inside (b:=8/100) hx (f.B.sub f.C) (by push_cast; linarith [n.c])
  have ea := QJet.inside (b:=8/100) hx (f.B.sub f.A) (by push_cast; linarith [n.a])
  have ed := QJet.inside (b:=3/100) hx f.D (by push_cast; rcases ht with rfl|rfl <;> simp <;> linarith [n.d])
  have e0 := high_false (p := z.p0) hx ht (a.v0_ok hx ht f 0 0 0) (a.w0_ok hx ht f 0 0 0) cap z.edge02 z.edge12 (by decide) (by decide)
  have e1 := high_false (p := z.p1) hx ht (a.v1_ok hx ht f 0 0 0) (a.w1_ok hx ht f 0 0 0) cap z.edge67 z.edge45 (by decide) (by decide)

  have e3 := high_false (p := z.p3) hx ht (a.v3_ok hx ht f 0 0 0) (a.w3_ok hx ht f 0 0 0) cap z.edge04 z.edge16 (by decide) (by decide)
  have e4 := high_false (p := z.p4) hx ht (a.v4_ok hx ht f 0 0 0) (a.w4_ok hx ht f 0 0 0) cap z.edge24 z.edge26 (by decide) (by decide)
  have e2 : ¬137/100 < a.v2.lo := by
    intro e
    have u := (Rat.cast_lt (K := ℝ)).mpr e
    push_cast at u
    have v := (a.v2_ok hx ht f 0 0 0).lo_le hx
    simp only [Trial.p2] at v
    linarith only [u,v,p.cap2]
  simp only [reject,ec,ea,ed,e0,e1,e3,e4,decide_eq_false e2,Bool.false_or] at ok
  exact False.elim (hmax.not_ge (low_sound hx ht f ok))
#print axioms prune
end Input
end Sphere.M733Proof.Mid
