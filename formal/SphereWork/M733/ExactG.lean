import SphereWork.M733.Prune

namespace Sphere.M733Proof.Mid.Input
open Sphere.Tasks Sphere.Proofs.M732Work

/-- force.cpp selects a single reason.  Codes 1–4 are the two signs of
y+x = c-b and y-x = a-b.  Code 21 is t[3]-w[3] > 0.37. -/
def exactG (a : Input) : ℕ → Bool
  | 1 => decide ((a.b.sub a.c).hi ≤ -(8/100))
  | 2 => decide (8/100 ≤ (a.b.sub a.c).lo)
  | 3 => decide ((a.b.sub a.baseA).hi ≤ -(8/100))
  | 4 => decide (8/100 ≤ (a.b.sub a.baseA).lo)
  | 21 => decide (137/100 < (a.v3.sub a.w3).lo)
  | _ => false

set_option maxHeartbeats 1000000 in
lemma exactG_sound {a : Input} {x : Coord} {p : Pose} {t : ℝ} {code : ℕ}
    (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (f : a.Fits x p t)
    (ok : a.exactG code = true) : Target p := by
  intro n
  have ec := QJet.inside (b:=8/100) hx (f.B.sub f.C) (by push_cast; linarith [n.c])
  have ea := QJet.inside (b:=8/100) hx (f.B.sub f.A) (by push_cast; linarith [n.a])
  let z : Trial := ⟨p,0,0,0⟩
  have cap : MaxLe z.cloud 0.370 := n.cap
  have e3 := high_false (p := z.p3) hx ht (a.v3_ok hx ht f 0 0 0)
    (a.w3_ok hx ht f 0 0 0) cap z.edge04 z.edge16 (by decide) (by decide)
  simp only [QJet.outside,high,decide_eq_false_iff_not] at ec ea e3
  unfold exactG at ok
  split at ok
  · exact (ec (.inr (of_decide_eq_true ok))).elim
  · exact (ec (.inl (of_decide_eq_true ok))).elim
  · exact (ea (.inr (of_decide_eq_true ok))).elim
  · exact (ea (.inl (of_decide_eq_true ok))).elim
  · exact (e3 (.inr (of_decide_eq_true ok))).elim
  · contradiction

#print axioms exactG_sound
end Sphere.M733Proof.Mid.Input
