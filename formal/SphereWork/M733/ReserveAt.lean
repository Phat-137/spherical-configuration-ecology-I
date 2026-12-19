import SphereWork.M733.Reserve
noncomputable section
namespace Sphere.M733Proof.Mid
open Sphere.Proofs.M732Work
structure SlopeAt (N : ℕ) (p : Pulse) (s : ℝ) : Prop where
  sound : p.Sound
  bound : ∃ q : Pulse, q.Sound ∧ 0 < q.v ∧ p.v ≤ q.v ∧ |p.w| ≤ |q.w| ∧ s*q.A N ≤ q.R N
lemma SlopeAt.floor {N : ℕ} {p : Pulse} {s cost : ℝ} (h : SlopeAt N p s) :
    Floor p N (credit p s cost + cost) := by
  obtain ⟨q,hq,hv,hu,hw,hr⟩ := h.bound
  exact ⟨q,s,h.sound,hq,hv,hu,hw,hr,by unfold credit; linarith⟩
lemma SlopeAt.free {N : ℕ} {p : Pulse} {s : ℝ} (h : SlopeAt N p s) :
    Floor p N (credit p s 0) := by simpa using h.floor (cost:=0)
lemma SlopeAt.borrow {N : ℕ} {p : Pulse} {s v r : ℝ} (h : SlopeAt N p s)
    (ok : 0 ≤ credit p s 0 ∨ (0 ≤ credit p s 0 + r/2 ∧ p.v+|p.w| ≤ v)) :
    Borrow p N v r := by
  obtain ⟨q,hq,hv,hu,hw,hr⟩ := h.bound
  unfold credit at ok
  rcases ok with e|⟨e,k⟩
  · exact Or.inl ⟨q,s,h.sound,hq,hv,hu,hw,hr,by linarith⟩
  · exact Or.inr ⟨⟨q,s,h.sound,hq,hv,hu,hw,hr,by linarith⟩,k⟩
structure ReserveAt (N : ℕ) (t : Trial) (s : Fin 5 → ℝ) (g : ℝ) (w : Fin 5 → ℝ) (v r : ℝ) : Prop where
  s0 : SlopeAt N t.p0 (s 0)
  g0 : Guard t.p5 t.p0 N (w 0)
  s1 : SlopeAt N t.p1 (s 1)
  g1 : Guard t.p6 t.p0 N (w 1)
  s2 : SlopeAt N t.p2 (s 2)
  g2 : Guard t.p7 t.p0 N (w 2)
  s3 : SlopeAt N t.p3 (s 3)
  g3 : Guard t.p8 t.p0 N (w 3)
  s4 : SlopeAt N t.p4 (s 4)
  g4 : Guard t.p9 t.p0 N (w 4)
  paid : w 0+w 1+2*w 2+4*w 3+4*w 4 ≤ 4*g
  hv : 0 < v
  hr : 0 < r
  dest : (v ≤ t.p0.v ∧ r ≤ credit t.p0 (s 0) g) ∨
    (v ≤ t.p3.v ∧ r ≤ credit t.p3 (s 3) 0) ∨ (v ≤ t.p4.v ∧ r ≤ credit t.p4 (s 4) 0)
  a : 0 ≤ credit t.p0 (s 0) g
  b : 0 ≤ credit t.p3 (s 3) 0
  c : 0 ≤ credit t.p4 (s 4) 0
  opt1 : 0 ≤ credit t.p1 (s 1) 0 ∨ (0 ≤ credit t.p1 (s 1) 0 + r/2 ∧ t.p1.v+|t.p1.w| ≤ v)
  opt2 : 0 ≤ credit t.p2 (s 2) 0 ∨ (0 ≤ credit t.p2 (s 2) 0 + r/2 ∧ t.p2.v+|t.p2.w| ≤ v)
lemma ReserveAt.tail {N : ℕ} {t : Trial} {s : Fin 5 → ℝ} {w : Fin 5 → ℝ} {g v r : ℝ}
    (h : ReserveAt N t s g w v r) : Nonempty (Tail t N) :=
  ⟨⟨v,r,g,_,_,_,_,_,_,_,_,h.hv,h.hr,h.s0.floor,h.s1.borrow h.opt1,h.s2.borrow h.opt2,
    h.s3.free,h.s4.free,h.g0,h.g1,h.g2,h.g3,h.g4,h.paid,h.a,h.b,h.c,h.dest⟩⟩
lemma Trial.testAt {N : ℕ} {t : Trial} {s : Fin 5 → ℝ} {w : Fin 5 → ℝ} {g v r : ℝ}
    (h : ReserveAt N t s g w v r) (first : 0 < t.eval t.H1)
    (orders : ∀ n : ℕ, 2 ≤ n → n < N → ∃ a, t.Precise n a ∧ 0 < t.eval (t.order a)) :
    Test t N := by
  refine ⟨t.H1_eval ▸ first,?_,h.tail⟩
  intro n lo hi
  obtain ⟨a,pr,e⟩ := orders n lo hi
  exact t.order_pos pr e
#print axioms Trial.testAt
end Sphere.M733Proof.Mid
