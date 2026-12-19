import SphereWork.M733.Orders
noncomputable section
namespace Sphere.M733Proof.Mid
open Sphere.Proofs.M732Work
structure Slope (p : Pulse) (s : ℝ) : Prop where
  sound : p.Sound
  bound : ∃ q : Pulse, q.Sound ∧ 0 < q.v ∧ p.v ≤ q.v ∧ |p.w| ≤ |q.w| ∧ s*q.A 23 ≤ q.R 23
def credit (p : Pulse) (s cost : ℝ) := p.L + s*p.w^2 - cost - |p.D|
lemma Slope.floor {p : Pulse} {s cost : ℝ} (h : Slope p s) :
    Floor p 23 (credit p s cost + cost) := by
  obtain ⟨q,hq,hv,hu,hw,hr⟩ := h.bound
  exact ⟨q,s,h.sound,hq,hv,hu,hw,hr,by unfold credit; linarith⟩
lemma Slope.free {p : Pulse} {s : ℝ} (h : Slope p s) :
    Floor p 23 (credit p s 0) := by simpa using h.floor (cost:=0)
lemma Slope.borrow {p : Pulse} {s v r : ℝ} (h : Slope p s)
    (ok : 0 ≤ credit p s 0 ∨ (0 ≤ credit p s 0 + r/2 ∧ p.v+|p.w| ≤ v)) :
    Borrow p 23 v r := by
  obtain ⟨q,hq,hv,hu,hw,hr⟩ := h.bound
  unfold credit at ok
  rcases ok with e|⟨e,k⟩
  · exact Or.inl ⟨q,s,h.sound,hq,hv,hu,hw,hr,by linarith⟩
  · exact Or.inr ⟨⟨q,s,h.sound,hq,hv,hu,hw,hr,by linarith⟩,k⟩
lemma credit_pos {p : Pulse} {s cost : ℝ}
    (h : 0 < p.L+s*p.w^2-cost+p.D) (g : 0 < p.L+s*p.w^2-cost-p.D) :
    0 < credit p s cost := by
  unfold credit
  rw [sub_pos,abs_lt]
  constructor <;> linarith
lemma credit_transfer {p q : Pulse} {s u cost : ℝ}
    (e : ∀ i ∈ ({-1,1} : Set ℝ), ∀ j ∈ ({-1,1} : Set ℝ),
      0 < p.L+s*p.w^2 + i*p.D + (q.L+u*q.w^2-cost+j*q.D)/2) :
    0 ≤ credit p s 0 + credit q u cost / 2 := by
  have negAbs (d : ℝ) : ∃ i ∈ ({-1,1} : Set ℝ), i*d = -|d| := by
    rcases le_total d 0 with h|h
    · exact ⟨1,by simp,by rw [abs_of_nonpos h];ring⟩
    · exact ⟨-1,by simp,by rw [abs_of_nonneg h];ring⟩
  obtain ⟨i,hi,ei⟩ := negAbs p.D
  obtain ⟨j,hj,ej⟩ := negAbs q.D
  specialize e i hi j hj
  unfold credit
  linarith
structure Reserve (t : Trial) (s : Fin 5 → ℝ) (g : ℝ) (w : Fin 5 → ℝ) (v r : ℝ) : Prop where
  s0 : Slope t.p0 (s 0)
  g0 : Guard t.p5 t.p0 23 (w 0)
  s1 : Slope t.p1 (s 1)
  g1 : Guard t.p6 t.p0 23 (w 1)
  s2 : Slope t.p2 (s 2)
  g2 : Guard t.p7 t.p0 23 (w 2)
  s3 : Slope t.p3 (s 3)
  g3 : Guard t.p8 t.p0 23 (w 3)
  s4 : Slope t.p4 (s 4)
  g4 : Guard t.p9 t.p0 23 (w 4)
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
lemma Reserve.tail {t : Trial} {s : Fin 5 → ℝ} {w : Fin 5 → ℝ} {g v r : ℝ}
    (h : Reserve t s g w v r) : Nonempty (Tail t 23) :=
  ⟨⟨v,r,g,_,_,_,_,_,_,_,_,h.hv,h.hr,h.s0.floor,h.s1.borrow h.opt1,h.s2.borrow h.opt2,
    h.s3.free,h.s4.free,h.g0,h.g1,h.g2,h.g3,h.g4,h.paid,h.a,h.b,h.c,h.dest⟩⟩
lemma Trial.test23 {t : Trial} {s : Fin 5 → ℝ} {w : Fin 5 → ℝ} {g v r : ℝ}
    (h : Reserve t s g w v r) (first : 0 < t.eval t.H1)
    (orders : ∀ n : ℕ, 2 ≤ n → n < 23 → ∃ a, t.Precise n a ∧ 0 < t.eval (t.order a)) :
    Test t 23 := by
  refine ⟨t.H1_eval ▸ first,?_,h.tail⟩
  intro n lo hi
  obtain ⟨a,pr,e⟩ := orders n lo hi
  exact t.order_pos pr e
#print axioms Trial.test23
end Sphere.M733Proof.Mid
