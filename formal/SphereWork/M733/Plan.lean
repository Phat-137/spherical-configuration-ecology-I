import SphereWork.M733.Signs
noncomputable section
namespace Sphere.M733Proof.Mid
open Sphere.Proofs.M732Work
structure Plan where
  cutoff : ℕ
  a : Fin 10 → Span
  c : Fin 5 → Charge
  g : ℚ
  s : Fin 5 → ℚ
def Plan.w (u : Plan) (i : Fin 5) := (u.c i).r^u.cutoff*(u.c i).u
def Plan.bill (u : Plan) := u.w 0+u.w 1+2*u.w 2+4*u.w 3+4*u.w 4
def Plan.paid (u : Plan) := 0 ≤ u.g ∧ u.bill ≤ 4*u.g
lemma Plan.pay {u : Plan} (h : u.paid) (z : Trial) :
    let w := fun i => (u.w i:ℝ)*z.totalSize^2
    w 0+w 1+2*w 2+4*w 3+4*w 4 ≤ 4*(3*u.g*z.norm2) := by
  have g : 0 ≤ (u.g:ℝ) := by exact_mod_cast h.1
  have p : (u.bill:ℝ) ≤ 4*u.g := by exact_mod_cast h.2
  have k := (mul_le_mul_of_nonneg_right p (sq_nonneg z.totalSize)).trans
    (mul_le_mul_of_nonneg_left z.size_le (by positivity))
  unfold bill at k
  push_cast at k
  dsimp
  linarith only [k]
namespace Input
variable (a : Input) (u : Plan)
def line0 := (margin a.l0 a.w0R (u.s 0)).plus (penalty u.g)
def line1 := margin a.l1 a.w1R (u.s 1)
def line2 := margin a.l2 nilForm (u.s 2)
def line3 := margin a.l3 a.w3R (u.s 3)
def line4 := margin a.l4 a.w4R (u.s 4)
def Loan (btm : ℚ) (x : Coord) (z : Trial) (i : Fin 10) (l d b e : QForm) :=
  Both x z l d ∨ ((u.a i).h+(u.a i).y ≤ btm ∧ Cross x z l d b e)
structure Checks (x : Coord) (z : Trial) : Prop where
  fee : u.paid
  t0 : (u.a 0).sufficient u.cutoff (u.s 0)
  f0 : (u.c 0).Check (u.a 5) (u.a 0) a.l5 nilForm
  t1 : (u.a 1).sufficient u.cutoff (u.s 1)
  f1 : (u.c 1).Check (u.a 6) (u.a 0) a.l6 nilForm
  t2 : (u.a 2).sufficient u.cutoff (u.s 2)
  f2 : (u.c 2).Check (u.a 7) (u.a 0) a.l7 nilForm
  t3 : (u.a 3).sufficient u.cutoff (u.s 3)
  f3 : (u.c 3).Check (u.a 8) (u.a 0) a.l8 a.d8
  t4 : (u.a 4).sufficient u.cutoff (u.s 4)
  f4 : (u.c 4).Check (u.a 9) (u.a 0) a.l9 a.d9
  p0 : Both x z (a.line0 u) a.d0
  p3 : Both x z (a.line3 u) a.d3
  p4 : Both x z (a.line4 u) a.d4
  chosen : ∃ v : ℚ, ∃ b e : QForm, 0 < v ∧
    ((v ≤ (u.a 0).l ∧ b = a.line0 u ∧ e = a.d0) ∨
     (v ≤ (u.a 3).l ∧ b = a.line3 u ∧ e = a.d3) ∨
     (v ≤ (u.a 4).l ∧ b = a.line4 u ∧ e = a.d4)) ∧
    Loan u v x z 1 (a.line1 u) a.d1 b e ∧ Loan u v x z 2 (a.line2 u) nilForm b e
  first : Positive a.H1 x z
  small : ∀ k : ℕ, k+2 < u.cutoff → Positive (a.finiteRow u.a k) x z
lemma Loan.get {x : Coord} {z : Trial} {i : Fin 10} {l d b e : QForm} {v : ℚ}
    {r j : ℝ} {p : Pulse} (loan : Loan u v x z i l d b e) (ok : (u.a i).Bound p)
    (f : Faces x z l d r) (a' : Faces x z b e j) (hx : ∀ i, |x i| ≤ 1) :
    0 ≤ r ∨ (0 ≤ r+j/2 ∧ p.v+|p.w| ≤ v) := by
  rcases loan with m|⟨k,g⟩
  · exact Or.inl (f.pos m).le
  · exact Or.inr ⟨f.borrow a' hx g,(add_le_add ok.hi ok.width).trans (by exact_mod_cast k)⟩
end Input
end Sphere.M733Proof.Mid
