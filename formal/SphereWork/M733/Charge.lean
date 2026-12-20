import SphereWork.M733.Budget
noncomputable section
namespace Sphere.M733Proof.Mid
open Sphere.Proofs.M732Work
structure Charge where
  j : ℚ
  r : ℚ
  u : ℚ
def Charge.Check (c : Charge) (a b : Span) (L D : QForm) :=
  0 ≤ c.r ∧ c.r ≤ 1 ∧ a.h+a.y ≤ c.r*b.l ∧
  (L.plus D).amp c.j ∧ (L.plus (D.times (QJet.fixed (-1)))).amp c.j ∧
  (L.plus D).cost c.j ≤ c.u ∧ (L.plus (D.times (QJet.fixed (-1)))).cost c.j ≤ c.u
lemma Charge.sound (N : ℕ) {z : Trial} {x : Coord} {t : ℝ} {p q : Pulse} {v w : QJet}
    {L D W : QForm} {c : Charge} {a b : Span} (h : c.Check a b L D)
    (f : Component z x t p v w L D W) (ha : a.Bound p) (hb : b.Bound q)
    (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (cap : z.RateCap) :
    Guard p q N (((c.r^N*c.u:ℚ):ℝ)*z.totalSize^2) := by
  obtain ⟨r0,r1,hi,j1,j2,u1,u2⟩ := h
  have hr : 0 ≤ (c.r:ℝ) := by exact_mod_cast r0
  refine ⟨c.r,ha.sound,hb.sound,hr,by exact_mod_cast r1,?_,?_⟩
  · exact (add_le_add ha.hi ha.width).trans ((show (a.h:ℝ)+a.y ≤ c.r*(b.l:ℝ) by exact_mod_cast hi).trans
      (mul_le_mul_of_nonneg_left hb.lo hr))
  have hn : (QJet.fixed (-1)).Fits x (-1) := by simpa using QJet.fixed_ok (-1) x
  have b1 := ((f.lf.plus f.df).bound hx cap j1).trans (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr u1) (sq_nonneg _))
  have b2 := ((f.lf.plus (f.df.times hn hx)).bound hx cap j2).trans (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr u2) (sq_nonneg _))
  rw [Rat.cast_mul,Rat.cast_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr _)
  have he : |t*p.D| = |p.D| := by rcases ht with rfl|rfl <;> simp
  rw [← he]
  rw [abs_le] at b1 b2
  cases le_total 0 p.L <;> cases le_total 0 (t*p.D) <;>
    (first | rw [abs_of_nonneg (show 0 ≤ p.L by assumption)] | rw [abs_of_nonpos (show p.L ≤ 0 by assumption)]) <;> (first | rw [abs_of_nonneg (show 0 ≤ t*p.D by assumption)] | rw [abs_of_nonpos (show t*p.D ≤ 0 by assumption)]) <;> linarith
end Sphere.M733Proof.Mid
