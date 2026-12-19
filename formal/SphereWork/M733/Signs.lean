import SphereWork.M733.Ratio
import SphereWork.M733.Charge
noncomputable section
namespace Sphere.M733Proof.Mid
open Sphere.Proofs.M732Work QForm QJet
def Trial.norm2 (z : Trial) := z.h^2+z.k^2+z.d^2
lemma Trial.size_le (z : Trial) : z.totalSize^2 ≤ 3*z.norm2 := by
  unfold totalSize norm2
  have a := sq_nonneg (|z.h|-|z.k|)
  have b := sq_nonneg (|z.h|-|z.d|)
  have c := sq_nonneg (|z.k|-|z.d|)
  linarith only [a,b,c,sq_abs z.h,sq_abs z.k,sq_abs z.d]
def penalty (g : ℚ) := ((basehh.plus basekk).plus basedd).times (QJet.fixed (-3*g))
def margin (L W : QForm) (s : ℚ) := L.plus (W.times (QJet.fixed s))
def Faces (x : Coord) (z : Trial) (q d : QForm) (r : ℝ) :=
  Rep (q.plus d) x z r ∨ Rep (q.plus (d.times (QJet.fixed (-1)))) x z r
variable {z : Trial} {x : Coord} {t : ℝ} {p : Pulse} {v w : QJet} {L D W : QForm}
lemma Component.face (f : Component z x t p v w L D W) (hx : ∀ i, |x i| ≤ 1)
    (ht : t=1 ∨ t= -1) (s : ℚ) {e : ℝ} {q : QForm}
    (m : Rep q x z (p.L+(s:ℝ)*p.w^2-e)) : Faces x z q D (credit p s e) := by
  have h : |t*p.D|=|p.D| := by rcases ht with rfl|rfl <;> simp
  unfold credit
  rw [← h]
  rcases le_total (t*p.D) 0 with a|a
  · left
    rw [abs_of_nonpos a,sub_neg_eq_add]
    exact m.plus f.df
  · right
    rw [abs_of_nonneg a,sub_eq_add_neg]
    exact m.plus ((f.df.times (show (QJet.fixed (-1)).Fits x (-1) by simpa using fixed_ok (-1) x) hx).eq (by ring))
lemma Component.freeFace (f : Component z x t p v w L D W) (hx : ∀ i, |x i| ≤ 1)
    (ht : t=1 ∨ t= -1) (s : ℚ) : Faces x z (margin L W s) D (credit p s 0) := by
  apply f.face hx ht
  rw [sub_zero]
  exact f.lf.plus (f.wf.times (fixed_ok s x) hx)
lemma Component.paidFace (f : Component z x t p v w L D W) (hx : ∀ i, |x i| ≤ 1)
    (ht : t=1 ∨ t= -1) (s g : ℚ) :
    Faces x z ((margin L W s).plus (penalty g)) D (credit p s (3*g*z.norm2)) := by
  apply f.face hx ht
  have a := ((rephh x z).plus (repkk x z)).plus (repdd x z)
  apply ((f.lf.plus (f.wf.times (fixed_ok s x) hx)).plus (a.times (fixed_ok (-3*g) x) hx)).eq
  all_goals
    unfold Trial.norm2
    push_cast
    ring
lemma Rep.positive {q : QForm} {r : ℝ} (h : Rep q x z r) (p : Input.Positive q x z) : 0 < r := by
  obtain ⟨w,f,rfl⟩ := h
  exact p w f
def Both (x : Coord) (z : Trial) (q d : QForm) :=
  Input.Positive (q.plus d) x z ∧ Input.Positive (q.plus (d.times (QJet.fixed (-1)))) x z
lemma Faces.pos {q d : QForm} {r : ℝ} (h : Faces x z q d r) (k : Both x z q d) : 0 < r :=
  h.elim (fun a => a.positive k.1) (fun a => a.positive k.2)
def assist (q a : QForm) := q.plus (a.times (QJet.fixed (1/2)))
def Cross (x : Coord) (z : Trial) (q d a b : QForm) :=
  (∀ u ∈ [q.plus d,q.plus (d.times (QJet.fixed (-1)))],
    ∀ v ∈ [a.plus b,a.plus (b.times (QJet.fixed (-1)))], Input.Positive (assist u v) x z)
lemma Faces.borrow {q d a b : QForm} {r u : ℝ} (h : Faces x z q d r) (k : Faces x z a b u)
    (hx : ∀ i, |x i| ≤ 1) (c : Cross x z q d a b) : 0 ≤ r+u/2 := by
  have e : (QJet.fixed (1/2)).Fits x (1/2) := by simpa using fixed_ok (1/2) x
  rcases h with h|h <;> rcases k with k|k <;>
    rw [div_eq_inv_mul,← one_div] <;> exact ((h.plus (k.times e hx)).positive (c _ (by simp) _ (by simp))).le
end Sphere.M733Proof.Mid
