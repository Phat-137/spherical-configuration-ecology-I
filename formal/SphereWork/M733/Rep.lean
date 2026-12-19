import SphereWork.M733.FirstForm
namespace Sphere.M733Proof.Mid
open QForm QJet
def Rep (q : QForm) (x : Coord) (z : Trial) (v : ℝ) := ∃ r : Row, q.Fits x r ∧ z.eval r = v
variable {q r : QForm} {x : Coord} {z : Trial} {v w : ℝ} {c : QJet}
lemma Rep.plus (h : Rep q x z v) (k : Rep r x z w) : Rep (q.plus r) x z (v+w) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := k
  exact ⟨_,ha.plus hb, Row.plus_eval ..⟩
lemma Rep.times (h : Rep q x z v) (k : c.Fits x w) (hx : ∀ i, |x i| ≤ 1) :
    Rep (q.times c) x z (w*v) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨_,ha.times k hx, Row.times_eval ..⟩
lemma Rep.eq (h : Rep q x z v) (e : v=w) : Rep q x z w := e ▸ h
lemma Rep.square {l m n : QJet} {L M N : ℝ} (hl : l.Fits x L) (hm : m.Fits x M) (hn : n.Fits x N)
    (hx : ∀ i, |x i| ≤ 1) : Rep (QForm.sq l m n) x z ((L*z.h+M*z.k+N*z.d)^2) :=
  ⟨_,sq_ok hl hm hn hx, Row.sq_eval ..⟩
lemma rephh (x : Coord) (z : Trial) : Rep basehh x z (z.h^2) := by
  refine ⟨_,basehh_ok x,?_⟩
  simp only [Trial.eval,Row.basehh_eval] <;> ring
lemma rephk (x : Coord) (z : Trial) : Rep basehk x z (2*z.h*z.k) := by
  refine ⟨_,basehk_ok x,?_⟩
  simp only [Trial.eval,Row.basehk_eval] <;> ring
lemma repkk (x : Coord) (z : Trial) : Rep basekk x z (z.k^2) := by
  refine ⟨_,basekk_ok x,?_⟩
  simp only [Trial.eval,Row.basekk_eval] <;> ring
lemma rephd (x : Coord) (z : Trial) : Rep basehd x z (2*z.h*z.d) := by
  refine ⟨_,basehd_ok x,?_⟩
  simp only [Trial.eval,Row.basehd_eval] <;> ring
lemma repkd (x : Coord) (z : Trial) : Rep basekd x z (2*z.k*z.d) := by
  refine ⟨_,basekd_ok x,?_⟩
  simp only [Trial.eval,Row.basekd_eval] <;> ring
lemma repdd (x : Coord) (z : Trial) : Rep basedd x z (z.d^2) := by
  refine ⟨_,basedd_ok x,?_⟩
  simp only [Trial.eval,Row.basedd_eval] <;> ring
lemma repB (x : Coord) (z : Trial) : Rep baseB x z (z.B) := by
  refine ⟨_,baseB_ok x,?_⟩
  simp only [Trial.eval,Row.baseB_eval] <;> ring
lemma repC (x : Coord) (z : Trial) : Rep baseC x z (z.C) := by
  refine ⟨_,baseC_ok x,?_⟩
  simp only [Trial.eval,Row.baseC_eval] <;> ring
lemma repM (x : Coord) (z : Trial) : Rep baseM x z (z.M) := by
  refine ⟨_,baseM_ok x,?_⟩
  simp only [Trial.eval,Row.baseM_eval] <;> ring
namespace Input
variable (a : Input)
def den := a.u.sq.sub a.e.sq
def regular := a.s.invOK && a.r.invOK && a.u.invOK && a.den.invOK
structure Data (a : Input) (x : Coord) (z : Trial) (t : ℝ) : Prop where
  f : a.Fits x z.toPose t
  hx : ∀ i, |x i| ≤ 1
  ht : t=1 ∨ t= -1
  ok : a.regular = true
variable {a} {t : ℝ}
lemma Data.invden (d : Data a x z t) : a.den.inv.Fits x z.iv := by
  have g := ((d.f.U.sq d.hx).sub (d.f.E.sq d.hx)).inv' d.hx (Bool.and_eq_true_iff.mp d.ok).2
  unfold Trial.iv
  rcases d.ht with rfl|rfl <;> simpa [den,pow_two] using g
lemma Data.invs (d : Data a x z t) : a.s.inv.Fits x (1/z.s) := by
  have k := d.ok
  simp only [regular,Bool.and_eq_true] at k
  exact d.f.S.inv' d.hx k.1.1.1
lemma Data.invr (d : Data a x z t) : a.r.inv.Fits x (1/z.r) := by
  have k := d.ok
  simp only [regular,Bool.and_eq_true] at k
  exact d.f.R.inv' d.hx k.1.1.2
lemma Data.invu (d : Data a x z t) : a.u.inv.Fits x (1/z.u) := by
  have k := d.ok
  simp only [regular,Bool.and_eq_true] at k
  exact d.f.U.inv' d.hx k.1.2
end Input
end Sphere.M733Proof.Mid
