import SphereWork.M733.Input
namespace Sphere.M733Proof.Mid
open QJet
lemma QJet.Fits.hi_le {a : QJet} {x : Coord} {v : ℝ} (h : a.Fits x v)
    (hx : ∀ i, |x i| ≤ 1) : v ≤ (a.hi:ℝ) := by
  rw [hi,Rat.cast_add,width_eq]
  have e := (abs_le.mp (Jet.I.width_le h hx)).2
  change v ≤ a.real.c+a.real.width
  linarith
namespace Input
variable (a : Input) {x : Coord} {p : Pose} {t : ℝ}
def v0 := ((QJet.fixed 1).add (a.c.mul a.baseA))
lemma v0_ok (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (f : a.Fits x p t) (B C M : ℝ) :
    a.v0.Fits x ((Trial.p0 ⟨p,B,C,M⟩).v) := by
  have h := ((fixed_ok 1 x).add (f.C.mul f.A hx))
  simp only [Trial.p0]
  unfold v0
  apply (show ∀ {u v : ℝ} {q : QJet}, q.Fits x u → u = v → q.Fits x v from by intros; subst_vars; assumption) h <;> rcases ht with rfl|rfl <;> push_cast <;> ring
def w0 := (a.s.mul a.h)
lemma w0_ok (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (f : a.Fits x p t) (B C M : ℝ) :
    a.w0.Fits x (t * (Trial.p0 ⟨p,B,C,M⟩).w) := by
  have h := (f.S.mul f.H hx)
  simp only [Trial.p0]
  unfold w0
  apply (show ∀ {u v : ℝ} {q : QJet}, q.Fits x u → u = v → q.Fits x v from by intros; subst_vars; assumption) h <;> rcases ht with rfl|rfl <;> push_cast <;> ring
def v1 := ((QJet.fixed 2).sub ((((((QJet.fixed 1).sub (a.b.sq)).sub (a.m.sq)).sub (a.d.sq)).sub (a.k.sq)).scale 2))
lemma v1_ok (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (f : a.Fits x p t) (B C M : ℝ) :
    a.v1.Fits x ((Trial.p1 ⟨p,B,C,M⟩).v) := by
  have h := ((fixed_ok 2 x).sub ((((((fixed_ok 1 x).sub (f.B.sq hx)).sub (f.M.sq hx)).sub (f.D.sq hx)).sub (f.K.sq hx)).scale 2))
  simp only [Trial.p1,Trial.P,Trial.Z]
  unfold v1
  apply (show ∀ {u v : ℝ} {q : QJet}, q.Fits x u → u = v → q.Fits x v from by intros; subst_vars; assumption) h <;> rcases ht with rfl|rfl <;> push_cast <;> ring
def w1 := ((((a.b.mul a.d).add (a.m.mul a.k)).scale 2).scale 2)
lemma w1_ok (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (f : a.Fits x p t) (B C M : ℝ) :
    a.w1.Fits x (t * (Trial.p1 ⟨p,B,C,M⟩).w) := by
  have h := ((((f.B.mul f.D hx).add (f.M.mul f.K hx)).scale 2).scale 2)
  simp only [Trial.p1,Trial.P,Trial.Z]
  unfold w1
  apply (show ∀ {u v : ℝ} {q : QJet}, q.Fits x u → u = v → q.Fits x v from by intros; subst_vars; assumption) h <;> rcases ht with rfl|rfl <;> push_cast <;> ring
def v2 := ((QJet.fixed 2).sub ((((a.m.sq).add (a.d.sq)).add (a.e.sq)).scale 2))
lemma v2_ok (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (f : a.Fits x p t) (B C M : ℝ) :
    a.v2.Fits x ((Trial.p2 ⟨p,B,C,M⟩).v) := by
  have h := ((fixed_ok 2 x).sub ((((f.M.sq hx).add (f.D.sq hx)).add (f.E.sq hx)).scale 2))
  simp only [Trial.p2]
  unfold v2
  apply (show ∀ {u v : ℝ} {q : QJet}, q.Fits x u → u = v → q.Fits x v from by intros; subst_vars; assumption) h <;> rcases ht with rfl|rfl <;> push_cast <;> ring
def w2 (_ : Input) := (QJet.fixed 0)
lemma w2_ok (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (f : a.Fits x p t) (B C M : ℝ) :
    a.w2.Fits x (t * (Trial.p2 ⟨p,B,C,M⟩).w) := by
  have h := (fixed_ok 0 x)
  simp only [Trial.p2]
  unfold w2
  apply (show ∀ {u v : ℝ} {q : QJet}, q.Fits x u → u = v → q.Fits x v from by intros; subst_vars; assumption) h <;> rcases ht with rfl|rfl <;> push_cast <;> ring
def v3 := (((QJet.fixed 1).sub (a.b.mul a.c)).add (a.m.mul a.s))
lemma v3_ok (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (f : a.Fits x p t) (B C M : ℝ) :
    a.v3.Fits x ((Trial.p3 ⟨p,B,C,M⟩).v) := by
  have h := (((fixed_ok 1 x).sub (f.B.mul f.C hx)).add (f.M.mul f.S hx))
  simp only [Trial.p3]
  unfold v3
  apply (show ∀ {u v : ℝ} {q : QJet}, q.Fits x u → u = v → q.Fits x v from by intros; subst_vars; assumption) h <;> rcases ht with rfl|rfl <;> push_cast <;> ring
def w3 := ((a.c.mul a.d).sub (a.s.mul a.k))
lemma w3_ok (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (f : a.Fits x p t) (B C M : ℝ) :
    a.w3.Fits x (t * (Trial.p3 ⟨p,B,C,M⟩).w) := by
  have h := ((f.C.mul f.D hx).sub (f.S.mul f.K hx))
  simp only [Trial.p3]
  unfold w3
  apply (show ∀ {u v : ℝ} {q : QJet}, q.Fits x u → u = v → q.Fits x v from by intros; subst_vars; assumption) h <;> rcases ht with rfl|rfl <;> push_cast <;> ring
def v4 := ((((QJet.fixed 1).sub (a.baseA.mul a.b)).sub (a.h.mul a.k)).add (a.r.mul a.u))
lemma v4_ok (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (f : a.Fits x p t) (B C M : ℝ) :
    a.v4.Fits x ((Trial.p4 ⟨p,B,C,M⟩).v) := by
  have h := ((((fixed_ok 1 x).sub (f.A.mul f.B hx)).sub (f.H.mul f.K hx)).add (f.R.mul f.U hx))
  simp only [Trial.p4]
  unfold v4
  apply (show ∀ {u v : ℝ} {q : QJet}, q.Fits x u → u = v → q.Fits x v from by intros; subst_vars; assumption) h <;> rcases ht with rfl|rfl <;> push_cast <;> ring
def w4 := (((a.baseA.mul a.d).add (a.m.mul a.h)).add (a.r.mul a.e))
lemma w4_ok (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (f : a.Fits x p t) (B C M : ℝ) :
    a.w4.Fits x (t * (Trial.p4 ⟨p,B,C,M⟩).w) := by
  have h := (((f.A.mul f.D hx).add (f.M.mul f.H hx)).add (f.R.mul f.E hx))
  simp only [Trial.p4]
  unfold w4
  apply (show ∀ {u v : ℝ} {q : QJet}, q.Fits x u → u = v → q.Fits x v from by intros; subst_vars; assumption) h <;> rcases ht with rfl|rfl <;> push_cast <;> ring
def v5 := ((a.c.sq).scale 2)
lemma v5_ok (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (f : a.Fits x p t) (B C M : ℝ) :
    a.v5.Fits x ((Trial.p5 ⟨p,B,C,M⟩).v) := by
  have h := ((f.C.sq hx).scale 2)
  simp only [Trial.p5]
  unfold v5
  apply (show ∀ {u v : ℝ} {q : QJet}, q.Fits x u → u = v → q.Fits x v from by intros; subst_vars; assumption) h <;> rcases ht with rfl|rfl <;> push_cast <;> ring
def w5 (_ : Input) := (QJet.fixed 0)
lemma w5_ok (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (f : a.Fits x p t) (B C M : ℝ) :
    a.w5.Fits x (t * (Trial.p5 ⟨p,B,C,M⟩).w) := by
  have h := (fixed_ok 0 x)
  simp only [Trial.p5]
  unfold w5
  apply (show ∀ {u v : ℝ} {q : QJet}, q.Fits x u → u = v → q.Fits x v from by intros; subst_vars; assumption) h <;> rcases ht with rfl|rfl <;> push_cast <;> ring
def v6 := (((a.baseA.sq).add (a.h.sq)).scale 2)
lemma v6_ok (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (f : a.Fits x p t) (B C M : ℝ) :
    a.v6.Fits x ((Trial.p6 ⟨p,B,C,M⟩).v) := by
  have h := (((f.A.sq hx).add (f.H.sq hx)).scale 2)
  simp only [Trial.p6]
  unfold v6
  apply (show ∀ {u v : ℝ} {q : QJet}, q.Fits x u → u = v → q.Fits x v from by intros; subst_vars; assumption) h <;> rcases ht with rfl|rfl <;> push_cast <;> ring
def w6 (_ : Input) := (QJet.fixed 0)
lemma w6_ok (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (f : a.Fits x p t) (B C M : ℝ) :
    a.w6.Fits x (t * (Trial.p6 ⟨p,B,C,M⟩).w) := by
  have h := (fixed_ok 0 x)
  simp only [Trial.p6]
  unfold w6
  apply (show ∀ {u v : ℝ} {q : QJet}, q.Fits x u → u = v → q.Fits x v from by intros; subst_vars; assumption) h <;> rcases ht with rfl|rfl <;> push_cast <;> ring
def v7 := ((((a.b.sq).add (a.k.sq)).add (a.e.sq)).scale 2)
lemma v7_ok (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (f : a.Fits x p t) (B C M : ℝ) :
    a.v7.Fits x ((Trial.p7 ⟨p,B,C,M⟩).v) := by
  have h := ((((f.B.sq hx).add (f.K.sq hx)).add (f.E.sq hx)).scale 2)
  simp only [Trial.p7]
  unfold v7
  apply (show ∀ {u v : ℝ} {q : QJet}, q.Fits x u → u = v → q.Fits x v from by intros; subst_vars; assumption) h <;> rcases ht with rfl|rfl <;> push_cast <;> ring
def w7 (_ : Input) := (QJet.fixed 0)
lemma w7_ok (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (f : a.Fits x p t) (B C M : ℝ) :
    a.w7.Fits x (t * (Trial.p7 ⟨p,B,C,M⟩).w) := by
  have h := (fixed_ok 0 x)
  simp only [Trial.p7]
  unfold w7
  apply (show ∀ {u v : ℝ} {q : QJet}, q.Fits x u → u = v → q.Fits x v from by intros; subst_vars; assumption) h <;> rcases ht with rfl|rfl <;> push_cast <;> ring
def v8 := (((QJet.fixed 1).sub (a.b.mul a.c)).sub (a.m.mul a.s))
lemma v8_ok (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (f : a.Fits x p t) (B C M : ℝ) :
    a.v8.Fits x ((Trial.p8 ⟨p,B,C,M⟩).v) := by
  have h := (((fixed_ok 1 x).sub (f.B.mul f.C hx)).sub (f.M.mul f.S hx))
  simp only [Trial.p8]
  unfold v8
  apply (show ∀ {u v : ℝ} {q : QJet}, q.Fits x u → u = v → q.Fits x v from by intros; subst_vars; assumption) h <;> rcases ht with rfl|rfl <;> push_cast <;> ring
def w8 := ((a.c.mul a.d).add (a.s.mul a.k))
lemma w8_ok (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (f : a.Fits x p t) (B C M : ℝ) :
    a.w8.Fits x (t * (Trial.p8 ⟨p,B,C,M⟩).w) := by
  have h := ((f.C.mul f.D hx).add (f.S.mul f.K hx))
  simp only [Trial.p8]
  unfold w8
  apply (show ∀ {u v : ℝ} {q : QJet}, q.Fits x u → u = v → q.Fits x v from by intros; subst_vars; assumption) h <;> rcases ht with rfl|rfl <;> push_cast <;> ring
def v9 := ((((QJet.fixed 1).sub (a.baseA.mul a.b)).sub (a.h.mul a.k)).sub (a.r.mul a.u))
lemma v9_ok (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (f : a.Fits x p t) (B C M : ℝ) :
    a.v9.Fits x ((Trial.p9 ⟨p,B,C,M⟩).v) := by
  have h := ((((fixed_ok 1 x).sub (f.A.mul f.B hx)).sub (f.H.mul f.K hx)).sub (f.R.mul f.U hx))
  simp only [Trial.p9]
  unfold v9
  apply (show ∀ {u v : ℝ} {q : QJet}, q.Fits x u → u = v → q.Fits x v from by intros; subst_vars; assumption) h <;> rcases ht with rfl|rfl <;> push_cast <;> ring
def w9 := (((a.baseA.mul a.d).add (a.m.mul a.h)).sub (a.r.mul a.e))
lemma w9_ok (hx : ∀ i, |x i| ≤ 1) (ht : t=1 ∨ t= -1) (f : a.Fits x p t) (B C M : ℝ) :
    a.w9.Fits x (t * (Trial.p9 ⟨p,B,C,M⟩).w) := by
  have h := (((f.A.mul f.D hx).add (f.M.mul f.H hx)).sub (f.R.mul f.E hx))
  simp only [Trial.p9]
  unfold w9
  apply (show ∀ {u v : ℝ} {q : QJet}, q.Fits x u → u = v → q.Fits x v from by intros; subst_vars; assumption) h <;> rcases ht with rfl|rfl <;> push_cast <;> ring
end Input
end Sphere.M733Proof.Mid
