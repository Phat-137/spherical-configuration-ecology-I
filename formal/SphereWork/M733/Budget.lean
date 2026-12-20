import SphereWork.M733.FiniteRows
noncomputable section
namespace Sphere.M733Proof.Mid
open Sphere.Proofs.M732Work
def QJet.mag (q : QJet) := |q.c|+q.width
lemma QJet.Fits.mag {q : QJet} {x : Coord} {v : ℝ} (f : q.Fits x v) (hx : ∀ i, |x i| ≤ 1) :
    |v| ≤ (q.mag:ℝ) := by
  rw [QJet.mag,Rat.cast_add,Rat.cast_abs,width_eq]
  have h := Jet.I.width_le f hx
  change |v-(q.c:ℝ)| ≤ _ at h
  calc
    |v| = |(q.c:ℝ)+(v-q.c)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add_right h _)
def Trial.totalSize (z : Trial) := |z.h|+|z.k|+|z.d|
def Trial.RateCap (z : Trial) := |z.B| ≤ 20*z.totalSize^2 ∧ |z.C| ≤ 20*z.totalSize^2 ∧ |z.M| ≤ 20*z.totalSize^2
def QForm.amp (q : QForm) (j : ℚ) :=
  q.hh.mag ≤ j ∧ q.hk.mag ≤ j ∧ q.kk.mag ≤ j ∧ q.hd.mag ≤ j ∧ q.kd.mag ≤ j ∧ q.dd.mag ≤ j
def QForm.cost (q : QForm) (j : ℚ) := j+20*(q.B.mag+q.C.mag+q.M.mag)
set_option maxHeartbeats 2000000 in
lemma Rep.bound {q : QForm} {x : Coord} {z : Trial} {v : ℝ} {j : ℚ}
    (h : Rep q x z v) (hx : ∀ i, |x i| ≤ 1) (cap : z.RateCap) (b : q.amp j) :
    |v| ≤ (q.cost j:ℝ)*z.totalSize^2 := by
  obtain ⟨w,f,rfl⟩ := h
  obtain ⟨b0,b1,b2,b3,b4,b5⟩ := b
  have p0 := (f.hh.mag hx).trans (Rat.cast_le.mpr b0)
  have p1 := (f.hk.mag hx).trans (Rat.cast_le.mpr b1)
  have p2 := (f.kk.mag hx).trans (Rat.cast_le.mpr b2)
  have p3 := (f.hd.mag hx).trans (Rat.cast_le.mpr b3)
  have p4 := (f.kd.mag hx).trans (Rat.cast_le.mpr b4)
  have p5 := (f.dd.mag hx).trans (Rat.cast_le.mpr b5)
  have p6 := (f.B.mag hx)
  have p7 := (f.C.mag hx)
  have p8 := (f.M.mag hx)
  have bb := mul_le_mul p6 cap.1 (abs_nonneg _) ((abs_nonneg _).trans p6)
  have cc := mul_le_mul p7 cap.2.1 (abs_nonneg _) ((abs_nonneg _).trans p7)
  have mm := mul_le_mul p8 cap.2.2 (abs_nonneg _) ((abs_nonneg _).trans p8)
  unfold Trial.totalSize at bb cc mm
  rw [Trial.eval,Row.atPair]
  dsimp
  calc
    _ ≤ |w.hh*(z.h*z.h)|+|w.hk*(z.h*z.k+z.k*z.h)|+|w.kk*(z.k*z.k)|+|w.hd*(z.h*z.d+z.d*z.h)|+|w.kd*(z.k*z.d+z.d*z.k)|+|w.dd*(z.d*z.d)|+|w.B*(z.B)|+|w.C*(z.C)|+|w.M*(z.M)| := by
      repeat' first | exact le_rfl | refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    _ ≤ _ := by
      simp only [show z.h*z.k+z.k*z.h=2*z.h*z.k by ring,show z.h*z.d+z.d*z.h=2*z.h*z.d by ring,
        show z.k*z.d+z.d*z.k=2*z.k*z.d by ring,abs_mul,show |(2:ℝ)| = 2 by norm_num,QForm.cost,Trial.totalSize]
      push_cast
      linarith only [mul_le_mul_of_nonneg_right p0 (show 0 ≤ |z.h| * |z.h| by positivity),
        mul_le_mul_of_nonneg_right p1 (show 0 ≤ 2* |z.h| * |z.k| by positivity),
        mul_le_mul_of_nonneg_right p2 (show 0 ≤ |z.k| * |z.k| by positivity),
        mul_le_mul_of_nonneg_right p3 (show 0 ≤ 2* |z.h| * |z.d| by positivity),
        mul_le_mul_of_nonneg_right p4 (show 0 ≤ 2* |z.k| * |z.d| by positivity),
        mul_le_mul_of_nonneg_right p5 (show 0 ≤ |z.d| * |z.d| by positivity),bb,cc,mm]
end Sphere.M733Proof.Mid
