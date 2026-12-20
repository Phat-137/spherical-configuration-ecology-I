import SphereWork.M733.Caps
import SphereWork.M733.ReserveAt
noncomputable section
namespace Sphere.M733Proof.Mid
open Sphere.Proofs.M732Work
def Span.avg (a : Span) (n : ℕ) := ((a.h+a.y)^n+(a.h-a.y)^n)/2
def Span.delta (a : Span) : ℕ → ℚ
  | 0 => 0
  | n+1 => a.avg n+a.h*a.delta n
def Span.upperPulse (a : Span) : Pulse := ⟨a.h,a.y,0,0⟩
lemma Span.avg_cast (a : Span) (n : ℕ) : (a.avg n:ℝ) = a.upperPulse.A n := by
  simp [avg,upperPulse,Pulse.A]
lemma Span.delta_cast (a : Span) (n : ℕ) : (a.delta n:ℝ) = a.upperPulse.R n := by
  induction n with
  | zero => simp [delta]
  | succ n ih =>
    rw [delta,Rat.cast_add,Rat.cast_mul,avg_cast,ih,Pulse.R]
    rfl
def Span.sufficient (a : Span) (N : ℕ) (s : ℚ) :=
  0 < a.h ∧ a.y ≤ a.h ∧ s*a.avg N ≤ a.delta N
lemma Span.Bound.slope {N : ℕ} {a : Span} {s : ℚ} {p : Pulse} (b : a.Bound p) (e : a.sufficient N s) :
    SlopeAt N p s := by
  have hy := (abs_nonneg _).trans b.width
  refine ⟨b.sound,a.upperPulse,?_,?_,b.hi,?_,?_⟩
  · change |(a.y:ℝ)| ≤ (a.h:ℝ)
    rw [abs_of_nonneg hy]
    exact Rat.cast_le.mpr e.2.1
  · exact Rat.cast_pos.mpr e.1
  · exact b.width.trans (le_abs_self _)
  · rw [← avg_cast,← delta_cast,← Rat.cast_mul]
    exact Rat.cast_le.mpr e.2.2
end Sphere.M733Proof.Mid
