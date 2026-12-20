import SphereWork.M733.Components
namespace Sphere.M733Proof.Mid
open Sphere.Proofs.M732Work
structure Span where
  l : ℚ
  h : ℚ
  y : ℚ
structure Span.Bound (a : Span) (p : Pulse) : Prop where
  sound : p.Sound
  nonneg : 0 ≤ a.l
  lo : (a.l:ℝ) ≤ p.v
  hi : p.v ≤ (a.h:ℝ)
  width : |p.w| ≤ (a.y:ℝ)
def Span.upper (a : Span) (n : ℕ) :=
  ((a.h+a.y)^n + (max (1/10000) (a.h-a.y))^n)/2
def Span.ratio (a : Span) (n : ℕ) :=
  if 0 < a.l then min 1 ((n:ℚ)*a.y/a.l) else 1
def Span.even (a : Span) (n : ℕ) :=
  (QJet.interval (a.l^n) (a.upper n)).scale ((4/5:ℚ)^n)
def Span.odd (a : Span) (n : ℕ) :=
  let m := a.upper n*a.ratio n
  (QJet.interval (-m) m).scale ((4/5:ℚ)^n)
def Span.small (a : Span) (n : ℕ) :=
  (4/5:ℚ)^n*n*a.l^(n-1)*(1-1/10000000000)
namespace Span.Bound
variable {a : Span} {p : Pulse} (h : a.Bound p)
include h
lemma upper (n : ℕ) : p.A n ≤ (a.upper n:ℝ) := by
  let q : Pulse := ⟨(a.h:ℝ),min (a.h:ℝ) a.y,0,0⟩
  have hp := h.sound
  have hh := hp.v0.trans h.hi
  have hy := (abs_nonneg _).trans h.width
  have qs : q.Sound := by
    change |min _ _| ≤ _
    rw [abs_of_nonneg (le_min hh hy)]
    exact min_le_left _ _
  have w : |p.w| ≤ |q.w| := (le_min (hp.trans h.hi) h.width).trans (le_abs_self _)
  apply (even_mono hp qs h.hi w n).1.trans
  simp only [Pulse.A,q,Span.upper]
  push_cast
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine add_le_add (pow_le_pow_left₀ (by positivity) (add_le_add_right (min_le_right _ _) _) _) ?_
  apply pow_le_pow_left₀ (sub_nonneg.mpr (min_le_left _ _))
  rcases le_total (a.h:ℝ) (a.y:ℝ) with e|e
  · rw [min_eq_left e,sub_self];exact le_trans (by norm_num) (le_max_left _ _)
  · rw [min_eq_right e];exact le_max_right _ _
lemma even (x : Coord) (n : ℕ) : (a.even n).Fits x ((4/5:ℝ)^n*p.A n) := by
  have l : ((a.l^n:ℚ):ℝ) ≤ p.A n := by
    rw [Rat.cast_pow]
    exact (pow_le_pow_left₀ (by exact_mod_cast h.nonneg) h.lo n).trans (h.sound.alow n)
  simpa [Span.even] using (QJet.interval_ok x l (h.upper n)).scale ((4/5:ℚ)^n)
lemma odd (x : Coord) (n : ℕ) (t : ℝ) (ht : t=1 ∨ t= -1) :
    (a.odd n).Fits x ((4/5:ℝ)^n*(t*p.B n)) := by
  have e : |p.B n| ≤ (↑(a.upper n*a.ratio n):ℝ) := by
    rw [Rat.cast_mul,Span.ratio]
    split
    next h0 =>
      have y := (abs_nonneg _).trans h.width
      have l : (0:ℝ) < a.l := by exact_mod_cast h0
      push_cast
      exact (odd_cap h.sound l h.lo h.width n).trans
        (mul_le_mul_of_nonneg_right (h.upper n) (le_min zero_le_one (by positivity)))
    next => simpa using (h.sound.babs n).trans (h.upper n)
  have f : |t*p.B n| ≤ (↑(a.upper n*a.ratio n):ℝ) := by rcases ht with rfl|rfl <;> simpa using e
  have g := QJet.interval_ok (l:= -(a.upper n*a.ratio n)) x
    (by rw [Rat.cast_neg];exact (abs_le.mp f).1) (abs_le.mp f).2
  simpa [Span.odd] using g.scale ((4/5:ℚ)^n)
lemma small (n : ℕ) : Approx p n ((4/5:ℝ)^n*p.A n) ((4/5:ℝ)^n*p.B n) (a.small n) := by
  have l : (0:ℝ) ≤ a.l := by exact_mod_cast h.nonneg
  apply approx h.sound l h.lo
  unfold Span.small
  push_cast
  exact mul_le_of_le_one_right (by positivity) (by norm_num)
end Span.Bound
end Sphere.M733Proof.Mid
