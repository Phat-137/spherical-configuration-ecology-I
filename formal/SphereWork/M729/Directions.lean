import SphereWork.M729.Accuracy

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-! Evaluate every angle at a shared seven-dimensional offset. -/

structure Sample (a : Axis) (x z : ℝ) : Prop where
  good : a.Bounded
  bound : |z| ≤ 1
  eq : x = a.center + a.radius*z

lemma Axis.Valid.sample {a : Axis} {x : ℝ} (h : a.Valid x) (hr : a.rad ≤ den) :
    ∃ z, Sample a x z := by
  have hp := realOf_nonneg a.rad
  change 0 ≤ a.radius at hp
  rcases eq_or_lt_of_le hp with he | he
  · have hh := h.mem
    rw [← he, abs_nonpos_iff, sub_eq_zero] at hh
    exact ⟨0, ⟨h.trig, hr⟩, by norm_num, by rw [hh, mul_zero, add_zero]⟩
  · refine ⟨(x-a.center)/a.radius, ⟨h.trig, hr⟩, ?_, ?_⟩
    · rw [abs_div, abs_of_pos he, div_le_iff₀ he, one_mul]
      exact h.mem
    · rw [mul_div_cancel₀ _ he.ne']
      ring

lemma Sample.offset {a : Axis} {x z : ℝ} (h : Sample a x z) :
    |a.radius*z| ≤ a.radius := by
  unfold Axis.radius
  rw [abs_mul, abs_of_nonneg (realOf_nonneg _)]
  exact (mul_le_mul_of_nonneg_left h.bound (realOf_nonneg _)).trans_eq (mul_one _)

lemma sample_flat : Sample flat 0 0 := by
  have hc : flat.center = 0 := by simp [Axis.center, flat, realOf]
  refine ⟨⟨?_, by decide⟩, by norm_num, by rw [hc, mul_zero, add_zero]⟩
  rw [hc]
  constructor
  · rw [Real.cos_zero]
    exact fixed_one.err.weaken (by decide)
  · rw [Real.sin_zero]
    exact fixed_zero.err.weaken (by decide)

def Phase.shift (p : Phase) (a b : ℝ) :=
  realOf p.x*a + orient p.sub*realOf p.y*b

def Phase.At (p : Phase) (t a b : ℝ) : Prop :=
  |a| ≤ 1 ∧ |b| ≤ 1 ∧ ∃ u, p.Bounded u ∧ t = u + p.shift a b

lemma phase_at {v w : Axis} {x y a b} (s : Bool)
    (hv : Sample v x a) (hw : Sample w y b) :
    (phase v w s).At (x+orient s*y) a b := by
  refine ⟨hv.bound, hw.bound, v.center + orient s*w.center, ⟨?_, ?_⟩, ?_⟩
  · cases s
    · simp only [phase, orient, Bool.false_eq_true, ite_false, one_mul]
      exact hv.good.trig.turn hw.good.trig
    · simp only [phase, orient, ite_true, neg_one_mul]
      exact hv.good.trig.turn hw.good.trig.back
  · simp only [phase]
    have hh := hv.good.rad
    have hi := hw.good.rad
    omega
  · rw [hv.eq, hw.eq]
    simp only [Phase.shift, phase, Axis.radius]
    ring

lemma twice_at {v : Axis} {x a} (hv : Sample v x a) :
    (twice v).At (2*x) a 0 := by
  refine ⟨hv.bound, by norm_num, v.center + v.center, ⟨?_, ?_⟩, ?_⟩
  · exact hv.good.trig.turn hv.good.trig
  · simp only [twice, Nat.mul_eq, Nat.add_zero]
    exact Nat.mul_le_mul_left _ hv.good.rad
  · rw [hv.eq]
    simp only [Phase.shift, twice, Axis.radius, realOf, Nat.mul_eq, Nat.cast_mul,
      Nat.cast_ofNat, mul_zero]
    ring

lemma Phase.shift_abs {a b t : ℝ} {p : Phase} (hp : p.At t a b) :
    |p.shift a b| ≤ p.width := by
  rw [width, realOf_add, shift]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_mul, orient_abs, one_mul,
    abs_of_nonneg (realOf_nonneg p.x), abs_of_nonneg (realOf_nonneg p.y)]
  exact add_le_add
    ((mul_le_mul_of_nonneg_left hp.1 (realOf_nonneg _)).trans_eq (mul_one _))
    ((mul_le_mul_of_nonneg_left hp.2.1 (realOf_nonneg _)).trans_eq (mul_one _))

def Packed (f : Pack) (z : Seven ℝ) (a b c d : ℝ) : Prop :=
  ∀ i j k l, (f i j k l).linear bias z =
    ((i:ℝ)-bias)*a + ((j:ℝ)-bias)*b + ((k:ℝ)-bias)*c + ((l:ℝ)-bias)*d

lemma linear_abs (g : Jet) {z : Seven ℝ} (hz : UnitOffsets z) :
    |g.d.linear bias z| ≤ g.spread := by
  have hh {a : ℝ} (ha : |a| ≤ 1) (n : ℕ) :
      |((n:ℝ)-bias)*a| ≤ delta bias n := by
    rw [abs_mul, delta_cast, abs_sub_comm (bias:ℝ)]
    exact (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans_eq (mul_one _)
  have ha := abs_le.mp (hh hz.a g.d.a)
  have hl := abs_le.mp (hh hz.l g.d.l)
  have hp := abs_le.mp (hh hz.p g.d.p)
  have hq := abs_le.mp (hh hz.q g.d.q)
  have hx := abs_le.mp (hh hz.x g.d.x)
  have hy := abs_le.mp (hh hz.y g.d.y)
  have hz := abs_le.mp (hh hz.z g.d.z)
  simp only [Jet.spread, Seven.map, Seven.total, Nat.add_eq, Nat.cast_add,
    Seven.linear, abs_le]
  constructor <;> linarith only [ha, hl, hp, hq, hx, hy, hz]

end
end Sphere.Proofs.M729Work
