import SphereWork.M729.LineModels
import SphereWork.M729.Coordinates

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-! Absorb the square roots in the normalization of the direction. The
    norm test then has only integer coefficients 24,16,48. -/

open Real

def decode (w : Five ℕ) : Five ℝ :=
  ⟨liftCoord w.h, liftCoord w.k, liftCoord w.r, liftCoord w.j, liftCoord w.c⟩

def Allow (w : Five ℝ) : Prop :=
  24*(w.h^2+w.k^2)+16*w.r^2+48*(w.j^2+w.c^2) ≤ 1

def direction (w : Five ℝ) : Fin 5 → ℝ :=
  ![-w.h*√24,-w.k*√24,-w.r*4,-w.j*√48,-w.c*√48]

lemma Allow.norm {w : Five ℝ} (h : Allow w) :
    ∑ i, (direction w i)^2 ≤ 1 := by
  simp [direction, Fin.sum_univ_succ, mul_pow]
  unfold Allow at h
  linarith only [h]

private lemma gap2_cast (x : ℕ) :
    (gap2 x : ℝ) = liftCoord x^2 * (den:ℝ)^2 := by
  simp only [gap2, Nat.mul_eq, Nat.cast_mul, delta_cast]
  rw [← sq, sq_abs, ← mul_pow, liftCoord_mul]
  ring

lemma direction_ok {w : Five ℕ} (h : directionCheck w = true) : Allow (decode w) := by
  simp only [directionCheck, Nat.ble_eq, Nat.add_eq, Nat.mul_eq] at h
  have hr : 24*((gap2 w.h:ℝ)+gap2 w.k)+16*(gap2 w.r:ℝ)+
      48*((gap2 w.j:ℝ)+gap2 w.c) ≤ (den:ℝ)*den := by exact_mod_cast h
  simp only [gap2_cast] at hr
  unfold Allow decode
  dsimp only
  apply le_of_mul_le_mul_right _ (pow_pos den_pos 2)
  linarith only [hr]

def GoodWeights (w : Five ℕ) : Prop :=
  Near den (liftCoord w.h) w.h 1 0 ∧ Near den (liftCoord w.k) w.k 1 0 ∧
    Near den (liftCoord w.r) w.r 1 0 ∧ Near den (liftCoord w.j) w.j 1 0 ∧
    Near den (liftCoord w.c) w.c 1 0

lemma good_weights {w : Five ℕ} (h : Allow (decode w)) : GoodWeights w := by
  have aux (x : ℕ) (hx : liftCoord x^2 ≤ 1) : Near den (liftCoord x) x 1 0 := by
    apply Near.const
    · rw [Nat.cast_one]
      apply le_of_sq_le_sq _ zero_le_one
      simpa using hx
    rw [add_mul, liftCoord_mul, ← bias_real]
    ring
  simp only [Allow, decode] at h
  have t := sq_nonneg (liftCoord w.h)
  have u := sq_nonneg (liftCoord w.k)
  have v := sq_nonneg (liftCoord w.r)
  have r := sq_nonneg (liftCoord w.j)
  have s := sq_nonneg (liftCoord w.c)
  exact ⟨aux _ (by linarith), aux _ (by linarith), aux _ (by linarith),
    aux _ (by linarith), aux _ (by linarith)⟩

def atFixed (w : Five ℝ) (v : ℝ) :=
  w.h*cos v + w.j*cos (2*v)

def atLat (w : Five ℝ) (s : Bool) (v u : ℝ) :=
  (w.h*px v u + (orient s*w.k)*py v u + w.r*cos v^2) +
    (w.j*(cos v^2*cos (2*u)) + (orient s*w.c)*(cos v^2*sin (2*u)))

def proposal (w : Five ℝ) (ω : Seven ℝ) :=
  1/3 - w.r*(5/3) + atFixed w ω.a + atLat w false ω.l ω.x +
    atLat w false ω.p ω.y + atLat w true ω.q ω.z

def actual (X : Points 8) : Fin 5 → ℝ :=
  ![(∑ i, X i 0)/(2*√24), (∑ i, X i 1)/(2*√24),
    (8/3-∑ i, X i 2 ^ 2)/8, (∑ i, (X i 0 ^ 2-X i 1 ^ 2))/(2*√48),
    (∑ i, X i 0 * X i 1)/√48]

private lemma cancel_two (x y d : ℝ) (hd : 0 < d) :
    (-x*d)*(y/(2*d)) = -x*y/2 := by field_simp

private lemma cancel_one (x y d : ℝ) (hd : 0 < d) :
    (-x*d)*(y/d) = -x*y := by field_simp

set_option maxHeartbeats 1500000 in
lemma proposal_eq (w : Five ℝ) (ω : Seven ℝ) :
    1/3 - (∑ i, direction w i * actual (chart ω) i) = proposal w ω := by
  have hp : 0 < √24 := by positivity
  have hq : 0 < √48 := by positivity
  simp only [Fin.sum_univ_succ, direction, actual, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Finset.sum_empty, Finset.univ_eq_empty, add_zero]
  simp only [cancel_two _ _ _ hp, cancel_two _ _ _ hq, cancel_one _ _ _ hq]
  simp [chart, xyz, proposal, atLat, atFixed, orient, px, py, cos_two_mul', sin_two_mul]
  linarith only [congrArg (fun t => w.r*t) (sin_sq_add_cos_sq ω.l),
    congrArg (fun t => w.r*t) (sin_sq_add_cos_sq ω.p),
    congrArg (fun t => w.r*t) (sin_sq_add_cos_sq ω.q)]

lemma height_proposal (hM429 : M429) {ω : Seven ℝ} (h : Configuration (chart ω))
    {w : Five ℝ} (hw : Allow w) : hStar (chart ω) ≤ proposal w ω := by
  rw [← proposal_eq]
  have hh := hM429 (chart ω) h (chart_mirror ω) (actual (chart ω))
    (fun _ => 0) (direction w) (by
      intro i
      change |actual (chart ω) i - actual (chart ω) i| ≤ 0
      simp) hw.norm
  simpa only [mul_zero, Finset.sum_const_zero, add_zero] using hh

end
end Sphere.Proofs.M729Work
