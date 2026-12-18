import SphereWork.M729.Affine

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-! Clear denominators in the affine inequalities for a pair of heights. -/

def liftCoord (n : ℕ) : ℝ := ((n:ℝ)-bias) / den

lemma liftCoord_le {a b : ℕ} : liftCoord a ≤ liftCoord b ↔ a ≤ b := by
  simp only [liftCoord, div_le_div_iff_of_pos_right den_pos, sub_le_sub_iff_right, Nat.cast_le]

lemma liftCoord_add (a : ℕ) : liftCoord (bias+a) = realOf a := by
  rw [liftCoord, Nat.cast_add, add_sub_cancel_left, realOf]

lemma liftCoord_min (a b : ℕ) : liftCoord (min a b) = min (liftCoord a) (liftCoord b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (liftCoord_le.2 h)]
  · rw [min_eq_right h, min_eq_right (liftCoord_le.2 h)]

lemma liftCoord_max (a b : ℕ) : liftCoord (max a b) = max (liftCoord a) (liftCoord b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (liftCoord_le.2 h)]
  · rw [max_eq_left h, max_eq_left (liftCoord_le.2 h)]

def scaleRoot (r : ℕ) : ℝ := (r:ℝ) / rootScale

lemma scaleRoot_pos {r : ℕ} (hr : 0 < r) : 0 < scaleRoot r :=
  div_pos (by exact_mod_cast hr) (by norm_num [rootScale])

def estimate (t : Blend) (r m n h y : ℕ) : ℝ :=
  t.mass * (realOf h - (m:ℝ)/n * (1+realOf h)) +
    t.power / scaleRoot r * ((m:ℝ)/n) * realOf y

set_option maxHeartbeats 800000 in
lemma ordinate_val (t : Blend) {r m n : ℕ} (hr : 0 < r) (hn : 0 < n) (hm : m ≤ n)
    (h y : ℕ) :
    (ordinate t r m n h y : ℝ) = ((n*r:ℕ):ℝ) *
      (estimate t r m n h y * den + (bias:ℝ)*t.mass) := by
  have hdb : den ≤ bias := by decide
  have h1 : m * (den + h) ≤ n * (bias + h) :=
    Nat.mul_le_mul hm (Nat.add_le_add_right hdb _)
  simp only [ordinate, unscale, Nat.mul_eq, Nat.sub_eq, Nat.add_eq, Nat.cast_add,
    Nat.cast_mul, Nat.cast_sub h1, estimate, scaleRoot, realOf]
  have hd := den_pos
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht' : (0:ℝ) < rootScale := by norm_num [rootScale]
  field_simp
  ring

set_option maxHeartbeats 800000 in
private lemma clear_above (t : Blend) (g : Jet) {z : Seven ℝ} (hz : UnitOffsets z)
    {d a b l u : ℕ} (hd : 0 < d) (hab : a ≤ b)
    {L U : ℝ} (hl : (l:ℝ) = d*(L*den + (bias:ℝ)*t.mass))
    (hu : (u:ℝ) = d*(U*den + (bias:ℝ)*t.mass))
    (hc : above t g d a b l u = true) :
    (liftCoord b - g.value z)*L + (g.value z - liftCoord a)*U ≤
      (liftCoord b - liftCoord a)*t.jet.eval t.mass z := by
  have h := above_sound t g hz hab hc
  have hb (n : ℕ) : (n:ℝ) = liftCoord n * den + bias := by
    rw [liftCoord, div_mul_cancel₀ _ den_pos.ne', sub_add_cancel]
  rw [hl, hu, g.raw_eq, t.jet.raw_eq, Nat.cast_one, mul_one, hb b, hb a] at h
  change ((liftCoord b * den + bias) - (g.value z * den + bias)) *
      (d * (L*den + (bias:ℝ)*t.mass)) +
    ((g.value z * den + bias) - (liftCoord a * den + bias)) *
      (d * (U*den + (bias:ℝ)*t.mass)) ≤ _ at h
  have hpos : 0 < (d:ℝ) * den ^ 2 := mul_pos (by exact_mod_cast hd) (pow_pos den_pos _)
  apply le_of_mul_le_mul_left _ hpos
  linarith only [h]

def projected (t : Blend) (c : Clip) (r m n data : ℕ) (z : Seven ℝ) : Prop :=
  Secant (c.h.value z) (liftCoord c.lo) (liftCoord c.hi)
    (realOf (height c.i)) (realOf (height c.j))
    (estimate t r m n (height c.i) (pick data c.i))
    (estimate t r m n (height c.j) (pick data c.j))
    (t.jet.eval t.mass z)

set_option maxHeartbeats 1000000 in
lemma project_sound (t : Blend) (c : Clip) {z : Seven ℝ} (hz : UnitOffsets z)
    {r m n data : ℕ} (hr : 0 < r) (hn : 0 < n) (hm : m ≤ n)
    (hj : height c.i ≤ height c.j) (h : project t c r m n data = true) :
    projected t c r m n data z := by
  let l := height c.i
  let u := height c.j
  let L := estimate t r m n l (pick data c.i)
  let U := estimate t r m n u (pick data c.j)
  let l' := ordinate t r m n l (pick data c.i)
  let u' := ordinate t r m n u (pick data c.j)
  have hl : (l':ℝ) = ((n*r:ℕ):ℝ)*(L*den+(bias:ℝ)*t.mass) :=
    ordinate_val t hr hn hm _ _
  have hu : (u':ℝ) = ((n*r:ℕ):ℝ)*(U*den+(bias:ℝ)*t.mass) :=
    ordinate_val t hr hn hm _ _
  have hd := Nat.mul_pos hn hr
  have hd' : (0:ℝ) < ((n*r:ℕ):ℝ) := by exact_mod_cast hd
  have he : l' ≤ u' ↔ L ≤ U := by
    rw [← Nat.cast_le (α := ℝ), hl, hu, mul_le_mul_iff_right₀ hd', add_le_add_iff_right,
      mul_le_mul_iff_left₀ den_pos]
  change Secant (c.h.value z) (liftCoord c.lo) (liftCoord c.hi)
    (realOf l) (realOf u) L U _
  unfold Secant
  simp only [project, Nat.beq_eq, Nat.ble_eq, Nat.add_eq, Nat.mul_eq] at h
  change l ≤ u at hj
  rcases eq_or_lt_of_le hj with heq | hlt
  · rw [ite_eq_left (congrArg realOf heq)]
    rw [ite_eq_left heq] at h
    have h' := clear_above t c.h hz hd (by decide : 0 ≤ (1:ℕ)) hl hl h
    have hdif : 0 < liftCoord 1 - liftCoord 0 := sub_pos.mpr (lt_of_not_ge
      (fun hh => by have := liftCoord_le.1 hh; omega))
    apply le_of_mul_le_mul_left _ hdif
    linarith only [h']
  have hne : realOf l ≠ realOf u := fun hh => (not_le_of_gt hlt) (realOf_le.1 hh.ge)
  rw [ite_eq_right hne]
  rw [ite_eq_right hlt.ne] at h
  by_cases h' : l' ≤ u'
  · rw [ite_eq_left h'] at h
    have hcoef := (min_le_left (bias+l) c.lo).trans (Nat.add_le_add_left hj bias)
    have h'' := clear_above t c.h hz hd hcoef hl hu h
    rw [liftCoord_min, liftCoord_add, liftCoord_add] at h''
    simp only [ite_eq_left (he.mp h')]
    exact h''
  · rw [ite_eq_right h'] at h
    have hcoef := (Nat.add_le_add_left hj bias).trans (le_max_left (bias+u) c.hi)
    have h'' := clear_above t c.h hz hd hcoef hl hu h
    rw [liftCoord_max, liftCoord_add, liftCoord_add] at h''
    simp only [ite_eq_right (mt he.mpr h')]
    exact h''

end
end Sphere.Proofs.M729Work
