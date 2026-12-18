import SphereWork.M729.Grid
import SphereWork.M729.Chord

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-!
The four reference bases are multiplied by a common exact denominator
before exponentiation. The two irrational bases are rounded outwards,
also in the smaller of the two cross terms.
-/

def realOf (h : ℕ) : ℝ := h / (den : ℝ)

lemma den_pos : 0 < (den : ℝ) := by norm_num [den]

lemma realOf_mul (h : ℕ) : realOf h * den = h :=
  div_mul_cancel₀ _ den_pos.ne'

lemma realOf_le {a b : ℕ} : realOf a ≤ realOf b ↔ a ≤ b := by
  simp only [realOf, div_le_div_iff_of_pos_right den_pos, Nat.cast_le]

lemma height_ok {i : ℕ} (hi : i < 70) :
    realOf (height i) ∈ Set.Icc (0.265 : ℝ) (1/3) := by
  have he : 795*tick ≤ height i ∧ 3 * height i ≤ den := by
    unfold height
    simp only [Nat.beq_eq]
    split <;> simp only [tick, den, Nat.mul_eq, Nat.add_eq] <;> omega
  have h1 : (795:ℝ) * tick ≤ height i := by exact_mod_cast he.1
  have h2 : (3:ℝ) * height i ≤ den := by exact_mod_cast he.2
  unfold realOf
  rw [Set.mem_Icc, le_div_iff₀ den_pos, div_le_iff₀ den_pos]
  unfold tick at h1
  unfold den at h2 ⊢
  rw [show (0.265:ℝ) = 265 / 1000 by norm_num]
  simp only [Nat.cast_ofNat] at h1 h2 ⊢
  constructor <;> linarith

private lemma ceil_bound (x : Nat) :
    (x : ℝ) / tick ≤ ↑((x + 1099511627775) / tick : ℕ) := by
  have hh := Nat.div_add_mod (x + 1099511627775) tick
  have ht := Nat.mod_lt (x + 1099511627775) (by decide : 0 < tick)
  have h : x ≤ (x + 1099511627775) / tick * tick := by
    rw [Nat.mul_comm]
    unfold tick at *
    omega
  rw [div_le_iff₀ (by norm_num [tick] : 0 < (tick : ℝ))]
  exact_mod_cast h

private lemma cross_limits {h : ℕ} (hh : h ≤ den) :
    ((den:ℝ) - h) * (1 + 1/Real.sqrt 2) ≤ crossHi h ∧
    ((den:ℝ) - h) * (1 - 1/Real.sqrt 2) ≤ crossLo h := by
  have he : 1/Real.sqrt 2 = Real.sqrt 2 / 2 := by
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  have ht1 : Real.sqrt 2 ≤ 1554944255988 / (1099511627776 : ℝ) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have ht2 : 1554944255986 / (1099511627776 : ℝ) ≤ Real.sqrt 2 := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have h1 : 1 + 1/Real.sqrt 2 ≤ 1876983755770 / (tick : ℝ) := by
    rw [he]
    norm_num [tick]
    linarith
  have h2 : 1 - 1/Real.sqrt 2 ≤ 322039499783 / (tick : ℝ) := by
    rw [he]
    norm_num [tick]
    linarith
  have hh' : 0 ≤ (den:ℝ) - h := sub_nonneg.mpr (by exact_mod_cast hh)
  constructor
  · apply (mul_le_mul_of_nonneg_left h1 hh').trans
    have ht := ceil_bound ((den - h) * 1876983755770)
    rw [Nat.cast_mul, Nat.cast_sub hh, Nat.cast_ofNat, mul_div_assoc] at ht
    exact ht
  · apply (mul_le_mul_of_nonneg_left h2 hh').trans
    have ht := ceil_bound ((den - h) * 322039499783)
    rw [Nat.cast_mul, Nat.cast_sub hh, Nat.cast_ofNat, mul_div_assoc] at ht
    exact ht

def refSum (v : ℝ) (n : ℕ) :=
  squareEnergy (fun t => ((1+t) / (1+v)) ^ n) v

private lemma ref_sum_le {h : ℕ} (n : ℕ) (hh : h ≤ den) :
    0 ≤ refSum (realOf h) n ∧
    refSum (realOf h) n * (unscale h : ℝ)^n ≤ refCount h n := by
  let v := realOf h
  let A : ℝ := unscale h
  have hv : v * den = h := realOf_mul h
  have hv0 : 0 ≤ v := div_nonneg (Nat.cast_nonneg _) den_pos.le
  have ha : A = (1+v) * den := by
    dsimp [A, unscale]
    rw [Nat.cast_add, add_mul, one_mul, hv]
  have hpos : 0 < 1 + v := by linarith
  have hap : 0 < A := ha.symm ▸ mul_pos hpos den_pos
  have hscale (t : ℝ) : (1+t)/(1+v)*A = (1+t)*den := by
    rw [ha, ← mul_assoc, div_mul_cancel₀ _ hpos.ne']
  have h1 : (1+v)/(1+v)*A = A := by rw [div_self hpos.ne', one_mul]
  have h2 : (1+(2*v-1))/(1+v)*A = 2*(h:ℝ) := by rw [hscale, ← hv]; ring
  have h3 : (1+(-v+(1-v)/Real.sqrt 2))/(1+v)*A =
      ((den:ℝ)-h)*(1+1/Real.sqrt 2) := by rw [hscale, ← hv]; ring
  have h4 : (1+(-v-(1-v)/Real.sqrt 2))/(1+v)*A =
      ((den:ℝ)-h)*(1-1/Real.sqrt 2) := by rw [hscale, ← hv]; ring
  have heq : refSum v n * A^n =
      8 * A^n + 4 * (2*(h:ℝ))^n +
      8 * (((den:ℝ)-h)*(1+1/Real.sqrt 2))^n + 8 * (((den:ℝ)-h)*(1-1/Real.sqrt 2))^n := by
    unfold refSum squareEnergy
    simp only [add_mul, mul_assoc, ← mul_pow, h1, h2, h3, h4]
  have hg : (1 : ℝ) ≤ Real.sqrt 2 := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hh' : 0 ≤ (den:ℝ)-h := sub_nonneg.mpr (by exact_mod_cast hh)
  have hlo : 0 ≤ (1:ℝ)-1/Real.sqrt 2 :=
    sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < Real.sqrt 2)).2 (by linarith))
  have hhi : 0 ≤ (1:ℝ)+1/Real.sqrt 2 := by positivity
  constructor
  · apply nonneg_of_mul_nonneg_left _ (pow_pos hap n)
    rw [heq]
    positivity
  · rw [heq]
    have hc := cross_limits hh
    have h₃ := pow_le_pow_left₀ (mul_nonneg hh' hhi) hc.1 n
    have h₄ := pow_le_pow_left₀ (mul_nonneg hh' hlo) hc.2 n
    simp only [refCount, Nat.add_eq, Nat.mul_eq, Nat.pow_eq, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    unfold A
    linarith only [h₃, h₄]


lemma ref_check_sound {a n h y : ℕ} (ha : 1 < a) (hn : a ≤ n) (hh : h ≤ den)
    (hcheck : refCheck a n h y = true) :
    (1+realOf h) * (refSum (realOf h) n)^(1/(a:ℝ)) ≤ realOf y := by
  have hpos : 0 < (unscale h : ℝ) := by
    rw [unscale, Nat.add_eq, Nat.cast_add]
    exact add_pos_of_pos_of_nonneg den_pos (Nat.cast_nonneg _)
  have hval : (1+realOf h) * den = unscale h := by
    rw [unscale, Nat.add_eq, Nat.cast_add, add_mul, one_mul, realOf_mul]
  have hh' := ref_sum_le n hh
  have ha0 : a ≠ 0 := by omega
  simp only [refCheck, Nat.ble_eq, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq] at hcheck
  have hub : (refCount h n : ℝ) ≤ (y:ℝ)^a * (unscale h:ℝ)^(n-a) := by
    exact_mod_cast hcheck
  rw [show realOf y = (y:ℝ) / den from rfl, le_div_iff₀ den_pos, mul_right_comm, hval]
  apply le_of_pow_le_pow_left₀ (n := a) ha0 (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_right _ (pow_pos hpos (n-a))
  rw [mul_pow, one_div, Real.rpow_inv_natCast_pow hh'.1 ha0, mul_comm _ (refSum _ _),
    mul_assoc, ← pow_add, Nat.add_sub_of_le hn]
  exact hh'.2.trans hub

def RatioBound (a n : ℕ) (v Y : ℝ) :=
  n = 0 ∨ (a ≤ n ∧ (1+v) * (refSum v n) ^ (1/(a:ℝ)) ≤ Y)

lemma Band.row {w : Band} (hw : w.good = true) {i : ℕ} (hi : i < 70) :
    5 ≤ w.a ∧
    RatioBound w.a w.a (realOf (height i)) (realOf (pick w.first i)) ∧
    RatioBound w.a w.b (realOf (height i)) (realOf (pick w.last i)) := by
  simp only [good, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at hw
  obtain ⟨⟨ha,hb⟩,h⟩ := hw
  have hc (n : ℕ) (hn : i < n) (ht : w.all n = true) : w.cell i = true := by
    induction n with
    | zero => omega
    | succ j ih =>
      rw [all, Bool.and_eq_true] at ht
      rcases eq_or_lt_of_le (by omega : i ≤ j) with h' | h'
      · exact h'.symm ▸ ht.1
      · exact ih h' ht.2
  have hh : height i ≤ den := by
    have hz := (height_ok hi).2.trans (by norm_num : (1:ℝ)/3 ≤ 1)
    rw [realOf, div_le_iff₀ den_pos, one_mul] at hz
    exact_mod_cast hz
  have hh' := hc 70 hi h
  simp only [cell, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hh'
  refine ⟨ha, .inr ⟨le_rfl, ref_check_sound (by omega) le_rfl hh hh'.1⟩, ?_⟩
  rcases hb with he | hbe
  · exact .inl he
  rcases hh'.2 with he | hc'
  · exact .inl he
  exact .inr ⟨hbe, ref_check_sound (by omega) hbe hh hc'⟩

lemma RatioBound.support {a n : ℕ} (ha : 1 < a) {v Y : ℝ} (h : RatioBound a n v Y)
    (S β : ℝ) (hb : 0 ≤ β) :
    supportPower a S β v ((a:ℝ)/n) ≤
      S*(v-((a:ℝ)/n)*(1+v))+β*((a:ℝ)/n)*Y := by
  rcases h with hn | ⟨hn, h⟩
  · simp [supportPower, hn]
  have ha0 : (0:ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr := div_pos ha0 hn0
  unfold supportPower
  rw [ite_eq_right hr.ne']
  dsimp only
  rw [div_div_cancel₀ ha0.ne']
  simp_rw [Real.rpow_natCast]
  exact add_le_add le_rfl ((mul_assoc _ _ _).le.trans
    (mul_le_mul_of_nonneg_left h (mul_nonneg hb hr.le)))

end
end Sphere.Proofs.M729Work
