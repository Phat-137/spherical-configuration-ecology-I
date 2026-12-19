import SphereWork.M715.Hinges
import ReplayCore

noncomputable section
namespace Sphere.M715
open Sphere.Tasks Sphere.SevenSlope Sphere.Numerics

private abbrev S : ℝ := 68719476736

def decode (n : ℤ) : ℝ := (n:ℝ)/S

variable {m : ℕ} {g z l : Fin m → ℤ} {w c d : ℤ}

def triples (g z l : Fin m → ℤ) := List.ofFn (fun i => (g i,z i,l i))

private lemma eval_sum (b t : Fin m → ℤ) (u : ℤ) :
    ((∑ i, b i * max 0 (t i-u) : ℤ) : ℝ) =
      S^2*truncPower (decode ∘ b) (decode ∘ t) 1 (decode u) := by
  unfold truncPower
  rw [Int.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Int.cast_mul,Int.cast_max,Int.cast_zero,Int.cast_sub,Function.comp_apply,pow_one,decode]
  rw [← sub_div,show max (0:ℝ) (((t i:ℝ)-u)/S) = max 0 ((t i:ℝ)-u)/S by
    rw [← max_div_div_right (show 0 ≤ S by norm_num [S]),zero_div]]
  unfold S
  ring

theorem high_kink (ok : kink true w c d (triples g z l) = true) :
    0 ≤ line (decode ∘ g) (decode ∘ z) 0 0 (decode w) := by
  simp only [kink,triples,ite_true,zero_add,List.map_ofFn,List.sum_ofFn,
    Function.comp_apply,decide_eq_true_eq] at ok
  have h := Int.cast_nonneg (R := ℝ) ok
  rw [eval_sum] at h
  simp only [line,zero_mul,zero_add]
  exact nonneg_of_mul_nonneg_right h (by norm_num [S])

theorem low_kink (ok : kink false w c d (triples g z l) = true) :
    0 ≤ line (decode ∘ g) (-(decode ∘ l)) (decode d) (decode c) (-decode w) := by
  simp only [kink,triples,Bool.false_eq_true,ite_false,List.map_ofFn,List.sum_ofFn,
    Function.comp_apply,decide_eq_true_eq] at ok
  have he := eval_sum g (-l) (-w)
  simp only [Pi.neg_apply,neg_sub_neg] at he
  have hl : decode ∘ (-l) = -(decode ∘ l) := by
    ext i
    simp [decode,neg_div]
  rw [hl,show decode (-w) = -decode w by simp [decode,neg_div]] at he
  have h := Int.cast_nonneg (R := ℝ) ok
  rw [Int.cast_add,he,Int.cast_sub,Int.cast_mul,Int.cast_mul] at h
  unfold line
  unfold decode S at h ⊢
  norm_num at h
  linarith only [h]

private theorem decode_le {i j : ℤ} : decode i ≤ decode j ↔ i ≤ j := by
  unfold decode
  rw [div_le_div_iff_of_pos_right (show 0 < S by norm_num [S]),Int.cast_le]

private theorem decode_pos {i : ℤ} : 0 < decode i ↔ 0 < i := by
  unfold decode
  rw [lt_div_iff₀ (show 0 < S by norm_num [S]),zero_mul,Int.cast_pos]

theorem kink_direction (old : M404) {b t : Fin m → ℝ}
    (strictRow : strict d c = true)
    (mass : decode d ≤ ∑ i, b i) (moment : decode c ≤ ∑ i, b i*t i)
    (hg : ∀ i, decode (g i) ≤ b i)
    (hz : ∀ i, if 0 ≤ g i then decode (z i) ≤ t i else t i ≤ decode (z i))
    (hl : ∀ i, if 0 ≤ g i then t i ≤ decode (l i) else decode (l i) ≤ t i)
    (split : w < 0)
    (right : kink true w c d (triples g z l) = true)
    (left : kink false w c d (triples g z l) = true)
    (rk : ∀ i, 0 < g i → w ≤ z i → kink true (z i) c d (triples g z l) = true)
    (lk : ∀ i, 0 < g i → l i ≤ w → kink false (l i) c d (triples g z l) = true) :
    0 ≤ ∑ i, b i ∧ 0 < ∑ i, b i*(1+t i) ∧ Breaks b t := by
  simp only [strict, decide_eq_true_eq] at strictRow
  have ha : 0 ≤ decode d := div_nonneg (Int.cast_nonneg strictRow.1) (by norm_num [S])
  have hc : 0 < decode d + decode c := by
    rw [show decode d + decode c = decode (d+c) by simp [decode,add_div]]
    exact decode_pos.mpr strictRow.2
  refine ⟨ha.trans mass,?_,?_⟩
  · simp only [mul_add,mul_one,Finset.sum_add_distrib]
    exact hc.trans_le (add_le_add mass moment)
  have hs : decode w ≤ 0 := le_of_not_gt (fun h => (not_lt_of_ge split.le) (decode_pos.mp h))
  apply split_breaks (g := decode ∘ g) (z := decode ∘ z) (l := decode ∘ l) old hs ha hc.le mass moment hg
  · intro i
    simpa only [Function.comp_apply,show (0:ℝ) = decode 0 by simp [decode],decode_le] using hz i
  · intro i
    simp only [Function.comp_apply,show (0:ℝ) = decode 0 by simp [decode],decode_le,neg_le_neg_iff]
    exact hl i
  · exact high_kink right
  · exact low_kink left
  · intro i h1 h2
    exact high_kink (rk i (decode_pos.mp h1) (decode_le.mp h2))
  · intro i h1 h2
    exact low_kink (lk i (decode_pos.mp h1) (decode_le.mp h2))

end Sphere.M715

