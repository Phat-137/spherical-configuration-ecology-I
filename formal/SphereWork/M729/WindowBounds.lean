import SphereWork.M729.Windows
import SphereWork.M729.LineModels

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

def Window.Contains (a : Window) (x : ℝ) : Prop :=
  (a.l:ℝ)-a.ln ≤ x*den ∧ x*den ≤ (a.h:ℝ)-a.hn

lemma window_ok {g : Line} {x a b : ℝ} (h : Atom g x a b) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    (window g).Contains x := by
  have hm := h.range ha hb
  simp only [Nat.cast_ofNat, abs_le] at hm
  simp only [Window.Contains, window, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat]
  constructor <;> linarith only [hm]

lemma milli_eq (n : ℕ) : (milli n:ℝ) = n / (1000:ℝ) * den := by
  rw [milli, Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat, den, Nat.cast_ofNat]
  ring

namespace Window.Contains

variable {a b : Window} {x y : ℝ} {t : ℕ}

lemma add (hx : a.Contains x) (hy : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [Contains, Window.add, Nat.add_eq, Nat.cast_add] at *
  constructor <;> linarith

lemma neg (hx : a.Contains x) : a.neg.Contains (-x) := by
  simp only [Contains, Window.neg] at *
  constructor <;> linarith

lemma sub (hx : a.Contains x) (hy : b.Contains y) : (a.sub b).Contains (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma greater (hx : a.Contains x) (h : a.gt t = true) : t / (1000:ℝ) < x := by
  simp only [gt, Nat.ble_eq, Nat.add_eq] at h
  have ht : (a.ln:ℝ) + milli t + 1 ≤ a.l := by exact_mod_cast h
  rw [milli_eq] at ht
  apply lt_of_mul_lt_mul_right _ den_pos.le
  linarith only [ht,hx.1]

lemma less (hx : a.Contains x) (h : a.lt t = true) : x < t / (1000:ℝ) := by
  simp only [lt, Nat.ble_eq, Nat.add_eq] at h
  have ht : (a.h:ℝ) + 1 ≤ a.hn + (milli t:ℝ) := by exact_mod_cast h
  rw [milli_eq] at ht
  apply lt_of_mul_lt_mul_right _ den_pos.le
  linarith only [ht,hx.2]

lemma abs_lt (hx : a.Contains x) (h : a.absLt t = true) : |x| < t / (1000:ℝ) := by
  rw [absLt, Bool.and_eq_true] at h
  rw [_root_.abs_lt]
  exact ⟨neg_lt.mp (hx.neg.less h.2), hx.less h.1⟩

lemma lower (hx : a.Contains x) (h : a.gt t = true) : realOf a.lo ≤ x := by
  simp only [gt, Nat.ble_eq, Nat.add_eq] at h
  rw [realOf, div_le_iff₀ den_pos, lo, Nat.sub_eq, Nat.cast_sub (by omega : a.ln ≤ a.l)]
  exact hx.1

lemma upper (hx : a.Contains x) : x ≤ realOf a.hi := by
  rw [realOf, le_div_iff₀ den_pos, hi, Nat.sub_eq]
  apply hx.2.trans
  rw [sub_le_iff_le_add, ← Nat.cast_add, Nat.cast_le]
  omega

end Window.Contains

private lemma ellipse_val (x y : ℕ) :
    (ellipse x y:ℝ) = (2*(realOf x)^2+(realOf y)^2)*(den:ℝ)^2 := by
  simp only [ellipse, Nat.add_eq, Nat.mul_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  rw [add_mul, mul_assoc (2:ℝ), ← mul_pow, ← mul_pow, realOf_mul, realOf_mul]
  ring

private lemma plus70 (x : ℕ) : realOf (x + milli 70) = realOf x + 70/1000 := by
  rw [realOf_add, show realOf (milli 70) = (milli 70:ℝ)/den from rfl,
    milli_eq, mul_div_cancel_right₀ _ den_pos.ne']
  norm_num

private lemma minus70 (x : ℕ) : realOf x - 70/1000 ≤ realOf (x - milli 70) := by
  apply le_of_mul_le_mul_right _ den_pos
  rw [sub_mul, realOf_mul, realOf_mul]
  have ht : (x:ℝ)-milli 70 ≤ ((x-milli 70:ℕ):ℝ) := by
    rw [sub_le_iff_le_add, ← Nat.cast_add, Nat.cast_le]
    omega
  rwa [milli_eq, Nat.cast_ofNat] at ht

lemma root_bounds {b m : Window} {x y : ℝ} (hb : b.Contains x) (hm : m.Contains y)
    (hx : b.gt 932 = true) (h : nearRoot b m = true) :
    70/1000 < y ∧ 4 < 2*(y+70/1000)^2+x^2 ∧ 2*(y-70/1000)^2+x^2 < 4 := by
  simp only [nearRoot, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.mul_eq,
    Nat.sub_eq] at h
  obtain ⟨⟨h₀,h₁⟩,h₂⟩ := h
  have h₃ : 4*((den:ℝ)*den)+1 ≤ ellipse (m.lo + milli 70) b.lo := by exact_mod_cast h₁
  have h₄ : (ellipse (m.hi - milli 70) b.hi:ℝ)+1 ≤ 4*((den:ℝ)*den) := by exact_mod_cast h₂
  rw [ellipse_val, plus70] at h₃
  rw [ellipse_val] at h₄
  have hy := hm.greater h₀
  have hx' := hb.greater hx
  rw [Nat.cast_ofNat] at hx' hy
  refine ⟨hy, ?_, ?_⟩
  · have ha : 4 < 2*(realOf m.lo + 70/1000)^2 + realOf b.lo ^ 2 := by
      apply lt_of_mul_lt_mul_right _ (sq_nonneg (den:ℝ))
      linarith only [h₃]
    exact ha.trans_le (add_le_add
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg (realOf_nonneg m.lo) (by norm_num))
          (show realOf m.lo + 70/1000 ≤ y + 70/1000 by linarith [hm.lower h₀]) 2) (by norm_num))
      (pow_le_pow_left₀ (realOf_nonneg b.lo) (hb.lower hx) 2))
  · have ha : 2*(realOf (m.hi - milli 70))^2 + realOf b.hi ^ 2 < 4 := by
      apply lt_of_mul_lt_mul_right _ (sq_nonneg (den:ℝ))
      linarith only [h₄]
    exact lt_of_le_of_lt (add_le_add
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr hy.le)
          ((show y-70/1000 ≤ realOf m.hi-70/1000 by linarith [hm.upper]).trans (minus70 m.hi)) 2) (by norm_num))
      (pow_le_pow_left₀ (by linarith : 0 ≤ x) hb.upper 2)) ha

end
end Sphere.Proofs.M729Work
