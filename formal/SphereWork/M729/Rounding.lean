import SphereWork.M729.Fixed
import SphereWork.M729.Affine

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-! Fixed-point error arithmetic in units of the last place. -/

def Close (d : ℕ) (x : ℝ) (u e : ℕ) : Prop :=
  |(u:ℝ) - (64+x)*d| ≤ e

structure Near (d : ℕ) (x : ℝ) (u m e : ℕ) : Prop where
  mag : |x| ≤ m
  err : Close d x u e

lemma sat_bound (a b : ℕ) {x e : ℝ} (hx : 0 ≤ x)
    (h : |(a:ℝ)-b-x| ≤ e) : |((a-b:ℕ):ℝ) - x| ≤ e := by
  rcases le_total b a with hab | hab
  · rwa [Nat.cast_sub hab]
  rw [Nat.sub_eq_zero_of_le hab, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hx]
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  linarith [abs_le.mp h]

lemma floor_bound (a k : ℕ) {x e : ℝ} (hk : 0 < k)
    (h : |(a:ℝ) - x*k| ≤ e*k) :
    |((a/k:ℕ):ℝ)-x| ≤ e+1 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h1 : ((a/k:ℕ):ℝ) * k ≤ a := by exact_mod_cast Nat.div_mul_le_self a k
  have h2 : (a:ℝ) ≤ ((a/k:ℕ):ℝ) * k + k := by
    have hm := Nat.div_add_mod a k
    have hr := Nat.mod_lt a hk
    rw [mul_comm] at hm
    exact_mod_cast (by omega : a ≤ a / k * k + k)
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ hk' <;> linarith [abs_le.mp h]

lemma Close.weaken {d x v e f} (h : Close d x v e) (hef : e ≤ f) : Close d x v f :=
  le_trans h (by exact_mod_cast hef : (e:ℝ) ≤ f)

lemma Close.add {d x y u v e f} (hx : Close d x u e) (hy : Close d y v f)
    (ht : -64 ≤ x+y) : Close d (x+y) (ad d u v) (e+f) := by
  unfold Close ad base
  rw [Nat.sub_eq, Nat.add_eq, Nat.mul_eq, Nat.cast_add]
  apply sat_bound _ _ (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, abs_le]
  unfold Close at hx hy
  constructor <;> linarith [abs_le.mp hx, abs_le.mp hy]

lemma Close.sub {d x y u v e f} (hx : Close d x u e) (hy : Close d y v f)
    (ht : -64 ≤ x-y) : Close d (x-y) (sb d u v) (e+f) := by
  unfold Close sb base
  rw [Nat.sub_eq, Nat.add_eq, Nat.mul_eq, Nat.cast_add]
  apply sat_bound _ _ (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, abs_le]
  unfold Close at hx hy
  constructor <;> linarith [abs_le.mp hx, abs_le.mp hy]

lemma Close.neg {d x u e} (hx : Close d x u e) (ht : x ≤ 64) :
    Close d (-x) (ng d u) e := by
  unfold Close ng
  rw [Nat.sub_eq, Nat.mul_eq]
  apply sat_bound _ _ (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  rw [Nat.cast_mul, Nat.cast_ofNat, abs_le]
  unfold Close at hx
  constructor <;> linarith [abs_le.mp hx]

private lemma abs_mul_upper {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

set_option maxHeartbeats 800000 in
lemma Close.mul_limited {d x y u v m n e f z} (hx : Close d x u e) (hy : Close d y v f)
    (hx' : |x| ≤ (m:ℕ)) (hy' : (e:ℝ)*|y| ≤ (n:ℕ)) (ht : -64 ≤ x*y)
    (hd : 0 < d) (hf : e*f ≤ z*d) :
    Close d (x*y) (ml d u v) (n+f*m+z+1) := by
  let a := (u:ℝ)-(64+x)*d
  let b := (v:ℝ)-(64+y)*d
  have h₁ : |a*b| ≤ (z:ℝ)*d := (abs_mul_upper hx hy).trans (by exact_mod_cast hf)
  have h₂ := (abs_mul_upper (show |a| ≤ e from hx) (le_refl |y|)).trans hy'
  have h₃ := abs_mul_upper (show |b| ≤ f from hy) hx'
  have h₄ := abs_mul_upper ((abs_add_le _ _).trans (add_le_add h₂ h₃))
    (le_of_eq (abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)))
  have h₅ := (abs_add_le _ _).trans (add_le_add h₁ h₄)
  have ht' : 0 ≤ (64+x*y)*(d:ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  unfold Close ml base
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.cast_add, Nat.cast_mul]
  rw [Nat.cast_one]
  apply floor_bound _ d hd
  apply sat_bound _ _ (mul_nonneg ht' (Nat.cast_nonneg _))
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  unfold a b at h₅
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₅]

lemma Close.mul_cost {d x y u v m n e f z} (hx : Close d x u e) (hy : Close d y v f)
    (hx' : |x| ≤ (m:ℕ)) (hy' : |y| ≤ (n:ℕ)) (ht : -64 ≤ x*y)
    (hd : 0 < d) (hf : e*f ≤ z*d) :
    Close d (x*y) (ml d u v) (e*n+f*m+z+1) := by
  apply hx.mul_limited hy hx' _ ht hd hf
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg _)

lemma Close.mul {d x y u v m n e f} (hx : Close d x u e) (hy : Close d y v f)
    (hx' : |x| ≤ (m:ℕ)) (hy' : |y| ≤ (n:ℕ)) (ht : -64 ≤ x*y)
    (hd : 0 < d) (hf : e*f ≤ d) :
    Close d (x*y) (ml d u v) (e*n+f*m+2) :=
  hx.mul_cost hy hx' hy' ht hd (z := 1) (by simpa only [one_mul] using hf)

namespace Near

variable {d u v m n e f : ℕ} {x y : ℝ}

lemma widen (h : Near d x u m e) (hm : m ≤ n := by decide) (he : e ≤ f := by decide) :
    Near d x u n f :=
  ⟨h.mag.trans (by exact_mod_cast hm), h.err.weaken he⟩

lemma sharpen (h : Near d x u m e) (hm : |x| ≤ (n:ℝ)) :
    Near d x u n e := ⟨hm, h.err⟩

lemma add (h : Near d x u m e) (k : Near d y v n f)
    (hb : m+n ≤ 64 := by decide) :
    Near d (x+y) (ad d u v) (m+n) (e+f) := by
  have hh := (abs_add_le _ _).trans (add_le_add h.mag k.mag)
  have h' : (m:ℝ)+n ≤ 64 := by exact_mod_cast hb
  exact ⟨by simpa only [Nat.cast_add] using hh, h.err.add k.err (by linarith [abs_le.mp hh])⟩

lemma sub (h : Near d x u m e) (k : Near d y v n f)
    (hb : m+n ≤ 64 := by decide) :
    Near d (x-y) (sb d u v) (m+n) (e+f) := by
  have hh := (abs_sub _ _).trans (add_le_add h.mag k.mag)
  have h' : (m:ℝ)+n ≤ 64 := by exact_mod_cast hb
  exact ⟨by simpa only [Nat.cast_add] using hh, h.err.sub k.err (by linarith [abs_le.mp hh])⟩

lemma neg (h : Near d x u m e) (hb : m ≤ 64 := by decide) :
    Near d (-x) (ng d u) m e := by
  have h' : (m:ℝ) ≤ 64 := by exact_mod_cast hb
  exact ⟨by rw [abs_neg]; exact h.mag, h.err.neg ((le_abs_self _).trans (h.mag.trans h'))⟩

lemma mul (h : Near d x u m e) (k : Near d y v n f)
    (hb : m*n ≤ 64 := by decide) (hd : 0 < d := by decide)
    (hf : e*f ≤ d := by decide) :
    Near d (x*y) (ml d u v) (m*n) (e*n+f*m+2) := by
  have hh := abs_mul_upper h.mag k.mag
  have h' : (m:ℝ)*n ≤ 64 := by exact_mod_cast hb
  exact ⟨by simpa only [Nat.cast_mul] using hh,
    h.err.mul k.err h.mag k.mag (by linarith [abs_le.mp hh]) hd hf⟩
end Near

end
end Sphere.Proofs.M729Work
