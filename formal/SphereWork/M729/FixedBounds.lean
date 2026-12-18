import SphereWork.M729.Rounding
import SphereWork.M729.Projection

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

lemma bias_real : (bias:ℝ) = 64 * den := by rw [bias, Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat]

lemma liftCoord_mul (v : ℕ) : liftCoord v * den = (v:ℝ) - bias :=
  div_mul_cancel₀ _ den_pos.ne'

lemma Close.dist {x u e} (hx : Close den x u e) : |liftCoord u - x| ≤ realOf e := by
  rw [realOf, le_div_iff₀ den_pos, ← abs_of_pos den_pos, ← abs_mul, sub_mul, liftCoord_mul,
    bias_real, show (u:ℝ)-64*den-x*den = u-(64+x)*den by ring]
  exact hx

lemma Close.pos {d x u e} (h : Close d x u e) :
    Close d (max 0 x) (takePos d u) e := by
  unfold Close takePos base at *
  rw [Nat.mul_eq, Nat.cast_max, Nat.cast_mul, Nat.cast_ofNat]
  rw [abs_le] at *
  rcases le_total (0:ℝ) x with hx | hx <;>
    rcases le_total (64*(d:ℝ)) (u:ℝ) with hu | hu
  · rwa [max_eq_right hx, max_eq_right hu]
  · rw [max_eq_right hx, max_eq_left hu]
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) e]
  · rw [max_eq_left hx, max_eq_right hu]
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) e]
  · rw [max_eq_left hx, max_eq_left hu]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) e]

lemma Close.abs {d x u e} (h : Close d x u e) : Close d |x| (ab d u) e := by
  unfold Close ab enc
  rw [Nat.add_eq, Nat.cast_add, delta_cast, base, Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat]
  have h' : |(u:ℝ)-64*d-x*d| ≤ e := by rw [show (u:ℝ)-64*d-x*d = u-(64+x)*d by ring]; exact h
  have hh := (abs_abs_sub_abs_le_abs_sub ((u:ℝ)-64*d) (x*d)).trans h'
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)] at hh
  rw [abs_sub_comm (64*(d:ℝ))]
  convert hh using 2
  ring

lemma Close.divide {d x u e} (h : Close d x u e) (k : ℕ) (hk : 0 < k) :
    Close d (x/(k:ℝ)) (dn d k u) (e+1) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  unfold Close dn base
  rw [Nat.cast_add, Nat.cast_one, Nat.add_eq, Nat.mul_eq, Nat.mul_eq, Nat.sub_eq]
  apply floor_bound _ _ hk
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one, Nat.cast_ofNat]
  have he : (e:ℝ) ≤ (e:ℝ)*k := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (by exact_mod_cast hk : (1:ℝ) ≤ k)
  apply le_trans _ he
  unfold Close at h
  convert h using 2
  field_simp
  ring

lemma Close.max {d x y u v e f} (h : Close d x u e) (k : Close d y v f) :
    Close d (max x y) (max u v) (max e f) := by
  unfold Close at *
  rw [Nat.cast_max, Nat.cast_max]
  have h1 := abs_le.mp (h.trans (le_max_left (e:ℝ) f))
  have h2 := abs_le.mp (k.trans (le_max_right (e:ℝ) f))
  rw [abs_le]
  rcases le_total x y with hh | hh
  · rw [max_eq_right hh]
    refine ⟨by linarith [le_max_right (u:ℝ) v], sub_le_iff_le_add.mpr (max_le ?_ ?_)⟩
    · nlinarith [Nat.cast_nonneg (α := ℝ) d]
    · linarith
  · rw [max_eq_left hh]
    refine ⟨by linarith [le_max_left (u:ℝ) v], sub_le_iff_le_add.mpr (max_le ?_ ?_)⟩
    · linarith
    · nlinarith [Nat.cast_nonneg (α := ℝ) d]

namespace Near

variable {d u v m n e f : ℕ} {x y : ℝ}

lemma encode_val (h : |realOf u| ≤ (m:ℝ)) :
    Near den (realOf u) (encode u) m 0 := by
  refine ⟨h, ?_⟩
  unfold Close
  change |((bias+u:ℕ):ℝ) - (64 + realOf u)*den| ≤ (0:ℕ)
  rw [Nat.cast_add, add_mul, realOf_mul, bias_real, sub_self, abs_zero, Nat.cast_zero]

lemma const (h : |x| ≤ (m:ℝ)) (k : (u:ℝ) = (64+x)*den) : Near den x u m 0 := by
  refine ⟨h, ?_⟩
  unfold Close
  rw [k, sub_self, abs_zero, Nat.cast_zero]

lemma abs (h : Near d x u m e) : Near d |x| (ab d u) m e :=
  ⟨by rw [abs_abs]; exact h.mag, h.err.abs⟩

lemma pos (h : Near d x u m e) : Near d (max 0 x) (takePos d u) m e := by
  refine ⟨?_, h.err.pos⟩
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le (Nat.cast_nonneg _) ((le_abs_self _).trans h.mag)

lemma div (h : Near d x u m e) (k : ℕ) (hk : 0 < k := by decide) :
    Near d (x/(k:ℝ)) (dn d k u) m (e+1) := by
  refine ⟨?_, h.err.divide k hk⟩
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast hk : (1:ℝ) ≤ k)).trans h.mag

lemma max (h : Near d x u m e) (k : Near d y v m f) :
    Near d (max x y) (max u v) m (max e f) := by
  refine ⟨?_, h.err.max k.err⟩
  rcases le_total x y with h' | h'
  · rw [max_eq_right h']; exact k.mag
  · rw [max_eq_left h']; exact h.mag
end Near

lemma fixed_zero : Near den 0 bias 0 0 :=
  Near.const (by norm_num) (by rw [bias_real, add_zero])

lemma fixed_one : Near den 1 (encode den) 1 0 := by
  apply Near.const (by norm_num)
  rw [encode, enc, Nat.add_eq, Nat.cast_add]
  change (bias:ℝ)+den = _
  rw [bias_real]
  ring

end
end Sphere.Proofs.M729Work
