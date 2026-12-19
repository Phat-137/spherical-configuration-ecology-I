import SphereWork.M721.PairedPowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Tail envelopes for the suppressed rows. The proof uses the two-state
recurrence directly, so it also covers exactly coincident shifted edges. -/
noncomputable section
namespace Sphere.Proofs.M721Work

lemma pairS_lower {t w : ℝ} (ht : 0≤t) (n : ℕ) :
    t^n ≤ pairS t w n := by
  induction n with
  | zero => simp [pairS,pairState]
  | succ n ih =>
    rw [pow_succ,pairS_succ,mul_comm (t^n) t]
    exact (mul_le_mul_of_nonneg_left ih ht).trans
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (pair_nonnegative w ht n).2))

lemma pairS_upper {t w : ℝ} (ht : 0≤t) (hw : 0≤w) (n : ℕ) :
    pairS t w n ≤ (t+w)^n := by
  rw [←pair_plus]
  exact le_add_of_nonneg_right (mul_nonneg hw (pair_nonnegative w ht n).2)

lemma pairL_upper_power {t w : ℝ} (ht : 0≤t) (hw : 0≤w) (n : ℕ) :
    pairL t w (n+1) ≤ ((n:ℝ)+1)*(t+w)^n := by
  induction n with
  | zero => simp [pairL,pairState]
  | succ n ih =>
    have htw : 0≤t+w := add_nonneg ht hw
    have hmul :
        t*pairL t w (n+1) ≤ (t+w)*(((n:ℝ)+1)*(t+w)^n) := by
      apply (mul_le_mul_of_nonneg_left ih ht).trans
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hw)
        (mul_nonneg (by positivity) (pow_nonneg htw n))
    rw [pairL_succ t w (n+1)]
    calc
      _ ≤ (t+w)^(n+1)+(t+w)*(((n:ℝ)+1)*(t+w)^n) :=
        add_le_add (pairS_upper ht hw (n+1)) hmul
      _ = _ := by rw [Nat.cast_succ,pow_succ]; ring

private lemma weighted_geo_step {s : ℝ} (h0 : 0≤s) (h1 : s≤1)
    {m n : ℕ} (hm : ((m:ℝ)+1)*s ≤ (m:ℝ)) (hn : m≤n+1) :
    ((n:ℝ)+2)*s^(n+1) ≤ ((n:ℝ)+1)*s^n := by
  have hmn : (m:ℝ)≤(n:ℝ)+1 := by exact_mod_cast hn
  have ha := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hmn)
  have hstep : ((n:ℝ)+2)*s ≤ (n:ℝ)+1 := by nlinarith only [ha,hm]
  calc
    ((n:ℝ)+2)*s^(n+1) = (((n:ℝ)+2)*s)*s^n := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hstep (pow_nonneg h0 _)

lemma weighted_geo_decay {s : ℝ} (h0 : 0≤s) (h1 : s≤1)
    {m n : ℕ} (hm : ((m:ℝ)+1)*s ≤ (m:ℝ)) (hn : m≤n) :
    ((n:ℝ)+1)*s^n ≤ ((m:ℝ)+1)*s^m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => simp
  | succ k ih =>
    have h : m ≤ m+k+1 := by omega
    have hs := weighted_geo_step h0 h1 hm h
    rw [Nat.add_succ,Nat.cast_succ]
    exact (by
      convert hs using 2 <;> ring :
      (((m+k:ℕ):ℝ)+1+1)*s^(m+k+1) ≤ (((m+k:ℕ):ℝ)+1)*s^(m+k)).trans ih

/-- Dividing an L row by the dominant S row is safe when the dominant
base is positive. The endpoint m=49 gives the start degree m+1=50. -/
lemma pairL_tail_ratio {t w T W σ : ℝ} (ht : 0≤t) (hw : 0≤w) (hT : 0<T)
    (hσ0 : 0≤σ) (hσ1 : σ≤1) (hbase : t+w≤σ*T)
    {m n : ℕ} (hstart : ((m:ℝ)+1)*σ≤(m:ℝ)) (hn : m≤n) :
    pairL t w (n+1) / pairS T W (n+1) ≤ ((m:ℝ)+1)*σ^m/T := by
  have hz : 0<T^(n+1) := pow_pos hT _
  have hs : 0<pairS T W (n+1) := hz.trans_le (pairS_lower hT.le _)
  have hL : pairL t w (n+1) ≤ (((n:ℝ)+1)*σ^n)*T^n := calc
    _ ≤ ((n:ℝ)+1)*(t+w)^n := pairL_upper_power ht hw _
    _ ≤ ((n:ℝ)+1)*(σ*T)^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg ht hw) hbase n) (by positivity)
    _ = _ := by rw [mul_pow]; ring
  have hW : (((n:ℝ)+1)*σ^n)*T^n ≤ (((m:ℝ)+1)*σ^m)*T^n :=
    mul_le_mul_of_nonneg_right (weighted_geo_decay hσ0 hσ1 hstart hn) (pow_nonneg hT.le _)
  apply (div_le_iff₀ hs).mpr
  refine hL.trans (hW.trans ?_)
  have hcoef : 0 ≤ ((m:ℝ)+1)*σ^m/T :=
    div_nonneg (mul_nonneg (by positivity) (pow_nonneg hσ0 _)) hT.le
  have he : (((m:ℝ)+1)*σ^m)*T^n = (((m:ℝ)+1)*σ^m/T)*T^(n+1) := by
    rw [pow_succ]
    field_simp [hT.ne'] <;> ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (pairS_lower hT.le _) hcoef

/-- Starting at degree m + 1, a single measured ratio lower bound
continues to hold. The polynomial difference is (n - m)(t - w). -/
lemma tail_ratio_monotone {t w : ℝ} (ht : 0<t) (hw : 0≤w) (hwt : w≤t)
    {m n : ℕ} (hmn : m≤n) :
    ((m:ℝ)+1)/(t+(m:ℝ)*w) ≤ ((n:ℝ)+1)/(t+(n:ℝ)*w) := by
  have hm : 0<t+(m:ℝ)*w := add_pos_of_pos_of_nonneg ht (mul_nonneg (by positivity) hw)
  have hn : 0<t+(n:ℝ)*w := add_pos_of_pos_of_nonneg ht (mul_nonneg (by positivity) hw)
  apply (div_le_div_iff₀ hm hn).mpr
  have hn' : (m:ℝ)≤(n:ℝ) := by exact_mod_cast hmn
  nlinarith only [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hwt)]

lemma pair_L_tail_lower {t w : ℝ} (ht : 0<t) (hw : 0≤w) (hwt : w≤t)
    {m n : ℕ} (hmn : m≤n) :
    ((((m:ℝ)+1)/(t+(m:ℝ)*w))*pairS t w (n+1)) ≤ pairL t w (n+1) := by
  have hS := (pair_nonnegative w ht.le (n+1)).1
  exact (mul_le_mul_of_nonneg_right (tail_ratio_monotone ht hw hwt hmn) hS).trans
    (pair_L_lower_div ht hw hwt n)

private lemma powers_contract {σ : ℝ} (h0 : 0≤σ) (h1 : σ≤1) {m n : ℕ} (hn : m≤n) :
    σ^n≤σ^m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ,pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg h0 _) h1).trans ih

lemma pairS_tail_ratio {t w T W σ : ℝ} (ht : 0≤t) (hw : 0≤w) (hT : 0<T)
    (hσ0 : 0≤σ) (hσ1 : σ≤1) (hbase : t+w≤σ*T)
    {m n : ℕ} (hn : m≤n) : pairS t w n/pairS T W n ≤ σ^m := by
  have hs : 0<pairS T W n := (pow_pos hT n).trans_le (pairS_lower hT.le n)
  apply (div_le_iff₀ hs).mpr
  calc
    pairS t w n ≤ (t+w)^n := pairS_upper ht hw n
    _ ≤ (σ*T)^n := pow_le_pow_left₀ (add_nonneg ht hw) hbase n
    _ = σ^n*T^n := mul_pow σ T n
    _ ≤ σ^m*T^n := mul_le_mul_of_nonneg_right (powers_contract hσ0 hσ1 hn) (pow_nonneg hT.le n)
    _ ≤ σ^m*pairS T W n := mul_le_mul_of_nonneg_left (pairS_lower hT.le n) (pow_nonneg hσ0 m)

end Sphere.Proofs.M721Work
