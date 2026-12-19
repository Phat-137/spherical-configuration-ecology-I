import SphereWork.M721.PairedPowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The finite interval checker divides every force row by 1.4 at each
recurrence step. Prove once that the computed matrix at degree n is
scaled by the common positive factor rather than a different per-row one. -/
noncomputable section
namespace Sphere.Proofs.M721Work

def scaledPairState (g t w : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | n+1 =>
    let p := scaledPairState g t w n
    ((t*p.1+w^2*p.2)/g,(p.1+t*p.2)/g)

theorem scaledPair_exact {g : ℝ} (hg : g ≠ 0) (t w : ℝ) (n : ℕ) :
    scaledPairState g t w n=(pairS t w n/g^n,pairL t w n/g^n) := by
  induction n with
  | zero => simp [scaledPairState,pairS,pairL,pairState]
  | succ n ih =>
    simp only [scaledPairState,ih,pairS_succ,pairL_succ,pow_succ]
    congr 1 <;> field_simp [hg,pow_ne_zero n hg] <;> ring

def scaledSingleRow (g t : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => scaledSingleRow g t n*t/g

theorem scaledSingle_exact {g : ℝ} (hg : g ≠ 0) (t : ℝ) (n : ℕ) :
    scaledSingleRow g t n=t^n/g^n := by
  induction n with
  | zero => simp [scaledSingleRow]
  | succ n ih =>
    simp only [scaledSingleRow,ih,pow_succ]
    field_simp [hg,pow_ne_zero n hg] <;> ring

lemma scaled_positive {g Q : ℝ} (hg : 0<g) (n : ℕ) (hQ : 0<Q/g^n) : 0<Q :=
  by simpa only [zero_mul] using (lt_div_iff₀ (pow_pos hg n)).mp hQ

lemma scaled_nonnegative {g Q : ℝ} (hg : 0<g) (n : ℕ) (hQ : 0≤Q/g^n) : 0≤Q :=
  by simpa only [zero_mul] using (le_div_iff₀ (pow_pos hg n)).mp hQ

end Sphere.Proofs.M721Work
