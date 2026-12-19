import SphereWork.M721.PairedPowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebra used on both sides of the H-sign split, with the first-family
estimate separate so that taking the near endpoint does not require
dividing by an interval lower bound for d. -/
noncomputable section
namespace Sphere.Proofs.M721Work

lemma positiveH_square {p q X D : ℝ} (hpq : p<q) :
    p*X^2-q*(X-D)^2 ≤ (p*q/(q-p))*D^2 := by
  have hn : 0<q-p := sub_pos.mpr hpq
  have he : (p*q/(q-p))*D^2-(p*X^2-q*(X-D)^2) =
      ((q-p)*X-q*D)^2/(q-p) := by
    field_simp [hn.ne'] <;> ring
  exact sub_nonneg.mp (by rw [he]; exact div_nonneg (sq_nonneg _) hn.le)

lemma negativeH_square {e r P Z : ℝ} (he : 0≤e) (her : e<r) :
    -(e*P^2/(r-e)) ≤ (P-r*Z)^2-e*r*Z^2 := by
  have hw : 0<r-e := sub_pos.mpr her
  have hf :
      ((P-r*Z)^2-e*r*Z^2) - (-(e*P^2/(r-e))) = r/(r-e)*((r-e)*Z-P)^2 := by
    field_simp [hw.ne'] <;> ring
  exact sub_nonneg.mp (by
    rw [hf]
    exact mul_nonneg (div_nonneg (he.trans her.le) hw.le) (sq_nonneg _))

lemma negative_mixed_bound {eta X D : ℝ} (h : 0<eta) :
    -2*X*D ≤ eta*X^2+D^2/eta := by
  have hf : eta*X^2+D^2/eta-(-2*X*D) = (eta*X+D)^2/eta := by
    field_simp [h.ne'] <;> ring
  exact sub_nonneg.mp (by rw [hf]; exact div_nonneg (sq_nonneg _) h.le)

lemma tinyH_square {H K A₁ A₂ A₃ X D phi : ℝ}
    (h : 0 < (1:ℝ)/2+H*A₃)
    (hphi : (A₁^2+A₂^2)/(4*((1:ℝ)/2+H*A₃))≤phi) :
    K^2/2 ≤ H*(K*(A₁*X+A₂*D+A₃*K)+H*phi*(X^2+D^2))+K^2 := by
  let d := (1:ℝ)/2+H*A₃
  let L := A₁*X+A₂*D
  have hd : 0<d := h
  have h4d : 0<4*d := mul_pos (by norm_num) hd
  have hcs : L^2 ≤ (A₁^2+A₂^2)*(X^2+D^2) := by
    unfold L
    nlinarith only [sq_nonneg (A₁*D-A₂*X)]
  have hb : L^2/(4*d) ≤ phi*(X^2+D^2) := calc
    _ ≤ ((A₁^2+A₂^2)*(X^2+D^2))/(4*d) := div_le_div_of_nonneg_right hcs h4d.le
    _ = ((A₁^2+A₂^2)/(4*d))*(X^2+D^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hphi (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hf :
      H*(K*(A₁*X+A₂*D+A₃*K)+H*phi*(X^2+D^2))+K^2-K^2/2 =
        d*(K+H*L/(2*d))^2 + H^2*(phi*(X^2+D^2)-L^2/(4*d)) := by
    field_simp [hd.ne']
    dsimp [L,d]
    ring
  exact sub_nonneg.mp (by
    rw [hf]
    exact add_nonneg (mul_nonneg hd.le (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hb)))

private lemma pair_state_neg (t w : ℝ) (n : ℕ) :
    pairState t (-w) n=pairState t w n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pairState,ih]

lemma pair_state_abs (t w : ℝ) (n : ℕ) :
    pairState t |w| n=pairState t w n := by
  rcases le_total 0 w with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,pair_state_neg]

/-- One row of the paired force ledger. The final argument m is half the
velocity of p²+r², namely p·dp+r·dr. No divided difference is formed when
s=0 or r=0. -/
lemma paired_force_average (n : ℕ) (t p r s c dp dr k : ℝ) :
    ((t+r*s)^n*(dp*c-p*s*k+dr*s+r*c*k)+
      (t-r*s)^n*(dp*c-p*s*k-dr*s-r*c*k))/2 =
      (r^2*c*pairL t (r*s) n-p*pairS t (r*s) n)*s*k +
      (c*pairS t (r*s) n-p*s^2*pairL t (r*s) n)*dp +
      s^2*pairL t (r*s) n*(p*dp+r*dr) := by
  rw [←pair_plus t (r*s) n,←pair_minus t (r*s) n]
  ring

end Sphere.Proofs.M721Work
