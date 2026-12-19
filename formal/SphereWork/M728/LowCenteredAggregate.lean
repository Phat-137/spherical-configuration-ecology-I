import SphereWork.M728.LowCenteredAlgebra
import SphereWork.M728.SideInterval

namespace Sphere.Proofs.M728Work

open scoped BigOperators

noncomputable section

def aggregateCenterSlope (m : Fin 9 → ℝ) (G : Fin 9 → Fin 4 → ℝ) (lam : ℝ) (j : Fin 4) : ℝ :=
  (∑ i, m i * G i j) + (if j.val < 2 then 0 else lam)

private theorem adverse_error {m e b : ℝ} (h : |e| ≤ b) : -(|m| * b) ≤ m*e := by
  have h₀ := neg_abs_le (m*e)
  rw [abs_mul] at h₀
  have h₁ := mul_le_mul_of_nonneg_left h (abs_nonneg m)
  linarith only [h₀,h₁]

/- At a centered leaf, combine all nine gradients (and the angle correction)
    before charging a coordinate's radius. Individual geometry errors and
    Hermite losses are charged separately. -/
set_option maxHeartbeats 1400000 in
theorem centered_low_aggregate (lam p q : ℝ) (F : Fin 9 → ℝ → ℝ)
    (v c m geom loss : Fin 9 → ℝ) (δ h : Fin 4 → ℝ) (G : Fin 9 → Fin 4 → ℝ)
    (hval : ∀ i, F i (c i)+m i*(v i-c i)-loss i ≤ F i (v i))
    (hcoord : ∀ j, |δ j| ≤ h j)
    (hgeom : ∀ i, |v i-c i-(∑ j, G i j*δ j)| ≤ geom i) :
    (∑ i, F i (c i)) + lam*(p+q-1) - (∑ i, loss i) -
      (∑ i, |m i| * geom i) - (∑ j, |aggregateCenterSlope m G lam j| * h j) ≤
        (∑ i, F i (v i)) + lam*(p+q-1+δ 2+δ 3) := by
  let rhsTerm (i : Fin 9) : ℝ :=
    F i (c i)+m i*(∑ j, G i j*δ j)-loss i- |m i| * geom i
  have hf (i : Fin 9) : rhsTerm i ≤ F i (v i) := by
    have hg := adverse_error (m := m i) (hgeom i)
    unfold rhsTerm
    nlinarith only [hg,hval i]
  have sumhf : (∑ i, rhsTerm i) ≤ ∑ i, F i (v i) := Finset.sum_le_sum (fun i _ => hf i)
  have hΓ (j : Fin 4) : -(|aggregateCenterSlope m G lam j| * h j) ≤
      aggregateCenterSlope m G lam j*δ j := adverse_error (hcoord j)
  have hG := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hΓ j)
  simp only [Finset.sum_neg_distrib] at hG
  have he :
      (∑ i, rhsTerm i)+lam*(p+q-1+δ 2+δ 3) =
      (∑ i, F i (c i))+lam*(p+q-1)-(∑ i, loss i)-(∑ i, |m i| * geom i)+
        ∑ j, aggregateCenterSlope m G lam j*δ j := by
    norm_num [rhsTerm,aggregateCenterSlope,Fin.sum_univ_succ] <;> ring
  have h' := add_le_add_left sumhf (lam*(p+q-1+δ 2+δ 3))
  rw [he] at h'
  linarith only [h',hG]

/-- Penalty used for a remainder evaluated at an inner product, taking the
    height-error maximum on the actual clipped box. -/
theorem weighted_low_loss (j : LowRow) {c t u w ρ : ℝ} (htu : t ≤ u)
    (hw : 0 ≤ w) (hρ : |t-c| ≤ ρ)
    (hpow : scaledDot c^lowExponent j+lowPowerSlope j c*(t-c) ≤ scaledDot t^lowExponent j) :
    w*residue j c+(w*remainderSlope j c)*(t-c)-w*lossBound j c u*ρ^2 ≤ w*residue j t := by
  have ht := mul_le_mul_of_nonneg_left (remainder_tangent_with_loss j htu hpow) hw
  have hs := pow_le_pow_left₀ (abs_nonneg (t-c)) hρ 2
  rw [sq_abs] at hs
  have hl : 0 ≤ lossBound j c u := le_max_left _ _
  have hm := mul_le_mul_of_nonneg_left hs (mul_nonneg hw hl)
  nlinarith only [ht,hm]

theorem weighted_low_zero_loss (j : LowRow) {c t w : ℝ} (hw : 0 ≤ w)
    (hc : 7/40 ≤ c) (ht : 7/40 ≤ t) :
    w*residue j c+(w*remainderSlope j c)*(t-c) ≤ w*residue j t := by
  have h := mul_le_mul_of_nonneg_left (remainder_tangent_above_node j hc ht) hw
  linarith only [h]

end
end Sphere.Proofs.M728Work
