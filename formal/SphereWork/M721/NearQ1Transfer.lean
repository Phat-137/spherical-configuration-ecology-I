import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The exact lower-bound transfer (equations (3)–(5)) for the near-region
first-degree force.  This handles the G denominators and the signed Gz
correction in real algebra, rather than trusting the interval program's
choice of a smaller positive matrix. -/
noncomputable section
namespace Sphere.Proofs.M721Work

theorem near_Q1_lower_transfer
    {G Gstar Gmin Gz J K E C γ b ρ R Q0 Q1 M db : ℝ}
    (hG : 0<G) (hstar : G≤Gstar) (hmin : 0<Gmin)
    (hscale : γ^2*Gmin≤G)
    (hb : 0≤b) (hR : 0≤R)
    (hGz : -(ρ*G)≤Gz)
    (hE : E^2≤C^2*γ^4*R)
    (hdb : db=-(R/100))
    (h0 : K^2≤Q0)
    (h1 : Q1=Q0+G*M-Gz*b*db+2*J*(J+E)) :
    M+(K^2+J^2)/Gstar -
      ((ρ*b)/100+C^2*γ^2/Gmin)*R ≤ Q1/G := by
  have hGstar : 0<Gstar := hG.trans_le hstar
  have hcross : J^2-E^2 ≤ 2*J*(J+E) := by
    nlinarith only [sq_nonneg (J+E)]
  have htop : (K^2+J^2)/Gstar ≤ (K^2+J^2)/G := by
    apply (div_le_div_iff₀ hGstar hG).mpr
    exact mul_le_mul_of_nonneg_left hstar (add_nonneg (sq_nonneg K) (sq_nonneg J))
  have hErr : E^2/G≤(C^2*γ^2/Gmin)*R := by
    apply (div_le_iff₀ hG).mpr
    have hcoef : 0≤(C^2*γ^2/Gmin)*R :=
      mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg C) (sq_nonneg γ)) hmin.le) hR
    have hm := mul_le_mul_of_nonneg_left hscale hcoef
    have hs : ((C^2*γ^2/Gmin)*R)*(γ^2*Gmin)=C^2*γ^4*R := by
      field_simp [hmin.ne'] <;> ring
    exact hE.trans (by simpa only [hs] using hm)
  have hz : -ρ≤Gz/G := by
    apply (le_div_iff₀ hG).mpr
    simpa only [neg_mul] using hGz
  have hZ : -((ρ*b)/100)*R≤(-Gz*b*db)/G := by
    have hp : 0≤(b/100)*R :=
      mul_nonneg (div_nonneg hb (by norm_num)) hR
    have hg := mul_le_mul_of_nonneg_right hz hp
    have hn : (-Gz*b*db)/G=(Gz/G)*((b/100)*R) := by
      rw [hdb]
      ring
    rw [hn]
    simpa only [show -((ρ*b)/100)*R=(-ρ)*((b/100)*R) by ring] using hg
  have hK := div_le_div_of_nonneg_right h0 hG.le
  have hJ := div_le_div_of_nonneg_right hcross hG.le
  have hEq : Q1/G=Q0/G+M+(-Gz*b*db)/G+(2*J*(J+E))/G := by
    rw [h1]
    field_simp [hG.ne'] <;> ring
  rw [hEq]
  have hsum :
      (K^2+J^2)/G = K^2/G+J^2/G := by ring
  have hsplit :
      (J^2-E^2)/G=J^2/G-E^2/G := by ring
  rw [hsum] at htop
  rw [hsplit] at hJ
  nlinarith only [hK,hJ,htop,hErr,hZ]

end Sphere.Proofs.M721Work
