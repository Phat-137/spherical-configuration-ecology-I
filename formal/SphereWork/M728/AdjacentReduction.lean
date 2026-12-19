import SphereWork.M728.AnchorLP
import SphereWork.M728.HighCaps
import SphereWork.M728.HighCombine
import SphereWork.M728.LowFixedCertificates
import SphereWork.M728.MomentBounds
import SphereWork.M728.CertLow5
import SphereWork.M728.CertLow8
import SphereWork.M728.CertLow12
import SphereWork.M728.CertLow17
import SphereWork.M728.CertHigh24S
import SphereWork.M728.CertHigh24W
import SphereWork.M728.CertHigh40S
import SphereWork.M728.CertHigh40W
import SphereWork.M728.CertHigh80S
import SphereWork.M728.CertHigh80W

/-! End-to-end proof of `M728` combining:
- bumped low-order anchor certificates (`n ∈ {5, 8, 12, 17}`),
- high-order side & fixed-edge certificates (`n ∈ {24, 40, 80}`, extended to all `n ≥ 24`),
- the 15-exponent linear-programming bridge (`AnchorLP.missing_exponents_from_anchors`). -/
namespace Sphere.Proofs.M728Work

open Sphere Sphere.Tasks Sphere.Work.M728 SideCover AnchorLP
open scoped BigOperators RealInnerProductSpace

noncomputable section

private theorem inclination_bounds {z : ℝ} (hz0 : 0 < z) (_hz1 : z ≤ 1)
    (hcap : angularCos (2 * inclination z) ≤ 121 / 200) :
    (14 / 100 : ℝ) ≤ inclination z ∧ inclination z ≤ 1 / 2 := by
  have ha0 : 0 ≤ inclination z := by
    unfold inclination
    exact div_nonneg (Real.arcsin_nonneg.mpr hz0.le) Real.pi_pos.le
  have ha1 : inclination z ≤ 1 / 2 := by
    unfold inclination
    have h := Real.arcsin_le_pi_div_two z
    exact (div_le_iff₀ Real.pi_pos).mpr (by linarith)
  have hlo : (14 / 100 : ℝ) ≤ inclination z := by
    have h := inclination_for_side ha0 ha1 (by unfold angularCos at hcap; exact hcap)
    linarith
  exact ⟨hlo, ha1⟩

private theorem inBox_of_bounds {p : AngularPoint} {aHi bHi : Int}
    (ha0 : (14 / 100 : ℝ) ≤ p 0) (ha1 : (1099511627776 : ℝ) * p 0 ≤ (aHi : ℝ))
    (hb0 : (14 / 100 : ℝ) ≤ p 1) (hb1 : (1099511627776 : ℝ) * p 1 ≤ (bHi : ℝ))
    (hx : p 2 ∈ Set.Icc (0 : ℝ) 1) (hy : p 3 ∈ Set.Icc (0 : ℝ) 1) :
    inBox ![⟨153931627888, aHi⟩, ⟨153931627888, bHi⟩, ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] p := by
  intro i
  have hG : (grid : ℝ) = 1099511627776 := by norm_num [grid]
  unfold Contains
  rw [hG]
  fin_cases i
  · change ((153931627888 : Int) : ℝ) ≤ 1099511627776 * p 0 ∧ 1099511627776 * p 0 ≤ (aHi : ℝ)
    exact ⟨by push_cast; linarith, ha1⟩
  · change ((153931627888 : Int) : ℝ) ≤ 1099511627776 * p 1 ∧ 1099511627776 * p 1 ≤ (bHi : ℝ)
    exact ⟨by push_cast; linarith, hb1⟩
  · change ((0 : Int) : ℝ) ≤ 1099511627776 * p 2 ∧ 1099511627776 * p 2 ≤ ((1099511627776 : Int) : ℝ)
    exact ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩
  · change ((0 : Int) : ℝ) ≤ 1099511627776 * p 3 ∧ 1099511627776 * p 3 ≤ ((1099511627776 : Int) : ℝ)
    exact ⟨by push_cast; linarith [hy.1], by push_cast; linarith [hy.2]⟩

private theorem pair_in_low_box {p : AngularPoint}
    (ha : (14 / 100 : ℝ) ≤ p 0 ∧ p 0 ≤ 1 / 2)
    (hb : (14 / 100 : ℝ) ≤ p 1 ∧ p 1 ≤ 1 / 2)
    (hx : p 2 ∈ Set.Icc (0 : ℝ) 1) (hy : p 3 ∈ Set.Icc (0 : ℝ) 1) :
    inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 549755813888⟩,
            ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] p :=
  inBox_of_bounds ha.1 (by push_cast; linarith [ha.2]) hb.1 (by push_cast; linarith [hb.2]) hx hy

private theorem pair_in_short_box {p : AngularPoint}
    (ha : (14 / 100 : ℝ) ≤ p 0 ∧ p 0 ≤ 35 / 100)
    (hb : (14 / 100 : ℝ) ≤ p 1 ∧ p 1 ≤ 1 / 2)
    (hx : p 2 ∈ Set.Icc (0 : ℝ) 1) (hy : p 3 ∈ Set.Icc (0 : ℝ) 1) :
    inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 549755813888⟩,
            ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] p :=
  inBox_of_bounds ha.1 (by push_cast; linarith [ha.2]) hb.1 (by push_cast; linarith [hb.2]) hx hy

private theorem pair_in_wide_box {p : AngularPoint}
    (ha : (14 / 100 : ℝ) ≤ p 0 ∧ p 0 ≤ 1 / 2)
    (hb : (14 / 100 : ℝ) ≤ p 1 ∧ p 1 ≤ 35 / 100)
    (hx : p 2 ∈ Set.Icc (0 : ℝ) 1) (hy : p 3 ∈ Set.Icc (0 : ℝ) 1) :
    inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 384830069722⟩,
            ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] p :=
  inBox_of_bounds ha.1 (by push_cast; linarith [ha.2]) hb.1 (by push_cast; linarith [hb.2]) hx hy

private theorem low_anchor_from_cover (j : LowRow) (bump : ℝ)
    {a : Fin 5 → ℝ} {z : Fin 3 → ℝ}
    (hz : ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1)
    (hX : Configuration (adjacentRep a z))
    (hcap : MaxLe (adjacentRep a z) (121 / 200))
    (hgap : leftX a ∈ Set.Icc 0 1 ∧ leftY a ∈ Set.Icc 0 1 ∧
      rightX a ∈ Set.Icc 0 1 ∧ rightY a ∈ Set.Icc 0 1 ∧ fixedGap a ∈ Set.Icc 0 1)
    (hsideL : requiredSide j + bump < lowBase j (leftPoint a z) + sixResidueSum j (leftPoint a z))
    (hsideR : requiredSide j + bump < lowBase j (rightPoint a z) + sixResidueSum j (rightPoint a z)) :
    normalizedJ (lowExponent j) + 2 * bump <
      sumAllEdges (fun i k => scaledDot ⟪adjacentRep a z i, adjacentRep a z k⟫ ^ lowExponent j) := by
  have hL : requiredSide j + bump <
      (lowBase j (leftPoint a z) - lowLambda j * (leftX a + leftY a - 1) + sixResidueSum j (leftPoint a z)) +
        lowLambda j * (leftX a + leftY a - 1) := by linarith only [hsideL]
  have hR : requiredSide j + bump <
      (lowBase j (rightPoint a z) - lowLambda j * (rightX a + rightY a - 1) + sixResidueSum j (rightPoint a z)) +
        lowLambda j * (rightX a + rightY a - 1) := by linarith only [hsideR]
  have hF : lowFixed j < residue j ⟪adjacentRep a z 0, adjacentRep a z 1⟫ + lowLambda j * fixedGap a := by
    have hfd := fixed_dot a z
    rw [hfd]; unfold angularCos
    exact low_fixed_certified j hgap.2.2.2.2.1 (by
      have hc := hcap 0 1 (by decide)
      rwa [hfd, angularCos] at hc)
  have hjoin := low_join_thresholds_bumped j bump (fixedGap a) (leftX a + leftY a) (rightX a + rightY a)
    (lowBase j (leftPoint a z) - lowLambda j * (leftX a + leftY a - 1) + sixResidueSum j (leftPoint a z))
    (lowBase j (rightPoint a z) - lowLambda j * (rightX a + rightY a - 1) + sixResidueSum j (rightPoint a z))
    (residue j ⟪adjacentRep a z 0, adjacentRep a z 1⟫)
    (gaps_sum a) hF hL hR
  have hresL := left_residue_slots j a z hz
  have hresR := right_residue_slots j a z hz
  have hbL := low_base_connection j (leftPoint a z)
  have hbR := low_base_connection j (rightPoint a z)
  have hcent := adjacent_centroid_sum a z hz
  have hax := adjacent_axial_sum a z hz
  let s := ∑ i : Fin 8, ⟪adjacentRep a z i, polar 0 (a 3)⟫
  let k := (∑ i : Fin 8, (adjacentRep a z i 2) ^ 2) - 8 / 3
  have hsum_le : residueEdges j (adjacentRep a z) 0 1 +
      leftLow (residueEdges j (adjacentRep a z)) + rightLow (residueEdges j (adjacentRep a z)) ≤
      sumAllEdges (residueEdges j (adjacentRep a z)) := by
    apply lowEdge_sum_le_total
    intro i l _
    exact residue_nonneg j (physical_edge_lower hX (i, l))
  have hres_tot : requiredResidue j + 2 * bump <
      sumAllEdges (fun i l => residue j ⟪adjacentRep a z i, adjacentRep a z l⟫) + lowMu j * s + lowNu j * k := by
    have hL2 : (leftPoint a z) 2 = leftX a := rfl
    have hL3 : (leftPoint a z) 3 = leftY a := rfl
    have hR2 : (rightPoint a z) 2 = rightX a := rfl
    have hR3 : (rightPoint a z) 3 = rightY a := rfl
    rw [hL2, hL3] at hbL
    rw [hR2, hR3] at hbR
    have hcomb : residue j ⟪adjacentRep a z 0, adjacentRep a z 1⟫ +
        (lowBase j (leftPoint a z) - lowLambda j * (leftX a + leftY a - 1) + sixResidueSum j (leftPoint a z)) +
        (lowBase j (rightPoint a z) - lowLambda j * (rightX a + rightY a - 1) + sixResidueSum j (rightPoint a z)) =
        (residueEdges j (adjacentRep a z) 0 1 + leftLow (residueEdges j (adjacentRep a z)) +
          rightLow (residueEdges j (adjacentRep a z))) + lowMu j * s + lowNu j * k := by
      rw [hL2, hL3, hR2, hR3] at hcent
      rw [hbL, hbR, ← hresL, ← hresR]
      change _ = residue j ⟪adjacentRep a z 0, adjacentRep a z 1⟫ + _ + _ + lowMu j * s + lowNu j * k
      rw [show s = sideCentroid (leftPoint a z 0) (leftPoint a z 1) (leftX a) (leftY a) +
            sideCentroid (rightPoint a z 0) (rightPoint a z 1) (rightX a) (rightY a) from hcent.symm,
          show k = sideAxialMoment (leftPoint a z 0) (leftPoint a z 1) +
            sideAxialMoment (rightPoint a z 0) (rightPoint a z 1) from hax.symm]
      ring
    rw [hcomb] at hjoin
    have hsum_eq : sumAllEdges (residueEdges j (adjacentRep a z)) =
        sumAllEdges (fun i l => residue j ⟪adjacentRep a z i, adjacentRep a z l⟫) := rfl
    rw [hsum_eq] at hsum_le
    linarith only [hjoin, hsum_le]
  have h1 := moment1_lower hX.2 (polar_zero_norm (a 3))
  have h2 := moment2_lower hX.2
  have h3 := moment3_lower hX.2
  rw [scaled_energy_split]
  have hc := cubic_moment_lower j (fun i l => ⟪adjacentRep a z i, adjacentRep a z l⟫) s k h1 h2 h3
  unfold requiredResidue at hres_tot
  linarith only [hc, hres_tot]

private theorem highSideTerms_eq_sideAux (p : AngularPoint) (i : Fin 4) :
    highSideTerms (Real.pi * p 0) (Real.pi * p 1) (Real.pi * p 2) (Real.pi * p 3) i =
      sideAux p (edgeCast (Fin.castLE (by decide : 4 ≤ 6) i)) := by
  fin_cases i
  · change Real.cos (2 * (Real.pi * p 0)) = angularCos (p 0 + p 0)
    unfold angularCos; congr 1; ring
  · change Real.cos (2 * (Real.pi * p 1)) = angularCos (p 1 + p 1)
    unfold angularCos; congr 1; ring
  · change Real.cos (Real.pi * p 0) * Real.cos (Real.pi * p 2) = angularCos (p 0) * angularCos (p 2)
    rfl
  · change sideT3 (Real.pi * p 0) (Real.pi * p 1) (Real.pi * p 3) =
      angularCos (p 0) * angularCos (p 1) * angularCos (p 3) + angularSin (p 0) * angularSin (p 1)
    unfold sideT3 angularCos angularSin; rfl

private theorem high_domain_of_cap {a : Fin 5 → ℝ} {z : Fin 3 → ℝ}
    (hz : ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1)
    (hX : Configuration (adjacentRep a z))
    (hcap : ∀ i j : Fin 8, i < j → ⟪adjacentRep a z i, adjacentRep a z j⟫ ≤ 23 / 50) :
    highDomain4 (leftPoint a z) ∧ highDomain4 (rightPoint a z) := by
  have helper (p : AngularPoint) (f : Fin 6 → (Fin 8 × Fin 8))
      (hdot : ∀ k : Fin 6, edgeDot (adjacentRep a z) (f k) = sideAux p (edgeCast k))
      (hsort : ∀ k : Fin 6, (f k).1 < (f k).2) : highDomain4 p := by
    intro i
    let k : Fin 6 := Fin.castLE (by decide : 4 ≤ 6) i
    rw [highSideTerms_eq_sideAux p i, ← hdot k]
    exact ⟨physical_edge_lower hX _, hcap _ _ (hsort k)⟩
  exact ⟨helper (leftPoint a z) leftRepresentativeEdge (left_representative_dot a z hz) left_rep_sorted,
         helper (rightPoint a z) rightRepresentativeEdge (right_representative_dot a z hz) right_rep_sorted⟩

private theorem pair_high_sum_le {a : Fin 5 → ℝ} {z : Fin 3 → ℝ} {n : ℕ}
    (_hz : ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1)
    (hX : Configuration (adjacentRep a z)) :
    (∑ i : Fin 12, normalizedEdge (edgeDot (adjacentRep a z) (highEdge i)) ^ n) ≤
      sumAllEdges (fun i j => scaledDot ⟪adjacentRep a z i, adjacentRep a z j⟫ ^ n) := by
  have h1 : ∀ i j : Fin 8, i < j → 0 ≤ scaledDot ⟪adjacentRep a z i, adjacentRep a z j⟫ ^ n := by
    intro i j _
    apply pow_nonneg
    have hlow := physical_edge_lower hX (i, j)
    unfold scaledDot edgeDot at *; linarith
  have h2 : (∑ i : Fin 12, normalizedEdge (edgeDot (adjacentRep a z) (highEdge i)) ^ n) =
      ∑ i : Fin 12, (fun i' j' => scaledDot ⟪adjacentRep a z i', adjacentRep a z j'⟫ ^ n) (highEdge i).1 (highEdge i).2 := by
    apply Finset.sum_congr rfl
    intro i _
    unfold normalizedEdge scaledDot edgeDot
    rfl
  rw [h2]
  exact highEdge_sum_le_total (fun i' j' => scaledDot ⟪adjacentRep a z i', adjacentRep a z j'⟫ ^ n) h1

private lemma high_edge_sum12 (f : Fin 8 × Fin 8 → ℝ) :
    (∑ i : Fin 12, f (highEdge i)) =
      f (0, 1) + f (leftRepresentativeEdge 1) + f (leftRepresentativeEdge 0) + f (rightRepresentativeEdge 0) +
      f (leftRepresentativeEdge 2) + f (leftOtherEdge 2) + f (rightRepresentativeEdge 2) + f (rightOtherEdge 2) +
      f (leftRepresentativeEdge 3) + f (leftOtherEdge 3) + f (rightRepresentativeEdge 3) + f (rightOtherEdge 3) := by
  norm_num [Fin.sum_univ_succ, highEdge, leftRepresentativeEdge, rightRepresentativeEdge, leftOtherEdge, rightOtherEdge]
  ring

private lemma high_picked_sum12 (g : ℝ → ℝ) (f0 : ℝ) (vL vR : Fin 4 → ℝ) :
    (∑ i : Fin 12, g (highPicked f0 vL vR i)) =
      g f0 + g (vL 1) + g (vL 0) + g (vR 0) +
      g (vL 2) + g (vL 2) + g (vR 2) + g (vR 2) +
      g (vL 3) + g (vL 3) + g (vR 3) + g (vR 3) := by
  norm_num [Fin.sum_univ_succ, highPicked]
  ring

private theorem high_side_combine_case {n : ℕ} {lam C D delta : ℝ}
    {a : Fin 5 → ℝ} {z : Fin 3 → ℝ}
    (hz : ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1)
    (hgap : leftX a ∈ Set.Icc 0 1 ∧ leftY a ∈ Set.Icc 0 1 ∧
      rightX a ∈ Set.Icc 0 1 ∧ rightY a ∈ Set.Icc 0 1 ∧ fixedGap a ∈ Set.Icc 0 1)
    (hbL : (14 / 100 : ℝ) ≤ inclination (z 0) ∧ inclination (z 0) ≤ 1 / 2)
    (hbM : (14 / 100 : ℝ) ≤ inclination (z 1) ∧ inclination (z 1) ≤ 1 / 2)
    (hbR : (14 / 100 : ℝ) ≤ inclination (z 2) ∧ inclination (z 2) ≤ 1 / 2)
    (hdomL : highDomain4 (leftPoint a z)) (hdomR : highDomain4 (rightPoint a z))
    (hpair01 : inclination (z 0) ≤ 35 / 100 ∨ inclination (z 1) ≤ 35 / 100)
    (hpair21 : inclination (z 2) ≤ 35 / 100 ∨ inclination (z 1) ≤ 35 / 100)
    (hpair02 : inclination (z 0) ≤ 35 / 100 ∨ inclination (z 2) ≤ 35 / 100)
    (hdelta0 : 0 ≤ delta)
    (hFF : C < normalizedEdge (Real.cos (Real.pi * fixedGap a)) ^ n + lam * fixedGap a)
    (hShort : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 549755813888⟩,
        ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] x → highDomain4 x →
      (D - C) / 2 + delta < sideHighPower n (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) +
        lam * (x 2 + x 3 - 1))
    (hWide : ∀ x, inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 384830069722⟩,
        ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] x → highDomain4 x →
      (D - C) / 2 - delta < sideHighPower n (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) +
        lam * (x 2 + x 3 - 1)) :
    D < ∑ i : Fin 12, normalizedEdge (edgeDot (adjacentRep a z) (highEdge i)) ^ n := by
  let vL : Fin 4 → ℝ := fun i => highSideTerms (Real.pi * leftPoint a z 0) (Real.pi * leftPoint a z 1) (Real.pi * leftPoint a z 2) (Real.pi * leftPoint a z 3) i
  let vR : Fin 4 → ℝ := fun i => highSideTerms (Real.pi * rightPoint a z 0) (Real.pi * rightPoint a z 1) (Real.pi * rightPoint a z 2) (Real.pi * rightPoint a z 3) i
  have hAB : vL 1 = vR 1 := by
    simp only [vL, vR, highSideTerms, leftPoint, rightPoint, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hEq : (∑ i : Fin 12, normalizedEdge (edgeDot (adjacentRep a z) (highEdge i)) ^ n) =
      ∑ i : Fin 12, normalizedEdge (highPicked (Real.cos (Real.pi * fixedGap a)) vL vR i) ^ n := by
    have hL (k : Fin 4) (k6 : Fin 6) (hk : Fin.castLE (by decide : 4 ≤ 6) k = k6) :
        edgeDot (adjacentRep a z) (leftRepresentativeEdge k6) = vL k := by
      rw [← hk, left_representative_dot a z hz, ← highSideTerms_eq_sideAux (leftPoint a z) k]
    have hR (k : Fin 4) (k6 : Fin 6) (hk : Fin.castLE (by decide : 4 ≤ 6) k = k6) :
        edgeDot (adjacentRep a z) (rightRepresentativeEdge k6) = vR k := by
      rw [← hk, right_representative_dot a z hz, ← highSideTerms_eq_sideAux (rightPoint a z) k]
    have hLo (k : Fin 6) := left_other_dot a z k
    have hRo (k : Fin 6) := right_other_dot a z k
    have hfd : edgeDot (adjacentRep a z) (0, 1) = Real.cos (Real.pi * fixedGap a) := fixed_dot a z
    rw [high_edge_sum12 (fun e => normalizedEdge (edgeDot (adjacentRep a z) e) ^ n),
        high_picked_sum12 (fun t => normalizedEdge t ^ n)]
    rw [hfd, hL 1 1 rfl, hL 0 0 rfl, hR 0 0 rfl,
        hLo 2, hL 2 2 rfl, hRo 2, hR 2 2 rfl,
        hLo 3, hL 3 3 rfl, hRo 3, hR 3 3 rfl]
  rw [hEq]
  have hshift : (leftX a + leftY a) + (rightX a + rightY a) + fixedGap a = 2 := by linarith [gaps_sum a]
  have hL2 : leftPoint a z 2 = leftX a := rfl
  have hL3 : leftPoint a z 3 = leftY a := rfl
  have hR2 : rightPoint a z 2 = rightX a := rfl
  have hR3 : rightPoint a z 3 = rightY a := rfl
  have hvL_eq : highSideTerms (Real.pi * leftPoint a z 0) (Real.pi * leftPoint a z 1) (Real.pi * leftPoint a z 2) (Real.pi * leftPoint a z 3) = vL := rfl
  have hvR_eq : highSideTerms (Real.pi * rightPoint a z 0) (Real.pi * rightPoint a z 1) (Real.pi * rightPoint a z 2) (Real.pi * rightPoint a z 3) = vR := rfl
  by_cases ha0 : inclination (z 0) ≤ 35 / 100
  · have hSL := hShort (leftPoint a z) (pair_in_short_box ⟨hbL.1, ha0⟩ hbM hgap.1 hgap.2.1) hdomL
    rw [hvL_eq, hL2, hL3] at hSL
    by_cases ha2 : inclination (z 2) ≤ 35 / 100
    · have hSR := hShort (rightPoint a z) (pair_in_short_box ⟨hbR.1, ha2⟩ hbM hgap.2.2.1 hgap.2.2.2.1) hdomR
      rw [hvR_eq, hR2, hR3] at hSR
      exact high_combine_sides (delta := 0) hAB hshift hFF
        (by linarith only [hSL, hdelta0])
        (by linarith only [hSR, hdelta0])
    · have ha1 : inclination (z 1) ≤ 35 / 100 := hpair21.resolve_left ha2
      have hWR := hWide (rightPoint a z) (pair_in_wide_box hbR ⟨hbM.1, ha1⟩ hgap.2.2.1 hgap.2.2.2.1) hdomR
      rw [hvR_eq, hR2, hR3] at hWR
      exact high_combine_sides (delta := delta) hAB hshift hFF hSL hWR
  · have ha1 : inclination (z 1) ≤ 35 / 100 := hpair01.resolve_left ha0
    have ha2 : inclination (z 2) ≤ 35 / 100 := hpair02.resolve_left ha0
    have hWL := hWide (leftPoint a z) (pair_in_wide_box hbL ⟨hbM.1, ha1⟩ hgap.1 hgap.2.1) hdomL
    have hSR := hShort (rightPoint a z) (pair_in_short_box ⟨hbR.1, ha2⟩ hbM hgap.2.2.1 hgap.2.2.2.1) hdomR
    rw [hvL_eq, hL2, hL3] at hWL
    rw [hvR_eq, hR2, hR3] at hSR
    exact high_combine_sides (delta := -delta) hAB hshift hFF
      (by linarith only [hWL])
      (by linarith only [hSR])

private theorem one_short_side_pair {z1 z2 θ1 θ2 : ℝ}
    (hz1 : z1 ∈ Set.Icc (0 : ℝ) 1) (hz2 : z2 ∈ Set.Icc (0 : ℝ) 1)
    (hcap : ⟪polar z1 θ1, polar z2 θ2⟫ ≤ 23 / 50) :
    inclination z1 ≤ 35 / 100 ∨ inclination z2 ≤ 35 / 100 := by
  have hz1' : z1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hz1.1], hz1.2⟩
  have hz2' : z2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hz2.1], hz2.2⟩
  have e1 := inclination_ground hz1'
  have e2 := inclination_ground hz2'
  have ha0 : 0 ≤ inclination z1 := div_nonneg (Real.arcsin_nonneg.mpr hz1.1) Real.pi_pos.le
  have hb0 : 0 ≤ inclination z2 := div_nonneg (Real.arcsin_nonneg.mpr hz2.1) Real.pi_pos.le
  have ha1 : inclination z1 ≤ 1 / 2 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.arcsin_le_pi_div_two z1])
  have hb1 : inclination z2 ≤ 1 / 2 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.arcsin_le_pi_div_two z2])
  have hinner : Real.cos (Real.pi * inclination z1) * Real.cos (Real.pi * inclination z2) * Real.cos (θ1 - θ2) +
      Real.sin (Real.pi * inclination z1) * Real.sin (Real.pi * inclination z2) ≤ 23 / 50 := by
    rw [polar_inner] at hcap
    have hc1 : Real.cos (Real.pi * inclination z1) = Real.sqrt (1 - z1 ^ 2) := e1.2
    have hc2 : Real.cos (Real.pi * inclination z2) = Real.sqrt (1 - z2 ^ 2) := e2.2
    have hs1 : Real.sin (Real.pi * inclination z1) = z1 := e1.1
    have hs2 : Real.sin (Real.pi * inclination z2) = z2 := e2.1
    rw [hc1, hc2, hs1, hs2]; exact hcap
  have h := one_short_side ha0 hb0 ha1 hb1 hinner
  norm_num at h ⊢; exact h

private lemma lowExp_0 : lowExponent (0 : LowRow) = 5 := by decide
private lemma lowExp_3 : lowExponent (3 : LowRow) = 8 := by decide
private lemma lowExp_7 : lowExponent (7 : LowRow) = 12 := by decide
private lemma lowExp_12 : lowExponent (12 : LowRow) = 17 := by decide

private theorem high_anchor_sum_24 {a : Fin 5 → ℝ} {z : Fin 3 → ℝ}
    (hz : ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1)
    (hgap : leftX a ∈ Set.Icc 0 1 ∧ leftY a ∈ Set.Icc 0 1 ∧
      rightX a ∈ Set.Icc 0 1 ∧ rightY a ∈ Set.Icc 0 1 ∧ fixedGap a ∈ Set.Icc 0 1)
    (hbL : (14 / 100 : ℝ) ≤ inclination (z 0) ∧ inclination (z 0) ≤ 1 / 2)
    (hbM : (14 / 100 : ℝ) ≤ inclination (z 1) ∧ inclination (z 1) ≤ 1 / 2)
    (hbR : (14 / 100 : ℝ) ≤ inclination (z 2) ∧ inclination (z 2) ≤ 1 / 2)
    (hdomH : highDomain4 (leftPoint a z) ∧ highDomain4 (rightPoint a z))
    (h01 : inclination (z 0) ≤ 35 / 100 ∨ inclination (z 1) ≤ 35 / 100)
    (h21 : inclination (z 2) ≤ 35 / 100 ∨ inclination (z 1) ≤ 35 / 100)
    (h02 : inclination (z 0) ≤ 35 / 100 ∨ inclination (z 2) ≤ 35 / 100)
    (hfc : Real.cos (Real.pi * fixedGap a) ≤ 23 / 50) :
    (9.7 : ℝ) < ∑ i : Fin 12, normalizedEdge (edgeDot (adjacentRep a z) (highEdge i)) ^ 24 := by
  have hF := fixed24 (fixedGap a) hgap.2.2.2.2.1 hgap.2.2.2.2.2 hfc
  have hS : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 549755813888⟩,
      ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] x → highDomain4 x →
      ((97 / 10 : ℝ) - 1691 / 100) / 2 + 47 / 20 <
        sideHighPower 24 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) +
        (204 / 5 : ℝ) * (x 2 + x 3 - 1) := by
    intro x hx hd; have h := coverHigh24S x hx hd; linarith only [h]
  have hW : ∀ x, inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 384830069722⟩,
      ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] x → highDomain4 x →
      ((97 / 10 : ℝ) - 1691 / 100) / 2 - 47 / 20 <
        sideHighPower 24 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) +
        (204 / 5 : ℝ) * (x 2 + x 3 - 1) := by
    intro x hx hd; have h := coverHigh24W x hx hd; linarith only [h]
  have h := high_side_combine_case (n := 24) (lam := 204 / 5) (C := 1691 / 100) (D := 97 / 10) (delta := 47 / 20)
    hz hgap hbL hbM hbR hdomH.1 hdomH.2 h01 h21 h02 (by norm_num) hF hS hW
  linarith only [h]

set_option maxRecDepth 4096 in
private theorem high_anchor_sum_40 {a : Fin 5 → ℝ} {z : Fin 3 → ℝ}
    (hz : ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1)
    (hgap : leftX a ∈ Set.Icc 0 1 ∧ leftY a ∈ Set.Icc 0 1 ∧
      rightX a ∈ Set.Icc 0 1 ∧ rightY a ∈ Set.Icc 0 1 ∧ fixedGap a ∈ Set.Icc 0 1)
    (hbL : (14 / 100 : ℝ) ≤ inclination (z 0) ∧ inclination (z 0) ≤ 1 / 2)
    (hbM : (14 / 100 : ℝ) ≤ inclination (z 1) ∧ inclination (z 1) ≤ 1 / 2)
    (hbR : (14 / 100 : ℝ) ≤ inclination (z 2) ∧ inclination (z 2) ≤ 1 / 2)
    (hdomH : highDomain4 (leftPoint a z) ∧ highDomain4 (rightPoint a z))
    (h01 : inclination (z 0) ≤ 35 / 100 ∨ inclination (z 1) ≤ 35 / 100)
    (h21 : inclination (z 2) ≤ 35 / 100 ∨ inclination (z 1) ≤ 35 / 100)
    (h02 : inclination (z 0) ≤ 35 / 100 ∨ inclination (z 2) ≤ 35 / 100)
    (hfc : Real.cos (Real.pi * fixedGap a) ≤ 23 / 50) :
    (10.4 : ℝ) < ∑ i : Fin 12, normalizedEdge (edgeDot (adjacentRep a z) (highEdge i)) ^ 40 := by
  have hF := fixed40 (fixedGap a) hgap.2.2.2.2.1 hgap.2.2.2.2.2 hfc
  have hS : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 549755813888⟩,
      ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] x → highDomain4 x →
      ((52 / 5 : ℝ) - 55 / 2) / 2 + 18 / 5 <
        sideHighPower 40 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) +
        (68 : ℝ) * (x 2 + x 3 - 1) := by
    intro x hx hd; have h := coverHigh40S x hx hd; linarith only [h]
  have hW : ∀ x, inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 384830069722⟩,
      ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] x → highDomain4 x →
      ((52 / 5 : ℝ) - 55 / 2) / 2 - 18 / 5 <
        sideHighPower 40 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) +
        (68 : ℝ) * (x 2 + x 3 - 1) := by
    intro x hx hd; have h := coverHigh40W x hx hd; linarith only [h]
  have h := high_side_combine_case (n := 40) (lam := 68) (C := 55 / 2) (D := 52 / 5) (delta := 18 / 5)
    hz hgap hbL hbM hbR hdomH.1 hdomH.2 h01 h21 h02 (by norm_num) hF hS hW
  linarith only [h]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private theorem high_anchor_sum_80 {a : Fin 5 → ℝ} {z : Fin 3 → ℝ}
    (hz : ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1)
    (hgap : leftX a ∈ Set.Icc 0 1 ∧ leftY a ∈ Set.Icc 0 1 ∧
      rightX a ∈ Set.Icc 0 1 ∧ rightY a ∈ Set.Icc 0 1 ∧ fixedGap a ∈ Set.Icc 0 1)
    (hbL : (14 / 100 : ℝ) ≤ inclination (z 0) ∧ inclination (z 0) ≤ 1 / 2)
    (hbM : (14 / 100 : ℝ) ≤ inclination (z 1) ∧ inclination (z 1) ≤ 1 / 2)
    (hbR : (14 / 100 : ℝ) ≤ inclination (z 2) ∧ inclination (z 2) ≤ 1 / 2)
    (hdomH : highDomain4 (leftPoint a z) ∧ highDomain4 (rightPoint a z))
    (h01 : inclination (z 0) ≤ 35 / 100 ∨ inclination (z 1) ≤ 35 / 100)
    (h21 : inclination (z 2) ≤ 35 / 100 ∨ inclination (z 1) ≤ 35 / 100)
    (h02 : inclination (z 0) ≤ 35 / 100 ∨ inclination (z 2) ≤ 35 / 100)
    (hfc : Real.cos (Real.pi * fixedGap a) ≤ 23 / 50) :
    (12.2 : ℝ) < ∑ i : Fin 12, normalizedEdge (edgeDot (adjacentRep a z) (highEdge i)) ^ 80 := by
  have hF := fixed80 (fixedGap a) hgap.2.2.2.2.1 hgap.2.2.2.2.2 hfc
  have hS : ∀ x, inBox ![⟨153931627888, 384830069722⟩, ⟨153931627888, 549755813888⟩,
      ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] x → highDomain4 x →
      ((61 / 5 : ℝ) - 54) / 2 + 33 / 5 <
        sideHighPower 80 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) +
        (136 : ℝ) * (x 2 + x 3 - 1) := by
    intro x hx hd; have h := coverHigh80S x hx hd; linarith only [h]
  have hW : ∀ x, inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 384830069722⟩,
      ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] x → highDomain4 x →
      ((61 / 5 : ℝ) - 54) / 2 - 33 / 5 <
        sideHighPower 80 (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) +
        (136 : ℝ) * (x 2 + x 3 - 1) := by
    intro x hx hd; have h := coverHigh80W x hx hd; linarith only [h]
  have h := high_side_combine_case (n := 80) (lam := 136) (C := 54) (D := 61 / 5) (delta := 33 / 5)
    hz hgap hbL hbM hbR hdomH.1 hdomH.2 h01 h21 h02 (by norm_num) hF hS hW
  linarith only [h]

private theorem dispatch_exponents {X : Points 8}
    (hX : Configuration X) (hcap : MaxLe X (121 / 200))
    (ha5 : normalizedJ 5 + 5 / 100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 5))
    (ha8 : normalizedJ 8 + 22 / 100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 8))
    (ha12 : normalizedJ 12 + 38 / 100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 12))
    (ha17 : normalizedJ 17 + 70 / 100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 17))
    (ha24 : normalizedJ 24 + 65 / 100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 24))
    (hge24 : ∀ m : ℕ, 24 ≤ m → normalizedJ m < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ m))
    {n : ℕ} (hn : 5 ≤ n) :
    normalizedJ n < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ n) := by
  by_cases h24 : 24 ≤ n
  · exact hge24 n h24
  · have h5 : normalizedJ 5 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 5) := by linarith only [ha5]
    have h8 : normalizedJ 8 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 8) := by linarith only [ha8]
    have h12 : normalizedJ 12 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 12) := by linarith only [ha12]
    have h17 : normalizedJ 17 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 17) := by linarith only [ha17]
    have hmiss : ∀ {k : ℕ},
        k ∈ ({6, 7, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23} : Set Nat) →
        normalizedJ k < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ k) :=
      fun hk => missing_exponents_from_anchors hX hcap ha5 ha8 ha12 ha17 ha24 hk
    interval_cases n
    · exact h5
    · exact hmiss (by simp)
    · exact hmiss (by simp)
    · exact h8
    · exact hmiss (by simp)
    · exact hmiss (by simp)
    · exact hmiss (by simp)
    · exact h12
    · exact hmiss (by simp)
    · exact hmiss (by simp)
    · exact hmiss (by simp)
    · exact hmiss (by simp)
    · exact h17
    · exact hmiss (by simp)
    · exact hmiss (by simp)
    · exact hmiss (by simp)
    · exact hmiss (by simp)
    · exact hmiss (by simp)
    · exact hmiss (by simp)

private theorem low_anchor_5 {a : Fin 5 → ℝ} {z : Fin 3 → ℝ}
    (hz : ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1) (hX : Configuration (adjacentRep a z))
    (hcap : MaxLe (adjacentRep a z) (121 / 200))
    (hgap : leftX a ∈ Set.Icc 0 1 ∧ leftY a ∈ Set.Icc 0 1 ∧
      rightX a ∈ Set.Icc 0 1 ∧ rightY a ∈ Set.Icc 0 1 ∧ fixedGap a ∈ Set.Icc 0 1)
    (hdom : lowDomain (leftPoint a z) ∧ lowDomain (rightPoint a z))
    (hboxL : inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 549755813888⟩,
      ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] (leftPoint a z))
    (hboxR : inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 549755813888⟩,
      ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] (rightPoint a z)) :
    normalizedJ 5 + 5 / 100 < sumAllEdges (fun i j => scaledDot ⟪adjacentRep a z i, adjacentRep a z j⟫ ^ 5) := by
  have h := low_anchor_from_cover (0 : LowRow) (25 / 1000) hz hX hcap hgap
    (coverLow5 normalizedJ_eq_rad (leftPoint a z) hboxL hdom.1)
    (coverLow5 normalizedJ_eq_rad (rightPoint a z) hboxR hdom.2)
  rw [lowExp_0] at h; linarith only [h]

private theorem low_anchor_8 {a : Fin 5 → ℝ} {z : Fin 3 → ℝ}
    (hz : ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1) (hX : Configuration (adjacentRep a z))
    (hcap : MaxLe (adjacentRep a z) (121 / 200))
    (hgap : leftX a ∈ Set.Icc 0 1 ∧ leftY a ∈ Set.Icc 0 1 ∧
      rightX a ∈ Set.Icc 0 1 ∧ rightY a ∈ Set.Icc 0 1 ∧ fixedGap a ∈ Set.Icc 0 1)
    (hdom : lowDomain (leftPoint a z) ∧ lowDomain (rightPoint a z))
    (hboxL : inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 549755813888⟩,
      ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] (leftPoint a z))
    (hboxR : inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 549755813888⟩,
      ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] (rightPoint a z)) :
    normalizedJ 8 + 22 / 100 < sumAllEdges (fun i j => scaledDot ⟪adjacentRep a z i, adjacentRep a z j⟫ ^ 8) := by
  have h := low_anchor_from_cover (3 : LowRow) (11 / 100) hz hX hcap hgap
    (coverLow8 normalizedJ_eq_rad (leftPoint a z) hboxL hdom.1)
    (coverLow8 normalizedJ_eq_rad (rightPoint a z) hboxR hdom.2)
  rw [lowExp_3] at h; linarith only [h]

private theorem low_anchor_12 {a : Fin 5 → ℝ} {z : Fin 3 → ℝ}
    (hz : ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1) (hX : Configuration (adjacentRep a z))
    (hcap : MaxLe (adjacentRep a z) (121 / 200))
    (hgap : leftX a ∈ Set.Icc 0 1 ∧ leftY a ∈ Set.Icc 0 1 ∧
      rightX a ∈ Set.Icc 0 1 ∧ rightY a ∈ Set.Icc 0 1 ∧ fixedGap a ∈ Set.Icc 0 1)
    (hdom : lowDomain (leftPoint a z) ∧ lowDomain (rightPoint a z))
    (hboxL : inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 549755813888⟩,
      ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] (leftPoint a z))
    (hboxR : inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 549755813888⟩,
      ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] (rightPoint a z)) :
    normalizedJ 12 + 38 / 100 < sumAllEdges (fun i j => scaledDot ⟪adjacentRep a z i, adjacentRep a z j⟫ ^ 12) := by
  have h := low_anchor_from_cover (7 : LowRow) (19 / 100) hz hX hcap hgap
    (coverLow12 normalizedJ_eq_rad (leftPoint a z) hboxL hdom.1)
    (coverLow12 normalizedJ_eq_rad (rightPoint a z) hboxR hdom.2)
  rw [lowExp_7] at h; linarith only [h]

private theorem low_anchor_17 {a : Fin 5 → ℝ} {z : Fin 3 → ℝ}
    (hz : ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1) (hX : Configuration (adjacentRep a z))
    (hcap : MaxLe (adjacentRep a z) (121 / 200))
    (hgap : leftX a ∈ Set.Icc 0 1 ∧ leftY a ∈ Set.Icc 0 1 ∧
      rightX a ∈ Set.Icc 0 1 ∧ rightY a ∈ Set.Icc 0 1 ∧ fixedGap a ∈ Set.Icc 0 1)
    (hdom : lowDomain (leftPoint a z) ∧ lowDomain (rightPoint a z))
    (hboxL : inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 549755813888⟩,
      ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] (leftPoint a z))
    (hboxR : inBox ![⟨153931627888, 549755813888⟩, ⟨153931627888, 549755813888⟩,
      ⟨0, 1099511627776⟩, ⟨0, 1099511627776⟩] (rightPoint a z)) :
    normalizedJ 17 + 70 / 100 < sumAllEdges (fun i j => scaledDot ⟪adjacentRep a z i, adjacentRep a z j⟫ ^ 17) := by
  have h := low_anchor_from_cover (12 : LowRow) (35 / 100) hz hX hcap hgap
    (coverLow17 normalizedJ_eq_rad (leftPoint a z) hboxL hdom.1)
    (coverLow17 normalizedJ_eq_rad (rightPoint a z) hboxR hdom.2)
  rw [lowExp_12] at h; linarith only [h]

set_option maxRecDepth 4096 in
private theorem high_case_finish (hM427 : M427) (zv : Fin 12 → ℝ) (rhs : ℕ → ℝ)
    (hnn : ∀ i : Fin 12, 0 ≤ zv i)
    (hle : ∀ m : ℕ, (∑ i : Fin 12, zv i ^ m) ≤ rhs m)
    (h24 : (9.7 : ℝ) < ∑ i : Fin 12, zv i ^ 24)
    (h40 : (10.4 : ℝ) < ∑ i : Fin 12, zv i ^ 40)
    (h80 : (12.2 : ℝ) < ∑ i : Fin 12, zv i ^ 80) :
    (normalizedJ 24 + 65 / 100 < rhs 24) ∧ (∀ m : ℕ, 24 ≤ m → normalizedJ m < rhs m) := by
  constructor
  · have hJ := normalizedJ24_lt_tight
    linarith only [hJ, h24, hle 24]
  · intro m hm
    exact (high_anchors_extend hM427 zv hnn h24 h40 h80 hm).trans_le (hle m)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private theorem high_anchors_both (hM427 : M427) {a : Fin 5 → ℝ} {z : Fin 3 → ℝ}
    (hzpos : ∀ i : Fin 3, 0 < z i ∧ z i ≤ 1)
    (hz : ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1)
    (hX : Configuration (adjacentRep a z))
    (hgap : leftX a ∈ Set.Icc 0 1 ∧ leftY a ∈ Set.Icc 0 1 ∧
      rightX a ∈ Set.Icc 0 1 ∧ rightY a ∈ Set.Icc 0 1 ∧ fixedGap a ∈ Set.Icc 0 1)
    (hbL : (14 / 100 : ℝ) ≤ inclination (z 0) ∧ inclination (z 0) ≤ 1 / 2)
    (hbM : (14 / 100 : ℝ) ≤ inclination (z 1) ∧ inclination (z 1) ≤ 1 / 2)
    (hbR : (14 / 100 : ℝ) ≤ inclination (z 2) ∧ inclination (z 2) ≤ 1 / 2) :
    (normalizedJ 24 + 65 / 100 < sumAllEdges (fun i j => scaledDot ⟪adjacentRep a z i, adjacentRep a z j⟫ ^ 24)) ∧
    (∀ m : ℕ, 24 ≤ m → normalizedJ m < sumAllEdges (fun i j => scaledDot ⟪adjacentRep a z i, adjacentRep a z j⟫ ^ m)) := by
  by_cases hbig : ∃ i j : Fin 8, i < j ∧ (23 / 50 : ℝ) < ⟪adjacentRep a z i, adjacentRep a z j⟫
  · obtain ⟨i₀, j₀, hlt, hgt⟩ := hbig
    have hterm_le (m : ℕ) : normalizedEdge ⟪adjacentRep a z i₀, adjacentRep a z j₀⟫ ^ m ≤
        sumAllEdges (fun i j => scaledDot ⟪adjacentRep a z i, adjacentRep a z j⟫ ^ m) := by
      unfold sumAllEdges
      have hmem_i : i₀ ∈ (Finset.univ : Finset (Fin 8)) := Finset.mem_univ _
      have hmem_j : j₀ ∈ Finset.univ.filter (fun j => i₀ < j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hnn (a' b' : Fin 8) : 0 ≤ scaledDot ⟪adjacentRep a z a', adjacentRep a z b'⟫ ^ m :=
        pow_nonneg (by have := physical_edge_lower hX (a', b'); unfold scaledDot edgeDot at *; linarith) m
      calc normalizedEdge ⟪adjacentRep a z i₀, adjacentRep a z j₀⟫ ^ m
          = scaledDot ⟪adjacentRep a z i₀, adjacentRep a z j₀⟫ ^ m := rfl
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j => i₀ < j), scaledDot ⟪adjacentRep a z i₀, adjacentRep a z j⟫ ^ m :=
            Finset.single_le_sum (fun j _ => hnn i₀ j) hmem_j
        _ ≤ ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j), scaledDot ⟪adjacentRep a z i, adjacentRep a z j⟫ ^ m :=
            Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => hnn i j)) hmem_i
    constructor
    · have hJ := normalizedJ24_lt_tight
      have hbase : (1.095 : ℝ) < normalizedEdge ⟪adjacentRep a z i₀, adjacentRep a z j₀⟫ := by
        unfold normalizedEdge; linarith
      have hpow : (1.095 : ℝ) ^ 24 < normalizedEdge ⟪adjacentRep a z i₀, adjacentRep a z j₀⟫ ^ 24 :=
        pow_lt_pow_left₀ hbase (by norm_num) (by decide)
      have hnum : (8179 / 1000 : ℝ) + 65 / 100 < (1.095 : ℝ) ^ 24 := by norm_num
      linarith only [hJ, hnum, hpow, hterm_le 24]
    · intro m hm
      exact (high_single_edge hM427 hm (by linarith)).trans_le (hterm_le m)
  · have hbig' : ∀ i j : Fin 8, i < j → ⟪adjacentRep a z i, adjacentRep a z j⟫ ≤ 23 / 50 := by
      intro i j hij; by_contra hgt; exact hbig ⟨i, j, hij, lt_of_not_ge hgt⟩
    have hdomH := high_domain_of_cap hz hX hbig'
    have h01 := one_short_side_pair (z1 := z 0) (z2 := z 1) (θ1 := a 2) (θ2 := a 3)
      ⟨(hzpos 0).1.le, (hzpos 0).2⟩ ⟨(hzpos 1).1.le, (hzpos 1).2⟩ (hbig' 2 4 (by decide))
    have h21 := (one_short_side_pair (z1 := z 1) (z2 := z 2) (θ1 := a 3) (θ2 := a 4)
      ⟨(hzpos 1).1.le, (hzpos 1).2⟩ ⟨(hzpos 2).1.le, (hzpos 2).2⟩ (hbig' 4 6 (by decide))).symm
    have h02 := one_short_side_pair (z1 := z 0) (z2 := z 2) (θ1 := a 2) (θ2 := a 4)
      ⟨(hzpos 0).1.le, (hzpos 0).2⟩ ⟨(hzpos 2).1.le, (hzpos 2).2⟩ (hbig' 2 6 (by decide))
    have hfc : Real.cos (Real.pi * fixedGap a) ≤ 23 / 50 := by
      have hc := hbig' 0 1 (by decide)
      have hfd := fixed_dot a z; unfold angularCos at hfd; rwa [hfd] at hc
    exact high_case_finish hM427
      (fun i => normalizedEdge (edgeDot (adjacentRep a z) (highEdge i)))
      (fun m => sumAllEdges (fun i j => scaledDot ⟪adjacentRep a z i, adjacentRep a z j⟫ ^ m))
      (fun i => by have hp := physical_edge_lower hX (highEdge i); unfold normalizedEdge edgeDot at *; linarith only [hp])
      (fun m => pair_high_sum_le (n := m) hz hX)
      (high_anchor_sum_24 hz hgap hbL hbM hbR hdomH h01 h21 h02 hfc)
      (high_anchor_sum_40 hz hgap hbL hbM hbR hdomH h01 h21 h02 hfc)
      (high_anchor_sum_80 hz hgap hbL hbM hbR hdomH h01 h21 h02 hfc)

set_option maxHeartbeats 600000 in
theorem verified_M728 (hM427 : M427) : M728 := by
  intro X hX hadj hcap n hn
  obtain ⟨a, z, hzpos, ha_mono, ha_wrap, hXeq⟩ := hadj
  have hXrep : X = adjacentRep a z := hXeq
  subst hXrep
  have hz : ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1 := fun i => ⟨by linarith [(hzpos i).1], (hzpos i).2⟩
  have hgap := gaps_cover a ha_mono ha_wrap
  have hbL : (14 / 100 : ℝ) ≤ inclination (z 0) ∧ inclination (z 0) ≤ 1 / 2 :=
    inclination_bounds (hzpos 0).1 (hzpos 0).2 (by
      rw [← ring_pair_dot (hz 0) (a 2)]; exact hcap 2 3 (by decide))
  have hbM : (14 / 100 : ℝ) ≤ inclination (z 1) ∧ inclination (z 1) ≤ 1 / 2 :=
    inclination_bounds (hzpos 1).1 (hzpos 1).2 (by
      rw [← ring_pair_dot (hz 1) (a 3)]; exact hcap 4 5 (by decide))
  have hbR : (14 / 100 : ℝ) ≤ inclination (z 2) ∧ inclination (z 2) ≤ 1 / 2 :=
    inclination_bounds (hzpos 2).1 (hzpos 2).2 (by
      rw [← ring_pair_dot (hz 2) (a 4)]; exact hcap 6 7 (by decide))
  have hdom := physical_low_domain a z hz hX hcap
  have hboxL := pair_in_low_box (p := leftPoint a z) hbL hbM hgap.1 hgap.2.1
  have hboxR := pair_in_low_box (p := rightPoint a z) hbR hbM hgap.2.2.1 hgap.2.2.2.1
  have ha5 := low_anchor_5 hz hX hcap hgap hdom hboxL hboxR
  have ha8 := low_anchor_8 hz hX hcap hgap hdom hboxL hboxR
  have ha12 := low_anchor_12 hz hX hcap hgap hdom hboxL hboxR
  have ha17 := low_anchor_17 hz hX hcap hgap hdom hboxL hboxR
  have hhigh := high_anchors_both hM427 hzpos hz hX hgap hbL hbM hbR
  rw [shiftSum_ref_eq_scaled, shiftSum_eq_scaled]
  exact mul_lt_mul_of_pos_left
    (dispatch_exponents hX hcap ha5 ha8 ha12 ha17 hhigh.1 hhigh.2 hn)
    (pow_pos (by norm_num) n)

end
end Sphere.Proofs.M728Work
