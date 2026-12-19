import SphereWork.M528.M3P.Global
import SphereWork.M528.Kernel.CappedPot

/-!
# Energy and penalty bounds for configurations

Elementary bounds for the pairwise energy of unit configurations and for the
capped penalty sums.  They are independent of any chart construction.
-/

noncomputable section

open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks

namespace Sphere.Proofs.M528Work.Kernel

open Sphere.Proofs.M528Work.Kernel
open Sphere.Proofs.M528Work.M3P

/-- The capped energy dominates the bare energy. -/
theorem EH_ge_energy (f : ℝ → ℝ) {M c H : ℝ} (hc : 0 ≤ c) (hH : 0 < H)
    (Y : Points 7) :
    Energy (dot f) Y ≤ EH f M c H Y := by
  unfold EH Energy dot cappedPot
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact le_cappedPot hc hH

/-- On a cap-feasible configuration the penalty is at most `49 * c/H`. -/
theorem EH_le_energy_add (f : ℝ → ℝ) {M c H : ℝ} (hc : 0 ≤ c) (hH : 0 < H)
    {Z : Points 7} (hZ : MaxLe Z M) :
    EH f M c H Z ≤ Energy (dot f) Z + 49 * c / H := by
  unfold EH Energy dot cappedPot
  simp only [Finset.sum_add_distrib]
  have hb : (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
      c / H * Real.exp (H * (⟪Z i, Z j⟫ - M))) ≤ 49 * c / H := by
    calc _ ≤ ∑ i : Fin 7, ∑ _j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), (c / H) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
          have hij : i < j := (Finset.mem_filter.mp hj).2
          have hle : ⟪Z i, Z j⟫ ≤ M := hZ i j hij
          have hexp : Real.exp (H * (⟪Z i, Z j⟫ - M)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hH.le (by linarith))
          calc c / H * Real.exp (H * (⟪Z i, Z j⟫ - M)) ≤ c / H * 1 :=
                mul_le_mul_of_nonneg_left hexp (div_nonneg hc hH.le)
            _ = c / H := mul_one _
      _ ≤ ∑ _i : Fin 7, 7 * (c / H) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hcard : (Finset.univ.filter (fun j : Fin 7 => i < j)).card ≤ 7 := by
            calc _ ≤ Fintype.card (Fin 7) := Finset.card_le_univ _
              _ = 7 := by simp
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (div_nonneg hc hH.le)
      _ = 49 * c / H := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
          ring
  linarith [hb]

/-- Absolute energy bound from a pointwise bound on the pair potential on `[-1,1]`. -/
theorem abs_energy_le {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f t| ≤ B)
    {Y : Points 7} (hY : ∀ i, ‖Y i‖ = 1) :
    |Energy (dot f) Y| ≤ 49 * B := by
  unfold Energy dot
  calc |∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), f ⟪Y i, Y j⟫|
      ≤ ∑ i : Fin 7, |∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), f ⟪Y i, Y j⟫| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), |f ⟪Y i, Y j⟫| := by
        refine Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 7, ∑ _j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), B := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h := inner_mem_Icc (hY i) (hY j)
        exact hf _ (Set.mem_Icc.mpr h)
    _ ≤ ∑ _i : Fin 7, 7 * B := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hcard : (Finset.univ.filter (fun j : Fin 7 => i < j)).card ≤ 7 := by
          calc _ ≤ Fintype.card (Fin 7) := Finset.card_le_univ _
            _ = 7 := by simp
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB
    _ = 49 * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
        ring

/-- Single-term penalty lower bound for a positive violation. -/
theorem exp_penalty_pos_lower {c H a L K : ℝ}
    (hc : 0 < c) (hH : 0 < H) (ha : 0 < a)
    (hL : L ≤ c) (hK : 0 ≤ K) (hKc : K ≤ c * H / 2) :
    c / H + L * a + K * a ^ 2 ≤ c / H * Real.exp (H * a) := by
  have h := exp_penalty_dominates (M := 0) (t := a) (L := L) (K := K)
    hc hH (by linarith) hL hK hKc
  simpa using h

/-- Summed penalty lower bound in terms of positive violations. -/
theorem sum_penalty_lower {ι : Type*} [Fintype ι] (a : ι → ℝ) {c H L K : ℝ}
    (hc : 0 < c) (hH : 0 < H) (hL : L ≤ c) (hK : 0 ≤ K) (hKc : K ≤ c * H / 2) :
    (∑ i ∈ Finset.univ.filter (fun i => 0 < a i), (c / H : ℝ)) +
        L * (∑ i ∈ Finset.univ.filter (fun i => 0 < a i), a i) +
        K * (∑ i ∈ Finset.univ.filter (fun i => 0 < a i), (a i) ^ 2) ≤
      ∑ i, c / H * Real.exp (H * a i) := by
  classical
  let P : Finset ι := Finset.univ.filter (fun i => 0 < a i)
  have hterm : ∀ i ∈ P, c / H + L * a i + K * (a i) ^ 2 ≤ c / H * Real.exp (H * a i) := by
    intro i hi
    exact exp_penalty_pos_lower hc hH (Finset.mem_filter.mp hi).2 hL hK hKc
  have hsum := Finset.sum_le_sum hterm
  have hleft : ∑ i ∈ P, (c / H + L * a i + K * (a i) ^ 2) =
      (∑ i ∈ P, (c / H : ℝ)) + L * (∑ i ∈ P, a i) + K * (∑ i ∈ P, (a i) ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset ι), i ∉ P → (0 : ℝ) ≤ c / H * Real.exp (H * a i) := by
    intro _ _ _
    exact mul_nonneg (div_nonneg hc.le hH.le) (Real.exp_pos _).le
  have hrestrict : ∑ i ∈ P, c / H * Real.exp (H * a i) ≤
      ∑ i, c / H * Real.exp (H * a i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P) (by
      intro i _ hi
      exact hnonneg i (Finset.mem_univ i) hi)
  calc (∑ i ∈ P, (c / H : ℝ)) + L * (∑ i ∈ P, a i) + K * (∑ i ∈ P, (a i) ^ 2)
      = ∑ i ∈ P, (c / H + L * a i + K * (a i) ^ 2) := hleft.symm
    _ ≤ ∑ i ∈ P, c / H * Real.exp (H * a i) := hsum
    _ ≤ ∑ i, c / H * Real.exp (H * a i) := hrestrict

end Sphere.Proofs.M528Work.Kernel
