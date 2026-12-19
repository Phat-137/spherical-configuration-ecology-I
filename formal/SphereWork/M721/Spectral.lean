import SphereTasks.Part4
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single velocity, with a nonnegative sequence of force coefficients
and one strict term, works for every positive spectral potential.
The finite sum/series exchange follows the argument in the repository's
M402 proof. No proof module is imported. -/
noncomputable section
namespace Sphere.Proofs.M721Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private lemma offDiagonal_mem {n : ℕ} {X : Points n} (hX : Configuration X)
    {i j : Fin n} (hij : i < j) :
    dGram X i j ∈ Set.Ico (-1:ℝ) 1 := by
  change ⟪X i,X j⟫ ∈ Set.Ico (-1:ℝ) 1
  have hle : |⟪X i,X j⟫| ≤ 1 := by
    simpa [hX.2 i,hX.2 j] using abs_real_inner_le_norm (X i) (X j)
  constructor
  · linarith [neg_abs_le (⟪X i,X j⟫)]
  · have hne : X i ≠ X j := hX.1.ne (ne_of_lt hij)
    have hpos : 0 < ‖X i-X j‖^2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
    have hsq : ‖X i-X j‖^2 = 2-2*⟪X i,X j⟫ := by
      rw [norm_sub_sq_real,hX.2 i,hX.2 j]
      ring
    linarith

theorem firstVar_pos_of_power_certificate (hM401 : M401) {n : ℕ}
    {f : ℝ → ℝ} {X v : Points n} (hf : Spectrum f) (hX : Configuration X)
    (hnn : ∀ k, 0 ≤ edgePowerD X v k)
    (hstrict : ∃ k, 0 < edgePowerD X v k) : 0 < firstVar f X v := by
  obtain ⟨c, hcpos, hseries⟩ := hM401 f hf
  let r : ℕ → ℝ := fun k => ((k : ℝ)+1)*c (k+1)
  have hedge (i j : Fin n) (hij : i<j) :
      HasSum (fun k : ℕ => r k*((1+dGram X i j)^k*edgeD X v i j))
        (deriv f (dGram X i j)*edgeD X v i j) := by
    have ht := offDiagonal_mem hX hij
    have hh := ((hseries (dGram X i j) ht).2).mul_right (edgeD X v i j)
    refine hh.congr_fun fun k => ?_
    dsimp only [r]
    ring
  have hinner (i : Fin n) :
      HasSum (fun k : ℕ => ∑ j ∈ Finset.univ.filter (fun j : Fin n => i<j),
          r k*((1+dGram X i j)^k*edgeD X v i j))
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => i<j),
          deriv f (dGram X i j)*edgeD X v i j) := by
    apply hasSum_sum
    intro j hj
    exact hedge i j (Finset.mem_filter.mp hj).2
  have houter := hasSum_sum (s := (Finset.univ : Finset (Fin n)))
    (f := fun i k => ∑ j ∈ Finset.univ.filter (fun j : Fin n => i<j),
      r k*((1+dGram X i j)^k*edgeD X v i j))
    (a := fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin n => i<j),
      deriv f (dGram X i j)*edgeD X v i j)
    (fun i _ => hinner i)
  have hsum : HasSum (fun k : ℕ => r k*edgePowerD X v k) (firstVar f X v) := by
    refine houter.congr_fun fun k => ?_
    simp only [edgePowerD,Finset.mul_sum]
  have hcoef (k : ℕ) : 0<r k :=
    mul_pos (by positivity) (hcpos (k+1) (Nat.succ_pos k))
  obtain ⟨k,hk⟩ := hstrict
  have hh := sum_le_hasSum (s := {k}) (f := fun n : ℕ => r n*edgePowerD X v n)
    (a := firstVar f X v) (fun n _ => mul_nonneg (hcoef n).le (hnn n)) hsum
  have hle : r k*edgePowerD X v k ≤ firstVar f X v := by simpa using hh
  exact (mul_pos (hcoef k) hk).trans_le hle

end Sphere.Proofs.M721Work
