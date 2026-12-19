import SphereWork.M528.M3P.Multiplier

/-!
# Uniqueness of active contact multipliers from row surjectivity
-/

set_option maxHeartbeats 1500000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M5

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P

/-- Under the row-full rank condition, the active weights of any two
`positiveContact7` witnesses agree. -/
lemma witness_eq_on_active_of_RowFull
    {Z : Points 7} {M : ℝ} {f : ℝ → ℝ} (hrow : RowFull Z M)
    {W1 W2 : Fin 7 → Fin 7 → ℝ}
    (hW1z : ∀ i j, i < j → ⟪Z i, Z j⟫ ≠ M → W1 i j = 0)
    (hW2z : ∀ i j, i < j → ⟪Z i, Z j⟫ ≠ M → W2 i j = 0)
    (hW1 : ∀ v : Points 7, Tangent Z v →
      firstVar f Z v +
        ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), W1 i j * edgeD Z v i j = 0)
    (hW2 : ∀ v : Points 7, Tangent Z v →
      firstVar f Z v +
        ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), W2 i j * edgeD Z v i j = 0) :
    ∀ p : Act Z M, W1 p.1.1 p.1.2 = W2 p.1.1 p.1.2 := by
  classical
  intro p
  let t : Act Z M → ℝ := fun q => if q = p then 1 else 0
  obtain ⟨v, hvtan, hvt⟩ := hrow t
  have h1 := hW1 v hvtan
  have h2 := hW2 v hvtan
  have hsum : ∀ W : Fin 7 → Fin 7 → ℝ,
      (∀ i j, i < j → ⟪Z i, Z j⟫ ≠ M → W i j = 0) →
      (∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), W i j * edgeD Z v i j) =
        W p.1.1 p.1.2 := by
    intro W hWz
    calc (∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), W i j * edgeD Z v i j)
        = ∑ a : Fin (Fintype.card (Act Z M)),
            W ((Fintype.equivFin (Act Z M)).symm a).1.1
              ((Fintype.equivFin (Act Z M)).symm a).1.2 *
              edgeD Z v ((Fintype.equivFin (Act Z M)).symm a).1.1
                ((Fintype.equivFin (Act Z M)).symm a).1.2 := by
          exact sum_act (Z := Z) (M := M) (fun i j => W i j * edgeD Z v i j)
            (fun i j hij hne => by rw [hWz i j hij hne, zero_mul])
      _ = ∑ q : Act Z M, W q.1.1 q.1.2 * edgeD Z v q.1.1 q.1.2 := by
          exact Equiv.sum_comp (Fintype.equivFin (Act Z M)).symm
            (fun q : Act Z M => W q.1.1 q.1.2 * edgeD Z v q.1.1 q.1.2)
      _ = W p.1.1 p.1.2 := by
          calc (∑ q : Act Z M, W q.1.1 q.1.2 * edgeD Z v q.1.1 q.1.2)
              = ∑ q : Act Z M, (if q = p then W p.1.1 p.1.2 else 0) := by
                refine Finset.sum_congr rfl fun q _ => ?_
                rw [hvt q]
                dsimp [t]
                split_ifs with hq <;> simp [hq]
            _ = W p.1.1 p.1.2 := by simp
  have hsum1 := hsum W1 hW1z
  have hsum2 := hsum W2 hW2z
  linarith

end Sphere.Proofs.M528Work.M5
