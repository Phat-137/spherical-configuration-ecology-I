import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

namespace Sphere.Proofs.M728Work

noncomputable section

abbrev EdgeWeight := Fin 8 → Fin 8 → ℝ

def sumAllEdges (f : EdgeWeight) : ℝ :=
  ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j

/-- The middle mirrored pair belongs half to each side. -/
def leftHigh (f : EdgeWeight) : ℝ := f 4 5/2 + f 2 3 + f 1 2 + f 1 3 + f 2 4 + f 3 5

def rightHigh (f : EdgeWeight) : ℝ := f 4 5/2 + f 6 7 + f 0 6 + f 0 7 + f 4 6 + f 5 7

def leftLow (f : EdgeWeight) : ℝ := leftHigh f + f 2 5 + f 3 4 + f 1 4 + f 1 5

def rightLow (f : EdgeWeight) : ℝ := rightHigh f + f 4 7 + f 5 6 + f 0 4 + f 0 5

def highRemainder (f : EdgeWeight) : ℝ := f 0 2 + f 0 3 + f 0 4 + f 0 5 + f 1 4 + f 1 5 + f 1 6 + f 1 7 + f 2 5 + f 2 6 + f 2 7 + f 3 4 + f 3 6 + f 3 7 + f 4 7 + f 5 6

def lowRemainder (f : EdgeWeight) : ℝ := f 0 2 + f 0 3 + f 1 6 + f 1 7 + f 2 6 + f 2 7 + f 3 6 + f 3 7

/-- Twelve distinct unordered pairs in the high-order sub-sum. -/
def highEdge : Fin 12 → (Fin 8 × Fin 8) :=
  ![(0,1), (4,5), (2,3), (6,7), (1,2), (1,3), (0,6), (0,7), (2,4), (3,5), (4,6), (5,7)]

theorem highEdge_sorted (i : Fin 12) : (highEdge i).1 < (highEdge i).2 := by
  fin_cases i <;> decide

theorem highEdge_sum (f : EdgeWeight) :
    (∑ i : Fin 12, f (highEdge i).1 (highEdge i).2) = f 0 1 + leftHigh f + rightHigh f := by
  norm_num [Fin.sum_univ_succ,highEdge,leftHigh,rightHigh] <;> ring

theorem highEdge_decomposition (f : EdgeWeight) :
    sumAllEdges f = f 0 1 + leftHigh f + rightHigh f + highRemainder f := by
  norm_num [sumAllEdges, Finset.sum_filter,Fin.sum_univ_succ,leftHigh,rightHigh,highRemainder] <;> ring

theorem lowEdge_decomposition (f : EdgeWeight) :
    sumAllEdges f = f 0 1 + leftLow f + rightLow f + lowRemainder f := by
  norm_num [sumAllEdges, Finset.sum_filter,Fin.sum_univ_succ,leftHigh,rightHigh,leftLow,rightLow,lowRemainder] <;> ring

theorem highEdge_sum_le_total (f : EdgeWeight) (h : ∀ i j, i < j → 0 ≤ f i j) :
    (∑ i : Fin 12, f (highEdge i).1 (highEdge i).2) ≤ sumAllEdges f := by
  rw [highEdge_sum,highEdge_decomposition]
  unfold highRemainder
  linarith only [h 0 2 (by decide), h 0 3 (by decide), h 0 4 (by decide), h 0 5 (by decide), h 1 4 (by decide), h 1 5 (by decide), h 1 6 (by decide), h 1 7 (by decide), h 2 5 (by decide), h 2 6 (by decide), h 2 7 (by decide), h 3 4 (by decide), h 3 6 (by decide), h 3 7 (by decide), h 4 7 (by decide), h 5 6 (by decide)]

theorem lowEdge_sum_le_total (f : EdgeWeight) (h : ∀ i j, i < j → 0 ≤ f i j) :
    f 0 1 + leftLow f + rightLow f ≤ sumAllEdges f := by
  rw [lowEdge_decomposition]
  unfold lowRemainder
  linarith only [h 0 2 (by decide), h 0 3 (by decide), h 1 6 (by decide), h 1 7 (by decide), h 2 6 (by decide), h 2 7 (by decide), h 3 6 (by decide), h 3 7 (by decide)]

end
end Sphere.Proofs.M728Work
