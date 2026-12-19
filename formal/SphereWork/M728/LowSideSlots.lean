import SphereWork.M728.AnglesAsEdges

namespace Sphere.Proofs.M728Work

open Sphere
open scoped RealInnerProductSpace

noncomputable section

def slotResidue (j : LowRow) (x : AngularPoint) (i : Fin 6) : ℝ :=
  residue j (sideAux x (edgeCast i))

def sixResidueSum (j : LowRow) (x : AngularPoint) : ℝ :=
  slotResidue j x 0 + slotResidue j x 1/2 +
    2*slotResidue j x 2+2*slotResidue j x 3+2*slotResidue j x 4+2*slotResidue j x 5

theorem prefix_low_scalar (j : LowRow) (x : AngularPoint) :
    prefixScalar (lowBase j x) (lowTerm j x) 6 = lowBase j x + sixResidueSum j x := by
  norm_num [prefixScalar,lowTerm,sixResidueSum,sixWeights,slotResidue] <;> ring

def residueEdges (j : LowRow) (X : Points 8) : EdgeWeight :=
  fun i k => residue j ⟪X i,X k⟫

theorem left_residue_slots (j : LowRow) (a : Fin 5 → ℝ) (z : Fin 3 → ℝ)
    (hz : ∀ k, z k ∈ Set.Icc (-1:ℝ) 1) :
    leftLow (residueEdges j (adjacentRep a z)) = sixResidueSum j (leftPoint a z) := by
  have h (k : Fin 6) : residue j (edgeDot (adjacentRep a z) (leftRepresentativeEdge k)) =
      slotResidue j (leftPoint a z) k := congrArg (residue j) (left_representative_dot a z hz k)
  have h' (k : Fin 6) : residue j (edgeDot (adjacentRep a z) (leftOtherEdge k)) =
      slotResidue j (leftPoint a z) k :=
    (congrArg (residue j) (left_other_dot a z k)).trans (h k)
  have e0 := h 0
  have e1 := h 1
  have e2 := h 2
  have e3 := h 3
  have e4 := h 4
  have e5 := h 5
  have f2 := h' 2
  have f3 := h' 3
  have f4 := h' 4
  have f5 := h' 5
  norm_num [edgeDot,leftRepresentativeEdge,leftOtherEdge] at e0 e1 e2 e3 e4 e5 f2 f3 f4 f5
  unfold leftLow leftHigh residueEdges sixResidueSum
  rw [e0,e1,e2,e3,e4,e5,f2,f3,f4,f5]
  ring

theorem right_residue_slots (j : LowRow) (a : Fin 5 → ℝ) (z : Fin 3 → ℝ)
    (hz : ∀ k, z k ∈ Set.Icc (-1:ℝ) 1) :
    rightLow (residueEdges j (adjacentRep a z)) = sixResidueSum j (rightPoint a z) := by
  have h (k : Fin 6) : residue j (edgeDot (adjacentRep a z) (rightRepresentativeEdge k)) =
      slotResidue j (rightPoint a z) k := congrArg (residue j) (right_representative_dot a z hz k)
  have h' (k : Fin 6) : residue j (edgeDot (adjacentRep a z) (rightOtherEdge k)) =
      slotResidue j (rightPoint a z) k :=
    (congrArg (residue j) (right_other_dot a z k)).trans (h k)
  have e0 := h 0
  have e1 := h 1
  have e2 := h 2
  have e3 := h 3
  have e4 := h 4
  have e5 := h 5
  have f2 := h' 2
  have f3 := h' 3
  have f4 := h' 4
  have f5 := h' 5
  norm_num [edgeDot,rightRepresentativeEdge,rightOtherEdge] at e0 e1 e2 e3 e4 e5 f2 f3 f4 f5
  unfold rightLow rightHigh residueEdges sixResidueSum
  rw [e0,e1,e2,e3,e4,e5,f2,f3,f4,f5]
  ring

theorem low_base_connection (j : LowRow) (x : AngularPoint) :
    lowBase j x = lowLambda j*(x 2+x 3-1)+
      lowMu j*sideCentroid (x 0) (x 1) (x 2) (x 3)+
      lowNu j*sideAxialMoment (x 0) (x 1) := by
  have hs := sideAux_moments x
  rw [hs.1,hs.2]
  unfold lowBase
  ring

end
end Sphere.Proofs.M728Work
