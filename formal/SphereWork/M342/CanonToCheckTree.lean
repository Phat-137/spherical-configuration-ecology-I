import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import SphereWork.M342.GreedyCTreeData
import SphereWork.M342.Leaves1_All
import SphereWork.M342.Leaves2_All
import SphereWork.M342.Leaves3_All
import SphereWork.M342.Leaves4_All

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

deriving instance DecidableEq for Sphere.Work.M341.Cert.Lay
deriving instance DecidableEq for Sphere.Work.M341.Cert.Box

namespace Sphere.Work.M342.CanonBridge
open Sphere.Work.M341.Cert
open Sphere.Work.M342.NearCTree

/-- Preorder leaf data of a canonical split tree, carrying the leaf round. -/
def leafDataCTree : CTree → Box → List (Box × Nat)
  | .leaf t, B => [(B, t)]
  | .node k m l r, B =>
      leafDataCTree l (setCoordL B k m) ++ leafDataCTree r (setCoordR B k m)

theorem canonLeafData1 :
    leafDataCTree greedyCTree0 (rootBox 1) = greedyLeaves1 := by
  decide +kernel

theorem canonLeafData2 :
    leafDataCTree greedyCTree1 (rootBox 2) = greedyLeaves2 := by
  decide +kernel

theorem canonLeafData3 :
    leafDataCTree greedyCTree2 (rootBox 3) = greedyLeaves3 := by
  decide +kernel

theorem canonLeafData4 :
    leafDataCTree greedyCTree3 (rootBox 4) = greedyLeaves4 := by
  decide +kernel

/-- Generic unfolding of `checkTree` into the conjunction of all leaf checks. -/
theorem checkTree_eq_all_leafData (T : CTree) (B : Box) :
    checkTree B T =
      (leafDataCTree T B).all (fun p => (chkOpt p.1 p.2 false).isNone) := by
  induction T generalizing B with
  | leaf t => simp [checkTree, leafDataCTree]
  | node k m l r ihl ihr =>
      simp [checkTree, leafDataCTree, List.all_append, ihl, ihr]

theorem checkTree_greedyCTree0 :
    checkTree (rootBox 1) greedyCTree0 = true := by
  rw [checkTree_eq_all_leafData, canonLeafData1]
  have h := greedyLeavesOK1
  simpa [List.all_map, Function.comp_def] using h

theorem checkTree_greedyCTree1 :
    checkTree (rootBox 2) greedyCTree1 = true := by
  rw [checkTree_eq_all_leafData, canonLeafData2]
  have h := greedyLeavesOK2
  simpa [List.all_map, Function.comp_def] using h

theorem checkTree_greedyCTree2 :
    checkTree (rootBox 3) greedyCTree2 = true := by
  rw [checkTree_eq_all_leafData, canonLeafData3]
  have h := greedyLeavesOK3
  simpa [List.all_map, Function.comp_def] using h

theorem checkTree_greedyCTree3 :
    checkTree (rootBox 4) greedyCTree3 = true := by
  rw [checkTree_eq_all_leafData, canonLeafData4]
  have h := greedyLeavesOK4
  simpa [List.all_map, Function.comp_def] using h

theorem greedyCTrees_checkTree_canon :
    ∀ k : Fin 4,
      checkTree (rootBox ((k.val : Int) + 1)) (greedyCTrees k) = true := by
  intro k
  fin_cases k
  · exact checkTree_greedyCTree0
  · exact checkTree_greedyCTree1
  · exact checkTree_greedyCTree2
  · exact checkTree_greedyCTree3

end Sphere.Work.M342.CanonBridge
