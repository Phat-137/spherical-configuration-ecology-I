import SphereWork.M728.AnchorLPPart1
import SphereWork.M728.AnchorLPPart2
import SphereWork.M728.AnchorLPPart3
import SphereWork.M728.AnchorLPPart4

namespace Sphere.Proofs.M728Work.AnchorLP

open Sphere Sphere.Tasks Sphere.Work.M728
open scoped BigOperators RealInnerProductSpace

set_option maxHeartbeats 800000 in
theorem missing_exponents_from_anchors {X : Points 8} (hX : Configuration X) (hcap : MaxLe X (121 / 200))
    (ha5 : normalizedJ 5 + 5/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 5))
    (ha8 : normalizedJ 8 + 22/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 8))
    (ha12 : normalizedJ 12 + 38/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 12))
    (ha17 : normalizedJ 17 + 70/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 17))
    (ha24 : normalizedJ 24 + 65/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 24))
    {n : Nat} (hn : n ∈ ({6, 7, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23} : Set Nat)) :
    normalizedJ n < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ n) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lp_6 hX hcap ha5 ha8 ha12 ha17 ha24
  · exact lp_7 hX hcap ha5 ha8 ha12 ha17 ha24
  · exact lp_9 hX hcap ha5 ha8 ha12 ha17 ha24
  · exact lp_10 hX hcap ha5 ha8 ha12 ha17 ha24
  · exact lp_11 hX hcap ha5 ha8 ha12 ha17 ha24
  · exact lp_13 hX hcap ha5 ha8 ha12 ha17 ha24
  · exact lp_14 hX hcap ha5 ha8 ha12 ha17 ha24
  · exact lp_15 hX hcap ha5 ha8 ha12 ha17 ha24
  · exact lp_16 hX hcap ha5 ha8 ha12 ha17 ha24
  · exact lp_18 hX hcap ha5 ha8 ha12 ha17 ha24
  · exact lp_19 hX hcap ha5 ha8 ha12 ha17 ha24
  · exact lp_20 hX hcap ha5 ha8 ha12 ha17 ha24
  · exact lp_21 hX hcap ha5 ha8 ha12 ha17 ha24
  · exact lp_22 hX hcap ha5 ha8 ha12 ha17 ha24
  · exact lp_23 hX hcap ha5 ha8 ha12 ha17 ha24

theorem normalizedJ24_lt_tight : normalizedJ 24 < 8179 / 1000 := by
  rw [normalizedJ_eq_rad, reference_radical_rec]
  norm_num [referencePairRec]

end Sphere.Proofs.M728Work.AnchorLP
