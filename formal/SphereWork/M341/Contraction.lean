import SphereWork.M341.Records

/-!
A successful interval cut transports the remaining computation to the
updated layer. The first twenty cuts are unconditional. Each optional
tightening is proved in both branches of the determinant test.
-/
namespace Sphere.Work.M341.Far.Fast
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

@[simp] lemma transfer_layPass (d H l : I) (L : Lay) :
    Option.map toLay (layPass d H l L) = Cert.layPass (toI d) (toI H) (toI l) (toLay L) := by
  unfold layPass Cert.layPass
  iterate 20
    refine transferBind toI ?_ ?_
    · simp
    intro
  refine transferIf ?_ ?_ ?_
  · simp
  · iterate 3
      refine transferBind toI ?_ ?_
      · simp
      intro
    refine transferIf ?_ ?_ ?_
    · simp
    · iterate 6
        refine transferBind toI ?_ ?_
        · simp
        intro
      simp
    · simp
  · refine transferIf ?_ ?_ ?_
    · simp
    · iterate 6
        refine transferBind toI ?_ ?_
        · simp
        intro
      simp
    · simp

@[simp] lemma transfer_layCheck (d H l : I) (L : Lay) :
    Option.map toLay (layCheck d H l L) = Cert.layCheck (toI d) (toI H) (toI l) (toLay L) := by
  unfold layCheck Cert.layCheck
  iterate 2
    refine transferBind toLay ?_ ?_
    · simp
    intro
  iterate 3
    refine transferBind toI ?_ ?_
    · simp
    intro
  refine transferIf ?_ ?_ ?_
  · simp
  · rfl
  iterate 5
    refine transferBind toI ?_ ?_
    · simp
    intro
  simp

end Sphere.Work.M341.Far.Fast
