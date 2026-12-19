import SphereTasks.Part5
import SphereWork.M528.M101Aux
import SphereWork.M528.M1CenterType
import SphereWork.M528.M1GroupOrder
import SphereWork.M528.M1ShapeTransfer
import SphereWork.M528.BranchTypes
import SphereWork.M528.M527.VertexCap

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter

namespace Sphere.Proofs
namespace M528Work
open Sphere Sphere.Tasks
open Sphere.Proofs.M527Work

/-- Eventually in small positive relaxation, any configuration whose shape is the
center branch or the mirror-vertex branch has the corresponding symmetry type,
and the two classes are distinct. -/
theorem branch_types :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (X Y : Points 7),
      shape X = shape (center (codeM + δ)) →
      shape Y = shape (gapLine (codeM + δ) (-vertexWidth δ)) →
      HasType X C3v [1, 3, 3] ∧ HasType Y Cs [1, 1, 1, 2, 2] ∧
        shape X ≠ shape Y := by
  have hcodeM220 : codeM < 11 / 50 := by
    have hroot : isCodeRoot codeM := (Sphere.Proofs.verifiedM517 Sphere.Proofs.verifiedM101).1
    linarith [hroot.2.1]
  filter_upwards [eventually_hasType_vertex_gap,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 11 / 50 - codeM by
      linarith)),
    self_mem_nhdsWithin] with δ hvert hδbound hδpos
  intro X Y hX hY
  change 0 < δ at hδpos
  change δ < 11 / 50 - codeM at hδbound
  have hδ0 : 0 < δ := hδpos
  have hδsmall : codeM + δ < 11 / 50 := by linarith
  have hm : codeM ≤ codeM + δ := le_add_of_nonneg_right hδ0.le
  have hcenter : HasType (center (codeM + δ)) C3v [1, 3, 3] :=
    center_hasType hm hδsmall
  have hXtype : HasType X C3v [1, 3, 3] :=
    (hasType_of_shape_eq hX C3v [1, 3, 3]).mpr hcenter
  have hYtype : HasType Y Cs [1, 1, 1, 2, 2] :=
    (hasType_of_shape_eq hY Cs [1, 1, 1, 2, 2]).mpr hvert
  have hne : shape X ≠ shape Y :=
    shape_ne_of_hasType_C3v_Cs hXtype hYtype
  exact ⟨hXtype, hYtype, hne⟩

end M528Work
end Sphere.Proofs
