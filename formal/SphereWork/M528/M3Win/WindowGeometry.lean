import SphereWork.M528.M3Win.WindowCenterContact
import SphereWork.M528.M3P.Geometry7
import SphereWork.M528.AssemblyTypes
import SphereWork.M528.M529reuse.Branch.RowFull

/-!
# Window-uniform geometry and type package for the two branches
-/

set_option maxHeartbeats 1200000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M3Win

open Sphere Sphere.Tasks Sphere.Work.M529
open Sphere.Proofs.M529Work.Geo Sphere.Proofs.M529Work.M3

/-- Definitional bridge between the two copies of `positiveContact7`. -/
lemma positiveContact7_bridge (X : Points 7) (M : ℝ) (f : ℝ → ℝ) :
    Sphere.Proofs.M528Work.M3P.positiveContact7 X M f ↔
      Sphere.Work.M529.positiveContact7 X M f := Iff.rfl

/-- Definitional bridge between the two copies of `RowFull`. -/
lemma RowFull_bridge (X : Points 7) (M : ℝ) :
    Sphere.Proofs.M528Work.M3P.RowFull X M ↔ Sphere.Work.M529.RowFull X M := Iff.rfl

/-- Definitional bridge between the two copies of `ColFull`. -/
lemma ColFull_bridge (X : Points 7) (M : ℝ) :
    Sphere.Proofs.M528Work.M3P.ColFull X M ↔ Sphere.Work.M529.ColFull X M := Iff.rfl

/-- The centre branch has all constraint-geometry properties uniformly near `δ = 0`. -/
theorem center_window_geometry :
    ∃ δ0, 0 < δ0 ∧ ∀ δ, 0 < δ → δ < δ0 →
      Configuration (Sphere.Proofs.M526Work.center (codeM + δ)) ∧
      MaxLe (Sphere.Proofs.M526Work.center (codeM + δ)) (codeM + δ) ∧
      FullRank (Sphere.Proofs.M526Work.center (codeM + δ)) ∧
      Sphere.Proofs.M528Work.M3P.RowFull
        (Sphere.Proofs.M526Work.center (codeM + δ)) (codeM + δ) ∧
      HasType (Sphere.Proofs.M526Work.center (codeM + δ)) C3v [1, 3, 3] := by
  rw [← eventually_nhdsGT_iff_exists]
  have hfull : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      FullRank (Sphere.Proofs.M526Work.center (codeM + δ)) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [codeM_quarter_local] : (0 : ℝ) < 1 - codeM))]
      with δ hδ hδ1
    have hδpos : 0 < δ := hδ
    have hδ1' : δ < 1 - codeM := hδ1
    exact Sphere.Proofs.M528Work.M3P.fullRank_center
      (by linarith [codeM_pos_local, hδpos]) (by linarith [codeM_quarter_local, hδ1'])
  have hrow : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Sphere.Proofs.M528Work.M3P.RowFull
        (Sphere.Proofs.M526Work.center (codeM + δ)) (codeM + δ) := by
    filter_upwards [centerZ_RowFull] with δ hδ
    simpa [Sphere.Proofs.M528Work.M3P.RowFull, Sphere.Work.M529.RowFull,
      Sphere.Proofs.M528Work.M3P.Act, Sphere.Work.M529.Act,
      Sphere.Work.M529.centerZ, Sphere.Proofs.M526Work.center] using hδ
  have hcfg : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Configuration (Sphere.Proofs.M526Work.center (codeM + δ)) ∧
      MaxLe (Sphere.Proofs.M526Work.center (codeM + δ)) (codeM + δ) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [codeM_quarter_local] : (0 : ℝ) < 1 / 4 - codeM))]
      with δ hδ hδ1
    have hδpos : 0 < δ := hδ
    have hδ1' : δ < 1 / 4 - codeM := hδ1
    have hδq : codeM + δ < 1 / 4 := by linarith
    exact ⟨Sphere.Proofs.M528Work.center_config (le_add_of_nonneg_right hδpos.le) hδq,
      Sphere.Proofs.M526Work.center_cap (le_add_of_nonneg_right hδpos.le) hδq⟩
  have htype : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      HasType (Sphere.Proofs.M526Work.center (codeM + δ)) C3v [1, 3, 3] := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by
        have hroot : isCodeRoot codeM := (Sphere.Proofs.verifiedM517 Sphere.Proofs.verifiedM101).1
        linarith [hroot.2.1] : (0 : ℝ) < 11 / 50 - codeM))]
      with δ hδ hδ1
    have hδ1' : δ < 11 / 50 - codeM := hδ1
    exact Sphere.Proofs.M528Work.center_hasType (le_add_of_nonneg_right hδ.le) (by linarith)
  filter_upwards [hcfg, hfull, hrow, htype] with δ hcfgδ hfullδ hrowδ htypeδ
  exact ⟨hcfgδ.1, hcfgδ.2, hfullδ, hrowδ, htypeδ⟩


/-- The mirror-vertex branch has all constraint-geometry properties uniformly near `δ = 0`. -/
theorem vertex_window_geometry :
    ∃ δ0, 0 < δ0 ∧ ∀ δ, 0 < δ → δ < δ0 →
      Configuration (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))) ∧
      MaxLe (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))) (codeM + δ) ∧
      FullRank (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))) ∧
      Sphere.Proofs.M528Work.M3P.RowFull
        (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))) (codeM + δ) ∧
      HasType (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))
        Cs [1, 1, 1, 2, 2] := by
  rw [← eventually_nhdsGT_iff_exists]
  have hcfg : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Configuration (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))) ∧
      MaxLe (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))) (codeM + δ) := by
    filter_upwards [Sphere.Proofs.M527Work.vertex_true_cap] with δ h
    simpa [Sphere.Proofs.M527Work.vertexGaps_line] using h
  have hfull : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      FullRank (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))) :=
    Sphere.Proofs.M528Work.M3P.eventually_fullRank_vertex
  have hrow : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Sphere.Proofs.M528Work.M3P.RowFull
        (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))) (codeM + δ) := by
    filter_upwards [vertexZ_RowFull] with δ hδ
    have hw : Sphere.Proofs.M529Work.Geo.vertexWidth δ =
        Sphere.Proofs.M527Work.vertexWidth δ := rfl
    rw [← hw]
    simpa [Sphere.Proofs.M528Work.M3P.RowFull, Sphere.Work.M529.RowFull,
      Sphere.Proofs.M528Work.M3P.Act, Sphere.Work.M529.Act,
      Sphere.Work.M529.vertexZ] using hδ
  have htype : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      HasType (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))
        Cs [1, 1, 1, 2, 2] :=
    Sphere.Proofs.M528Work.eventually_hasType_vertex_gap
  filter_upwards [hcfg, hfull, hrow, htype] with δ hcfgδ hfullδ hrowδ htypeδ
  exact ⟨hcfgδ.1, hcfgδ.2, hfullδ, hrowδ, htypeδ⟩

end Sphere.Proofs.M528Work.M3Win
