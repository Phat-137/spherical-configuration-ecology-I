import SphereTasks.Part5
import SphereWork.M528.M1CenterType
import SphereWork.M528.M527.GapEdges
import SphereWork.M528.M527.SlackChart
import SphereWork.M528.M527.VertexCap

noncomputable section
set_option maxHeartbeats 400000
open scoped RealInnerProductSpace BigOperators Topology
open Filter

namespace Sphere.Proofs.M528Work.M3P

open Sphere Sphere.Tasks

private lemma inner_xyz7 (x y z u v w : ℝ) : ⟪xyz x y z, xyz u v w⟫ = x*u + y*v + z*w := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  change u*x + v*y + w*z = _
  ring

/-- Full rank criterion from three polar coordinates. -/
lemma fullRank_coords7 (V : Points 7) (M θ : ℝ)
    (h0 : V 0 = xyz 0 0 1) (h1 : V 1 = polar M 0) (h3 : V 3 = polar M θ)
    (hM0 : 0 < M) (hM1 : M < 1) (hsin : Real.sin θ ≠ 0) : FullRank V := by
  let r := Real.sqrt (1 - M ^ 2)
  have hr0 : 0 < r := by
    dsimp [r]
    exact Real.sqrt_pos.mpr (by nlinarith)
  let S := Submodule.span ℝ (Set.range V)
  have hV0 : V 0 ∈ S := Submodule.subset_span ⟨0, rfl⟩
  have hV1 : V 1 ∈ S := Submodule.subset_span ⟨1, rfl⟩
  have hV3 : V 3 ∈ S := Submodule.subset_span ⟨3, rfl⟩
  have he3 : xyz 0 0 1 ∈ S := by rwa [← h0]
  have hr0' : Real.sqrt (1 - M ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have he1 : xyz 1 0 0 ∈ S := by
    have hm := Submodule.smul_mem S r⁻¹ (Submodule.sub_mem S hV1 (Submodule.smul_mem S M hV0))
    convert hm using 1
    ext k
    fin_cases k <;> simp [h1, h0, polar, xyz, r]
    all_goals field_simp [hr0']
    all_goals ring
  have hbase : V 3 - M • V 0 - Real.cos θ • (V 1 - M • V 0) =
      (r * Real.sin θ) • xyz 0 1 0 := by
    ext k
    fin_cases k <;> simp [h3, h1, h0, polar, xyz, r]
    all_goals ring
  have he2 : xyz 0 1 0 ∈ S := by
    have hcoef : (r * Real.sin θ) ≠ 0 := mul_ne_zero hr0.ne' hsin
    have hmem := Submodule.smul_mem S (r * Real.sin θ)⁻¹
      (Submodule.sub_mem S (Submodule.sub_mem S hV3 (Submodule.smul_mem S M hV0))
        (Submodule.smul_mem S (Real.cos θ) (Submodule.sub_mem S hV1 (Submodule.smul_mem S M hV0))))
    have heq : (r * Real.sin θ)⁻¹ •
        (V 3 - M • V 0 - Real.cos θ • (V 1 - M • V 0)) = xyz 0 1 0 := by
      rw [hbase, smul_smul, inv_mul_cancel₀ hcoef, one_smul]
    rwa [heq] at hmem
  change Submodule.span ℝ (Set.range V) = ⊤
  rw [eq_top_iff]
  intro p hp
  have hpdecomp : p = p 0 • xyz 1 0 0 + p 1 • xyz 0 1 0 + p 2 • xyz 0 0 1 := by
    apply PiLp.ext
    intro k
    fin_cases k <;> simp [xyz]
  rw [hpdecomp]
  exact Submodule.add_mem S
    (Submodule.add_mem S (Submodule.smul_mem S _ he1) (Submodule.smul_mem S _ he2))
    (Submodule.smul_mem S _ he3)

/-- The centre branch has full rank for `0 < m < 1`. -/
lemma fullRank_center {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    FullRank (M526Work.center m) := by
  have h0 := M528Work.cen0 m
  have h1 := M528Work.cen1 m
  have h3 := M528Work.cen3 m
  have hsin : Real.sin (2 * Real.pi / 3) ≠ 0 := by
    have := Real.sin_pos_of_pos_of_lt_pi (by positivity : (0:ℝ) < 2 * Real.pi / 3)
      (by linarith [Real.pi_pos])
    exact this.ne'
  exact fullRank_coords7 (M526Work.center m) m (2 * Real.pi / 3) h0 h1 h3 hm0 hm1 hsin

/-- The mirror vertex branch has full rank eventually in positive relaxation. -/
lemma eventually_vertexWidth_lt_pi_six :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), M527Work.vertexWidth δ < Real.pi / 6 := by
  have hwlim : Tendsto (fun δ : ℝ => M527Work.vertexWidth δ / δ)
      (𝓝[>] (0 : ℝ)) (𝓝 sevenL) := M527Work.vertexWidth_lim
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < Real.pi / (6 * (sevenL + 1)) := by
    apply nhdsWithin_le_nhds
    exact Iio_mem_nhds (by
      have := M527Work.sevenL_pos
      positivity)
  have hb : ∀ᶠ δ in 𝓝[>] (0 : ℝ), M527Work.vertexWidth δ / δ < sevenL + 1 :=
    hwlim.eventually_lt_const (by linarith [M527Work.sevenL_pos])
  filter_upwards [hb, hδ, self_mem_nhdsWithin] with δ hb hd hpos
  have hpos' : 0 < δ := hpos
  have hwlt : M527Work.vertexWidth δ < (sevenL + 1) * δ := (div_lt_iff₀ hpos').mp hb
  have hmul : (sevenL + 1) * δ < (sevenL + 1) * (Real.pi / (6 * (sevenL + 1))) :=
    mul_lt_mul_of_pos_left hd (by linarith [M527Work.sevenL_pos])
  have heq : (sevenL + 1) * (Real.pi / (6 * (sevenL + 1))) = Real.pi / 6 := by
    have hne : sevenL + 1 ≠ 0 := by linarith [M527Work.sevenL_pos]
    field_simp [hne]
  linarith

lemma fullRank_vertex_of_bounds {M w : ℝ}
    (h0 : gapLine M (-w) 0 = xyz 0 0 1) (h1 : gapLine M (-w) 1 = polar M 0)
    (h3 : gapLine M (-w) 3 = polar M (2 * Real.pi / 3 - 2 * w))
    (hM0 : 0 < M) (hM1 : M < 1) (hw0 : 0 < w) (hw1 : w < Real.pi / 6) :
    FullRank (gapLine M (-w)) := by
  have hθ0 : 0 < 2 * Real.pi / 3 - 2 * w := by
    have := Real.pi_pos; linarith
  have hθ1 : 2 * Real.pi / 3 - 2 * w < Real.pi := by
    have := Real.pi_pos; linarith
  exact fullRank_coords7 (gapLine M (-w)) M (2 * Real.pi / 3 - 2 * w) h0 h1 h3 hM0 hM1
    (Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1).ne'

lemma eventually_fullRank_vertex :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      FullRank (gapLine (codeM + δ) (-M527Work.vertexWidth δ)) := by
  have hδsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 / 4 := by
    apply nhdsWithin_le_nhds
    exact Iio_mem_nhds (by norm_num)
  filter_upwards [eventually_vertexWidth_lt_pi_six, hδsmall,
    M527Work.vertexWidth_positive, self_mem_nhdsWithin]
    with δ hw hd hwpos hδpos
  have hδp : 0 < δ := hδpos
  have hM0 : 0 < codeM + δ := add_pos M526Work.codeM_pos hδp
  have hM1 : codeM + δ < 1 := by linarith [M526Work.codeM_quarter, hd]
  have hV : gapLine (codeM + δ) (-M527Work.vertexWidth δ) =
      gapPoints (codeM + δ) (M527Work.vertexGaps δ) :=
    (M527Work.vertexGaps_line (codeM + δ) δ).symm
  have hgz0 : M527Work.gapAngle (M527Work.vertexGaps δ) 0 =
      2 * Real.pi / 3 - 2 * M527Work.vertexWidth δ := by
    simp [M527Work.gapAngle, M527Work.vertexGaps, M527Work.facetPoint]
    ring
  have h0 : gapLine (codeM + δ) (-M527Work.vertexWidth δ) 0 = xyz 0 0 1 := by
    rw [hV]; exact M527Work.gapP0 _ _
  have h1 : gapLine (codeM + δ) (-M527Work.vertexWidth δ) 1 = polar (codeM + δ) 0 := by
    rw [hV]; exact M527Work.gapU0 _ _
  have h3 : gapLine (codeM + δ) (-M527Work.vertexWidth δ) 3 =
      polar (codeM + δ) (2 * Real.pi / 3 - 2 * M527Work.vertexWidth δ) := by
    rw [hV, M527Work.gapU1, hgz0]
  exact fullRank_vertex_of_bounds h0 h1 h3 hM0 hM1 hwpos hw

end Sphere.Proofs.M528Work.M3P
