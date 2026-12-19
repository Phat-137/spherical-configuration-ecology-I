import SphereWork.M528.M1Compact.CenterHgap
import SphereWork.M528.M5.GlueFinal
import SphereWork.M528.M2CriticalWindow
import SphereWork.M528.M3F.FeasibleGapToEH
import SphereWork.M528.M529reuse.Branch.Basic
import SphereWork.M528.M3Win.WindowCenterContact
import SphereWork.M528.M526.Cap

/-!
# Quantitative separation of the centre and mirror-vertex branches

Using the already proved centre annulus gap `M1Compact.hgap_c_center`, we show
that the two branch shapes are separated by a linear distance `κ δ`.
-/

set_option maxHeartbeats 2000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M8Audit

open Sphere Sphere.Tasks
open Sphere.Proofs.M527Work
open Sphere.Proofs.M528Work
open Sphere.Proofs.M528Work.M5
open Sphere.Proofs.M528Work.M3P

/-- At the left endpoint of the critical window, the vertex energy is strictly
below the centre energy (eventually in `δ`). -/
lemma energy_vertex_lt_center_left_eventually (hM523 : M523) (hM524 : M524) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Energy (dot (softExp (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)))
          (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))
        < Energy (dot (softExp (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)))
          (Sphere.Proofs.M526Work.center (codeM + δ)) := by
  let ρ1 : ℝ := sevenRho0 hM523 hM524 - 1
  have hlim := Sphere.Proofs.M528Work.energy_diff_window_tendsto hM523 hM524 ρ1
  have hval : sevenL ^ 2 * (sevenXi sevenThreshold + ρ1 * sevenAs) < 0 := by
    have hL : 0 < sevenL ^ 2 := by
      have := Sphere.Proofs.M527Work.sevenL_pos; positivity
    have hspec := sevenRho0_spec hM523 hM524
    have hAs := sevenAs_pos hM523
    have hlin : sevenXi sevenThreshold + ρ1 * sevenAs = -sevenAs := by
      dsimp [ρ1]; linarith
    rw [hlin]
    nlinarith
  have hev := hlim.eventually (Iio_mem_nhds hval)
  filter_upwards [hev, self_mem_nhdsWithin] with δ hratio hδpos
  have h3 : 0 < δ ^ 3 := pow_pos hδpos 3
  have hlt : (Energy (dot (softExp (sevenThreshold + ρ1 * δ)))
        (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))) -
      Energy (dot (softExp (sevenThreshold + ρ1 * δ)))
        (Sphere.Proofs.M526Work.center (codeM + δ))) / δ ^ 3 < 0 := by
    linarith [hratio, hval]
  have hnum : Energy (dot (softExp (sevenThreshold + ρ1 * δ)))
        (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))) -
      Energy (dot (softExp (sevenThreshold + ρ1 * δ)))
        (Sphere.Proofs.M526Work.center (codeM + δ)) < 0 := by
    by_contra hnot
    push Not at hnot
    have := div_nonneg hnot h3.le
    linarith
  dsimp [ρ1] at hnum ⊢
  linarith

/-- The centre and mirror-vertex branch shapes are linearly separated on the
critical window. -/
theorem center_vertex_shape_sep_of_gapC
    (hM521 : M521) (hM523 : M523) (hM524 : M524) :
    ∃ cSep > 0, ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 →
      cSep * δ ≤ dist (shape (Sphere.Proofs.M526Work.center (codeM + δ)))
        (shape (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))) := by
  classical
  obtain ⟨κg, hκg, δ3, hδ3, hgap⟩ :=
    Sphere.Proofs.M528Work.M1Compact.hgap_c_center hM521 hM523 hM524 (c := 1) one_pos
  refine ⟨κg, hκg, ?_⟩
  rw [← Sphere.Proofs.M528Work.M3Win.eventually_nhdsGT_iff_exists]
  have hev1 := energy_vertex_lt_center_left_eventually hM523 hM524
  have hcfg_c := Sphere.Work.M529.centerZ_config_cap
  have hcfg_v := Sphere.Work.M529.vertexZ_config_cap
  have hs7pos : 0 < sevenThreshold := sevenThreshold_pos hM523
  have hleftpos : 0 < sevenThreshold / (2 * (|sevenRho0 hM523 hM524 - 1| + 1)) := by
    have : 0 ≤ |sevenRho0 hM523 hM524 - 1| + 1 := by positivity
    positivity
  filter_upwards [self_mem_nhdsWithin, hev1, hcfg_c, hcfg_v,
    nhdsWithin_le_nhds (Iio_mem_nhds hδ3),
    nhdsWithin_le_nhds (Iio_mem_nhds hleftpos)] with δ hδpos hev hCc hCv hδ3lt hδleft
  have hδ0' : (0 : ℝ) < δ := hδpos
  have hs0pos : 0 < sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ :=
    Sphere.Proofs.M528Work.M3F.window_left_pos_aux hs7pos hδ0' hδleft
  by_contra hsep
  have hdlt : dist (shape (Sphere.Proofs.M526Work.center (codeM + δ)))
      (shape (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))) < κg * δ :=
    lt_of_not_ge hsep
  have hdpos : 0 < dist (shape (Sphere.Proofs.M526Work.center (codeM + δ)))
      (shape (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))) := by
    by_contra hnot
    have hd0 : dist (shape (Sphere.Proofs.M526Work.center (codeM + δ)))
        (shape (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))) = 0 :=
      le_antisymm (not_lt.mp hnot) dist_nonneg
    have hshape : shape (Sphere.Proofs.M526Work.center (codeM + δ)) =
        shape (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))) :=
      dist_eq_zero.mp hd0
    have heq := Sphere.Proofs.M526Work.energy_eq_of_shape hshape
      (softExp (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ))
    linarith [hev, heq]
  let r0 : ℝ := dist (shape (Sphere.Proofs.M526Work.center (codeM + δ)))
      (shape (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))) / 2
  have hr0pos : 0 < r0 := half_pos hdpos
  have hr0le : r0 ≤ κg * δ := by
    dsimp [r0]; linarith
  obtain ⟨H0, hH0⟩ := hgap δ hδ0' hδ3lt r0 hr0pos hr0le
  let s0 : ℝ := sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ
  have hs0mem : s0 ∈ Set.Icc (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)
      (sevenThreshold + (sevenRho0 hM523 hM524 + 1) * δ) := by
    constructor
    · rfl
    · dsimp [s0]; nlinarith [hδ0']
  let Ezc : ℝ := Energy (dot (softExp s0)) (Sphere.Proofs.M526Work.center (codeM + δ))
  let Ezv : ℝ := Energy (dot (softExp s0))
      (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))
  have hΔEpos : 0 < Ezc - Ezv := by
    dsimp [Ezc, Ezv, s0]
    linarith [hev]
  let H : ℝ := max H0 (max 1 (98 / (Ezc - Ezv)))
  have hHge0 : H0 ≤ H := le_max_left _ _
  have hHge1 : 1 ≤ H := le_trans (le_max_left 1 (98 / (Ezc - Ezv))) (le_max_right _ _)
  have hHge98 : 98 / (Ezc - Ezv) ≤ H :=
    le_trans (le_max_right 1 (98 / (Ezc - Ezv))) (le_max_right _ _)
  have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one hHge1
  have hHΔ : 98 ≤ H * (Ezc - Ezv) := by
    have := (div_le_iff₀ hΔEpos).mp hHge98
    linarith
  have hdist_ge : r0 ≤ dist (shape (Sphere.Work.M529.vertexZ δ))
      (shape (Sphere.Work.M529.centerZ δ)) := by
    dsimp [r0]
    have hcomm : dist (shape (Sphere.Work.M529.vertexZ δ))
        (shape (Sphere.Work.M529.centerZ δ)) =
        dist (shape (Sphere.Proofs.M526Work.center (codeM + δ)))
          (shape (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))) := by
      rw [dist_comm]; rfl
    rw [hcomm]; linarith
  have hdist_le : dist (shape (Sphere.Work.M529.vertexZ δ))
      (shape (Sphere.Work.M529.centerZ δ)) ≤ κg * δ := by
    have hcomm : dist (shape (Sphere.Work.M529.vertexZ δ))
        (shape (Sphere.Work.M529.centerZ δ)) =
        dist (shape (Sphere.Proofs.M526Work.center (codeM + δ)))
          (shape (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))) := by
      rw [dist_comm]; rfl
    rw [hcomm]; exact le_of_lt hdlt
  have hEH := hH0 H hHge0 s0 hs0mem (Sphere.Work.M529.vertexZ δ) hCv.1
    hdist_ge hdist_le
  have hZv_eq : Sphere.Work.M529.vertexZ δ =
      gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)) := by
    dsimp [Sphere.Work.M529.vertexZ]
    rw [show Sphere.Proofs.M529Work.Geo.vertexWidth δ =
      Sphere.Proofs.M527Work.vertexWidth δ from rfl]
  have hEH' : EH (softExp s0) (codeM + δ) 1 H (Sphere.Proofs.M526Work.center (codeM + δ)) <
      EH (softExp s0) (codeM + δ) 1 H
        (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))) := by
    simpa [Sphere.Work.M529.centerZ, hZv_eq] using hEH
  have hle_c : Ezc ≤ EH (softExp s0) (codeM + δ) 1 H
      (Sphere.Proofs.M526Work.center (codeM + δ)) :=
    Sphere.Proofs.M528Work.M5.softEnergy_le_EH (softExp s0) (codeM + δ) 1 H
      (by norm_num) hHpos (Sphere.Proofs.M526Work.center (codeM + δ))
  have hle_v : EH (softExp s0) (codeM + δ) 1 H
        (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))) ≤
      Ezv + 49 * 1 / H := by
    have := Sphere.Proofs.M528Work.M5.EH_le_energy_add (softExp s0) (codeM + δ) 1 H
      (by norm_num) hHpos (Z := Sphere.Work.M529.vertexZ δ) hCv.2
    have hZv : Sphere.Work.M529.vertexZ δ =
        gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)) := rfl
    simpa [Ezv, hZv] using this
  have h49 : 49 * 1 / H ≤ (Ezc - Ezv) / 2 := by
    rw [mul_one, div_le_iff₀ hHpos]
    nlinarith [hHΔ]
  dsimp [Ezc, Ezv, s0] at hΔEpos h49 hle_c hle_v hEH'
  linarith [hle_c, hle_v, hEH', h49]

end Sphere.Proofs.M528Work.M8Audit
