import SphereWork.M528.M2Final.UniformRank
import SphereWork.M528.M529reuse.Branch.RankPersist
import SphereWork.M528.Finish.UniformChart
import SphereWork.M528.M3Win.WindowGeometry
import SphereWork.M528.M2Final.Weights

/-!
# Branch packages: controlled chart linear and uniform right inverse

For the centre and mirror-vertex branch families we combine `exists_chart_family`
(explicit controlled chart linear `Lf δ`), the uniform quantitative chart
decode (`Finish.uniform_chart_quant_all`), and the uniform right inverse of the
active-edge derivative map (`branch_rightInverse_of_chart_family`).
-/

set_option maxHeartbeats 3000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M2Final

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P Sphere.Proofs.M528Work.KKT

private lemma actEdgeLin_apply (S : Finset (Fin 7 × Fin 7)) (Z : Points 7)
    (L : Vec 11 →ₗ[ℝ] Points 7) (v : Vec 11) (p : {p : Fin 7 × Fin 7 // p ∈ S}) :
    actEdgeLin S Z L v p = edgeD Z (L v) p.1.1 p.1.2 := rfl

/-- Generic branch package. -/
theorem branch_package
    (S : Finset (Fin 7 × Fin 7))
    (hSsurj : ∀ t : {p : Fin 7 × Fin 7 // p ∈ S} → ℝ,
      ∃ v : Points 7, Tangent optSeven v ∧
        ∀ p : {p : Fin 7 × Fin 7 // p ∈ S}, edgeD optSeven v p.1.1 p.1.2 = t p)
    (hSlt : ∀ p ∈ S, p.1 < p.2)
    (Zf : ℝ → Points 7) (hcont : Tendsto Zf (𝓝[>] (0 : ℝ)) (𝓝 optSeven))
    (hgood : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Configuration (Zf δ) ∧ FullRank (Zf δ))
    (hrow : ∀ᶠ δ in 𝓝[>] (0 : ℝ), M3P.RowFull (Zf δ) (codeM + δ))
    (hact : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j : Fin 7, i < j →
      (⟪Zf δ i, Zf δ j⟫ = codeM + δ ↔ (i, j) ∈ S)) :
    ∃ δ0 > 0, ∃ cL > 0, ∃ CL > 0, CL ≤ 10 ∧ ∃ cR > 0, ∃ ρ > 0, ∃ C > 0, ∃ K > 0,
      ∃ Lf : ℝ → (Vec 11 →ₗ[ℝ] Points 7),
        (∀ δ, 0 < δ → δ < δ0 →
          Function.Injective (Lf δ) ∧
          Set.range (Lf δ) = {v | normalSlice (Zf δ) v} ∧
          (∀ x : Vec 11, cL * ‖x‖ ≤ ‖Lf δ x‖) ∧
          (∀ x : Vec 11, ‖Lf δ x‖ ≤ CL * ‖x‖) ∧
          (∀ a : E, cR * ‖a‖ ≤ ‖rotC (Zf δ) a‖) ∧
          (∀ Y : Points 7, Configuration Y → dist (shape Y) (shape (Zf δ)) < ρ →
            ∃ z : Vec 11, ‖z‖ ≤ C * dist (shape Y) (shape (Zf δ)) ∧
              shape Y = shape (chartMap (Zf δ) (Lf δ) z)) ∧
          ∃ RJI : ((IF (Zf δ) (codeM + δ)) → ℝ) →L[ℝ] Vec 11,
            (∀ t, JI (Zf δ) (Lf δ) (codeM + δ) (RJI t) = t) ∧ ‖RJI‖ ≤ K) := by
  classical
  obtain ⟨δ1, hδ1, cL, hcL, CL, hCL, hCL10, Ccl, hCcl, Lf, hprops, hLtend⟩ :=
    exists_chart_family Zf hcont hgood
  obtain ⟨δ2, hδ2, cR, hcR, hrot⟩ := KKT.exists_uniform_rotC_lower hcont hgood
  obtain ⟨δ3, hδ3, K, hKpos, hR⟩ :=
    branch_rightInverse_of_chart_family S hSsurj Zf hcont hgood Lf hLtend
  obtain ⟨δ4, hδ4, hrowδ⟩ := KKT.eventually_nhdsGT_iff_exists.mp hrow
  obtain ⟨δ5, hδ5, hactδ⟩ := KKT.eventually_nhdsGT_iff_exists.mp hact
  obtain ⟨δ6, hδ6, hgoodδ⟩ := KKT.eventually_nhdsGT_iff_exists.mp hgood
  obtain ⟨ρ, hρ, C, hC, hchart⟩ :=
    Finish.uniform_chart_quant_all cL CL cR hcL hCL hcR hCL10
  let δ0 : ℝ := min (min (min (min (min δ1 δ2) δ3) δ4) δ5) δ6
  have hδ0pos : 0 < δ0 := by
    dsimp [δ0]
    exact lt_min (lt_min (lt_min (lt_min (lt_min hδ1 hδ2) hδ3) hδ4) hδ5) hδ6
  have hδ1le : δ0 ≤ δ1 := by
    dsimp [δ0]
    exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
      (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))))
  have hδ2le : δ0 ≤ δ2 := by
    dsimp [δ0]
    exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
      (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))))
  have hδ3le : δ0 ≤ δ3 := by
    dsimp [δ0]
    exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
      (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hδ4le : δ0 ≤ δ4 := by
    dsimp [δ0]
    exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hδ5le : δ0 ≤ δ5 := by
    dsimp [δ0]
    exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ6le : δ0 ≤ δ6 := by
    dsimp [δ0]
    exact min_le_right _ _
  refine ⟨δ0, hδ0pos, cL, hcL, CL, hCL, hCL10, cR, hcR, ρ, hρ, C, hC, K, hKpos, Lf, ?_⟩
  intro δ hδpos hδlt
  have hδ1' : δ < δ1 := lt_of_lt_of_le hδlt hδ1le
  have hδ2' : δ < δ2 := lt_of_lt_of_le hδlt hδ2le
  have hδ3' : δ < δ3 := lt_of_lt_of_le hδlt hδ3le
  have hδ4' : δ < δ4 := lt_of_lt_of_le hδlt hδ4le
  have hδ5' : δ < δ5 := lt_of_lt_of_le hδlt hδ5le
  have hδ6' : δ < δ6 := lt_of_lt_of_le hδlt hδ6le
  obtain ⟨hLinj, hLrange, hLlow, hLup, hLclose⟩ := hprops δ hδpos hδ1'
  have hrotδ := hrot δ hδpos hδ2'
  have hgoodδ' := hgoodδ δ hδpos hδ6'
  have hrowδ' := hrowδ δ hδpos hδ4'
  have hactδ' := hactδ δ hδpos hδ5'
  have hchartδ : ∀ Y : Points 7, Configuration Y →
      dist (shape Y) (shape (Zf δ)) < ρ →
      ∃ z : Vec 11, ‖z‖ ≤ C * dist (shape Y) (shape (Zf δ)) ∧
        shape Y = shape (chartMap (Zf δ) (Lf δ) z) :=
    hchart (Zf δ) (Lf δ) hgoodδ'.1 hgoodδ'.2 hLinj hLrange hLlow hLup hrotδ
  obtain ⟨R, hRact, hRnorm⟩ := hR δ hδpos hδ3'
  let e : {p : Fin 7 × Fin 7 // p ∈ S} → (IF (Zf δ) (codeM + δ)) := fun p =>
    ⟨pairIdx.symm p.1, by
      rw [mem_IF_iff]
      refine ⟨?_, ?_⟩
      · simpa using hSlt p.1 p.2
      · have h := (hactδ' p.1.1 p.1.2 (hSlt p.1 p.2)).mpr p.2
        simpa using h⟩
  let einv : (IF (Zf δ) (codeM + δ)) → {p : Fin 7 × Fin 7 // p ∈ S} := fun i =>
    ⟨pairIdx i.1, by
      have hi := (mem_IF_iff (Z := Zf δ) (M := codeM + δ) i.1).mp i.2
      exact (hactδ' (pairIdx i.1).1 (pairIdx i.1).2 hi.1).mp hi.2⟩
  have he_left : ∀ p, einv (e p) = p := by
    intro p
    apply Subtype.ext
    simp [einv, e, Equiv.apply_symm_apply]
  have he_right : ∀ i, e (einv i) = i := by
    intro i
    apply Subtype.ext
    simp [e, einv, Equiv.symm_apply_apply]
  let eEquiv : {p : Fin 7 × Fin 7 // p ∈ S} ≃ (IF (Zf δ) (codeM + δ)) :=
    { toFun := e, invFun := einv, left_inv := he_left, right_inv := he_right }
  let reindexLin : ((IF (Zf δ) (codeM + δ)) → ℝ) →ₗ[ℝ]
      ({p : Fin 7 × Fin 7 // p ∈ S} → ℝ) :=
    { toFun := fun t p => t (eEquiv p)
      map_add' := fun s t => by funext p; simp
      map_smul' := fun r t => by funext p; simp }
  let reindex : ((IF (Zf δ) (codeM + δ)) → ℝ) →L[ℝ]
      ({p : Fin 7 × Fin 7 // p ∈ S} → ℝ) := reindexLin.toContinuousLinearMap
  have hreindex_norm : ∀ t, ‖reindex t‖ = ‖t‖ := by
    intro t
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg t)]
      intro p
      exact norm_le_pi_norm t (eEquiv p)
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (reindex t))]
      intro i
      have h := norm_le_pi_norm (reindex t) (eEquiv.symm i)
      simpa [reindex, reindexLin] using h
  refine ⟨hLinj, hLrange, hLlow, hLup, hrotδ, hchartδ, R.comp reindex, ?_, ?_⟩
  · intro t
    funext i
    rw [JI_apply_edgeD hgoodδ'.1.2]
    have h := congrFun (hRact (reindex t)) (eEquiv.symm i)
    have hpair : (eEquiv.symm i).1 = pairIdx i.1 := rfl
    have hval : reindex t (eEquiv.symm i) = t i := by
      simp [reindex, reindexLin]
    rw [actEdgeLin_apply] at h
    rw [hpair, hval] at h
    exact h
  · refine ContinuousLinearMap.opNorm_le_bound _ hKpos.le fun t => ?_
    change ‖R (reindex t)‖ ≤ K * ‖t‖
    have h1 := R.le_opNorm (reindex t)
    rw [hreindex_norm t] at h1
    have h2 : ‖R‖ * ‖t‖ ≤ K * ‖t‖ := mul_le_mul_of_nonneg_right hRnorm (norm_nonneg t)
    exact h1.trans h2

/-! ## Instantiation on the two branches -/

/-- The centre branch package. -/
theorem center_branch_package :
    ∃ δ0 > 0, ∃ cL > 0, ∃ CL > 0, CL ≤ 10 ∧ ∃ cR > 0, ∃ ρ > 0, ∃ C > 0, ∃ K > 0,
      ∃ Lf : ℝ → (Vec 11 →ₗ[ℝ] Points 7),
        (∀ δ, 0 < δ → δ < δ0 →
          Function.Injective (Lf δ) ∧
          Set.range (Lf δ) = {v | normalSlice (Sphere.Proofs.M526Work.center (codeM + δ)) v} ∧
          (∀ x : Vec 11, cL * ‖x‖ ≤ ‖Lf δ x‖) ∧
          (∀ x : Vec 11, ‖Lf δ x‖ ≤ CL * ‖x‖) ∧
          (∀ a : E, cR * ‖a‖ ≤ ‖rotC (Sphere.Proofs.M526Work.center (codeM + δ)) a‖) ∧
          (∀ Y : Points 7, Configuration Y →
            dist (shape Y) (shape (Sphere.Proofs.M526Work.center (codeM + δ))) < ρ →
            ∃ z : Vec 11,
              ‖z‖ ≤ C * dist (shape Y) (shape (Sphere.Proofs.M526Work.center (codeM + δ))) ∧
              shape Y = shape (chartMap (Sphere.Proofs.M526Work.center (codeM + δ)) (Lf δ) z)) ∧
          ∃ RJI : ((IF (Sphere.Proofs.M526Work.center (codeM + δ)) (codeM + δ)) → ℝ) →L[ℝ] Vec 11,
            (∀ t, JI (Sphere.Proofs.M526Work.center (codeM + δ)) (Lf δ) (codeM + δ) (RJI t) = t) ∧
              ‖RJI‖ ≤ K) := by
  classical
  have hcont : Tendsto (fun δ : ℝ => Sphere.Proofs.M526Work.center (codeM + δ))
      (𝓝[>] (0 : ℝ)) (𝓝 optSeven) := by
    have h := Sphere.Work.M529.centerZ_tendsto
    change Tendsto (fun δ : ℝ => gapLine (codeM + δ) 0) (𝓝[>] (0 : ℝ)) (𝓝 optSeven) at h
    change Tendsto (fun δ : ℝ => gapLine (codeM + δ) 0) (𝓝[>] (0 : ℝ)) (𝓝 optSeven)
    exact h
  obtain ⟨δg, hδg, hgeom⟩ := M3Win.center_window_geometry
  have hgood : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Configuration (Sphere.Proofs.M526Work.center (codeM + δ)) ∧
        FullRank (Sphere.Proofs.M526Work.center (codeM + δ)) :=
    KKT.eventually_nhdsGT_iff_exists.mpr ⟨δg, hδg, fun δ hδ hlt => by
      obtain ⟨h1, _, h3, _, _⟩ := hgeom δ hδ hlt
      exact ⟨h1, h3⟩⟩
  have hrow : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      M3P.RowFull (Sphere.Proofs.M526Work.center (codeM + δ)) (codeM + δ) :=
    KKT.eventually_nhdsGT_iff_exists.mpr ⟨δg, hδg, fun δ hδ hlt => by
      obtain ⟨_, _, _, h4, _⟩ := hgeom δ hδ hlt
      exact h4⟩
  have hact : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j : Fin 7, i < j →
      (⟪Sphere.Proofs.M526Work.center (codeM + δ) i,
          Sphere.Proofs.M526Work.center (codeM + δ) j⟫ = codeM + δ ↔
        (i, j) ∈ Sphere.Work.M529.S9f) := by
    filter_upwards [Sphere.Work.M529.centerZ_active_eventually] with δ hδ
    have h := hδ
    change ∀ i j : Fin 7, i < j →
      (⟪gapLine (codeM + δ) 0 i, gapLine (codeM + δ) 0 j⟫ = codeM + δ ↔
        (i, j) ∈ Sphere.Work.M529.S9f) at h
    intro i j hij
    have hij' := h i j hij
    change (⟪gapLine (codeM + δ) 0 i, gapLine (codeM + δ) 0 j⟫ = codeM + δ ↔
        (i, j) ∈ Sphere.Work.M529.S9f) at hij' ⊢
    exact hij'
  exact branch_package Sphere.Work.M529.S9f Sphere.Work.M529.surj_S9_at_optSeven
    Sphere.Work.M529.S9f_lt
    (fun δ : ℝ => Sphere.Proofs.M526Work.center (codeM + δ)) hcont hgood hrow hact

/-- The mirror-vertex branch package. -/
theorem vertex_branch_package :
    ∃ δ0 > 0, ∃ cL > 0, ∃ CL > 0, CL ≤ 10 ∧ ∃ cR > 0, ∃ ρ > 0, ∃ C > 0, ∃ K > 0,
      ∃ Lf : ℝ → (Vec 11 →ₗ[ℝ] Points 7),
        (∀ δ, 0 < δ → δ < δ0 →
          Function.Injective (Lf δ) ∧
          Set.range (Lf δ) = {v | normalSlice
            (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))) v} ∧
          (∀ x : Vec 11, cL * ‖x‖ ≤ ‖Lf δ x‖) ∧
          (∀ x : Vec 11, ‖Lf δ x‖ ≤ CL * ‖x‖) ∧
          (∀ a : E, cR * ‖a‖ ≤ ‖rotC
            (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))) a‖) ∧
          (∀ Y : Points 7, Configuration Y →
            dist (shape Y) (shape
              (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))) < ρ →
            ∃ z : Vec 11,
              ‖z‖ ≤ C * dist (shape Y) (shape
                (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))) ∧
              shape Y = shape (chartMap
                (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))) (Lf δ) z)) ∧
          ∃ RJI : ((IF (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))
              (codeM + δ)) → ℝ) →L[ℝ] Vec 11,
            (∀ t, JI (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))
              (Lf δ) (codeM + δ) (RJI t) = t) ∧ ‖RJI‖ ≤ K) := by
  classical
  let Zv : ℝ → Points 7 := fun δ =>
    gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))
  have hcont : Tendsto Zv (𝓝[>] (0 : ℝ)) (𝓝 optSeven) := by
    have h := Sphere.Work.M529.vertexZ_tendsto
    change Tendsto (fun δ : ℝ => gapLine (codeM + δ)
      (-(Sphere.Proofs.M529Work.Geo.vertexWidth δ))) (𝓝[>] (0 : ℝ)) (𝓝 optSeven) at h
    change Tendsto (fun δ : ℝ => gapLine (codeM + δ)
      (-(Sphere.Proofs.M527Work.vertexWidth δ))) (𝓝[>] (0 : ℝ)) (𝓝 optSeven)
    exact h
  obtain ⟨δg, hδg, hgeom⟩ := M3Win.vertex_window_geometry
  have hgood : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Configuration (Zv δ) ∧ FullRank (Zv δ) :=
    KKT.eventually_nhdsGT_iff_exists.mpr ⟨δg, hδg, fun δ hδ hlt => by
      obtain ⟨h1, _, h3, _, _⟩ := hgeom δ hδ hlt
      exact ⟨h1, h3⟩⟩
  have hrow : ∀ᶠ δ in 𝓝[>] (0 : ℝ), M3P.RowFull (Zv δ) (codeM + δ) :=
    KKT.eventually_nhdsGT_iff_exists.mpr ⟨δg, hδg, fun δ hδ hlt => by
      obtain ⟨_, _, _, h4, _⟩ := hgeom δ hδ hlt
      exact h4⟩
  have hact : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j : Fin 7, i < j →
      (⟪Zv δ i, Zv δ j⟫ = codeM + δ ↔ (i, j) ∈ Sphere.Work.M529.S11f) := by
    filter_upwards [Sphere.Work.M529.vertexZ_active_eventually] with δ hδ
    have h := hδ
    change ∀ i j : Fin 7, i < j →
      (⟪gapLine (codeM + δ) (-(Sphere.Proofs.M529Work.Geo.vertexWidth δ)) i,
        gapLine (codeM + δ) (-(Sphere.Proofs.M529Work.Geo.vertexWidth δ)) j⟫ = codeM + δ ↔
        (i, j) ∈ Sphere.Work.M529.S11f) at h
    intro i j hij
    have hij' := h i j hij
    change (⟪gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)) i,
        gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)) j⟫ = codeM + δ ↔
        (i, j) ∈ Sphere.Work.M529.S11f) at hij' ⊢
    exact hij'
  exact branch_package Sphere.Work.M529.S11f Sphere.Work.M529.surj_S11_at_optSeven
    Sphere.Work.M529.S11f_lt Zv hcont hgood hrow hact

end Sphere.Proofs.M528Work.M2Final
