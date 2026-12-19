import SphereWork.M528.M3Win.VertexWeights
import SphereWork.M528.M3Win.WindowCenterContact
import SphereWork.M528.M3Win.WindowGeometry

/-!
# Window-uniform positive contact multipliers for the vertex branch

The only non-algebraic inputs are the two uniform first-variation signs along
the vertex curves `vCurvePlus` and `vCurveMinus`.
-/

set_option maxHeartbeats 2000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set Finset

namespace Sphere.Proofs.M528Work.M3Win

open Sphere Sphere.Tasks Sphere.Work.M529
open Sphere.Proofs.M529Work.Geo Sphere.Proofs.M529Work.M3

private lemma sum_pair_filter_eq_local (g : Fin 7 × Fin 7 → ℝ) :
    (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), g (i,j)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin 7 × Fin 7 => p.1 < p.2), g p := by
  simp only [Finset.sum_filter]
  rw [Fintype.sum_prod_type (fun p : Fin 7 × Fin 7 => if p.1 < p.2 then g p else 0)]

/-- Vertex positive contact multipliers on the window, conditional on the two
uniform first-variation signs along the vertex curves. -/
theorem positiveContact7_vertexZ_window
    (hM521 : M521) (hM523 : M523) {ρL ρU : ℝ}
    (hsignP : ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 → ∀ ρ ∈ Set.Icc ρL ρU,
      firstVar (softExp (sevenThreshold + ρ * δ)) (vertexZ δ)
        (cvel (vCurvePlus δ)) < 0)
    (hsignM : ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 → ∀ ρ ∈ Set.Icc ρL ρU,
      firstVar (softExp (sevenThreshold + ρ * δ)) (vertexZ δ)
        (cvel (vCurveMinus δ)) = 0) :
    ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 → ∀ ρ ∈ Set.Icc ρL ρU,
      Sphere.Work.M529.positiveContact7 (vertexZ δ) (codeM + δ)
        (softExp (sevenThreshold + ρ * δ)) := by
  obtain ⟨δS9, hδS9pos, hS9⟩ := vertex_weights_S9_pos hM521
  obtain ⟨δP, hδPpos, hP⟩ := hsignP
  obtain ⟨δM, hδMpos, hM⟩ := hsignM
  obtain ⟨δeP, hδePpos, heP⟩ := eventually_nhdsGT_iff_exists.mp vCurvePlus_edgeD_new_pos
  obtain ⟨δeM, hδeMpos, heM⟩ := eventually_nhdsGT_iff_exists.mp vCurveMinus_edgeD_new_sign
  obtain ⟨δdep, hδdeppos, hdep⟩ := eventually_nhdsGT_iff_exists.mp
    (Filter.eventually_all.mpr (fun i : Fin 3 =>
      Sphere.Proofs.M529Work.M2Types.eventually_vertex_depth_bounds i
        (w := vertexWidth) vertexWidth_lim))
  obtain ⟨δcos, hδcospos, hcos⟩ := eventually_nhdsGT_iff_exists.mp vertexGaps_cos_pos
  obtain ⟨δsym, hδsympos, hsym⟩ :=
    eventually_nhdsGT_iff_exists.mp
      (rootParam_symmetric.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
  let Mρ : ℝ := max |ρL| |ρU| + 1
  have hMρpos : 0 < Mρ := by
    dsimp [Mρ]
    have h1 := le_max_left |ρL| |ρU|
    have h2 := abs_nonneg ρL
    linarith
  have hδS9ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < δS9 :=
    nhdsWithin_le_nhds (Iio_mem_nhds hδS9pos)
  have hδPev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < δP :=
    nhdsWithin_le_nhds (Iio_mem_nhds hδPpos)
  have hδMev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < δM :=
    nhdsWithin_le_nhds (Iio_mem_nhds hδMpos)
  have hδePev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < δeP :=
    nhdsWithin_le_nhds (Iio_mem_nhds hδePpos)
  have hδeMev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < δeM :=
    nhdsWithin_le_nhds (Iio_mem_nhds hδeMpos)
  have hδdepev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < δdep :=
    nhdsWithin_le_nhds (Iio_mem_nhds hδdeppos)
  have hδcosev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < δcos :=
    nhdsWithin_le_nhds (Iio_mem_nhds hδcospos)
  have hδsymev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < δsym :=
    nhdsWithin_le_nhds (Iio_mem_nhds hδsympos)
  have hδsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      δ < 1 / (2 * Mρ) ∧ δ < 1 / 4 - codeM := by
    have h1 : (0 : ℝ) < 1 / (2 * Mρ) := by positivity
    have h2 : (0 : ℝ) < 1 / 4 - codeM := by linarith [Sphere.Proofs.M526Work.codeM_quarter]
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h1),
      nhdsWithin_le_nhds (Iio_mem_nhds h2)] with δ hδ1 hδ2
    exact ⟨hδ1, hδ2⟩
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ ρ ∈ Set.Icc ρL ρU,
        Sphere.Work.M529.positiveContact7 (vertexZ δ) (codeM + δ)
          (softExp (sevenThreshold + ρ * δ)) := by
    filter_upwards [self_mem_nhdsWithin, hδS9ev, hδPev, hδMev, vertexZ_config_cap,
      vertexZ_fullRank, vertexZ_rowMap11_surj, vertexZ_active_eventually,
      hδePev, hδeMev, hδdepev, hδcosev, hδsymev, hδsmall]
      with δ hδpos hδS9' hδP' hδM' hcfgcap hfullX hsurjX hactX
        hδeP' hδeM' hδdep' hδcos' hδsym' hsmall
    intro ρ hρ
    have hδpos' : 0 < δ := hδpos
    have hρabs : |ρ| ≤ Mρ := by
      have h1 : |ρ| ≤ max |ρL| |ρU| := by
        rw [abs_le]; constructor
        · have := neg_abs_le ρL; have hle := le_max_left |ρL| |ρU|; have := hρ.1; linarith
        · have := le_abs_self ρU; have hle := le_max_right |ρL| |ρU|; have := hρ.2; linarith
      dsimp [Mρ]; linarith
    have hprod_abs : |ρ * δ| ≤ Mρ * δ := by
      rw [abs_mul, abs_of_pos hδpos']
      exact mul_le_mul_of_nonneg_right hρabs hδpos'.le
    have hδsmall1 : δ < 1 / (2 * Mρ) := hsmall.1
    have hprod_lt : Mρ * δ < 1 / 2 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Mρ)).mp hδsmall1
      nlinarith
    have hsabs : |(sevenThreshold + ρ * δ) - sevenThreshold| < 1 := by
      have : (sevenThreshold + ρ * δ) - sevenThreshold = ρ * δ := by ring
      rw [this, abs_mul, abs_of_pos hδpos']
      have h1 : |ρ| * δ ≤ Mρ * δ := mul_le_mul_of_nonneg_right hρabs hδpos'.le
      nlinarith
    have hMlt : codeM + δ < 1 / 4 := by
      have := hsmall.2
      linarith
    have hM0 : 0 < codeM + δ := by linarith [Sphere.Proofs.M526Work.codeM_pos, hδpos']
    set s : ℝ := sevenThreshold + ρ * δ
    set X : Points 7 := vertexZ δ
    have hcfgX : Configuration X := hcfgcap.1
    have hfullX' : FullRank X := hfullX
    have hsurjX' : Function.Surjective (rowMap11 X) := hsurjX
    have hactX' : ∀ i j : Fin 7, i < j → (⟪X i, X j⟫ = codeM + δ ↔ (i, j) ∈ S11f) := hactX
    have hdepδ := hdep δ hδpos hδdep'
    have hcosδ := hcos δ hδpos hδcos'
    have hsymδ := hsym δ hδpos hδsym'
    obtain ⟨u, hu⟩ := exists_vertex_weights (f := softExp s) hcfgX hfullX'
      hsurjX' (fun a => firstVar_rot (f := softExp s) X a)
    have huEq : edgeMap X u = - firstRiesz s X :=
      edgeMap_eq_of_weights hcfgX u hu rfl
    have hS9pos := hS9 δ hδpos hδS9' s hsabs u huEq
    let q24 : S11Idx := ⟨(2,4), by decide⟩
    let q26 : S11Idx := ⟨(2,6), by decide⟩
    have hsumPlusDir : (∑ i : Fin 3, gapDirPlus i) = 0 := by
      norm_num [gapDirPlus, Fin.sum_univ_three]
    have hsumMinusDir : (∑ i : Fin 3, gapDirMinus i) = 0 := by
      norm_num [gapDirMinus, Fin.sum_univ_three]
    have hxeq : X = gapPoints (codeM + δ) (vertexGaps δ) := by
      change vertexZ δ = gapPoints (codeM + δ) (vertexGaps δ)
      exact vertexZ_eq_gapPoints δ
    have htanP : Tangent X (cvel (vCurvePlus δ)) := by
      rw [hxeq]
      have h := vCurve_cvel_tangent δ hδpos' hM0 hMlt hMlt hdepδ gapDirPlus
      change Tangent (gapPoints (codeM + δ) (vertexGaps δ))
        (cvel (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • gapDirPlus)))
      exact h
    have htanM : Tangent X (cvel (vCurveMinus δ)) := by
      rw [hxeq]
      have h := vCurve_cvel_tangent δ hδpos' hM0 hMlt hMlt hdepδ gapDirMinus
      change Tangent (gapPoints (codeM + δ) (vertexGaps δ))
        (cvel (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • gapDirMinus)))
      exact h
    have hsumP := sum_edgeD_eq_neg_firstVar (s := s) huEq htanP
    have hsumM := sum_edgeD_eq_neg_firstVar (s := s) huEq htanM
    have hzeroS9P : (∑ q : {p : Fin 7 × Fin 7 // p ∈ S9f},
        u ⟨q.1, S9f_subset_S11f q.2⟩ *
          edgeD X (cvel (vCurvePlus δ)) q.1.1 q.1.2) = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      have hz := vCurve_edgeD_S9f_zero δ hδpos' hMlt hdepδ hcosδ gapDirPlus hsumPlusDir q.2
      have hz' : edgeD X (cvel (vCurvePlus δ)) q.1.1 q.1.2 = 0 := by
        rw [hxeq]
        change edgeD (gapPoints (codeM + δ) (vertexGaps δ))
          (cvel (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • gapDirPlus)))
          q.1.1 q.1.2 = 0
        exact hz
      rw [hz']; ring
    have hzeroS9M : (∑ q : {p : Fin 7 × Fin 7 // p ∈ S9f},
        u ⟨q.1, S9f_subset_S11f q.2⟩ *
          edgeD X (cvel (vCurveMinus δ)) q.1.1 q.1.2) = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      have hz := vCurve_edgeD_S9f_zero δ hδpos' hMlt hdepδ hcosδ gapDirMinus hsumMinusDir q.2
      have hz' : edgeD X (cvel (vCurveMinus δ)) q.1.1 q.1.2 = 0 := by
        rw [hxeq]
        change edgeD (gapPoints (codeM + δ) (vertexGaps δ))
          (cvel (fun t : ℝ => gapPoints (codeM + δ) (vertexGaps δ + t • gapDirMinus)))
          q.1.1 q.1.2 = 0
        exact hz
      rw [hz']; ring
    have hsplitP := sum_S11_subtype_split
      (fun q : S11Idx => u q * edgeD X (cvel (vCurvePlus δ)) q.1.1 q.1.2)
    have hsplitM := sum_S11_subtype_split
      (fun q : S11Idx => u q * edgeD X (cvel (vCurveMinus δ)) q.1.1 q.1.2)
    have hpEq : u q24 * edgeD X (cvel (vCurvePlus δ)) 2 4 +
        u q26 * edgeD X (cvel (vCurvePlus δ)) 2 6 =
        - firstVar (softExp s) X (cvel (vCurvePlus δ)) := by
      rw [← hsumP, hsplitP, hzeroS9P, zero_add]
    have hmEq : u q24 * edgeD X (cvel (vCurveMinus δ)) 2 4 +
        u q26 * edgeD X (cvel (vCurveMinus δ)) 2 6 =
        - firstVar (softExp s) X (cvel (vCurveMinus δ)) := by
      rw [← hsumM, hsplitM, hzeroS9M, zero_add]
    have hJ24P : 0 < edgeD X (cvel (vCurvePlus δ)) 2 4 := by
      have := (heP δ hδpos' hδeP').1
      simpa [X] using this
    have hJ26P : 0 < edgeD X (cvel (vCurvePlus δ)) 2 6 := by
      have := (heP δ hδpos' hδeP').2
      simpa [X] using this
    have hJ24M : edgeD X (cvel (vCurveMinus δ)) 2 4 < 0 := by
      have := (heM δ hδpos' hδeM').1
      simpa [X] using this
    have hJ26M : 0 < edgeD X (cvel (vCurveMinus δ)) 2 6 := by
      have := (heM δ hδpos' hδeM').2
      simpa [X] using this
    have hPneg : firstVar (softExp s) X (cvel (vCurvePlus δ)) < 0 := by
      have := hP δ hδpos' hδP' ρ hρ
      simpa [s, X] using this
    have hMzero : firstVar (softExp s) X (cvel (vCurveMinus δ)) = 0 := by
      have := hM δ hδpos' hδM' ρ hρ
      simpa [s, X] using this
    let J24P := edgeD X (cvel (vCurvePlus δ)) 2 4
    let J26P := edgeD X (cvel (vCurvePlus δ)) 2 6
    let J24M := edgeD X (cvel (vCurveMinus δ)) 2 4
    let J26M := edgeD X (cvel (vCurveMinus δ)) 2 6
    have hJ24Mne : J24M ≠ 0 := ne_of_lt hJ24M
    let lam : ℝ := (-J26M) / J24M
    have hlam : u q24 = lam * u q26 := by
      dsimp [lam]
      have h := hmEq
      rw [hMzero] at h
      field_simp [hJ24Mne] at h ⊢
      linarith
    have hlampos : 0 < lam := by
      dsimp [lam]
      have h1 : 0 < J26M := hJ26M
      have h2 : 0 < -J24M := by linarith
      have heq : (-J26M) / J24M = J26M / (-J24M) := by
        field_simp [hJ24Mne]
      rw [heq]
      exact div_pos h1 h2
    have hcoefpos : 0 < lam * J24P + J26P := by
      have h1 : 0 < lam * J24P := mul_pos hlampos hJ24P
      linarith
    have hsumPpos : 0 < u q24 * J24P + u q26 * J26P := by
      have h := hpEq
      dsimp [J24P, J26P] at h ⊢
      linarith
    have hu26pos : 0 < u q26 := by
      by_contra hcon
      push_neg at hcon
      have hnonpos : u q24 * J24P + u q26 * J26P ≤ 0 := by
        have h1 : u q24 * J24P = (lam * J24P) * u q26 := by rw [hlam]; ring
        have h2 : (lam * J24P) * u q26 + u q26 * J26P =
            u q26 * (lam * J24P + J26P) := by ring
        have h3 : u q26 * (lam * J24P + J26P) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hcon hcoefpos.le
        linarith
      linarith
    have hu24pos : 0 < u q24 := by
      rw [hlam]
      exact mul_pos hlampos hu26pos
    -- build W and the positive contact-weight package
    let W : Fin 7 → Fin 7 → ℝ := fun i j =>
      if h : i < j ∧ (i, j) ∈ S11f then u ⟨(i, j), h.2⟩ else 0
    have hposW : ∀ i j, i < j → ⟪X i, X j⟫ = codeM + δ → 0 < W i j := by
      intro i j hij heq
      have hmem : (i, j) ∈ S11f := (hactX' i j hij).mp heq
      have hW : W i j = u ⟨(i,j), hmem⟩ := by simp [W, hij, hmem]
      rw [hW]
      have hmem_split : (i,j) ∈ S9f ∪ ({(2,4),(2,6)} : Finset (Fin 7 × Fin 7)) := by
        rw [← S11f_split_eq]; exact hmem
      rcases Finset.mem_union.mp hmem_split with h9 | hnew
      · exact hS9pos ⟨(i,j), hmem⟩ h9
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hnew
        rcases hnew with h24 | h26
        · have hq : (⟨(i,j), hmem⟩ : S11Idx) = q24 := Subtype.ext h24
          rw [hq]; exact hu24pos
        · have hq : (⟨(i,j), hmem⟩ : S11Idx) = q26 := Subtype.ext h26
          rw [hq]; exact hu26pos
    have hzeroW : ∀ i j, i < j → ⟪X i, X j⟫ ≠ codeM + δ → W i j = 0 := by
      intro i j hij hne
      have hmemnot : (i,j) ∉ S11f := fun h => hne ((hactX' i j hij).mpr h)
      simp [W, hij, hmemnot]
    have hfirstW : ∀ v : Points 7, Tangent X v →
        firstVar (softExp s) X v +
          ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            W i j * edgeD X v i j = 0 := by
      intro v hv
      let G : Fin 7 × Fin 7 → ℝ := fun p =>
        if h : p.1 < p.2 ∧ p ∈ S11f then u ⟨p, h.2⟩ * edgeD X v p.1 p.2 else 0
      have hWsum : (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
          W i j * edgeD X v i j) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin 7 × Fin 7 => p.1 < p.2), G p := by
        rw [← sum_pair_filter_eq_local (fun p : Fin 7 × Fin 7 =>
          if h : p.1 < p.2 ∧ p ∈ S11f then u ⟨p, h.2⟩ * edgeD X v p.1 p.2 else 0)]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
        have hij : i < j := (Finset.mem_filter.mp hj).2
        simp [W, hij]
      have hsub : S11f ⊆ Finset.univ.filter (fun p : Fin 7 × Fin 7 => p.1 < p.2) := by
        intro p hp
        simp [S11f_lt p hp]
      have h1 : (∑ p ∈ Finset.univ.filter (fun p : Fin 7 × Fin 7 => p.1 < p.2), G p) =
          ∑ p ∈ S11f, G p := by
        refine (Finset.sum_subset hsub ?_).symm
        intro p hp hnot
        have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        simp [G, hp', hnot]
      have h2 : (∑ p ∈ S11f, G p) =
          ∑ q : S11Idx, u q * edgeD X v q.1.1 q.1.2 := by
        rw [← Finset.sum_coe_sort (s := S11f) (f := G)]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp [G, q.2, S11f_lt q.1 q.2]
      rw [hWsum, h1, h2]
      exact hu v hv
    exact positiveContact7_of_vertex_weights hcfgX hfullX' hsurjX' hactX' W hposW hzeroW hfirstW
  exact eventually_nhdsGT_iff_exists.mp hev

end Sphere.Proofs.M528Work.M3Win
