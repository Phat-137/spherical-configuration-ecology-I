import SphereWork.M528.M2Final.Weights
import SphereWork.M528.D3.CriterionFinal

/-! Canonical multiplier facts for the local-criterion instantiation. -/

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M2Final

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P

set_option maxHeartbeats 2000000

variable {Z : Points 7} {L : Vec 11 →ₗ[ℝ] Points 7} {M c : ℝ}

lemma lam_eq_witness (hZc : Configuration Z) (hfull : FullRank Z)
    (hLrange : Set.range L = {v | normalSlice Z v})
    (hrow : RowFull Z M)
    (hsurj : Function.Surjective (JI Z L M))
    {s : ℝ} (hs : s ≠ 0)
    (hpc : positiveContact7 Z M (softExp s)) (i : IF Z M) :
    lam hsurj s i = (Classical.choose hpc) (pairIdx i.1).1 (pairIdx i.1).2 := by
  let W := Classical.choose hpc
  have hW := Classical.choose_spec hpc
  have hWrel : ∀ v : Vec 11,
      ∑ j : IF Z M, W (pairIdx j.1).1 (pairIdx j.1).2 * JI Z L M v j =
        -(fderiv ℝ (M4.gFam Z L s) 0 v) := by
    intro v
    have htan : Tangent Z (L v) := (normal_of_range hLrange v).1
    have h1 := hW.2.1 (L v) htan
    rw [M4.gFam_fderiv_zero hZc.2 L hs]
    have hsumW : (∑ p : Fin 7, ∑ q ∈ Finset.univ.filter (fun q : Fin 7 => p < q),
        W p q * edgeD Z (L v) p q) =
        ∑ j : IF Z M, W (pairIdx j.1).1 (pairIdx j.1).2 * JI Z L M v j := by
      rw [sum_act_filter_eq_sum_IF (Z := Z) (M := M)
        (fun p q => W p q * edgeD Z (L v) p q)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [JI_apply_edgeD hZc.2]
      · intro p q hpq hne
        have hz : W p q = 0 := by
          dsimp [W]
          exact (hW.1 p q hpq).2 hne
        rw [hz, zero_mul]
    rw [← hsumW]
    linarith
  have hkill : ∀ v : Vec 11, JI Z L M v = 0 → fderiv ℝ (M4.gFam Z L s) 0 v = 0 := by
    intro v hv
    have h := hWrel v
    rw [hv] at h
    simp at h
    linarith
  have hlamrel : ∀ v : Vec 11,
      ∑ j : IF Z M, lam hsurj s j * JI Z L M v j =
        -(fderiv ℝ (M4.gFam Z L s) 0 v) := fun v => lam_spec (Z := Z) (M := M) hsurj hkill v
  have hzero : ∀ v : Vec 11,
      ∑ j : IF Z M, (lam hsurj s j - W (pairIdx j.1).1 (pairIdx j.1).2) *
        JI Z L M v j = 0 := by
    intro v
    have h1 := hlamrel v
    have h2 := hWrel v
    have hsub : (∑ j : IF Z M, lam hsurj s j * JI Z L M v j) -
        (∑ j : IF Z M, W (pairIdx j.1).1 (pairIdx j.1).2 * JI Z L M v j) = 0 := by
      linarith
    rw [← Finset.sum_sub_distrib] at hsub
    simpa [sub_mul] using hsub
  obtain ⟨v, hv⟩ := hsurj (Pi.single i 1)
  have h := hzero v
  rw [Finset.sum_eq_single i] at h
  · have hvi : JI Z L M v i = 1 := by
      rw [hv]
      simp
    rw [hvi] at h
    simp at h
    exact sub_eq_zero.mp h
  · intro j _ hji
    have hvj : JI Z L M v j = 0 := by
      rw [hv]
      simp [Pi.single_apply, Ne.symm hji]
    rw [hvj, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma continuousOn_lam
    (hZ : UnitPoints Z) (hsurj : Function.Surjective (JI Z L M))
    {K : Set ℝ} (hK0 : ∀ s ∈ K, s ≠ 0) (i : IF Z M) :
    ContinuousOn (fun s : ℝ => lam hsurj s i) K := by
  classical
  let R : Vec 11 := Rinv hsurj (fun j : IF Z M => if i = j then (1 : ℝ) else 0)
  let F : ℝ → ℝ := fun s =>
    -(∑ p : Fin 7, ∑ q ∈ Finset.univ.filter (fun q : Fin 7 => p < q),
      Real.exp (s * ⟪Z p, Z q⟫) * edgeD Z (L R) p q)
  have hFcont : Continuous F := by
    have h1 : Continuous (fun s : ℝ =>
        ∑ p : Fin 7, ∑ q ∈ Finset.univ.filter (fun q : Fin 7 => p < q),
          Real.exp (s * ⟪Z p, Z q⟫) * edgeD Z (L R) p q) := by
      refine continuous_finsetSum (Finset.univ : Finset (Fin 7)) ?_
      intro p _
      refine continuous_finsetSum (Finset.univ.filter (fun q : Fin 7 => p < q)) ?_
      intro q _
      exact (Real.continuous_exp.comp (continuous_id.mul continuous_const)).mul continuous_const
    exact h1.neg
  refine hFcont.continuousOn.congr ?_
  intro s hs
  exact lam_eq_sum (Z := Z) (L := L) (M := M) hsurj hZ (hK0 s hs) i

lemma lam_uniform_bounds
    (hZ : UnitPoints Z) (hsurj : Function.Surjective (JI Z L M))
    {K : Set ℝ} (hKcomp : IsCompact K) (hKne : K.Nonempty)
    (hK0 : ∀ s ∈ K, s ≠ 0)
    (hIne : (IF Z M).Nonempty)
    (hpos : ∀ s ∈ K, ∀ i : IF Z M, 0 < lam hsurj s i) :
    ∃ lmin lmax : ℝ, 0 < lmin ∧ 0 < lmax ∧
      ∀ s ∈ K, ∀ i : IF Z M, lmin ≤ lam hsurj s i ∧ lam hsurj s i ≤ lmax := by
  classical
  have hlow_each : ∀ i : IF Z M, ∃ l : ℝ, 0 < l ∧ ∀ s ∈ K, l ≤ lam hsurj s i := by
    intro i
    have hcont := continuousOn_lam (M := M) hZ hsurj hK0 i
    obtain ⟨s0, hs0K, hmin⟩ := hKcomp.exists_isMinOn hKne hcont
    have hpos0 : 0 < lam hsurj s0 i := hpos s0 hs0K i
    exact ⟨lam hsurj s0 i, hpos0, fun s hs => hmin hs⟩
  choose li hli_pos hli_le using hlow_each
  let S : ℝ := (∑ i : IF Z M, (li i)⁻¹) + 1
  have hSpos : 0 < S := by
    have hsum : 0 ≤ ∑ i : IF Z M, (li i)⁻¹ :=
      Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hli_pos i).le
    exact add_pos_of_nonneg_of_pos hsum zero_lt_one
  have hlminpos : 0 < 1 / S := div_pos one_pos hSpos
  have hup_each : ∀ i : IF Z M, ∃ b : ℝ, 0 ≤ b ∧ ∀ s ∈ K, lam hsurj s i ≤ b := by
    intro i
    have hcont := continuousOn_lam (M := M) hZ hsurj hK0 i
    obtain ⟨b, hb⟩ := hKcomp.exists_bound_of_continuousOn hcont
    refine ⟨max b 0, le_max_right _ _, fun s hs => ?_⟩
    have h1 : |lam hsurj s i| ≤ b := by simpa [Real.norm_eq_abs] using hb s hs
    have h2 : lam hsurj s i ≤ |lam hsurj s i| := le_abs_self _
    exact h2.trans (h1.trans (le_max_left _ _))
  choose bi hbi_nn hbi_bound using hup_each
  let lmax : ℝ := (∑ i : IF Z M, bi i) + 1
  have hlmaxpos : 0 < lmax := by
    have hsum : 0 ≤ ∑ i : IF Z M, bi i := Finset.sum_nonneg fun i _ => hbi_nn i
    exact add_pos_of_nonneg_of_pos hsum zero_lt_one
  refine ⟨1 / S, lmax, hlminpos, hlmaxpos, ?_⟩
  intro s hs i
  constructor
  · -- lower bound
    have hli : li i ≤ lam hsurj s i := hli_le i s hs
    have hinv : (lam hsurj s i)⁻¹ ≤ (li i)⁻¹ := by
      simpa [one_div] using one_div_le_one_div_of_le (hli_pos i) hli
    have hsingle : (li i)⁻¹ ≤ ∑ j : IF Z M, (li j)⁻¹ :=
      Finset.single_le_sum (f := fun j : IF Z M => (li j)⁻¹)
        (fun j _ => inv_nonneg.mpr (hli_pos j).le) (Finset.mem_univ i)
    have hsum_le : ∑ j : IF Z M, (li j)⁻¹ ≤ S := by
      change (∑ j : IF Z M, (li j)⁻¹) ≤ (∑ j : IF Z M, (li j)⁻¹) + 1
      linarith
    have h1 : (lam hsurj s i)⁻¹ ≤ S := hinv.trans (hsingle.trans hsum_le)
    have hposlam := hpos s hs i
    have hmul : 1 ≤ lam hsurj s i * S := by
      have h2 := mul_le_mul_of_nonneg_left h1 hposlam.le
      rw [mul_inv_cancel₀ hposlam.ne'] at h2
      simpa [mul_comm] using h2
    rw [div_le_iff₀ hSpos]
    simpa [mul_comm] using hmul
  · -- upper bound
    have hbound := hbi_bound i s hs
    have hsingle : bi i ≤ ∑ j : IF Z M, bi j :=
      Finset.single_le_sum (f := fun j : IF Z M => bi j)
        (fun j _ => hbi_nn j) (Finset.mem_univ i)
    have hle : (∑ j : IF Z M, bi j) ≤ lmax := by
      change (∑ j : IF Z M, bi j) ≤ (∑ j : IF Z M, bi j) + 1
      linarith
    exact hbound.trans (hsingle.trans hle)

end Sphere.Proofs.M528Work.M2Final
