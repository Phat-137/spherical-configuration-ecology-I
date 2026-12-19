import SphereWork.M528.D3.Weights
import SphereWork.M528.M4.ChartBounds
import SphereWork.M528.M4.ChartAlgebra
import SphereWork.M528.M3P.Multiplier

/-!
# Instantiating the abstract local data at a branch configuration

We build `D3.LocalData` from a configuration `Z`, a slice chart `L`, a compact
exponent window `K` on which `positiveContact7` holds, and the canonical
multipliers `M4.lam`.
-/

set_option maxHeartbeats 4000000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M5

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P Sphere.Proofs.M528Work.M4

variable {Z : Points 7} {L : Vec 11 →ₗ[ℝ] Points 7} {M c : ℝ}

/-- The canonical multiplier from `M4.lam` agrees with the active weights of
any `positiveContact7` witness when the active Jacobian is surjective. -/
lemma lam_eq_witness
    (hZc : Configuration Z) (hfull : FullRank Z)
    (hLrange : Set.range L = {v | normalSlice Z v})
    (hrow : RowFull Z M)
    (hsurj : Function.Surjective (JI Z L M))
    {s : ℝ} (hs : s ≠ 0)
    (hpc : positiveContact7 Z M (softExp s)) (i : IF Z M) :
    M4.lam hsurj s i = (Classical.choose hpc) (pairIdx i.1).1 (pairIdx i.1).2 := by
  let W : Fin 7 → Fin 7 → ℝ := Classical.choose hpc
  have hW := Classical.choose_spec hpc
  change M4.lam hsurj s i = W (pairIdx i.1).1 (pairIdx i.1).2
  -- First-order relation for the witness weights W.
  have hWrel : ∀ v : Vec 11,
      ∑ j : IF Z M, W (pairIdx j.1).1 (pairIdx j.1).2 * JI Z L M v j =
        -(fderiv ℝ (gFam Z L s) 0 v) := by
    intro v
    have htan : Tangent Z (L v) := (normal_of_range hLrange v).1
    have h1 := hW.2.1 (L v) htan
    rw [gFam_fderiv_zero hZc.2 L hs]
    have hsumW : (∑ p : Fin 7, ∑ q ∈ Finset.univ.filter (fun q : Fin 7 => p < q),
        W p q * edgeD Z (L v) p q) =
        ∑ j : IF Z M, W (pairIdx j.1).1 (pairIdx j.1).2 * JI Z L M v j := by
      rw [sum_act_filter_eq_sum_IF (Z := Z) (M := M)
        (fun p q => W p q * edgeD Z (L v) p q)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [JI_apply_edgeD hZc.2]
      · intro p q hpq hne
        have hz : W p q = 0 := by simpa [W] using (hW.1 p q hpq).2 hne
        rw [hz, zero_mul]
    rw [← hsumW]
    linarith
  have hkill : ∀ v : Vec 11, JI Z L M v = 0 → fderiv ℝ (gFam Z L s) 0 v = 0 := by
    intro v hv
    have h := hWrel v
    rw [hv] at h
    simp at h
    linarith
  -- The canonical multipliers satisfy the same linear equation.
  have hlamrel : ∀ v : Vec 11,
      ∑ j : IF Z M, M4.lam hsurj s j * JI Z L M v j =
        -(fderiv ℝ (gFam Z L s) 0 v) := fun v => lam_spec (Z := Z) (M := M) hsurj hkill v
  -- Subtract and test on basis vectors of `IF → ℝ`.
  have hzero : ∀ v : Vec 11,
      ∑ j : IF Z M, (M4.lam hsurj s j - W (pairIdx j.1).1 (pairIdx j.1).2) *
        JI Z L M v j = 0 := by
    intro v
    have h1 := hlamrel v
    have h2 := hWrel v
    have hsub : (∑ j : IF Z M, M4.lam hsurj s j * JI Z L M v j) -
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
    exact sub_eq_zero.mp (by simpa using h)
  · intro j _ hji
    have hvj : JI Z L M v j = 0 := by
      rw [hv]
      simp [Pi.single_apply, hji]
    rw [hvj, mul_zero]
  · intro hi
    simp at hi

/-- Continuity of the canonical multipliers in the exponent parameter. -/
lemma continuousOn_lam
    (hZ : UnitPoints Z) (hsurj : Function.Surjective (JI Z L M))
    {K : Set ℝ} (hK0 : ∀ s ∈ K, s ≠ 0) (i : IF Z M) :
    ContinuousOn (fun s : ℝ => M4.lam hsurj s i) K := by
  classical
  let R : Vec 11 := Rinv hsurj (fun j : IF Z M => if i = j then (1 : ℝ) else 0)
  let F : ℝ → ℝ := fun s =>
    -(∑ p : Fin 7, ∑ q ∈ Finset.univ.filter (fun q : Fin 7 => p < q),
      Real.exp (s * ⟪Z p, Z q⟫) * edgeD Z (L R) p q)
  have hFcont : Continuous F := by
    dsimp [F]
    fun_prop
  refine (hFcont.continuousOn).congr ?_
  intro s hs
  exact (lam_eq_sum (Z := Z) (M := M) hsurj hZ (hK0 s hs) i)

/-- Uniform positive lower and upper bounds for the canonical multipliers on a
compact window. -/
lemma lam_uniform_bounds
    (hZ : UnitPoints Z) (hsurj : Function.Surjective (JI Z L M))
    {K : Set ℝ} (hKcomp : IsCompact K) (hKne : K.Nonempty)
    (hK0 : ∀ s ∈ K, s ≠ 0)
    (hpos : ∀ s ∈ K, ∀ i : IF Z M, 0 < M4.lam hsurj s i) :
    ∃ lmin lmax : ℝ, 0 < lmin ∧ 0 < lmax ∧
      ∀ s ∈ K, ∀ i : IF Z M, lmin ≤ M4.lam hsurj s i ∧ M4.lam hsurj s i ≤ lmax := by
  classical
  -- positive lower bound for each multiplier
  have hlow_each : ∀ i : IF Z M, ∃ l : ℝ, 0 < l ∧ ∀ s ∈ K, l ≤ M4.lam hsurj s i := by
    intro i
    have hcont := continuousOn_lam (M := M) hZ hsurj hK0 i
    obtain ⟨s0, hs0K, hmin⟩ := hKcomp.exists_isMinOn hKne hcont
    have hpos0 : 0 < M4.lam hsurj s0 i := hpos s0 hs0K i
    refine ⟨M4.lam hsurj s0 i, hpos0, fun s hs => ?_⟩
    exact hmin hs
  choose li hli_pos hli_le using hlow_each
  let S : ℝ := (∑ i : IF Z M, (li i)⁻¹) + 1
  have hSpos : 0 < S := by
    dsimp [S]
    have hsum : 0 ≤ ∑ i : IF Z M, (li i)⁻¹ :=
      Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hli_pos i).le
    have hsum' : 0 ≤ ∑ i ∈ (IF Z M).attach, (li i)⁻¹ := by
      simpa [Finset.sum_attach] using hsum
    linarith
  let lmin : ℝ := 1 / S
  have hlminpos : 0 < lmin := div_pos one_pos hSpos
  -- upper bound for each multiplier
  have hup_each : ∀ i : IF Z M, ∃ b : ℝ, 0 ≤ b ∧ ∀ s ∈ K, M4.lam hsurj s i ≤ b := by
    intro i
    have hcont := continuousOn_lam (M := M) hZ hsurj hK0 i
    obtain ⟨b, hb⟩ := hKcomp.exists_bound_of_continuousOn hcont
    refine ⟨max b 0, le_max_right _ _, fun s hs => ?_⟩
    have h := hb s hs
    have hlamnn : 0 ≤ M4.lam hsurj s i := (hpos s hs i).le
    have hle : M4.lam hsurj s i ≤ |M4.lam hsurj s i| := le_abs_self _
    have h2 : |M4.lam hsurj s i| ≤ max b 0 := by
      have h3 : |M4.lam hsurj s i| ≤ b := by simpa [Real.norm_eq_abs] using h
      exact h3.trans (le_max_left _ _)
    exact hle.trans h2
  choose bi hbi_nn hbi_bound using hup_each
  let lmax : ℝ := (∑ i : IF Z M, bi i) + 1
  have hlmaxpos : 0 < lmax := by
    dsimp [lmax]
    have hsum : 0 ≤ ∑ i : IF Z M, bi i := Finset.sum_nonneg fun i _ => hbi_nn i
    have hsum' : 0 ≤ ∑ i ∈ (IF Z M).attach, bi i := by
      simpa [Finset.sum_attach] using hsum
    linarith
  refine ⟨lmin, lmax, hlminpos, hlmaxpos, ?_⟩
  intro s hs i
  constructor
  · -- lmin ≤ lam
    have hli : li i ≤ M4.lam hsurj s i := hli_le i s hs
    have hinv : (M4.lam hsurj s i)⁻¹ ≤ (li i)⁻¹ := by
      exact inv_anti₀ (hli_pos i) hli
    have hsingle : (li i)⁻¹ ≤ ∑ j : IF Z M, (li j)⁻¹ :=
      Finset.single_le_sum (f := fun j : IF Z M => (li j)⁻¹)
        (fun j _ => inv_nonneg.mpr (hli_pos j).le) (Finset.mem_univ i)
    have hsum_le : ∑ j : IF Z M, (li j)⁻¹ ≤ S := by
      dsimp [S]
      linarith
    have h1 : (M4.lam hsurj s i)⁻¹ ≤ S := hinv.trans (hsingle.trans hsum_le)
    have hposlam := hpos s hs i
    have hmul : M4.lam hsurj s i * (M4.lam hsurj s i)⁻¹ ≤
        M4.lam hsurj s i * S := mul_le_mul_of_nonneg_left h1 (le_of_lt hposlam)
    rw [mul_inv_cancel₀ hposlam.ne'] at hmul
    unfold lmin
    rw [div_le_iff₀ hSpos]
    simpa [mul_comm] using hmul
  · -- lam ≤ lmax
    have hbound := hbi_bound i s hs
    have hsingle : bi i ≤ ∑ j : IF Z M, bi j :=
      Finset.single_le_sum (f := fun j : IF Z M => bi j)
        (fun j _ => hbi_nn j) (Finset.mem_univ i)
    have hle := hbound.trans hsingle
    have hle' : M4.lam hsurj s i ≤ lmax := by
      have hs' : bi i ≤ ∑ j ∈ (IF Z M).attach, bi j := by
        simpa [Finset.sum_attach] using hsingle
      dsimp [lmax]
      linarith
    exact hle'

end Sphere.Proofs.M528Work.M5
