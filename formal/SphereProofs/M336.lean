import SphereTasks.Part3
import Mathlib.Data.Fin.Tuple.Sort

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private def s4Z (j : Fin 4) (a : Fin 3) : ℤ :=
  (![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]] : Fin 4 → Fin 3 → ℤ) j a

private lemma signs4_eq_cast (j : Fin 4) (a : Fin 3) : signs4 j a = (s4Z j a : ℝ) := by
  fin_cases j <;> fin_cases a <;> norm_num [signs4, s4Z]

private lemma signs4_perm_reverse_search :
    ∀ (π : Equiv.Perm (Fin 3)) (l : Fin 4),
      ∃ τ : Equiv.Perm (Fin 4), ∀ i a, s4Z (τ i) a = s4Z l a * s4Z i (π a) := by
  decide

private lemma signs4_perm_reverse (π : Equiv.Perm (Fin 3)) (l : Fin 4) :
    ∃ τ : Equiv.Perm (Fin 4), ∀ i a, signs4 (τ i) a = signs4 l a * signs4 i (π a) := by
  obtain ⟨τ, hτ⟩ := signs4_perm_reverse_search π l
  refine ⟨τ, fun i a => ?_⟩
  rw [signs4_eq_cast, signs4_eq_cast, signs4_eq_cast]
  exact_mod_cast hτ i a

private lemma signs4_sq (j : Fin 4) (a : Fin 3) : signs4 j a ^ 2 = 1 := by
  fin_cases j <;> fin_cases a <;> norm_num [signs4]

private lemma signs4_norm (j : Fin 4) (a : Fin 3) : ‖signs4 j a‖ = 1 := by
  rw [Real.norm_eq_abs]
  have h := signs4_sq j a
  nlinarith [abs_nonneg (signs4 j a), sq_abs (signs4 j a)]

private lemma exists_sign_row (b0 b2 : ℝ) :
    ∃ l : Fin 4, 0 ≤ signs4 l 0 * b0 ∧ 0 ≤ signs4 l 2 * b2 := by
  by_cases h0 : 0 ≤ b0 <;> by_cases h2 : 0 ≤ b2
  · refine ⟨0, ?_, ?_⟩ <;> simp [signs4] <;> linarith
  · refine ⟨1, ?_, ?_⟩ <;> simp [signs4] <;> linarith
  · refine ⟨3, ?_, ?_⟩ <;> simp [signs4] <;> linarith
  · refine ⟨2, ?_, ?_⟩ <;> simp [signs4] <;> linarith

private lemma center4_perm (Y : Points 4) (τ : Equiv.Perm (Fin 4)) :
    center4 (fun i => Y (τ.symm i)) = center4 Y := by
  unfold center4
  congr 1
  exact Equiv.sum_comp τ.symm Y

private lemma axis4_perm (Y : Points 4) (τ : Equiv.Perm (Fin 4))
    (π : Equiv.Perm (Fin 3)) (l : Fin 4)
    (hτ : ∀ i a, signs4 (τ i) a = signs4 l a * signs4 i (π a)) (a : Fin 3) :
    axis4 (fun i => Y (τ.symm i)) a = signs4 l a • axis4 Y (π a) := by
  unfold axis4
  have hsum : (∑ i : Fin 4, signs4 i a • Y (τ.symm i)) =
      ∑ j : Fin 4, signs4 (τ j) a • Y j := by
    rw [← Equiv.sum_comp τ (fun i => signs4 i a • Y (τ.symm i))]
    simp
  rw [hsum]
  simp_rw [hτ]
  simp_rw [mul_smul]
  rw [← Finset.smul_sum, smul_comm]

private lemma aLen_perm (Y : Points 4) (τ : Equiv.Perm (Fin 4))
    (π : Equiv.Perm (Fin 3)) (l : Fin 4)
    (hτ : ∀ i a, signs4 (τ i) a = signs4 l a * signs4 i (π a)) (a : Fin 3) :
    aLen (fun i => Y (τ.symm i)) a = aLen Y (π a) := by
  unfold aLen
  rw [axis4_perm Y τ π l hτ a]
  rw [norm_smul, signs4_norm, one_mul]

private lemma beta4_perm (Y : Points 4) (τ : Equiv.Perm (Fin 4))
    (π : Equiv.Perm (Fin 3)) (l : Fin 4)
    (hτ : ∀ i a, signs4 (τ i) a = signs4 l a * signs4 i (π a)) (a : Fin 3) :
    beta4 (fun i => Y (τ.symm i)) a = signs4 l a * beta4 Y (π a) := by
  unfold beta4
  rw [center4_perm Y τ, axis4_perm Y τ π l hτ a, inner_smul_right]

private lemma exists_sort3 (L : Fin 3 → ℝ) :
    ∃ π : Equiv.Perm (Fin 3), ∀ i j : Fin 3, i ≤ j → L (π j) ≤ L (π i) := by
  refine ⟨Tuple.sort (fun i => -L i), ?_⟩
  have h := Tuple.monotone_sort (fun i : Fin 3 => -L i)
  intro i j hij
  have := h hij
  simp only [Function.comp_apply] at this
  linarith

private lemma exists_sorted_perm (Y : Points 4) :
    ∃ τ : Equiv.Perm (Fin 4), sorted4 (fun i => Y (τ.symm i)) := by
  obtain ⟨π, hπ⟩ := exists_sort3 (aLen Y)
  obtain ⟨l, hl0, hl2⟩ := exists_sign_row (beta4 Y (π 0)) (beta4 Y (π 2))
  obtain ⟨τ, hτ⟩ := signs4_perm_reverse π l
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro i j hij
    rw [aLen_perm Y τ π l hτ i, aLen_perm Y τ π l hτ j]
    exact hπ i j hij
  · rw [beta4_perm Y τ π l hτ 0]
    exact hl0
  · rw [beta4_perm Y τ π l hτ 2]
    exact hl2

private noncomputable def enumEquiv (I : Finset (Fin 8)) (hI : I.card = 4) :
    Fin 4 ⊕ Fin 4 ≃ Fin 8 :=
  let eI : Fin 4 ≃ I := (Finset.equivFinOfCardEq hI).symm
  have hIc : Iᶜ.card = 4 := by
    rw [Finset.card_compl, Fintype.card_fin, hI]
  let eIc0 : Fin 4 ≃ ↥(Iᶜ) := (Finset.equivFinOfCardEq hIc).symm
  let eIc : Fin 4 ≃ {a : Fin 8 // ¬ a ∈ I} :=
    eIc0.trans (Equiv.subtypeEquivRight (fun a => Finset.mem_compl))
  (Equiv.sumCongr eI eIc).trans (Equiv.sumCompl (fun a : Fin 8 => a ∈ I))

private noncomputable def enumPerm (I : Finset (Fin 8)) (hI : I.card = 4) :
    Equiv.Perm (Fin 8) :=
  finSumFinEquiv.symm.trans (enumEquiv I hI)

private lemma enumPerm_castAdd (I : Finset (Fin 8)) (hI : I.card = 4) (i : Fin 4) :
    enumPerm I hI (Fin.castAdd 4 i) =
      (((Finset.equivFinOfCardEq hI).symm i : I) : Fin 8) := by
  unfold enumPerm enumEquiv
  rw [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd (n := 4) i]
  simp [Equiv.sumCompl_apply_inl]

private lemma enumPerm_natAdd (I : Finset (Fin 8)) (hI : I.card = 4) (i : Fin 4) :
    enumPerm I hI (Fin.natAdd 4 i) =
      ((((Finset.equivFinOfCardEq
        (by rw [Finset.card_compl, Fintype.card_fin, hI])).symm i : ↥(Iᶜ)) : Fin 8)) := by
  unfold enumPerm enumEquiv
  rw [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd (m := 4) i]
  simp [Equiv.sumCompl_apply_inr]

private lemma center4_Y0 {X : Points 8} {I : Finset (Fin 8)} (hI : I.card = 4) :
    let Y0 : Points 4 := fun i => Real.sqrt 3 • X (enumPerm I hI (Fin.castAdd 4 i))
    center4 Y0 = (Real.sqrt 3 / 4) • (∑ j ∈ I, X j) := by
  intro Y0
  have hsum : (∑ i : Fin 4, X (enumPerm I hI (Fin.castAdd 4 i))) = ∑ j ∈ I, X j := by
    simp_rw [enumPerm_castAdd]
    exact (Equiv.sum_comp (Finset.equivFinOfCardEq hI).symm
      (fun j : I => X (j : Fin 8))).trans (Finset.sum_coe_sort I (fun j : Fin 8 => X j))
  unfold center4 Y0
  rw [show (∑ i : Fin 4, Real.sqrt 3 • X (enumPerm I hI (Fin.castAdd 4 i)))
        = Real.sqrt 3 • ∑ i : Fin 4, X (enumPerm I hI (Fin.castAdd 4 i)) by
        rw [Finset.smul_sum]]
  rw [hsum, smul_comm, smul_smul]
  congr 1
  ring

private lemma center4_Z0 {X : Points 8} {I : Finset (Fin 8)} (hI : I.card = 4) :
    let Z0 : Points 4 := fun i => Real.sqrt 3 • X (enumPerm I hI (Fin.natAdd 4 i))
    center4 Z0 = (Real.sqrt 3 / 4) • (∑ j ∈ Iᶜ, X j) := by
  intro Z0
  have hIc : Iᶜ.card = 4 := by rw [Finset.card_compl, Fintype.card_fin, hI]
  have hsum : (∑ i : Fin 4, X (enumPerm I hI (Fin.natAdd 4 i))) = ∑ j ∈ Iᶜ, X j := by
    simp_rw [enumPerm_natAdd]
    exact (Equiv.sum_comp (Finset.equivFinOfCardEq hIc).symm
      (fun j : ↥(Iᶜ) => X (j : Fin 8))).trans (Finset.sum_coe_sort Iᶜ (fun j : Fin 8 => X j))
  unfold center4 Z0
  rw [show (∑ i : Fin 4, Real.sqrt 3 • X (enumPerm I hI (Fin.natAdd 4 i)))
        = Real.sqrt 3 • ∑ i : Fin 4, X (enumPerm I hI (Fin.natAdd 4 i)) by
        rw [Finset.smul_sum]]
  rw [hsum, smul_comm, smul_smul]
  congr 1
  ring

private lemma norm_center4_Y0 {X : Points 8} {I : Finset (Fin 8)} {h : ℝ}
    (hI : I.card = 4) (hIh : fourHeight X I = h) :
    let Y0 : Points 4 := fun i => Real.sqrt 3 • X (enumPerm I hI (Fin.castAdd 4 i))
    ‖center4 Y0‖ ^ 2 = h := by
  intro Y0
  rw [center4_Y0 hI]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [← hIh]
  unfold fourHeight
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

private lemma center4_Z0_eq_neg {X : Points 8} {I : Finset (Fin 8)}
    (hI : I.card = 4) (hcent : (∑ i, X i) = 0) :
    let Z0 : Points 4 := fun i => Real.sqrt 3 • X (enumPerm I hI (Fin.natAdd 4 i))
    let Y0 : Points 4 := fun i => Real.sqrt 3 • X (enumPerm I hI (Fin.castAdd 4 i))
    center4 Z0 = -center4 Y0 := by
  intro Z0 Y0
  have hcomp : (∑ i ∈ Iᶜ, X i) = - ∑ i ∈ I, X i := by
    have h := Finset.sum_add_sum_compl I X
    rw [hcent] at h
    exact eq_neg_of_add_eq_zero_right h
  rw [center4_Z0 hI, center4_Y0 hI, hcomp, smul_neg]

private noncomputable def blockPerm (τY τZ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 8) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr τY.symm τZ.symm).trans finSumFinEquiv)

private lemma blockPerm_castAdd (τY τZ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    blockPerm τY τZ (Fin.castAdd 4 i) = Fin.castAdd 4 (τY.symm i) := by
  unfold blockPerm
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.sumCongr_apply,
    finSumFinEquiv_symm_apply_castAdd (n := 4) i, Sum.map_inl, finSumFinEquiv_apply_left]

private lemma blockPerm_natAdd (τY τZ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    blockPerm τY τZ (Fin.natAdd 4 i) = Fin.natAdd 4 (τZ.symm i) := by
  unfold blockPerm
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.sumCongr_apply,
    finSumFinEquiv_symm_apply_natAdd (m := 4) i, Sum.map_inr, finSumFinEquiv_apply_right]

private lemma normalizedFour_rowPerm {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hn : normalizedFour X Y Z h) (τY τZ : Equiv.Perm (Fin 4)) :
    normalizedFour X (fun i => Y (τY.symm i)) (fun i => Z (τZ.symm i)) h := by
  obtain ⟨⟨σ0, hY0, hZ0⟩, hnormY, hcenterZ⟩ := hn
  refine ⟨⟨(blockPerm τY τZ).trans σ0, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    simp only [Equiv.trans_apply, blockPerm_castAdd]
    exact hY0 (τY.symm i)
  · intro i
    simp only [Equiv.trans_apply, blockPerm_natAdd]
    exact hZ0 (τZ.symm i)
  · rw [center4_perm Y τY]
    exact hnormY
  · rw [center4_perm Z τZ, center4_perm Y τY]
    exact hcenterZ

private noncomputable def blockSwap : Equiv.Perm (Fin 8) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin 4) (Fin 4)).trans finSumFinEquiv)

private lemma blockSwap_castAdd (i : Fin 4) :
    blockSwap (Fin.castAdd 4 i) = Fin.natAdd 4 i := by
  unfold blockSwap
  rw [Equiv.trans_apply, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd (n := 4) i]
  exact finSumFinEquiv_apply_right (m := 4) (n := 4) i

private lemma blockSwap_natAdd (i : Fin 4) :
    blockSwap (Fin.natAdd 4 i) = Fin.castAdd 4 i := by
  unfold blockSwap
  rw [Equiv.trans_apply, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd (m := 4) i]
  exact finSumFinEquiv_apply_left (m := 4) (n := 4) i

private lemma normalizedFour_swap {X : Points 8} {Y Z : Points 4} {h : ℝ}
    (hn : normalizedFour X Y Z h) : normalizedFour X Z Y h := by
  obtain ⟨⟨σ0, hY0, hZ0⟩, hnormY, hcenterZ⟩ := hn
  refine ⟨⟨blockSwap.trans σ0, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    rw [Equiv.trans_apply, blockSwap_castAdd]
    exact hZ0 i
  · intro i
    rw [Equiv.trans_apply, blockSwap_natAdd]
    exact hY0 i
  · rw [hcenterZ, norm_neg]
    exact hnormY
  · rw [hcenterZ, neg_neg]

theorem verifiedM336 (hM307 : M307) (hM335 : M335) : M336 := by
  have _ := hM307
  have _ := hM335
  intro X h hc hbest
  obtain ⟨I, hI_mem, hIh⟩ := hbest.1
  have hI_card : I.card = 4 := (Finset.mem_powersetCard.mp hI_mem).2
  have hcent : (∑ i : Fin 8, X i) = 0 := hc.1.2.1
  let σ0 := enumPerm I hI_card
  let Y0 : Points 4 := fun i => Real.sqrt 3 • X (σ0 (Fin.castAdd 4 i))
  let Z0 : Points 4 := fun i => Real.sqrt 3 • X (σ0 (Fin.natAdd 4 i))
  have hnorm0 : normalizedFour X Y0 Z0 h := by
    refine ⟨⟨σ0, ?_, ?_⟩, ?_, ?_⟩
    · intro i; rfl
    · intro i; rfl
    · exact norm_center4_Y0 hI_card hIh
    · exact center4_Z0_eq_neg hI_card hcent
  obtain ⟨τY, hτY⟩ := exists_sorted_perm Y0
  obtain ⟨τZ, hτZ⟩ := exists_sorted_perm Z0
  let Y1 : Points 4 := fun i => Y0 (τY.symm i)
  let Z1 : Points 4 := fun i => Z0 (τZ.symm i)
  have hsortedY : sorted4 Y1 := hτY
  have hsortedZ : sorted4 Z1 := hτZ
  have hnorm1 : normalizedFour X Y1 Z1 h := normalizedFour_rowPerm hnorm0 τY τZ
  by_cases hle : betaSum Y1 ≤ betaSum Z1
  · exact ⟨Y1, Z1, ⟨hc, hbest, hnorm1, hsortedY, hsortedZ⟩, hle⟩
  · have hle' : betaSum Z1 ≤ betaSum Y1 := le_of_lt (not_le.mp hle)
    have hnorm1' : normalizedFour X Z1 Y1 h := normalizedFour_swap hnorm1
    exact ⟨Z1, Y1, ⟨hc, hbest, hnorm1', hsortedZ, hsortedY⟩, hle'⟩

end Sphere.Proofs
