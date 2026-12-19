import SphereWork.M528.M4.ChartAlgebra
import SphereWork.M528.M3P.Multiplier

/-! Corrected active-index and canonical-multiplier package. -/

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M2Final

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P

set_option maxHeartbeats 1200000

variable {Z : Points 7} {L : Vec 11 →ₗ[ℝ] Points 7} {M : ℝ}

def actF (Z : Points 7) (M : ℝ) (m : Fin 49) : Prop :=
  (pairIdx m).1 < (pairIdx m).2 ∧ ⟪Z (pairIdx m).1, Z (pairIdx m).2⟫ = M

open Classical in
def IF (Z : Points 7) (M : ℝ) : Finset (Fin 49) :=
  Finset.univ.filter (fun m => actF Z M m)

lemma mem_IF_iff (m : Fin 49) : m ∈ IF Z M ↔ actF Z M m := by
  classical
  simp [IF]

lemma aFam_zero_eq (Z : Points 7) (L : Vec 11 →ₗ[ℝ] Points 7) (M : ℝ) (m : Fin 49) :
    M4.aFam Z L M m 0 =
      if (pairIdx m).1 < (pairIdx m).2 then
        ⟪Z (pairIdx m).1, Z (pairIdx m).2⟫ - M else -1 := by
  unfold M4.aFam aOf
  rw [chartMap_zero]

lemma aFam_zero_eq_zero_iff (m : Fin 49) :
    M4.aFam Z L M m 0 = 0 ↔ actF Z M m := by
  rw [aFam_zero_eq]
  unfold actF
  by_cases h : (pairIdx m).1 < (pairIdx m).2
  · simp [h, sub_eq_zero]
  · simp [h]

def JI (Z : Points 7) (L : Vec 11 →ₗ[ℝ] Points 7) (M : ℝ) :
    Vec 11 →ₗ[ℝ] ((IF Z M) → ℝ) where
  toFun v i := fderiv ℝ (M4.aFam Z L M i.1) 0 v
  map_add' v w := by
    funext i
    simp [map_add]
  map_smul' r v := by
    funext i
    simp [map_smul]

lemma JI_apply (v : Vec 11) (i : IF Z M) :
    JI Z L M v i = fderiv ℝ (M4.aFam Z L M i.1) 0 v := rfl

lemma JI_apply_edgeD (hZ : UnitPoints Z) (v : Vec 11) (i : IF Z M) :
    JI Z L M v i = edgeD Z (L v) (pairIdx i.1).1 (pairIdx i.1).2 := by
  rw [JI_apply]
  have hi := (mem_IF_iff (Z := Z) (M := M) i.1).mp i.2
  exact M4.aFam_fderiv_zero hZ L M i.1 hi.1 v

lemma sum_act_filter_eq_sum_IF (G : Fin 7 → Fin 7 → ℝ)
    (hG : ∀ i j, i < j → ⟪Z i, Z j⟫ ≠ M → G i j = 0) :
    (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), G i j) =
      ∑ i : IF Z M, G (pairIdx i.1).1 (pairIdx i.1).2 := by
  classical
  -- rewrite both sides over `Fin 49`
  have hL : (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), G i j) =
      ∑ m : Fin 49, if actF Z M m then G (pairIdx m).1 (pairIdx m).2 else 0 := by
    have h1 : (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), G i j) =
        ∑ i : Fin 7, ∑ j : Fin 7, if i < j then G i j else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_filter]
    rw [h1, ← sum_pairIdx (fun i j => if i < j then G i j else 0)]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hlt : (pairIdx m).1 < (pairIdx m).2
    · by_cases heq : ⟪Z (pairIdx m).1, Z (pairIdx m).2⟫ = M
      · have : actF Z M m := ⟨hlt, heq⟩
        simp [this, hlt]
      · have hnot : ¬ actF Z M m := fun h => heq h.2
        simp [hnot, hlt, hG _ _ hlt heq]
    · have hnot : ¬ actF Z M m := fun h => hlt h.1
      simp [hnot, hlt]
  have hR : (∑ i : IF Z M, G (pairIdx i.1).1 (pairIdx i.1).2) =
      ∑ m : Fin 49, if actF Z M m then G (pairIdx m).1 (pairIdx m).2 else 0 := by
    rw [Finset.sum_coe_sort (s := IF Z M)
      (f := fun m : Fin 49 => G (pairIdx m).1 (pairIdx m).2)]
    rw [← Finset.sum_filter (s := Finset.univ) (p := fun m : Fin 49 => actF Z M m)]
    rfl
  rw [hL, hR]

lemma JI_surjective (hZc : Configuration Z) (hfull : FullRank Z)
    (hLrange : Set.range L = {v | normalSlice Z v}) (hrow : RowFull Z M) :
    Function.Surjective (JI Z L M) := by
  classical
  intro t
  let t' : Act Z M → ℝ := fun p =>
    t ⟨pairIdx.symm (p.1.1, p.1.2), by
      rw [mem_IF_iff]
      dsimp [actF]
      rw [Equiv.apply_symm_apply]
      exact p.2⟩
  obtain ⟨v, hvtan, hvt⟩ := hrow t'
  obtain ⟨w, a, hwn, hveq⟩ := tangent_split hZc hfull hvtan
  have hwr : w ∈ Set.range L := by rw [hLrange]; exact hwn
  obtain ⟨x, rfl⟩ := hwr
  refine ⟨x, funext fun i => ?_⟩
  rw [JI_apply_edgeD hZc.2 x i]
  have hi := (mem_IF_iff (Z := Z) (M := M) i.1).mp i.2
  let p : Act Z M := ⟨pairIdx i.1, hi⟩
  have h := hvt p
  have hrot : edgeD Z (rot Z a) p.1.1 p.1.2 = 0 := edgeD_rot Z a p.1.1 p.1.2
  have hsplit : edgeD Z v p.1.1 p.1.2 =
      edgeD Z (L x) p.1.1 p.1.2 + edgeD Z (rot Z a) p.1.1 p.1.2 := by
    rw [hveq, edgeD_add]
  rw [hrot, add_zero] at hsplit
  have hti : t' p = t i := by
    dsimp [t', p]
    congr 1
    apply Subtype.ext
    simp
  rw [← hti, ← hsplit]
  exact h

noncomputable def Rinv (hsurj : Function.Surjective (JI Z L M)) :
    ((IF Z M) → ℝ) →ₗ[ℝ] Vec 11 :=
  Classical.choose (LinearMap.exists_rightInverse_of_surjective (JI Z L M)
    (LinearMap.range_eq_top.mpr hsurj))

lemma JI_Rinv (hsurj : Function.Surjective (JI Z L M)) (t : (IF Z M) → ℝ) :
    JI Z L M (Rinv hsurj t) = t := by
  have h := congrArg (fun F : ((IF Z M) → ℝ) →ₗ[ℝ] ((IF Z M) → ℝ) => F t)
    (Classical.choose_spec (LinearMap.exists_rightInverse_of_surjective (JI Z L M)
      (LinearMap.range_eq_top.mpr hsurj)))
  simpa [Rinv] using h

noncomputable def lam (hsurj : Function.Surjective (JI Z L M)) (s : ℝ) (i : IF Z M) : ℝ :=
  -(fderiv ℝ (M4.gFam Z L s) 0 (Rinv hsurj (fun j => if i = j then (1 : ℝ) else 0)))

lemma lam_spec (hsurj : Function.Surjective (JI Z L M)) {s : ℝ}
    (hkill : ∀ v : Vec 11, JI Z L M v = 0 → fderiv ℝ (M4.gFam Z L s) 0 v = 0) (v : Vec 11) :
    ∑ i : IF Z M, lam (M := M) hsurj s i * JI Z L M v i =
      - fderiv ℝ (M4.gFam Z L s) 0 v := by
  classical
  let φ : ((IF Z M) → ℝ) →ₗ[ℝ] ℝ :=
    ((fderiv ℝ (M4.gFam Z L s) 0 : Vec 11 →L[ℝ] ℝ).toLinearMap).comp (Rinv hsurj)
  have hpi := LinearMap.pi_apply_eq_sum_univ φ (JI Z L M v)
  have hsum : (∑ i : IF Z M, (JI Z L M v i) * φ (fun j => if i = j then (1 : ℝ) else 0)) =
      φ (JI Z L M v) := by
    rw [hpi]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [smul_eq_mul]
  have hleft : (∑ i : IF Z M, lam (M := M) hsurj s i * JI Z L M v i) =
      - ∑ i : IF Z M, (JI Z L M v i) * φ (fun j => if i = j then (1 : ℝ) else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [lam, φ, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    ring
  rw [hleft, hsum]
  simp only [φ, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  have hker : v - Rinv hsurj (JI Z L M v) ∈ LinearMap.ker (JI Z L M) := by
    rw [LinearMap.mem_ker, map_sub, JI_Rinv, sub_self]
  have h0 := hkill _ hker
  have hv : v = (v - Rinv hsurj (JI Z L M v)) + Rinv hsurj (JI Z L M v) := by abel
  have hlin : fderiv ℝ (M4.gFam Z L s) 0 v =
      fderiv ℝ (M4.gFam Z L s) 0 (v - Rinv hsurj (JI Z L M v)) +
        fderiv ℝ (M4.gFam Z L s) 0 (Rinv hsurj (JI Z L M v)) := by
    conv_lhs => rw [hv]
    exact map_add _ _ _
  rw [hlin, h0, zero_add]

lemma lam_eq_sum (hsurj : Function.Surjective (JI Z L M)) (hZ : UnitPoints Z)
    {s : ℝ} (hs : s ≠ 0) (i : IF Z M) :
    lam (M := M) hsurj s i =
      - ∑ p : Fin 7, ∑ q ∈ Finset.univ.filter (fun q : Fin 7 => p < q),
        Real.exp (s * ⟪Z p, Z q⟫) *
          edgeD Z (L (Rinv hsurj (fun j => if i = j then (1 : ℝ) else 0))) p q := by
  unfold lam
  rw [M4.gFam_fderiv_zero hZ L hs]
  unfold firstVar
  rw [M4.deriv_softExp_eq hs]

end Sphere.Proofs.M528Work.M2Final
