import SphereTasks.Part5
import SphereWork.M528.M3P.Global
import SphereWork.M528.Kernel.EnergyBounds
import SphereWork.M528.M1Compact.CompactUniform
import SphereWork.M528.M3Win.WindowGeometry
import SphereWork.M528.M8.FinalConditional

/-!
# From a feasible hard-energy gap to the capped exponential-energy gap

On a compact window of exponents, if the bare energy of `Z δ` is strictly
below the energy of every **cap-feasible** configuration in the shape annulus
`r0 ≤ dist(shape Y, shape (Z δ)) ≤ κg δ`, then for `H` large the capped
exponential energy `EH` has a strict gap at `Z δ` over **all** configurations
in the same annulus:

* configurations with small constraint violation are separated by the bare
  energy gap (the violation is bounded below by compactness);
* configurations with large violation pay an exponential penalty that
  dominates the bounded energy deficit.

This reduces `M8.GapV` to the feasible hard-energy gap at the mirror vertex.
-/

set_option maxHeartbeats 2400000

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M3F

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P

/-- Uniform absolute bound on the soft-exponential energy of unit configurations. -/
lemma abs_energy_softExp_le {s s1 s2 : ℝ} (hs1 : 0 < s1) (hs : s1 ≤ s)
    (hs2 : s ≤ s2) (Y : Points 7) (hY : ∀ i, ‖Y i‖ = 1) :
    |Energy (dot (softExp s)) Y| ≤ 49 * ((Real.exp s2 + 1) / s1) := by
  have hs0 : 0 < s := lt_of_lt_of_le hs1 hs
  have hmem : ∀ i j : Fin 7, |⟪Y i, Y j⟫| ≤ 1 := by
    intro i j
    have h1 := abs_real_inner_le_norm (Y i) (Y j)
    rw [hY i, hY j, mul_one] at h1
    exact h1
  have hbound : ∀ t : ℝ, |t| ≤ 1 → |softExp s t| ≤ (Real.exp s2 + 1) / s1 := by
    intro t ht
    have ht' := abs_le.mp ht
    have hst_le : s * t ≤ s2 := by nlinarith [ht'.2, hs2, hs0]
    have hst_ge : -s2 ≤ s * t := by nlinarith [ht'.1, hs2, hs0]
    have hexp_le : Real.exp (s * t) ≤ Real.exp s2 := Real.exp_le_exp.mpr hst_le
    have hexp_ge : Real.exp (-s2) ≤ Real.exp (s * t) := Real.exp_le_exp.mpr hst_ge
    have hpos_exp : 0 < Real.exp (s * t) := Real.exp_pos _
    have hexp_pos2 : 0 < Real.exp s2 := Real.exp_pos _
    have habs : |softExp s t| = |Real.exp (s * t) - 1| / s := by
      unfold softExp
      rw [abs_div, abs_of_pos hs0]
    rw [habs]
    have hnum : |Real.exp (s * t) - 1| ≤ Real.exp s2 + 1 := by
      rw [abs_le]
      constructor
      · have h1 : Real.exp (-s2) ≤ Real.exp s2 := Real.exp_le_exp.mpr (by linarith)
        linarith
      · linarith
    calc |Real.exp (s * t) - 1| / s ≤ (Real.exp s2 + 1) / s :=
          div_le_div_of_nonneg_right hnum hs0.le
      _ ≤ (Real.exp s2 + 1) / s1 := by
          rw [div_le_div_iff₀ hs0 hs1]
          have h2 : (Real.exp s2 + 1) * s1 ≤ (Real.exp s2 + 1) * s :=
            mul_le_mul_of_nonneg_left hs (by positivity)
          linarith
  unfold Energy dot
  calc |∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        softExp s ⟪Y i, Y j⟫|
      ≤ ∑ i : Fin 7, |∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
          softExp s ⟪Y i, Y j⟫| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
          |softExp s ⟪Y i, Y j⟫| := by
        refine Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
          ((Real.exp s2 + 1) / s1) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
        exact hbound _ (hmem i j)
    _ ≤ 49 * ((Real.exp s2 + 1) / s1) := by
        have hBnn : 0 ≤ (Real.exp s2 + 1) / s1 := by positivity
        have hcard : ∀ i : Fin 7,
            (Finset.univ.filter (fun j : Fin 7 => i < j)).card ≤ 7 := by
          intro i
          calc _ ≤ Fintype.card (Fin 7) := Finset.card_le_univ _
            _ = 7 := by simp
        calc (∑ i : Fin 7, ∑ _j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
              ((Real.exp s2 + 1) / s1))
            ≤ ∑ _i : Fin 7, 7 * ((Real.exp s2 + 1) / s1) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard i) hBnn
          _ = 49 * ((Real.exp s2 + 1) / s1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring

/-- Sum of the positive constraint violations of a configuration. -/
def viol (M : ℝ) (Y : Points 7) : ℝ :=
  ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
    max (⟪Y i, Y j⟫ - M) 0

lemma viol_nonneg (M : ℝ) (Y : Points 7) : 0 ≤ viol M Y := by
  unfold viol
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact le_max_right _ _

lemma viol_pos_iff (M : ℝ) (Y : Points 7) :
    0 < viol M Y ↔ ¬ MaxLe Y M := by
  unfold viol
  constructor
  · intro hpos hle
    have hzero : (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        max (⟪Y i, Y j⟫ - M) 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      have h := hle i j hij
      exact max_eq_right (by linarith)
    linarith
  · intro hnot
    by_contra hcon
    push_neg at hcon
    apply hnot
    intro i j hij
    have hsum0 : (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        max (⟪Y i, Y j⟫ - M) 0) = 0 := by
      apply le_antisymm hcon
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      exact le_max_right _ _
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => (le_max_right (⟪Y i, Y j⟫ - M) 0))).mp hsum0 i
      (Finset.mem_univ i)
    have hterm : max (⟪Y i, Y j⟫ - M) 0 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => (le_max_right (⟪Y i, Y j⟫ - M) 0))).mp h1 j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
    have := le_max_left (⟪Y i, Y j⟫ - M) 0
    linarith

lemma continuous_viol (M : ℝ) : Continuous (viol M) := by
  unfold viol
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have h1 : Continuous (fun Y : Points 7 => ⟪Y i, Y j⟫) :=
    (continuous_apply i).inner (continuous_apply j)
  exact (h1.sub continuous_const).max continuous_const

/-- Counting bound: a double sum over the 21 pairs is at most `21 * c`. -/
lemma sum_pairs_le (f : Fin 7 → Fin 7 → ℝ) {c : ℝ}
    (hf : ∀ i j : Fin 7, i < j → f i j ≤ c) :
    (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), f i j) ≤ 21 * c := by
  have hcard : (∑ i : Fin 7, ((Finset.univ.filter (fun j : Fin 7 => i < j)).card : ℝ)) = 21 := by
    have hnat : (∑ i : Fin 7, (Finset.univ.filter (fun j : Fin 7 => i < j)).card) = 21 := by
      decide
    calc (∑ i : Fin 7, ((Finset.univ.filter (fun j : Fin 7 => i < j)).card : ℝ))
        = ((∑ i : Fin 7, (Finset.univ.filter (fun j : Fin 7 => i < j)).card : ℕ) : ℝ) := by
          push_cast
          rfl
      _ = 21 := by rw [hnat]; norm_num
  calc (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), f i j)
      ≤ ∑ i : Fin 7, ∑ _j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), c := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
        exact hf i j (Finset.mem_filter.mp hj).2
    _ = ∑ i : Fin 7, ((Finset.univ.filter (fun j : Fin 7 => i < j)).card : ℝ) * c := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 21 * c := by rw [← Finset.sum_mul, hcard]

lemma exists_pair_violation {M v0 : ℝ} {Y : Points 7} (hv0pos : 0 < v0)
    (hv0 : v0 ≤ viol M Y) :
    ∃ i j : Fin 7, i < j ∧ v0 / 49 ≤ ⟪Y i, Y j⟫ - M := by
  by_contra hcon
  push_neg at hcon
  have hbound : viol M Y ≤ 21 * (v0 / 49) := by
    unfold viol
    refine sum_pairs_le _ fun i j hij => ?_
    have h1 : ⟪Y i, Y j⟫ - M < v0 / 49 := hcon i j hij
    have h2 : (0 : ℝ) ≤ v0 / 49 := by positivity
    exact (max_le_iff.mpr ⟨le_of_lt h1, h2⟩)
  have : 21 * (v0 / 49) < v0 := by
    have : (21 : ℝ) / 49 < 1 := by norm_num
    nlinarith [hv0pos]
  linarith

/-- Elementary exponential lower bound `t^2 / 4 ≤ exp t`. -/
lemma sq_div_four_le_exp {t : ℝ} (ht : 0 ≤ t) : t ^ 2 / 4 ≤ Real.exp t := by
  have h1 : t / 2 + 1 ≤ Real.exp (t / 2) := Real.add_one_le_exp (t / 2)
  have h2 : 0 ≤ t / 2 + 1 := by linarith
  have h3 : (t / 2 + 1) ^ 2 ≤ (Real.exp (t / 2)) ^ 2 := by
    exact pow_le_pow_left₀ h2 h1 2
  have h4 : (Real.exp (t / 2)) ^ 2 = Real.exp t := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h5 : t ^ 2 / 4 ≤ (t / 2 + 1) ^ 2 := by nlinarith [sq_nonneg t, ht]
  linarith

/-- Main compactness conversion: a feasible hard-energy gap yields a capped
exponential-energy gap over all configurations. -/
theorem EH_gap_of_feasible_gap
    {Z : ℝ → Points 7} {s1 s2 : ℝ → ℝ} {c κg δ3 : ℝ}
    (hc : 0 < c) (hκg : 0 < κg) (hδ3 : 0 < δ3)
    (hM1 : ∀ δ, 0 < δ → δ < δ3 → codeM + δ < 1)
    (hs1pos : ∀ δ, 0 < δ → δ < δ3 → 0 < s1 δ)
    (hs12 : ∀ δ, 0 < δ → δ < δ3 → s1 δ ≤ s2 δ)
    (hZ : ∀ δ, 0 < δ → δ < δ3 → Configuration (Z δ) ∧ MaxLe (Z δ) (codeM + δ))
    (hfeas : ∀ δ, 0 < δ → δ < δ3 → ∀ r0 : ℝ, 0 < r0 → r0 ≤ κg * δ →
      ∃ η > 0, ∀ s ∈ Set.Icc (s1 δ) (s2 δ), ∀ Y : Points 7, Configuration Y →
        MaxLe Y (codeM + δ) →
        r0 ≤ dist (shape Y) (shape (Z δ)) →
        dist (shape Y) (shape (Z δ)) ≤ κg * δ →
        Energy (dot (softExp s)) (Z δ) + η ≤ Energy (dot (softExp s)) Y) :
    ∃ κg > 0, ∃ δ3 > 0, ∀ δ, 0 < δ → δ < δ3 → ∀ r0 : ℝ, 0 < r0 → r0 ≤ κg * δ →
      ∃ H0 : ℝ, ∀ H ≥ H0,
        ∀ s ∈ Set.Icc (s1 δ) (s2 δ), ∀ Y : Points 7, Configuration Y →
        r0 ≤ dist (shape Y) (shape (Z δ)) →
        dist (shape Y) (shape (Z δ)) ≤ κg * δ →
        EH (softExp s) (codeM + δ) c H (Z δ) < EH (softExp s) (codeM + δ) c H Y := by
  classical
  refine ⟨κg, hκg, δ3, hδ3, fun δ hδ hδlt r0 hr0 hr0le => ?_⟩
  obtain ⟨η, hηpos, hη⟩ := hfeas δ hδ hδlt r0 hr0 hr0le
  obtain ⟨hZcfg, hZmax⟩ := hZ δ hδ hδlt
  have hs1δ : 0 < s1 δ := hs1pos δ hδ hδlt
  have hs12δ : s1 δ ≤ s2 δ := hs12 δ hδ hδlt
  have hMlt : codeM + δ < 1 := hM1 δ hδ hδlt
  let M : ℝ := codeM + δ
  let Zδ : Points 7 := Z δ
  let K : Set ℝ := Set.Icc (s1 δ) (s2 δ)
  let A : Set (Points 7) :=
    {Y | (∀ i, ‖Y i‖ = 1) ∧ r0 ≤ dist (shape Y) (shape Zδ) ∧
      dist (shape Y) (shape Zδ) ≤ κg * δ}
  let B : ℝ := 49 * ((Real.exp (s2 δ) + 1) / s1 δ)
  have hBnn : 0 ≤ B := by dsimp [B]; positivity
  have hEnergy_bound : ∀ s ∈ K, ∀ Y : Points 7, (∀ i, ‖Y i‖ = 1) →
      |Energy (dot (softExp s)) Y| ≤ B := by
    intro s hs Y hY
    exact abs_energy_softExp_le hs1δ hs.1 hs.2 Y hY
  -- compactness of the unit-point annulus
  have hAcomp : IsCompact A := by
    have hKP : IsCompact {Y : Points 7 | ∀ i, ‖Y i‖ = 1} := isCompact_KP
    have hclosed : IsClosed A := by
      have h1 : IsClosed {Y : Points 7 | ∀ i, ‖Y i‖ = 1} := by
        have : {Y : Points 7 | ∀ i, ‖Y i‖ = 1} = ⋂ i, {Y : Points 7 | ‖Y i‖ = 1} := by
          ext Y; simp
        rw [this]
        exact isClosed_iInter fun i => isClosed_eq (continuous_apply i).norm continuous_const
      have h2 : IsClosed {Y : Points 7 | r0 ≤ dist (shape Y) (shape Zδ)} :=
        isClosed_Ici.preimage (Sphere.Proofs.M528Work.M1Compact.continuous_shape_dist Zδ)
      have h3 : IsClosed {Y : Points 7 | dist (shape Y) (shape Zδ) ≤ κg * δ} :=
        isClosed_Iic.preimage (Sphere.Proofs.M528Work.M1Compact.continuous_shape_dist Zδ)
      have hAeq : A = {Y : Points 7 | ∀ i, ‖Y i‖ = 1} ∩
          ({Y : Points 7 | r0 ≤ dist (shape Y) (shape Zδ)} ∩
           {Y : Points 7 | dist (shape Y) (shape Zδ) ≤ κg * δ}) := by
        ext Y
        simp only [A, Set.mem_ofPred_eq, Set.mem_inter_iff]
      rw [hAeq]
      exact h1.inter (h2.inter h3)
    exact hKP.of_isClosed_subset hclosed (fun Y hY => hY.1)
  -- continuity of the energy difference on the compact window
  have hK0 : ∀ s ∈ K, s ≠ 0 := fun s hs => (lt_of_lt_of_le hs1δ hs.1).ne'
  have hcontE : ContinuousOn (fun p : ℝ × Points 7 => Energy (dot (softExp p.1)) p.2)
      (K ×ˢ A) := Sphere.Proofs.M528Work.M1Compact.continuousOn_energy_softExp (K := K) (A := A) hK0
  have hcontEZ : ContinuousOn (fun p : ℝ × Points 7 => Energy (dot (softExp p.1)) Zδ)
      (K ×ˢ A) := by
    have hmaps : Set.MapsTo (fun p : ℝ × Points 7 => (p.1, Zδ)) (K ×ˢ A)
        (K ×ˢ ({Zδ} : Set (Points 7))) := by
      intro p hp; exact ⟨hp.1, rfl⟩
    have hcomp := (Sphere.Proofs.M528Work.M1Compact.continuousOn_energy_softExp (K := K) (A := {Zδ}) hK0).comp
      (continuous_fst.prodMk continuous_const).continuousOn hmaps
    simpa [Function.comp_def] using hcomp
  have hcontDiff : ContinuousOn (fun p : ℝ × Points 7 =>
      Energy (dot (softExp p.1)) p.2 - Energy (dot (softExp p.1)) Zδ) (K ×ˢ A) :=
    hcontE.sub hcontEZ
  -- the closed set where the bare energy gap is not yet large
  let C : Set (ℝ × Points 7) :=
    (K ×ˢ A) ∩ {p | Energy (dot (softExp p.1)) p.2 - Energy (dot (softExp p.1)) Zδ ≤ η / 2}
  have hKAcomp : IsCompact (K ×ˢ A) := isCompact_Icc.prod hAcomp
  have hCcomp : IsCompact C := by
    haveI : CompactSpace {p : ℝ × Points 7 // p ∈ K ×ˢ A} :=
      isCompact_iff_compactSpace.mp hKAcomp
    have hcont' : Continuous (fun p : {p : ℝ × Points 7 // p ∈ K ×ˢ A} =>
        Energy (dot (softExp p.1.1)) p.1.2 - Energy (dot (softExp p.1.1)) Zδ) :=
      hcontDiff.comp_continuous continuous_subtype_val (fun p => p.2)
    have hclosed' : IsClosed {p : {p : ℝ × Points 7 // p ∈ K ×ˢ A} |
        Energy (dot (softExp p.1.1)) p.1.2 - Energy (dot (softExp p.1.1)) Zδ ≤ η / 2} :=
      isClosed_Iic.preimage hcont'
    have hcomp' : IsCompact {p : {p : ℝ × Points 7 // p ∈ K ×ˢ A} |
        Energy (dot (softExp p.1.1)) p.1.2 - Energy (dot (softExp p.1.1)) Zδ ≤ η / 2} :=
      hclosed'.isCompact
    have himg : Subtype.val '' {p : {p : ℝ × Points 7 // p ∈ K ×ˢ A} |
        Energy (dot (softExp p.1.1)) p.1.2 - Energy (dot (softExp p.1.1)) Zδ ≤ η / 2} = C := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.2, hq⟩
      · rintro ⟨hp, hle⟩
        exact ⟨⟨p, hp⟩, hle, rfl⟩
    rw [← himg]
    exact hcomp'.image continuous_subtype_val
  -- on `C` every point is infeasible with positive violation
  have hC_infeas : ∀ p ∈ C, 0 < viol M p.2 := by
    rintro ⟨s, Y⟩ ⟨⟨hsK, hYA⟩, hle⟩
    change Energy (dot (softExp s)) Y - Energy (dot (softExp s)) Zδ ≤ η / 2 at hle
    have hYA' : (∀ i, ‖Y i‖ = 1) ∧ r0 ≤ dist (shape Y) (shape Zδ) ∧
        dist (shape Y) (shape Zδ) ≤ κg * δ := hYA
    by_contra hcon
    have hmax : MaxLe Y M := by
      by_contra hnm
      exact hcon ((viol_pos_iff M Y).mpr hnm)
    have hYinj : Function.Injective Y := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h1 := hmax i j hlt
        have h2 : ⟪Y i, Y j⟫ = 1 := by
          rw [hij]
          have hsq : ⟪Y j, Y j⟫ = ‖Y j‖ ^ 2 := real_inner_self_eq_norm_sq (Y j)
          rw [hsq, hYA'.1 j]
          norm_num
        linarith
      · have h1 := hmax j i hlt
        have h2 : ⟪Y j, Y i⟫ = 1 := by
          rw [hij]
          have hsq : ⟪Y j, Y j⟫ = ‖Y j‖ ^ 2 := real_inner_self_eq_norm_sq (Y j)
          rw [hsq, hYA'.1 j]
          norm_num
        linarith
    have hYcfg : Configuration Y := ⟨hYinj, hYA'.1⟩
    have hgap := hη s hsK Y hYcfg hmax hYA'.2.1 hYA'.2.2
    have hZle : Energy (dot (softExp s)) Zδ ≤ Energy (dot (softExp s)) Y - η := by
      linarith [hgap]
    linarith
  -- uniform positive violation on `C`
  obtain ⟨v0, hv0pos, hv0⟩ : ∃ v0 > 0, ∀ p ∈ C, v0 ≤ viol M p.2 := by
    have hcontV : ContinuousOn (fun p : ℝ × Points 7 => viol M p.2) (K ×ˢ A) :=
      ((continuous_viol M).comp continuous_snd).continuousOn
    have hcontVC : ContinuousOn (fun p : ℝ × Points 7 => viol M p.2) C :=
      hcontV.mono (fun p hp => hp.1)
    exact hCcomp.exists_forall_le' hcontVC hC_infeas
  let L : ℝ := v0 / 49
  have hLpos : 0 < L := by dsimp [L]; positivity
  let H0 : ℝ := max (98 * c / η + 1)
    (max 1 (4 * (2 * B + η / 2 + 49 * c) / (c * L ^ 2) + 1))
  refine ⟨H0, ?_⟩
  intro H hH s hsK Y hYcfg hdist1 hdist2
  have hH1 : 1 ≤ H0 :=
    le_trans (le_max_left (1 : ℝ) _) (le_max_right (98 * c / η + 1) _)
  have hHpos : 0 < H := by linarith [hH1, hH]
  have hHbig : 98 * c / η + 1 ≤ H := le_trans (le_max_left _ _) hH
  have hHrec : 4 * (2 * B + η / 2 + 49 * c) / (c * L ^ 2) + 1 ≤ H := by
    refine le_trans ?_ hH
    exact le_trans (le_max_right (1 : ℝ) _) (le_max_right (98 * c / η + 1) _)
  -- energy identities and bounds
  have hEHZ : EH (softExp s) (codeM + δ) c H Zδ ≤ Energy (dot (softExp s)) Zδ + 49 * c / H := by
    have h := Kernel.EH_le_energy_add (softExp s) (M := codeM + δ) (c := c) (H := H)
      hc.le hHpos hZmax
    simpa [Zδ] using h
  have hEHY : Energy (dot (softExp s)) Y ≤ EH (softExp s) (codeM + δ) c H Y := by
    have h := Kernel.EH_ge_energy (softExp s) (M := codeM + δ) (c := c) (H := H)
      hc.le hHpos Y
    simpa using h
  have hBndY : |Energy (dot (softExp s)) Y| ≤ B :=
    hEnergy_bound s hsK Y hYcfg.2
  have hBndZ : |Energy (dot (softExp s)) Zδ| ≤ B :=
    hEnergy_bound s hsK Zδ hZcfg.2
  have hEYE : -B ≤ Energy (dot (softExp s)) Y := (abs_le.mp hBndY).1
  have hEZE : Energy (dot (softExp s)) Zδ ≤ B := (abs_le.mp hBndZ).2
  by_cases hcase : Energy (dot (softExp s)) Y - Energy (dot (softExp s)) Zδ ≤ η / 2
  · -- small violation: use the compact positive-violation bound
    have hpC : (s, Y) ∈ C := by
      refine ⟨⟨hsK, ?_⟩, hcase⟩
      exact ⟨hYcfg.2, hdist1, hdist2⟩
    have hv0Y : v0 ≤ viol M Y := hv0 (s, Y) hpC
    obtain ⟨i, j, hij, hpair⟩ := exists_pair_violation hv0pos hv0Y
    have hLle : L ≤ ⟪Y i, Y j⟫ - M := by
      dsimp [L]; exact hpair
    -- exponential penalty of the violating pair
    have hpen : (c / H) * Real.exp (H * L) ≤
        ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
          c / H * Real.exp (H * (⟪Y i, Y j⟫ - M)) := by
      have hnn : ∀ i : Fin 7, ∀ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
          0 ≤ c / H * Real.exp (H * (⟪Y i, Y j⟫ - M)) := by
        intro i j hj
        exact mul_nonneg (div_nonneg hc.le hHpos.le) (Real.exp_pos _).le
      have hsingle := Finset.single_le_sum (f := fun j : Fin 7 =>
          c / H * Real.exp (H * (⟪Y i, Y j⟫ - M)))
        (fun j hj => hnn i j hj)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
      have hsingle2 := Finset.single_le_sum (f := fun i : Fin 7 =>
          ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
            c / H * Real.exp (H * (⟪Y i, Y j⟫ - M)))
        (fun i _ => Finset.sum_nonneg fun j hj => hnn i j hj)
        (Finset.mem_univ i)
      have hexp : Real.exp (H * L) ≤ Real.exp (H * (⟪Y i, Y j⟫ - M)) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left hLle hHpos.le
      have h1 : c / H * Real.exp (H * L) ≤
          c / H * Real.exp (H * (⟪Y i, Y j⟫ - M)) :=
        mul_le_mul_of_nonneg_left hexp (div_nonneg hc.le hHpos.le)
      exact h1.trans (le_trans hsingle hsingle2)
    -- expansion of `EH`
    have hEHsplit : EH (softExp s) (codeM + δ) c H Y =
        Energy (dot (softExp s)) Y +
          ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
            c / H * Real.exp (H * (⟪Y i, Y j⟫ - M)) := by
      rw [EH_split]
    -- the exponential dominates
    have hexp_big : 2 * B + η / 2 + 49 * c ≤ (c / H) * Real.exp (H * L) := by
      have h1 : (H * L) ^ 2 / 4 ≤ Real.exp (H * L) := sq_div_four_le_exp (by positivity)
      have h2 : c / H * ((H * L) ^ 2 / 4) ≤ c / H * Real.exp (H * L) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg hc.le hHpos.le)
      have h3 : c / H * ((H * L) ^ 2 / 4) = c * H * L ^ 2 / 4 := by
        field_simp
      have h4 : 4 * (2 * B + η / 2 + 49 * c) ≤ c * H * L ^ 2 := by
        have hden : 0 < c * L ^ 2 := by positivity
        have hle : 4 * (2 * B + η / 2 + 49 * c) / (c * L ^ 2) ≤ H := by linarith [hHrec]
        have h := (div_le_iff₀ hden).mp hle
        have hring : H * (c * L ^ 2) = c * H * L ^ 2 := by ring
        linarith [h, hring]
      have h5 : 2 * B + η / 2 + 49 * c ≤ c * H * L ^ 2 / 4 := by linarith
      linarith
    have h49 : 49 * c / H ≤ 49 * c := by
      rw [div_le_iff₀ hHpos]
      have h1 : 1 ≤ H := by linarith [hH1, hH]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 49 * c)
      linarith [h2]
    have hmain : EH (softExp s) (codeM + δ) c H Zδ < EH (softExp s) (codeM + δ) c H Y := by
      rw [hEHsplit]
      linarith [hEHZ, hpen, hEYE, hEZE, hexp_big, h49]
    exact hmain
  · -- bare energy gap already suffices
    push_neg at hcase
    have h49 : 49 * c / H ≤ η / 2 := by
      have ha : 98 * c / η ≤ 98 * c / η + 1 := le_add_of_nonneg_right zero_le_one
      have h1 : 98 * c / η ≤ H := le_trans ha hHbig
      have h2 : 98 * c ≤ H * η := by
        have h := (div_le_iff₀ hηpos).mp h1
        linarith [h]
      have h3 : 49 * c ≤ (η / 2) * H := by nlinarith [h2]
      rw [div_le_iff₀ hHpos]
      linarith [h3]
    linarith [hEHZ, hEHY, hcase, h49]

/-- Elementary positivity of the left endpoint of the critical window. -/
lemma window_left_pos_aux {ρ0 : ℝ} (hs7 : 0 < sevenThreshold) {δ : ℝ} (hδ : 0 < δ)
    (h : δ < sevenThreshold / (2 * (|ρ0 - 1| + 1))) :
    0 < sevenThreshold + (ρ0 - 1) * δ := by
  have hρ : |ρ0 - 1| ≤ |ρ0 - 1| + 1 := by linarith [abs_nonneg (ρ0 - 1)]
  have hprod : |ρ0 - 1| * δ < sevenThreshold / 2 := by
    have h1 : |ρ0 - 1| * δ ≤ (|ρ0 - 1| + 1) * δ :=
      mul_le_mul_of_nonneg_right hρ hδ.le
    have h2 : (|ρ0 - 1| + 1) * δ < sevenThreshold / 2 := by
      have hden : 0 < 2 * (|ρ0 - 1| + 1) := by positivity
      have := (lt_div_iff₀ hden).mp h
      nlinarith
    linarith
  have hlow : -(|ρ0 - 1| * δ) ≤ (ρ0 - 1) * δ := by
    calc -(|ρ0 - 1| * δ) = -|ρ0 - 1| * δ := by ring
      _ ≤ (ρ0 - 1) * δ := mul_le_mul_of_nonneg_right (neg_abs_le _) hδ.le
  linarith

/-- `M8.GapV` from the feasible hard-energy gap at the mirror vertex. -/
theorem gapV_of_feasible_gap
    (hM521 : M521) (hM523 : M523) (hM524 : M524) {c : ℝ} (hc : 0 < c)
    (hfeas : ∃ κg > 0, ∃ δf > 0, ∀ δ, 0 < δ → δ < δf → ∀ r0 : ℝ, 0 < r0 → r0 ≤ κg * δ →
      ∃ η > 0, ∀ s ∈ Set.Icc (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)
          (sevenThreshold + (sevenRho0 hM523 hM524 + 1) * δ),
        ∀ Y : Points 7, Configuration Y → MaxLe Y (codeM + δ) →
        r0 ≤ dist (shape Y) (shape (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))) →
        dist (shape Y) (shape (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ)))) ≤ κg * δ →
        Energy (dot (softExp s)) (gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))) + η ≤
          Energy (dot (softExp s)) Y) :
    Sphere.Proofs.M528Work.M8.GapV c hM523 hM524 := by
  obtain ⟨κg, hκg, δf, hδf, hf⟩ := hfeas
  obtain ⟨δg, hδg, hgeom⟩ := Sphere.Proofs.M528Work.M3Win.vertex_window_geometry
  have hs7 : 0 < sevenThreshold := sevenThreshold_pos hM523
  have hcode : codeM < 1 / 4 := Sphere.Proofs.M526Work.codeM_quarter
  let ρ0 : ℝ := sevenRho0 hM523 hM524
  let Zv : ℝ → Points 7 := fun δ =>
    gapLine (codeM + δ) (-(Sphere.Proofs.M527Work.vertexWidth δ))
  let s1 : ℝ → ℝ := fun δ => sevenThreshold + (ρ0 - 1) * δ
  let s2 : ℝ → ℝ := fun δ => sevenThreshold + (ρ0 + 1) * δ
  let δ3 : ℝ := min (min δf δg) (min (1 / 2) (sevenThreshold / (2 * (|ρ0 - 1| + 1))))
  have hδ3 : 0 < δ3 := by
    dsimp only [δ3]
    refine lt_min (lt_min hδf hδg) (lt_min (by norm_num) (div_pos hs7 (by positivity)))
  have hδf_of : ∀ δ, 0 < δ → δ < δ3 → δ < δf := fun δ _ hδlt =>
    lt_of_lt_of_le hδlt ((min_le_left _ _).trans (min_le_left _ _))
  have hδg_of : ∀ δ, 0 < δ → δ < δ3 → δ < δg := fun δ _ hδlt =>
    lt_of_lt_of_le hδlt ((min_le_left _ _).trans (min_le_right _ _))
  have hδhalf_of : ∀ δ, 0 < δ → δ < δ3 → δ < 1 / 2 := fun δ _ hδlt =>
    lt_of_lt_of_le hδlt ((min_le_right _ _).trans (min_le_left _ _))
  have hδwin_of : ∀ δ, 0 < δ → δ < δ3 → δ < sevenThreshold / (2 * (|ρ0 - 1| + 1)) :=
    fun δ _ hδlt => lt_of_lt_of_le hδlt ((min_le_right _ _).trans (min_le_right _ _))
  have hZ : ∀ δ, 0 < δ → δ < δ3 → Configuration (Zv δ) ∧ MaxLe (Zv δ) (codeM + δ) := by
    intro δ hδ hδlt
    obtain ⟨h1, h2, -, -, -⟩ := hgeom δ hδ (hδg_of δ hδ hδlt)
    exact ⟨h1, h2⟩
  have hM1' : ∀ δ, 0 < δ → δ < δ3 → codeM + δ < 1 := by
    intro δ hδ hδlt
    linarith [hcode, hδhalf_of δ hδ hδlt]
  have hs1' : ∀ δ, 0 < δ → δ < δ3 → 0 < s1 δ := by
    intro δ hδ hδlt
    dsimp only [s1]
    exact window_left_pos_aux hs7 hδ (hδwin_of δ hδ hδlt)
  have hs12' : ∀ δ, 0 < δ → δ < δ3 → s1 δ ≤ s2 δ := by
    intro δ hδ _
    dsimp only [s1, s2]
    nlinarith [hδ.le]
  have hfeas' : ∀ δ, 0 < δ → δ < δ3 → ∀ r0 : ℝ, 0 < r0 → r0 ≤ κg * δ →
      ∃ η > 0, ∀ s ∈ Set.Icc (s1 δ) (s2 δ), ∀ Y : Points 7, Configuration Y →
        MaxLe Y (codeM + δ) →
        r0 ≤ dist (shape Y) (shape (Zv δ)) →
        dist (shape Y) (shape (Zv δ)) ≤ κg * δ →
        Energy (dot (softExp s)) (Zv δ) + η ≤ Energy (dot (softExp s)) Y := by
    intro δ hδ hδlt r0' hr0' hr0'le
    exact hf δ hδ (hδf_of δ hδ hδlt) r0' hr0' hr0'le
  obtain ⟨κg', hκg', δ3', hδ3', hmain⟩ :=
    EH_gap_of_feasible_gap (Z := Zv) (s1 := s1) (s2 := s2)
      (c := c) (κg := κg) (δ3 := δ3) hc hκg hδ3 hM1' hs1' hs12' hZ hfeas'
  exact ⟨κg', hκg', δ3', hδ3', hmain⟩

end Sphere.Proofs.M528Work.M3F
