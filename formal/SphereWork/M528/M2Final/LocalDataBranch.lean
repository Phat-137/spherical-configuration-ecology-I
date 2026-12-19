import SphereWork.M528.M2Final.Lam
import SphereWork.M528.M2Final.DerivCLM
import SphereWork.M528.D3.CriterionFinal

/-!
# Building the uniform local criterion data at a branch configuration

This packages the abstract `D3.LocalData` at a configuration `Z` with a
controlled slice chart `L` and uniform positive contacts / kernel curvature on
a compact exponent window.
-/

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M2Final

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P
open Sphere.Proofs.M528Work.D3

set_option maxHeartbeats 4000000

variable {Z : Points 7} {L : Vec 11 →ₗ[ℝ] Points 7} {M c : ℝ}

/-- Absolute logarithm comparison on a positive interval. -/
lemma abs_log_le_max {a b x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) (hb : 0 < b) :
    |Real.log x| ≤ max |Real.log a| |Real.log b| := by
  have hx : 0 < x := lt_of_lt_of_le ha hax
  have hlog1 : Real.log a ≤ Real.log x := Real.log_le_log ha hax
  have hlog2 : Real.log x ≤ Real.log b := Real.log_le_log hx hxb
  have h1 : |Real.log x| ≤ max |Real.log a| |Real.log b| := by
    rw [abs_le]
    constructor
    · have hle1 : -|Real.log a| ≤ Real.log a := neg_abs_le _
      have hle2 : |Real.log a| ≤ max |Real.log a| |Real.log b| := le_max_left _ _
      linarith
    · have hle1 : Real.log b ≤ |Real.log b| := le_abs_self _
      have hle2 : |Real.log b| ≤ max |Real.log a| |Real.log b| := le_max_right _ _
      linarith
  exact h1

lemma sum_IF_subtype_eq {n : ℕ} (s : Finset (Fin n)) (g : (i : s) → ℝ) :
    (∑ i : s, g i) = ∑ i ∈ s, if h : i ∈ s then g ⟨i, h⟩ else 0 := by
  classical
  rw [← Finset.sum_coe_sort s
    (fun i : Fin n => if h : i ∈ s then g ⟨i, h⟩ else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dif_pos i.2]

/-- Generic branch criterion: from uniform positive contacts, RowFull and the
kernel Hessian lower bound one obtains a uniform ball-minimizer theorem. -/
theorem uniform_ball_minimizer_rowfull
    (hZc : Configuration Z) (hZmax : MaxLe Z M) (hfull : FullRank Z)
    (hL : Function.Injective L) (hLrange : Set.range L = {v | normalSlice Z v})
    (hrow : RowFull Z M) (hsurj : Function.Surjective (JI Z L M))
    (hMlt : M < 1) (hc : 0 < c)
    {s1 s2 : ℝ} (hs1 : 0 < s1) (hs12 : s1 ≤ s2)
    (hIne : (IF Z M).Nonempty)
    (hpc : ∀ s ∈ Set.Icc s1 s2, positiveContact7 Z M (softExp s))
    (hpos : ∃ c1 > 0, ∀ s ∈ Set.Icc s1 s2, ∀ v : Vec 11,
      (∀ i ∈ IF Z M, fderiv ℝ (M4.aFam Z L M i) 0 v = 0) →
        c1 * ‖v‖ ^ 2 ≤
          hessAt (fun x => M4.gFam Z L s x +
            ∑ i : IF Z M, lam hsurj s i * M4.aFam Z L M i.1 x) 0 v) :
    ∃ r > 0, ∃ h0 > 0, ∀ s ∈ Set.Icc s1 s2, ∀ h ∈ Set.Ioo (0 : ℝ) h0,
      ∃ x0 : Vec 11, ‖x0‖ ≤ r ∧
        minimizesBall (highPenalty (M4.gFam Z L s) (M4.aFam Z L M) c (1 / h)) r x0 ∧
        (∀ z : Vec 11,
          minimizesBall (highPenalty (M4.gFam Z L s) (M4.aFam Z L M) c (1 / h)) r z → z = x0) := by
  classical
  let K : Set ℝ := Set.Icc s1 s2
  have hKcomp : IsCompact K := isCompact_Icc
  have hKne : K.Nonempty := ⟨s1, le_rfl, hs12⟩
  have hK0 : ∀ s ∈ K, s ≠ 0 := fun s hs => (lt_of_lt_of_le hs1 hs.1).ne'
  have hlam_pos : ∀ s ∈ K, ∀ i : IF Z M, 0 < lam hsurj s i := by
    intro s hs i
    have hpc' := hpc s hs
    rw [lam_eq_witness hZc hfull hLrange hrow hsurj (hK0 s hs) hpc' i]
    have hi := (mem_IF_iff (Z := Z) (M := M) i.1).mp i.2
    exact ((Classical.choose_spec hpc').1 (pairIdx i.1).1 (pairIdx i.1).2 hi.1).1 hi.2
  obtain ⟨lmin, lmax, hlminpos, hlmaxpos, hlam_bounds⟩ :=
    lam_uniform_bounds (Z := Z) (L := L) (M := M) hZc.2 hsurj hKcomp hKne hK0 hIne hlam_pos
  -- the comparison vector `y(s)`
  let yfun : ℝ → Vec 11 := fun s =>
    Rinv hsurj (fun i : IF Z M => Real.log (lam hsurj s i / c))
  have hJI_y : ∀ s ∈ K, JI Z L M (yfun s) = fun i : IF Z M => Real.log (lam hsurj s i / c) := by
    intro s hs
    exact JI_Rinv (Z := Z) (L := L) (M := M) hsurj _
  have hderiv_y : ∀ s ∈ K, ∀ i : IF Z M,
      fderiv ℝ (M4.aFam Z L M i.1) 0 (yfun s) = Real.log (lam hsurj s i / c) := by
    intro s hs i
    have h := congrFun (hJI_y s hs) i
    simpa [JI_apply] using h
  have hweight_eq : ∀ s ∈ K, ∀ i : IF Z M,
      c * Real.exp (fderiv ℝ (M4.aFam Z L M i.1) 0 (yfun s)) = lam hsurj s i := by
    intro s hs i
    rw [hderiv_y s hs i]
    have hposi : 0 < lam hsurj s i := hlam_pos s hs i
    rw [Real.exp_log (div_pos hposi hc)]
    field_simp
  -- bound `‖yfun s‖`
  let Mlog : ℝ := max |Real.log (lmin / c)| |Real.log (lmax / c)|
  have hMlog_nn : 0 ≤ Mlog := le_max_of_le_left (abs_nonneg _)
  let Y0 : ℝ := ‖(Rinv hsurj).toContinuousLinearMap‖ * Mlog + 1
  have hY0_nn : 0 ≤ Y0 := by positivity
  have hy_bound : ∀ s ∈ K, ‖yfun s‖ ≤ Y0 := by
    intro s hs
    have hnorm := (Rinv hsurj).toContinuousLinearMap.le_opNorm
      (fun i : IF Z M => Real.log (lam hsurj s i / c))
    have hlog_norm : ‖(fun i : IF Z M => Real.log (lam hsurj s i / c))‖ ≤ Mlog := by
      rw [pi_norm_le_iff_of_nonneg hMlog_nn]
      intro i
      have hb := hlam_bounds s hs i
      have hcpos : 0 < c := hc
      have ha : 0 < lmin / c := div_pos hlminpos hcpos
      have hbpos : 0 < lmax / c := div_pos hlmaxpos hcpos
      have h1 : lmin / c ≤ lam hsurj s i / c :=
        div_le_div_of_nonneg_right hb.1 hcpos.le
      have h2 : lam hsurj s i / c ≤ lmax / c :=
        div_le_div_of_nonneg_right hb.2 hcpos.le
      have := abs_log_le_max ha h1 h2 hbpos
      simpa only [Real.norm_eq_abs] using this
    have h1 : ‖yfun s‖ ≤ ‖(Rinv hsurj).toContinuousLinearMap‖ *
        ‖(fun i : IF Z M => Real.log (lam hsurj s i / c))‖ := hnorm
    have h2 : ‖(Rinv hsurj).toContinuousLinearMap‖ * ‖(fun i : IF Z M => Real.log (lam hsurj s i / c))‖
        ≤ ‖(Rinv hsurj).toContinuousLinearMap‖ * Mlog :=
      mul_le_mul_of_nonneg_left hlog_norm (norm_nonneg _)
    dsimp [Y0]
    linarith [h1, h2]
  -- inactive gap
  have inactive_lt : ∀ i : Fin 49, i ∉ IF Z M → M4.aFam Z L M i 0 < 0 := by
    intro i hi
    rw [aFam_zero_eq]
    by_cases hltp : (pairIdx i).1 < (pairIdx i).2
    · simp only [hltp, ite_true]
      have hle := hZmax (pairIdx i).1 (pairIdx i).2 hltp
      have hne' : ⟪Z (pairIdx i).1, Z (pairIdx i).2⟫ ≠ M := by
        intro heq
        exact hi ((mem_IF_iff (Z := Z) (M := M) i).mpr ⟨hltp, heq⟩)
      exact sub_neg.mpr (lt_of_le_of_ne hle hne')
    · simp [hltp]
  obtain ⟨eta, heta_pos, hneg_inactive⟩ : ∃ eta > 0, ∀ i ∉ IF Z M, M4.aFam Z L M i 0 ≤ -eta := by
    classical
    let S : Finset (Fin 49) := Finset.univ.filter (fun i : Fin 49 => i ∉ IF Z M)
    by_cases hS : S.Nonempty
    · obtain ⟨i0, hi0S, hmax⟩ := Finset.exists_max_image S (fun i : Fin 49 => M4.aFam Z L M i 0) hS
      have hi0not : i0 ∉ IF Z M := by
        have := (Finset.mem_filter.mp hi0S).2
        exact this
      refine ⟨-M4.aFam Z L M i0 0, by linarith [inactive_lt i0 hi0not], fun i hi => ?_⟩
      have hiS : i ∈ S := by simp [S, hi]
      have hle := hmax i hiS
      linarith
    · refine ⟨1, one_pos, fun i hi => ?_⟩
      exfalso
      apply hS
      exact ⟨i, by simp [S, hi]⟩
  -- ball radius and derivative bounds on the compact window
  let r0 : ℝ := 1 / (2 * (‖L.toContinuousLinearMap‖ + 1))
  have hr0 : 0 < r0 := by dsimp [r0]; positivity
  have hrL : ‖L.toContinuousLinearMap‖ * r0 < 1 := by
    dsimp [r0]
    have hn : 0 ≤ ‖L.toContinuousLinearMap‖ := norm_nonneg _
    have hden : 0 < 2 * (‖L.toContinuousLinearMap‖ + 1) := by positivity
    rw [mul_one_div, div_lt_iff₀ hden]
    nlinarith
  obtain ⟨G2, hG2nn, hG2b⟩ := M4.gFam_dx2_bound Z L hKcomp hK0 hrL
  obtain ⟨LG, hLGnn, hLGb⟩ := M4.gFam_dx2_lip Z L hKcomp hK0 hr0.le hrL
  let A1seq : Fin 49 → ℝ := fun m =>
    Classical.choose (M4.aFam_dx1_bound Z L M m hrL)
  have hA1seq_nn : ∀ m, 0 ≤ A1seq m := fun m =>
    (Classical.choose_spec (M4.aFam_dx1_bound Z L M m hrL)).1
  have hA1seq_bd : ∀ m, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ‖fderiv ℝ (M4.aFam Z L M m) x‖ ≤ A1seq m := fun m =>
    (Classical.choose_spec (M4.aFam_dx1_bound Z L M m hrL)).2
  let A1 : ℝ := ∑ m : Fin 49, A1seq m
  have hA1nn : 0 ≤ A1 := Finset.sum_nonneg fun m _ => hA1seq_nn m
  have hA1bd : ∀ m, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ‖fderiv ℝ (M4.aFam Z L M m) x‖ ≤ A1 := by
    intro m x hx
    exact (hA1seq_bd m x hx).trans
      (Finset.single_le_sum (f := A1seq) (fun j _ => hA1seq_nn j) (Finset.mem_univ m))
  let A2seq : Fin 49 → ℝ := fun m =>
    Classical.choose (M4.aFam_dx2_bound Z L M m hrL)
  have hA2seq_nn : ∀ m, 0 ≤ A2seq m := fun m =>
    (Classical.choose_spec (M4.aFam_dx2_bound Z L M m hrL)).1
  have hA2seq_bd : ∀ m, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ‖fderiv ℝ (fderiv ℝ (M4.aFam Z L M m)) x‖ ≤ A2seq m := fun m =>
    (Classical.choose_spec (M4.aFam_dx2_bound Z L M m hrL)).2
  let A2 : ℝ := ∑ m : Fin 49, A2seq m
  have hA2nn : 0 ≤ A2 := Finset.sum_nonneg fun m _ => hA2seq_nn m
  have hA2bd : ∀ m, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ‖fderiv ℝ (fderiv ℝ (M4.aFam Z L M m)) x‖ ≤ A2 := by
    intro m x hx
    exact (hA2seq_bd m x hx).trans
      (Finset.single_le_sum (f := A2seq) (fun j _ => hA2seq_nn j) (Finset.mem_univ m))
  let LAseq : Fin 49 → ℝ := fun m =>
    Classical.choose (M4.aFam_dx2_lip Z L M m hrL)
  have hLAseq_nn : ∀ m, 0 ≤ LAseq m := fun m =>
    (Classical.choose_spec (M4.aFam_dx2_lip Z L M m hrL)).1
  have hLAseq_bd : ∀ m, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ∀ z ∈ Metric.closedBall (0 : Vec 11) r0,
        ‖fderiv ℝ (fderiv ℝ (M4.aFam Z L M m)) x -
          fderiv ℝ (fderiv ℝ (M4.aFam Z L M m)) z‖ ≤ LAseq m * ‖x - z‖ := fun m =>
    (Classical.choose_spec (M4.aFam_dx2_lip Z L M m hrL)).2
  let LA : ℝ := ∑ m : Fin 49, LAseq m
  have hLAnn : 0 ≤ LA := Finset.sum_nonneg fun m _ => hLAseq_nn m
  have hLAbd : ∀ m, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ∀ z ∈ Metric.closedBall (0 : Vec 11) r0,
        ‖fderiv ℝ (fderiv ℝ (M4.aFam Z L M m)) x -
          fderiv ℝ (fderiv ℝ (M4.aFam Z L M m)) z‖ ≤ LA * ‖x - z‖ := by
    intro m x hx z hz
    exact (hLAseq_bd m x hx z hz).trans
      (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := LAseq) (fun j _ => hLAseq_nn j) (Finset.mem_univ m))
        (norm_nonneg _))
  -- smoothness on the ball
  have hxlt_of_mem : ∀ x ∈ Metric.closedBall (0 : Vec 11) r0, ∀ i : Fin 7, ‖L x i‖ < 1 :=
    fun x hx i => M4.L_apply_norm_lt hrL hx i
  have hgC2_D : ∀ s ∈ K, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ContDiffAt ℝ 2 (M4.gFam Z L s) x := by
    intro s hs x hx
    have h := M4.gFam_joint_contDiffAt (n := 2) Z L (s := s) (x := x) (hK0 s hs) (hxlt_of_mem x hx)
    exact h.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have haC2_D : ∀ i : Fin 49, ∀ x ∈ Metric.closedBall (0 : Vec 11) r0,
      ContDiffAt ℝ 2 (M4.aFam Z L M i) x := by
    intro i x hx
    have h := M4.aFam_joint_contDiffAt (n := 2) Z L M i (s := 0) (x := x) (hxlt_of_mem x hx)
    exact h.comp x (contDiffAt_const.prodMk contDiffAt_id)
  -- stationarity and kernel well-posedness
  have hkill : ∀ s ∈ K, ∀ v : Vec 11, JI Z L M v = 0 →
      fderiv ℝ (M4.gFam Z L s) 0 v = 0 := by
    intro s hs v hv
    obtain ⟨W, hW⟩ := hpc s hs
    have htan : Tangent Z (L v) := (normal_of_range hLrange v).1
    have h1 := hW.2.1 (L v) htan
    rw [M4.gFam_fderiv_zero hZc.2 L (hK0 s hs)]
    have hsum0 : (∑ p : Fin 7, ∑ q ∈ Finset.univ.filter (fun q : Fin 7 => p < q),
        W p q * edgeD Z (L v) p q) = 0 := by
      rw [sum_act_filter_eq_sum_IF (Z := Z) (M := M)
        (fun p q => W p q * edgeD Z (L v) p q)]
      · refine Finset.sum_eq_zero fun i _ => ?_
        have h0 : JI Z L M v i = 0 := congrFun hv i
        rw [JI_apply_edgeD hZc.2 v i] at h0
        rw [h0, mul_zero]
      · intro p q hpq hne
        have hz := (hW.1 p q hpq).2 hne
        rw [hz, zero_mul]
    linarith
  have hstat_D : ∀ s ∈ K, ∀ v : Vec 11,
      fderiv ℝ (M4.gFam Z L s) 0 v +
        ∑ i ∈ IF Z M,
          (c * Real.exp (fderiv ℝ (M4.aFam Z L M i) 0 (yfun s))) *
            fderiv ℝ (M4.aFam Z L M i) 0 v = 0 := by
    intro s hs v
    have hspec := lam_spec (Z := Z) (L := L) (M := M) hsurj (hkill s hs) v
    rw [← Finset.sum_coe_sort (s := IF Z M)
      (f := fun i : Fin 49 => (c * Real.exp (fderiv ℝ (M4.aFam Z L M i) 0 (yfun s))) *
        fderiv ℝ (M4.aFam Z L M i) 0 v)]
    have hcongr : (∑ i : IF Z M,
        (c * Real.exp (fderiv ℝ (M4.aFam Z L M i.1) 0 (yfun s))) *
          fderiv ℝ (M4.aFam Z L M i.1) 0 v) =
        ∑ i : IF Z M, lam hsurj s i * JI Z L M v i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hweight_eq s hs i]
      rfl
    rw [hcongr, hspec]
    ring
  -- the kernel Hessian lower bound and the frozen-weight function
  obtain ⟨c1, hc1pos, hpos_ass⟩ := hpos
  let cvec : ℝ → Fin 49 → ℝ := fun s i =>
    if h : i ∈ IF Z M then lam hsurj s ⟨i, h⟩ else 0
  let Fs : ℝ → Vec 11 → ℝ := fun s x =>
    M4.gFam Z L s x + ∑ i : Fin 49, cvec s i * M4.aFam Z L M i x
  have hsum_sub : ∀ s x,
      (∑ i : IF Z M, lam hsurj s i * M4.aFam Z L M i.1 x) =
        ∑ i ∈ IF Z M, cvec s i * M4.aFam Z L M i x := by
    intro s x
    rw [← Finset.sum_coe_sort (s := IF Z M)
      (f := fun i : Fin 49 => cvec s i * M4.aFam Z L M i x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [cvec, i.2]
  have hsum_cvec : ∀ s x,
      (∑ i : Fin 49, cvec s i * M4.aFam Z L M i x) =
        ∑ i ∈ IF Z M, cvec s i * M4.aFam Z L M i x := by
    intro s x
    rw [← sum_ite_mem_eq (IF Z M)
      (fun i : Fin 49 => cvec s i * M4.aFam Z L M i x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ IF Z M <;> simp [cvec, hi]
  have hFs_exp : ∀ s ∈ K, Fs s = fun x => M4.gFam Z L s x +
      ∑ i ∈ IF Z M,
        (c * Real.exp (fderiv ℝ (M4.aFam Z L M i) 0 (yfun s))) * M4.aFam Z L M i x := by
    intro s hs
    funext x
    dsimp [Fs]
    congr 1
    rw [hsum_cvec s x]
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp [cvec]
    rw [dif_pos hi, ← hweight_eq s hs ⟨i, hi⟩]
  have hpos_D : ∀ s ∈ K, ∀ v : Vec 11,
      (∀ i ∈ IF Z M, fderiv ℝ (M4.aFam Z L M i) 0 v = 0) →
        c1 * ‖v‖ ^ 2 ≤ hessAt (Fs s) 0 v := by
    intro s hs v hv
    have h1 := hpos_ass s hs v hv
    have hfun : (fun x => M4.gFam Z L s x +
        ∑ i : IF Z M, lam hsurj s i * M4.aFam Z L M i.1 x) = Fs s := by
      funext x
      have h := (hsum_sub s x).trans (hsum_cvec s x).symm
      simpa [Fs] using congrArg (fun t => M4.gFam Z L s x + t) h
    rwa [hfun] at h1
  have hFs_smooth : ∀ s ∈ K, ContDiffAt ℝ 2 (Fs s) 0 := by
    intro s hs
    have h0mem : (0 : Vec 11) ∈ Metric.closedBall (0 : Vec 11) r0 := by simp [hr0.le]
    have hg := hgC2_D s hs 0 h0mem
    have hsum : ContDiffAt ℝ 2 (fun x => ∑ i : Fin 49, cvec s i * M4.aFam Z L M i x) 0 :=
      contDiffAt_sum_fin fun i => contDiffAt_const.mul (haC2_D i 0 h0mem)
    exact hg.add hsum
  -- linear map recording the active derivatives
  let Jlin : Vec 11 →ₗ[ℝ] Vec 49 :=
    { toFun := fun v i => if i ∈ IF Z M then fderiv ℝ (M4.aFam Z L M i) 0 v else 0
      map_add' := by
        intro v w
        funext i
        by_cases hi : i ∈ IF Z M
        · simp [hi, map_add]
        · simp [hi]
      map_smul' := by
        intro r v
        funext i
        by_cases hi : i ∈ IF Z M
        · simp [hi, map_smul]
        · simp [hi] }
  have hJnorm : ∀ v : Vec 11,
      ‖Jlin v‖ ^ 2 ≤ ∑ i ∈ IF Z M, (fderiv ℝ (M4.aFam Z L M i) 0 v) ^ 2 := by
    intro v
    have h1 := norm_vec_sq_le_sum_sq (Jlin v)
    have hsum : (∑ i : Fin 49, (Jlin v i) ^ 2) =
        ∑ i ∈ IF Z M, (fderiv ℝ (M4.aFam Z L M i) 0 v) ^ 2 := by
      rw [← sum_ite_mem_eq (IF Z M) (fun i : Fin 49 => (fderiv ℝ (M4.aFam Z L M i) 0 v) ^ 2)]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ IF Z M <;> simp [Jlin, hi]
    rwa [hsum] at h1
  -- operator-norm bound for the Hessian of `Fs s`
  have hA_bound : ∀ s ∈ K,
      ‖fderiv ℝ (fderiv ℝ (Fs s)) 0‖ ≤ G2 + 49 * lmax * A2 := by
    intro s hs
    have h0mem : (0 : Vec 11) ∈ Metric.closedBall (0 : Vec 11) r0 := by simp [hr0.le]
    have hdecomp := fderiv_fderiv_add_sum_fin_clm (g := M4.gFam Z L s) (c := cvec s)
      (a := fun i : Fin 49 => M4.aFam Z L M i) (z := 0)
      (hgC2_D s hs 0 h0mem) (fun i => haC2_D i 0 h0mem)
    have hFs_eq : Fs s = fun y => M4.gFam Z L s y + ∑ i : Fin 49, cvec s i * M4.aFam Z L M i y := rfl
    rw [hFs_eq, hdecomp]
    have h1 : ‖fderiv ℝ (fderiv ℝ (M4.gFam Z L s)) 0‖ ≤ G2 := hG2b s hs 0 h0mem
    have h2 : ‖∑ i : Fin 49, cvec s i • fderiv ℝ (fderiv ℝ (M4.aFam Z L M i)) 0‖
        ≤ 49 * lmax * A2 := by
      refine (norm_sum_le _ _).trans ?_
      have hstep : ∀ i : Fin 49,
          ‖cvec s i • fderiv ℝ (fderiv ℝ (M4.aFam Z L M i)) 0‖ ≤ lmax * A2 := by
        intro i
        rw [norm_smul, Real.norm_eq_abs]
        have hcabs : |cvec s i| ≤ lmax := by
          dsimp [cvec]
          by_cases hi : i ∈ IF Z M
          · rw [dif_pos hi]
            have hb := hlam_bounds s hs ⟨i, hi⟩
            rw [abs_of_nonneg (le_trans hlminpos.le hb.1)]
            exact hb.2
          · rw [dif_neg hi]
            simpa using hlmaxpos.le
        have hA := hA2bd i 0 h0mem
        exact mul_le_mul hcabs hA (norm_nonneg _) hlmaxpos.le
      have hsumle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep i
      have hconst : (∑ _i : Fin 49, (lmax * A2)) = 49 * lmax * A2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp [nsmul_eq_mul, mul_assoc]
      simpa [hconst] using hsumle
    have htri :
        ‖fderiv ℝ (fderiv ℝ (M4.gFam Z L s)) 0 +
          (∑ i : Fin 49, cvec s i • fderiv ℝ (fderiv ℝ (M4.aFam Z L M i)) 0)‖ ≤
          ‖fderiv ℝ (fderiv ℝ (M4.gFam Z L s)) 0‖ +
            ‖∑ i : Fin 49, cvec s i • fderiv ℝ (fderiv ℝ (M4.aFam Z L M i)) 0‖ := by
      exact norm_add_le _ _
    linarith
  -- complement and antilipschitz bound for `Jlin`
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl (LinearMap.ker Jlin)
  have hkerW : (Jlin.domRestrict W).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hx0 : (x : Vec 11) = 0 := by
      have hxT : (x : Vec 11) ∈ LinearMap.ker Jlin := by
        change Jlin (x : Vec 11) = 0
        exact hx
      have hxboth : (x : Vec 11) ∈ LinearMap.ker Jlin ⊓ W := ⟨hxT, x.2⟩
      have hle : LinearMap.ker Jlin ⊓ W ≤ ⊥ := disjoint_iff_inf_le.mp hcompl.disjoint
      have hmem : (x : Vec 11) ∈ (⊥ : Submodule ℝ (Vec 11)) := hle hxboth
      simpa using hmem
    exact Subtype.ext hx0
  obtain ⟨K0, hK0pos, hanti⟩ :=
    LinearMap.exists_antilipschitzWith (𝕜 := ℝ) (Jlin.domRestrict W) hkerW
  let K0r : ℝ := (K0 : ℝ)
  have hK0rpos : 0 < K0r := by exact_mod_cast hK0pos
  have hanti' : ∀ w : W, ‖(w : Vec 11)‖ ≤ K0r * ‖Jlin (w : Vec 11)‖ := by
    intro w
    have h := hanti.le_mul_dist (x := w) (y := 0)
    simpa [K0r, map_zero] using h
  let CA : ℝ := G2 + 49 * lmax * A2
  have hCAnn : 0 ≤ CA := by
    dsimp [CA]
    have h49 : 0 ≤ 49 * lmax * A2 := by
      have : 0 ≤ 49 * lmax := mul_nonneg (by norm_num) hlmaxpos.le
      exact mul_nonneg this hA2nn
    linarith
  let Kcoer : ℝ := (c1 / 2 + (2 * CA ^ 2 / c1 + CA)) * K0r ^ 2
  have hKcoerpos : 0 < Kcoer := by
    dsimp [Kcoer]
    have h1 : 0 < c1 / 2 + (2 * CA ^ 2 / c1 + CA) := by
      have h2 : 0 ≤ 2 * CA ^ 2 / c1 := div_nonneg (by positivity) hc1pos.le
      linarith
    exact mul_pos h1 (sq_pos_of_pos hK0rpos)
  -- coercivity
  have hcoerc_D : ∀ s ∈ K, ∀ v : Vec 11,
      (c1 / 8) * ‖v‖ ^ 2 ≤
        (1 / 2) * hessAt (Fs s) 0 v +
          Kcoer * ∑ i ∈ IF Z M, (fderiv ℝ (M4.aFam Z L M i) 0 v) ^ 2 := by
    intro s hs v
    let A : Vec 11 →L[ℝ] (Vec 11 →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ (Fs s)) 0
    have hAb : ∀ u w : Vec 11, |A u w| ≤ CA * ‖u‖ * ‖w‖ := by
      intro u w
      have hNormA := hA_bound s hs
      calc |A u w| = ‖A u w‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖A u‖ * ‖w‖ := ContinuousLinearMap.le_opNorm (A u) w
        _ ≤ (‖A‖ * ‖u‖) * ‖w‖ := by
            gcongr
            exact A.le_opNorm u
        _ ≤ (CA * ‖u‖) * ‖w‖ := by
            gcongr
        _ = CA * ‖u‖ * ‖w‖ := by ring
    have hpos_ker : ∀ u : Vec 11, Jlin u = 0 → c1 * ‖u‖ ^ 2 ≤ A u u := by
      intro u hu
      have huI : ∀ i ∈ IF Z M, fderiv ℝ (M4.aFam Z L M i) 0 u = 0 := by
        intro i hi
        have hcoord := congrFun hu i
        dsimp [Jlin] at hcoord
        simpa [hi] using hcoord
      have h := hpos_D s hs u huI
      simpa [A, hessAt] using h
    have hexpl := quadratic_coercivity_explicit A Jlin W hcompl hc1pos hCAnn hK0rpos
      hAb hanti' hpos_ker v
    have hnorm := hJnorm v
    have hKnn := hKcoerpos.le
    calc (c1 / 8) * ‖v‖ ^ 2 ≤
          (1 / 2) * (A v v) + ((c1 / 2 + (2 * CA ^ 2 / c1 + CA)) * K0r ^ 2) * ‖Jlin v‖ ^ 2 := hexpl
      _ ≤ (1 / 2) * hessAt (Fs s) 0 v +
            Kcoer * ∑ i ∈ IF Z M, (fderiv ℝ (M4.aFam Z L M i) 0 v) ^ 2 := by
          dsimp [Kcoer]
          have hAeq : A v v = hessAt (Fs s) 0 v := rfl
          have hmul : ((c1 / 2 + (2 * CA ^ 2 / c1 + CA)) * K0r ^ 2) * ‖Jlin v‖ ^ 2 ≤
              ((c1 / 2 + (2 * CA ^ 2 / c1 + CA)) * K0r ^ 2) *
                ∑ i ∈ IF Z M, (fderiv ℝ (M4.aFam Z L M i) 0 v) ^ 2 := by
            apply mul_le_mul_of_nonneg_left hnorm
            have h1 : 0 < c1 / 2 + (2 * CA ^ 2 / c1 + CA) := by
              have h2 : 0 ≤ 2 * CA ^ 2 / c1 := div_nonneg (by positivity) hc1pos.le
              linarith
            positivity
          rw [hAeq] at hexpl
          linarith
  -- assemble the local-criterion data
  let D : LocalData 11 49 :=
    { K := K
      hKne := hKne
      g := fun s x => M4.gFam Z L s x
      a := fun i x => M4.aFam Z L M i x
      c := c
      hc := hc
      I := IF Z M
      hIne := hIne
      hk := by norm_num
      y := yfun
      r0 := r0
      G2 := G2
      LG := LG
      A1 := A1
      A2 := A2
      LA := LA
      η := eta
      Y0 := Y0
      lmin := lmin
      lmax := lmax
      c1 := c1
      Kcoer := Kcoer
      hr0 := hr0
      hη := heta_pos
      hLG := hLGnn
      hLA := hLAnn
      hA1 := hA1nn
      hA2 := hA2nn
      hG2 := hG2nn
      hY0 := hY0_nn
      hlmin := hlminpos
      hlmax := hlmaxpos
      hc1 := hc1pos
      hKcoer := hKcoerpos
      haI := by
        intro i
        rw [aFam_zero_eq_zero_iff (Z := Z) (L := L) (M := M)]
        exact (mem_IF_iff (Z := Z) (M := M) i).symm
      ha_neg := by
        intro i hi
        exact hneg_inactive i hi
      hgC2 := hgC2_D
      hg2 := by
        intro s hs x hx
        exact hG2b s hs x hx
      hgLip := by
        intro s hs x hx z hz
        exact hLGb s hs x hx z hz
      haC2 := haC2_D
      ha1 := by
        intro i x hx
        exact hA1bd i x hx
      ha2 := by
        intro i x hx
        exact hA2bd i x hx
      haLip := by
        intro i x hx z hz
        exact hLAbd i x hx z hz
      hy := hy_bound
      hlam := by
        intro s hs i hi
        rw [hweight_eq s hs ⟨i, hi⟩]
        exact hlam_bounds s hs ⟨i, hi⟩
      hstat := by
        intro s hs v
        exact hstat_D s hs v
      hpos := by
        intro s hs v hv
        simpa [hFs_exp s hs] using hpos_D s hs v hv
      hcoerc := by
        intro s hs v
        simpa [hFs_exp s hs] using hcoerc_D s hs v }
  exact uniform_local_criterion D

end Sphere.Proofs.M528Work.M2Final
