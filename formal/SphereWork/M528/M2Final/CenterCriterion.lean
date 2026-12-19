import SphereWork.M528.M2Final.LocalDataBranch
import SphereWork.M528.M3Win.WindowCenterContact
import SphereWork.M528.M3Win.WindowKKTData
import SphereWork.M528.M3Win.WindowGeometry
import SphereWork.M528.M1CenterType

/-!
# Local criterion on the centre branch window
-/

noncomputable section
open scoped RealInnerProductSpace Topology BigOperators
open Filter Set

namespace Sphere.Proofs.M528Work.M2Final

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.M3P
open Sphere.Proofs.M528Work.D3
open Sphere.Work.M529
open Sphere.Proofs.M529Work.Geo
open Sphere.Proofs.M529Work.M3

set_option maxHeartbeats 4000000

lemma centerW_eq_zero_of_not_active'
    {δ s : ℝ} {Z : Points 7} (hX : Z = centerZ δ) (hδ : 0 < δ)
    (hM1 : codeM + δ < 1 / 4)
    (hactive : ∀ i j : Fin 7, i < j → (⟪centerZ δ i, centerZ δ j⟫ = codeM + δ ↔ (i, j) ∈ S9f))
    {p q : Fin 7} (h : ¬ (p < q ∧ ⟪Z p, Z q⟫ = codeM + δ)) :
    centerW s δ p q = 0 := by
  subst hX
  have hnotdisj : ¬ ((p = 0 ∧ q = 1) ∨ (p = 0 ∧ q = 3) ∨ (p = 0 ∧ q = 5) ∨
      (p = 1 ∧ q = 2) ∨ (p = 1 ∧ q = 6) ∨ (p = 2 ∧ q = 3) ∨
      (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 5) ∨ (p = 5 ∧ q = 6)) := by
    intro hd
    have hpq : p < q := by
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hmem : (p, q) ∈ S9f := by
      have hd' := hd
      simp only [S9f, S9list]
      fin_cases p <;> fin_cases q <;> simp_all
    exact h ⟨hpq, (hactive p q hpq).mpr hmem⟩
  dsimp [centerW]
  exact wCenter_eq_zero_of_not_active hnotdisj

/-- The canonical multiplier of the centre branch equals the explicit centre
contact weight `centerW`. -/
lemma lam_eq_centerW
    {δ s : ℝ} (hδ : 0 < δ) (hM1 : codeM + δ < 1 / 4) (hs0 : 0 < s)
    {L : Vec 11 →ₗ[ℝ] Points 7}
    (hZc : Configuration (centerZ δ)) (hfull : FullRank (centerZ δ))
    (hLrange : Set.range L = {v | normalSlice (centerZ δ) v})
    (hrow : M3P.RowFull (centerZ δ) (codeM + δ))
    (hactive : ∀ i j : Fin 7, i < j → (⟪centerZ δ i, centerZ δ j⟫ = codeM + δ ↔ (i, j) ∈ S9f))
    (hsurj : Function.Surjective (JI (centerZ δ) L (codeM + δ)))
    (i : IF (centerZ δ) (codeM + δ)) :
    lam hsurj s i = centerW s δ (M3P.pairIdx i.1).1 (M3P.pairIdx i.1).2 := by
  classical
  let Z := centerZ δ
  let M := codeM + δ
  let W := centerW s δ
  have hWz : ∀ p q : Fin 7, ¬ (p < q ∧ ⟪Z p, Z q⟫ = M) → W p q = 0 :=
    fun p q h => centerW_eq_zero_of_not_active' (Z := Z) (by rfl) hδ hM1 hactive h
  -- the centre first-order identity, reindexed on the active contacts
  have hfirst : ∀ x : Vec 11,
      ∑ i : IF Z M, W (M3P.pairIdx i.1).1 (M3P.pairIdx i.1).2 * JI Z L M x i =
        - fderiv ℝ (M4.gFam Z L s) 0 x := by
    intro x
    have htan : Tangent Z (L x) := (M3P.normal_of_range hLrange x).1
    have h1 := center_first_order hδ hM1 hs0 htan
    have h1' : firstVar (softExp s) Z (L x) +
        ∑ p : Fin 7, ∑ q ∈ Finset.univ.filter (fun q : Fin 7 => p < q),
          W p q * edgeD Z (L x) p q = 0 := by
      simpa [W, centerW, Z, M, centerZ, hδ.ne'] using h1
    rw [← M4.gFam_fderiv_zero (Z := Z) hZc.2 L hs0.ne'] at h1'
    have hsum : (∑ p : Fin 7, ∑ q ∈ Finset.univ.filter (fun q : Fin 7 => p < q),
        W p q * edgeD Z (L x) p q) =
        ∑ i : IF Z M, W (M3P.pairIdx i.1).1 (M3P.pairIdx i.1).2 * JI Z L M x i := by
      rw [sum_act_filter_eq_sum_IF (Z := Z) (M := M)
        (fun p q => W p q * edgeD Z (L x) p q)]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [JI_apply_edgeD hZc.2]
      · intro p q hpq hne
        rw [hWz p q (fun h => hne h.2), zero_mul]
    rw [hsum] at h1'
    linarith
  -- the multiplier equation for `lam`
  have hkill : ∀ x : Vec 11, JI Z L M x = 0 → fderiv ℝ (M4.gFam Z L s) 0 x = 0 := by
    intro x hx
    have h := hfirst x
    rw [hx] at h
    simp at h
    linarith
  have hlam : ∀ x : Vec 11,
      ∑ i : IF Z M, lam hsurj s i * JI Z L M x i =
        - fderiv ℝ (M4.gFam Z L s) 0 x := by
    intro x
    exact lam_spec (Z := Z) (L := L) (M := M) hsurj (hkill) x
  have hdiff : ∀ x : Vec 11,
      ∑ i : IF Z M, (lam hsurj s i - W (M3P.pairIdx i.1).1 (M3P.pairIdx i.1).2) *
        JI Z L M x i = 0 := by
    intro x
    have h1 := hlam x
    have h2 := hfirst x
    have hsub : (∑ i : IF Z M, lam hsurj s i * JI Z L M x i) -
        (∑ i : IF Z M, W (M3P.pairIdx i.1).1 (M3P.pairIdx i.1).2 * JI Z L M x i) = 0 := by
      linarith
    rw [← Finset.sum_sub_distrib] at hsub
    simpa [sub_mul] using hsub
  obtain ⟨x, hx⟩ := hsurj (Pi.single i 1)
  have h := hdiff x
  rw [Finset.sum_eq_single i] at h
  · have hxi : JI Z L M x i = 1 := by
      rw [hx]
      simp
    rw [hxi] at h
    simp at h
    exact sub_eq_zero.mp h
  · intro j _ hji
    have hxj : JI Z L M x j = 0 := by
      rw [hx]
      simp [Ne.symm hji]
    rw [hxj, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi


/-- The chart Hessian of the centre Lagrangian equals the geometric second
variation plus the centre contact pair form. -/
lemma center_hessAt_eq
    {δ s : ℝ} (hδ : 0 < δ) (hM1 : codeM + δ < 1 / 4) (hs0 : 0 < s)
    {L : Vec 11 →ₗ[ℝ] Points 7}
    (hZc : Configuration (centerZ δ)) (hfull : FullRank (centerZ δ))
    (hLrange : Set.range L = {v | normalSlice (centerZ δ) v})
    (hrow : M3P.RowFull (centerZ δ) (codeM + δ))
    (hactive : ∀ i j : Fin 7, i < j → (⟪centerZ δ i, centerZ δ j⟫ = codeM + δ ↔ (i, j) ∈ S9f))
    (hsurj : Function.Surjective (JI (centerZ δ) L (codeM + δ)))
    (v : Vec 11) :
    hessAt (fun x => M4.gFam (centerZ δ) L s x +
        ∑ i : IF (centerZ δ) (codeM + δ),
          lam hsurj s i * M4.aFam (centerZ δ) L (codeM + δ) i.1 x) 0 v =
      secondVar (softExp s) (centerZ δ) (L v) +
        ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
          centerW s δ i j * (2 * ⟪L v i, L v j⟫ -
            (codeM + δ) * (‖L v i‖ ^ 2 + ‖L v j‖ ^ 2)) := by
  classical
  let Z := centerZ δ
  let M := codeM + δ
  let W := centerW s δ
  have hWz : ∀ p q : Fin 7, ¬ (p < q ∧ ⟪Z p, Z q⟫ = M) → W p q = 0 :=
    fun p q h => centerW_eq_zero_of_not_active' (Z := Z) (by rfl) hδ hM1 hactive h
  have hlagr_fun : (fun x => M4.gFam Z L s x +
      ∑ i : IF Z M, lam hsurj s i * M4.aFam Z L M i.1 x) = M4.lagr Z L M s W := by
    funext x
    unfold M4.lagr
    congr 1
    rw [sum_act_filter_eq_sum_IF (Z := Z) (M := M)
      (fun p q => W p q *
        (if p < q then M4.aFam Z L M (M3P.pairIdx.symm (p, q)) x else 0))]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hi := (mem_IF_iff (Z := Z) (M := M) i.1).mp i.2
      have hpq : (M3P.pairIdx i.1).1 < (M3P.pairIdx i.1).2 := hi.1
      rw [if_pos hpq]
      dsimp [W]
      rw [← lam_eq_centerW hδ hM1 hs0 hZc hfull hLrange hrow hactive hsurj i]
      have hsym : M3P.pairIdx.symm (M3P.pairIdx i.1) = i.1 :=
        Equiv.symm_apply_apply M3P.pairIdx i.1
      rw [hsym]
    · intro p q hpq hne
      rw [if_pos hpq, hWz p q (fun h => hne h.2), zero_mul]
  rw [hlagr_fun]
  have hWz_upper : ∀ i j : Fin 7, ¬ i < j → W i j = 0 := by
    intro i j hij
    exact hWz i j (fun h => hij h.1)
  rw [M4.hessAt_lagr_zero hZc.2 L M hs0.ne' W hWz_upper v]
  have hpair := pairVar_centerW_eq_M (s := s) (δ := δ) (X := Z) rfl hδ hM1 (L v)
  unfold pairVar at hpair
  rw [hpair]



/-- Uniform ball-minimizer criterion on the centre window. -/
theorem center_ball_minimizer_window
    (hM521 : M521) (hM523 : M523) (hM524 : M524) {c : ℝ} (hc : 0 < c)
    (hposcenter : 0 < sevenK + (sevenRho0 hM523 hM524 - 1) * sevenAs) :
    ∃ δ0 > 0, ∀ δ, 0 < δ → δ < δ0 →
      ∀ L : Vec 11 →ₗ[ℝ] Points 7,
        Function.Injective L →
        Set.range L = {v | normalSlice (Sphere.Proofs.M526Work.center (codeM + δ)) v} →
        ∃ r > 0, ∃ h0 > 0,
          ∀ s ∈ Set.Icc (sevenThreshold + (sevenRho0 hM523 hM524 - 1) * δ)
              (sevenThreshold + (sevenRho0 hM523 hM524 + 1) * δ),
            ∀ h ∈ Set.Ioo (0 : ℝ) h0,
              ∃ x0 : Vec 11, ‖x0‖ ≤ r ∧
                minimizesBall (Fpen (softExp s) (Sphere.Proofs.M526Work.center (codeM + δ))
                  L (codeM + δ) c (1 / h)) r x0 ∧
                (∀ z : Vec 11,
                  minimizesBall (Fpen (softExp s) (Sphere.Proofs.M526Work.center (codeM + δ))
                    L (codeM + δ) c (1 / h)) r z → z = x0) := by
  classical
  let ρ0 := sevenRho0 hM523 hM524
  let ρL := ρ0 - 1
  let ρU := ρ0 + 1
  have hs7pos : 0 < sevenThreshold := sevenThreshold_pos hM523
  have hposcenter' : 0 < sevenK + ρL * sevenAs := by simpa [ρL, ρ0] using hposcenter
  obtain ⟨δpc, hδpcpos, hpcall⟩ :=
    Sphere.Proofs.M528Work.M3Win.positiveContact7_center_window
      (hM521 := hM521) (hM523 := hM523) (ρL := ρL) (ρU := ρU) hposcenter'
  obtain ⟨δrow, hδrowpos, hrowall⟩ :=
    Sphere.Proofs.M528Work.M3Win.eventually_nhdsGT_iff_exists.mp centerZ_RowFull
  obtain ⟨δact, hδactpos, hactall⟩ :=
    Sphere.Proofs.M528Work.M3Win.eventually_nhdsGT_iff_exists.mp centerZ_active_eventually
  obtain ⟨δsec, hδsecpos, c0, hc0pos, hsec⟩ :=
    Sphere.Proofs.M528Work.M3Win.center_secondVar_lower_window (hM521 := hM521) (hM523 := hM523)
      (ρL := ρL) (ρU := ρU) hposcenter'
  let Rρ : ℝ := |ρL| + |ρU| + 1
  have hRρpos : 0 < Rρ := by dsimp [Rρ]; positivity
  let δth : ℝ := sevenThreshold / (2 * Rρ)
  have hδthpos : 0 < δth := div_pos hs7pos (by positivity)
  let δ0 : ℝ := min (min (min (min δpc δrow) (min δact δsec)) δth) (1 / 4 - codeM)
  have hδ0pos : 0 < δ0 := by
    dsimp [δ0]
    have hq : 0 < 1 / 4 - codeM := by
      linarith [Sphere.Proofs.M526Work.codeM_quarter]
    exact lt_min (lt_min (lt_min (lt_min hδpcpos hδrowpos) (lt_min hδactpos hδsecpos)) hδthpos) hq
  refine ⟨δ0, hδ0pos, ?_⟩
  intro δ hδpos hδlt L hLinj hLrange
  have hpack := hδlt
  simp only [δ0, lt_min_iff] at hpack
  rcases hpack with ⟨⟨⟨⟨hδpc, hδrow⟩, ⟨hδact, hδsec⟩⟩, hδth⟩, hδq⟩
  have hM0 : 0 < codeM + δ := by linarith [Sphere.Proofs.M526Work.codeM_pos]
  have hM1 : codeM + δ < 1 / 4 := by linarith
  have hMlt : codeM + δ < 1 := by linarith
  let Z : Points 7 := centerZ δ
  let M : ℝ := codeM + δ
  have hZeq : Z = Sphere.Proofs.M526Work.center M := by rfl
  have hZc : Configuration Z := by
    rw [hZeq]; exact Sphere.Proofs.M528Work.center_config (le_add_of_nonneg_right hδpos.le) hM1
  have hZmax : MaxLe Z M := by
    rw [hZeq]; exact Sphere.Proofs.M526Work.center_cap (le_add_of_nonneg_right hδpos.le) hM1
  have hfull : FullRank Z := by
    have h := Sphere.Proofs.M528Work.M3P.fullRank_center (m := codeM + δ) hM0 (by linarith)
    simpa [Z, centerZ, Sphere.Proofs.M526Work.center] using h
  have hrow : M3P.RowFull Z M := hrowall δ hδpos hδrow
  have hactive : ∀ i j : Fin 7, i < j → (⟪Z i, Z j⟫ = M ↔ (i, j) ∈ S9f) := by
    intro i j hij
    simpa [Z, M] using hactall δ hδpos hδact i j hij
  have hLrange' : Set.range L = {v | normalSlice Z v} := by
    simpa [Z, centerZ, Sphere.Proofs.M526Work.center] using hLrange
  have hsurj : Function.Surjective (JI Z L M) :=
    JI_surjective hZc hfull hLrange' hrow
  -- window is positive and ordered
  have hs1pos : 0 < sevenThreshold + ρL * δ := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < 2 * Rρ)).mp hδth
    have hρL : |ρL| ≤ Rρ := by dsimp [Rρ]; linarith [abs_nonneg ρU]
    have hprod : |ρL| * δ ≤ Rρ * δ := mul_le_mul_of_nonneg_right hρL hδpos.le
    have hlt2 : 2 * (|ρL| * δ) < sevenThreshold := by nlinarith [hprod, hlt]
    have hneg : -(|ρL| * δ) ≤ ρL * δ := by
      calc -(|ρL| * δ) = -|ρL| * δ := by ring
        _ ≤ ρL * δ := mul_le_mul_of_nonneg_right (neg_abs_le ρL) hδpos.le
    linarith
  have hs12 : sevenThreshold + ρL * δ ≤ sevenThreshold + ρU * δ := by
    have hρ : ρL ≤ ρU := by dsimp [ρL, ρU]; linarith
    nlinarith [mul_le_mul_of_nonneg_right hρ hδpos.le]
  have hs2pos : 0 < sevenThreshold + ρU * δ := lt_of_lt_of_le hs1pos hs12
  -- contact hypothesis on the window
  have hpc : ∀ s ∈ Set.Icc (sevenThreshold + ρL * δ) (sevenThreshold + ρU * δ),
      M3P.positiveContact7 Z M (softExp s) := by
    intro s hs
    let ρ : ℝ := (s - sevenThreshold) / δ
    have hs_eq : s = sevenThreshold + ρ * δ := by
      dsimp [ρ]; field_simp [hδpos.ne']; ring
    have hρmem : ρ ∈ Set.Icc ρL ρU := by
      dsimp [ρ] at hs ⊢
      constructor
      · rw [le_div_iff₀ hδpos]; linarith [hs.1]
      · rw [div_le_iff₀ hδpos]; linarith [hs.2]
    have h := hpcall δ hδpos hδpc ρ hρmem
    simpa [Z, M, Sphere.Proofs.M526Work.center, centerZ, hs_eq] using h
  -- the kernel Hessian lower bound
  have hpos : ∃ c1 > 0, ∀ s ∈ Set.Icc (sevenThreshold + ρL * δ) (sevenThreshold + ρU * δ),
      ∀ v : Vec 11,
        (∀ i ∈ IF Z M, fderiv ℝ (M4.aFam Z L M i) 0 v = 0) →
          c1 * ‖v‖ ^ 2 ≤
            hessAt (fun x => M4.gFam Z L s x +
              ∑ i : IF Z M, lam hsurj s i * M4.aFam Z L M i.1 x) 0 v := by
    obtain ⟨K, hKpos, hK⟩ := L.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hLinj)
    let KL : ℝ := (K : ℝ)
    have hKLpos : 0 < KL := by exact_mod_cast hKpos
    have hKle : ∀ v : Vec 11, ‖v‖ ≤ KL * ‖L v‖ := by
      intro v
      have h := hK.le_mul_norm (map_zero L) v
      simpa [KL] using h
    refine ⟨c0 * δ / KL ^ 2, by positivity, fun s hs v hv => ?_⟩
    let ρ : ℝ := (s - sevenThreshold) / δ
    have hs_eq : s = sevenThreshold + ρ * δ := by
      dsimp [ρ]; field_simp [hδpos.ne']; ring
    have hρmem : ρ ∈ Set.Icc ρL ρU := by
      dsimp [ρ] at hs ⊢
      constructor
      · rw [le_div_iff₀ hδpos]; linarith [hs.1]
      · rw [div_le_iff₀ hδpos]; linarith [hs.2]
    have hs0 : 0 < s := lt_of_lt_of_le hs1pos (by simpa [hs_eq] using hs.1)
    -- active edge derivatives of `L v`
    have hactv : ∀ i j : Fin 7, i < j → ⟪Z i, Z j⟫ = M → edgeD Z (L v) i j = 0 := by
      intro i j hij heq
      let idx : Fin 49 := M3P.pairIdx.symm (i, j)
      have hidx : idx ∈ IF Z M := by
        rw [mem_IF_iff]
        refine ⟨?_, ?_⟩
        · simpa [idx] using hij
        · simpa [idx] using heq
      have h0 := hv idx hidx
      have hpair : M3P.pairIdx idx = (i, j) := Equiv.apply_symm_apply M3P.pairIdx (i, j)
      have hfd := M4.aFam_fderiv_zero hZc.2 L M idx (by simpa [hpair] using hij) v
      rw [h0] at hfd
      simpa [hpair] using hfd.symm
    have hsecv := hsec δ hδpos hδsec ρ hρmem (L v)
      (M3P.normal_of_range hLrange' v).1 (M3P.normal_of_range hLrange' v) hactv
    have hsecv' : c0 * δ * ‖L v‖ ^ 2 ≤
        secondVar (softExp s) Z (L v) +
          ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
            centerW s δ i j * (2 * ⟪L v i, L v j⟫ -
              M * (‖L v i‖ ^ 2 + ‖L v j‖ ^ 2)) := by
      have h := hsecv
      -- rewrite s = sevenThreshold + ρδ and centerZ δ = Z
      simpa [hs_eq, Z, M, centerZ] using h
    have hhess := center_hessAt_eq hδpos hM1 hs0 hZc hfull hLrange' hrow hactive hsurj v
    rw [hhess]
    have hnormv := hKle v
    have hsq : ‖v‖ ^ 2 ≤ KL ^ 2 * ‖L v‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg v) hnormv 2
      nlinarith
    calc c0 * δ / KL ^ 2 * ‖v‖ ^ 2
        ≤ c0 * δ / KL ^ 2 * (KL ^ 2 * ‖L v‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_left hsq
          positivity
      _ = c0 * δ * ‖L v‖ ^ 2 := by
          field_simp [hKLpos.ne']
      _ ≤ _ := hsecv'
  -- apply the abstract criterion
  obtain ⟨r, hrpos, h0pos, hh0pos, hcrit⟩ :=
    uniform_ball_minimizer_rowfull (Z := Z) (L := L) (M := M) (c := c)
      hZc hZmax hfull hLinj hLrange' hrow hsurj hMlt hc
      hs1pos hs12 (by
        refine ⟨M3P.pairIdx.symm (0, 1), ?_⟩
        rw [mem_IF_iff]
        refine ⟨by simp, ?_⟩
        have hmem : ((0, 1) : Fin 7 × Fin 7) ∈ S9f := by decide
        have hinnerZ : ⟪Z 0, Z 1⟫ = M := (hactive 0 1 (by decide)).mpr hmem
        simpa using hinnerZ)
      hpc hpos
  refine ⟨r, hrpos, h0pos, hh0pos, ?_⟩
  intro s hs h hh
  obtain ⟨x0, hx0r, hmin, huniq⟩ := hcrit s hs h hh
  refine ⟨x0, hx0r, ?_, ?_⟩
  · have hmin' : minimizesBall (highPenalty (M4.gFam (Sphere.Proofs.M526Work.center (codeM + δ)) L s)
        (M4.aFam (Sphere.Proofs.M526Work.center (codeM + δ)) L (codeM + δ)) c (1 / h)) r x0 := by
      simpa [Z, M, hZeq] using hmin
    have hF : M3P.Fpen (softExp s) (Sphere.Proofs.M526Work.center (codeM + δ)) L (codeM + δ) c (1 / h) =
        highPenalty (M4.gFam (Sphere.Proofs.M526Work.center (codeM + δ)) L s)
          (M4.aFam (Sphere.Proofs.M526Work.center (codeM + δ)) L (codeM + δ)) c (1 / h) := rfl
    rw [hF]
    exact hmin'
  · intro z hz
    have hF : M3P.Fpen (softExp s) (Sphere.Proofs.M526Work.center (codeM + δ)) L (codeM + δ) c (1 / h) =
        highPenalty (M4.gFam (Sphere.Proofs.M526Work.center (codeM + δ)) L s)
          (M4.aFam (Sphere.Proofs.M526Work.center (codeM + δ)) L (codeM + δ)) c (1 / h) := rfl
    rw [hF] at hz
    exact huniq z hz

end Sphere.Proofs.M528Work.M2Final
