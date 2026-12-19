import SphereWork.M528.D3.UniformBranch

/-!
# Uniform-in-exponent local branch type

Uniform family version of `local_branch_type_uniform`: for a compact set of
exponents `s ∈ K` and uniform ball-minimizer uniqueness / collision-freeness,
the neighborhoods and thresholds are uniform in `s`.
-/

noncomputable section
set_option maxHeartbeats 4000000
open scoped RealInnerProductSpace Topology
open Filter Finset

namespace Sphere.Proofs.M528Work.D3

open Sphere Sphere.Tasks
open Sphere.Proofs.M528Work.M3P

theorem local_branch_type_uniform_family
    (hM501 : M501)
    {M c : ℝ} (hM : M < 1) (hc : 0 < c)
    {Z : Points 7} (hZc : Configuration Z) (hZmax : MaxLe Z M) (hfull : FullRank Z)
    {L : Vec 11 →ₗ[ℝ] Points 7} (hinj : Function.Injective L)
    (hrange : Set.range L = {v | normalSlice Z v})
    {G : Set (E → E)} {Ls : List ℕ} (htype : HasType Z G Ls)
    {K : Set ℝ}
    {r : ℝ} (hr : 0 < r)
    (hfree : ∀ᶠ H in atTop, ∀ s ∈ K, ∀ Y ∈ KP,
      EH (softExp s) M c H Y ≤ EH (softExp s) M c H Z → Function.Injective Y)
    (hball : ∀ᶠ H in atTop, ∀ s ∈ K, ∃ x0 : Vec 11, ‖x0‖ ≤ r ∧
      minimizesBall (Fpen (softExp s) Z L M c H) r x0 ∧
      ∀ z, minimizesBall (Fpen (softExp s) Z L M c H) r z → z = x0) :
    ∃ rNear > 0, ∃ H0 : ℝ, ∀ H ≥ H0, ∀ s ∈ K, ∀ Y : Points 7,
      Minimum (dot (cappedPot (softExp s) M c H)) Y →
      (∃ (Q : O) (σ : Equiv.Perm (Fin 7)), ∀ i, ‖Z i - Q (Y (σ i))‖ < rNear) →
      HasType Y G Ls := by
  have hn : ∀ z, normalSlice Z (L z) := normal_of_range hrange
  obtain ⟨r501, δ501, hr501, -, h501, -⟩ := hM501 7 Z G Ls hZc hfull htype
  obtain ⟨Kanti, hKpos, hK⟩ := L.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hinj)
  set nL := ‖L.toContinuousLinearMap‖ with hnL
  set C : ℝ := (Kanti : ℝ) with hCdef
  have hCnn : 0 ≤ C := Kanti.2
  have hnLnn : 0 ≤ nL := norm_nonneg _
  have hC : ∀ x, ‖x‖ ≤ C * ‖L x‖ := fun x => hK.le_mul_norm (map_zero L) x
  have hLb : ∀ x, ‖L x‖ ≤ nL * ‖x‖ := fun x => L.toContinuousLinearMap.le_opNorm x
  set rs := min (min r (1 / (nL + 1))) (min (r / (C * nL + 1)) (r501 / (nL + 1)))
    with hrsdef
  have hrs : 0 < rs := by
    refine lt_min (lt_min hr (by positivity)) (lt_min (by positivity) ?_)
    positivity
  obtain ⟨δc, hδc, hchart⟩ := local_chart hZc hfull hinj hn hrs
  refine ⟨δc, hδc, ?_⟩
  have hev : ∀ᶠ H in atTop, (∀ s ∈ K, ∃ x0 : Vec 11, ‖x0‖ ≤ r ∧
      minimizesBall (Fpen (softExp s) Z L M c H) r x0 ∧
      ∀ z, minimizesBall (Fpen (softExp s) Z L M c H) r z → z = x0) ∧
      (∀ s ∈ K, ∀ Y ∈ KP, EH (softExp s) M c H Y ≤ EH (softExp s) M c H Z →
        Function.Injective Y) ∧ 0 < H :=
    hball.and (hfree.and (eventually_gt_atTop 0))
  obtain ⟨H0, hH0⟩ := eventually_atTop.mp hev
  refine ⟨max H0 1, ?_⟩
  intro H hH s hs Y hY ⟨Q, σ, hQ⟩
  have hHge : H ≥ H0 := le_of_max_le_left hH
  obtain ⟨hballH, hfreeH, hHpos⟩ := hH0 H hHge
  obtain ⟨x0, hx0r, hmin0, huniq0⟩ := hballH s hs
  have hfcont : Continuous (softExp s) := by
    unfold softExp
    fun_prop
  have hfree' : ∀ Y' ∈ KP, EH (softExp s) M c H Y' ≤ EH (softExp s) M c H Z →
      Function.Injective Y' := fun Y' hY' hle => hfreeH s hs Y' hY' hle
  have hYc : Configuration Y := hY.1
  let Ycopy : Points 7 := fun i => Q (Y (σ i))
  have hYcopy_c : Configuration Ycopy := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · exact σ.injective (hYc.1 (Q.injective hij))
    · simp only [Ycopy, LinearIsometryEquiv.norm_map]
      exact hYc.2 _
  have hYcopy_near : ∀ i, ‖Z i - Ycopy i‖ < δc := hQ
  have hdist : dist Z Ycopy < δc := (dist_pi_lt_iff hδc).mpr fun i => by
    rw [dist_eq_norm]; exact hYcopy_near i
  obtain ⟨R, z, hzr, hYz⟩ := hchart Ycopy hYcopy_c hdist
  have hYunit : Y ∈ KP ∧ ∀ Y' ∈ KP, EH (softExp s) M c H Y ≤ EH (softExp s) M c H Y' :=
    (min_of_free (f := softExp s) (M := M) (c := c) (H := H) hfcont hZc hfree').2 Y hY
  have hshape_copy : shape Ycopy = shape Y :=
    (shape_eq_iff _ _).mpr ⟨Q, σ, fun i => rfl⟩
  have hshape_chartz : shape Ycopy = shape (chartMap Z L z) :=
    (shape_eq_iff _ _).mpr ⟨R, Equiv.refl _, fun i => by simpa [chartMap] using hYz i⟩
  have hshape_z : shape Y = shape (chartMap Z L z) := hshape_copy.symm.trans hshape_chartz
  have hz_min : minimizesBall (Fpen (softExp s) Z L M c H) r z := by
    refine ⟨le_of_lt (lt_of_lt_of_le hzr ((min_le_left _ _).trans (min_le_left _ _))), ?_⟩
    intro z' hz'
    have h1' : EH (softExp s) M c H Y ≤ EH (softExp s) M c H (chartMap Z L z') :=
      hYunit.2 (chartMap Z L z') (chartMap_norm hZc.2 hn z')
    rw [Fpen_eq, Fpen_eq, ← EH_shape hshape_z]
    exact add_le_add h1' le_rfl
  have hzx : z = x0 := huniq0 z hz_min
  have hx0_small : ‖x0‖ < rs := by rwa [← hzx]
  have hx01 : ‖x0‖ < 1 / (nL + 1) :=
    lt_of_lt_of_le hx0_small ((min_le_left _ _).trans (min_le_right _ _))
  have hx0C : ‖x0‖ < r / (C * nL + 1) :=
    lt_of_lt_of_le hx0_small ((min_le_right _ _).trans (min_le_left _ _))
  have hx05 : ‖x0‖ < r501 / (nL + 1) :=
    lt_of_lt_of_le hx0_small ((min_le_right _ _).trans (min_le_right _ _))
  have hsmall : ∀ i, ‖L x0 i‖ < 1 := by
    intro i
    have h := hLb x0
    have hb : nL * ‖x0‖ < 1 := by
      rw [lt_div_iff₀ (by positivity)] at hx01
      nlinarith [norm_nonneg x0]
    exact lt_of_le_of_lt ((norm_le_pi_norm (L x0) i).trans h) hb
  have hCx0 : C * ‖L x0‖ ≤ r := by
    have h := hLb x0
    rw [lt_div_iff₀ (by positivity)] at hx0C
    have : C * ‖L x0‖ ≤ C * nL * ‖x0‖ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h hCnn
    nlinarith [norm_nonneg x0, mul_nonneg hCnn hnLnn]
  have hfix := fixed_of_unique hrange (F := Fpen (softExp s) Z L M c H)
    (fun x x' hs' => by rw [Fpen_eq, Fpen_eq, EH_shape hs']) hC hCx0 hmin0 huniq0
  have hLx0 : ‖L x0‖ < r501 := by
    have h := hLb x0
    rw [lt_div_iff₀ (by positivity)] at hx05
    nlinarith [norm_nonneg x0]
  have htypeX : HasType (chartMap Z L x0) G Ls := (h501 (L x0) hfix hLx0).2
  have hshape_final : shape Y = shape (chartMap Z L x0) := by
    rw [hshape_z, ← hzx]
  exact (Sphere.Proofs.M528Work.hasType_of_shape_eq hshape_final G Ls).mpr htypeX

end Sphere.Proofs.M528Work.D3
