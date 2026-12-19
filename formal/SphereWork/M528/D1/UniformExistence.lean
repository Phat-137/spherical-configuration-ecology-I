import SphereWork.M528.D1.UniformPenalty

/-!
# Uniform existence of capped minimizers in the exponent

For `s` in a compact interval of positive exponents, global minimizers of
`cappedPot (softExp s) m c H` exist for all sufficiently large `H`, with a
common threshold.
-/

set_option maxHeartbeats 1000000

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Topology

namespace Sphere.Proofs.M528Work.D1

open Sphere Sphere.Tasks Sphere.Proofs.M528Work.PenaltyCompact


/-- A uniform negative lower bound for `softExp s` over a compact interval of exponents. -/
lemma softExp_energy_lower_bound_uniform {s1 s2 : ℝ} (hs1 : 0 < s1) :
    ∀ s ∈ Set.Icc s1 s2, ∀ X : Points 7, (∀ i, ‖X i‖ = 1) →
      -(21 / s1) ≤ Energy (dot (softExp s)) X := by
  intro s hs X hX
  have hs0 : 0 < s := lt_of_lt_of_le hs1 hs.1
  refine le_trans ?_ (MinimumExists.softExp_energy_lower_bound hs0 X hX)
  have hle : (21 : ℝ) / s ≤ 21 / s1 :=
    div_le_div_of_nonneg_left (by norm_num) hs1 hs.1
  linarith

/-- A uniform upper bound for the energy at a fixed configuration. -/
lemma softExp_energy_upper_bound_uniform {s1 s2 : ℝ} (hs1 : 0 < s1) (hs12 : s1 ≤ s2)
    (W : Points 7) (hW : ∀ i, ‖W i‖ = 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ s ∈ Set.Icc s1 s2,
      Energy (dot (softExp s)) W ≤ B := by
  refine ⟨(Real.exp s2 + 1) / s1 * 21, by positivity, ?_⟩
  intro s hs
  have hs0 : 0 < s := lt_of_lt_of_le hs1 hs.1
  have hbound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |softExp s t| ≤ (Real.exp s2 + 1) / s1 := by
    intro t ht
    have h1 : |Real.exp (s * t) - 1| ≤ Real.exp s2 + 1 := by
      rw [abs_le]
      constructor
      · have hpos1 := Real.exp_pos (s * t)
        have hpos2 := Real.exp_pos s2
        linarith
      · have hle : Real.exp (s * t) ≤ Real.exp s2 := by
          apply Real.exp_le_exp.mpr
          have hts : |s * t| ≤ s2 := by
            rw [abs_mul, abs_of_pos hs0]
            have ht' : |t| ≤ 1 := by rw [abs_le]; exact ⟨ht.1, ht.2⟩
            obtain ⟨ht1, ht2⟩ := abs_le.mp ht'
            have hsle : s ≤ s2 := hs.2
            nlinarith [hs0, ht1, ht2, hsle]
          exact (le_abs_self _).trans hts
        linarith
    rw [softExp, abs_div, abs_of_pos hs0]
    calc |Real.exp (s * t) - 1| / s ≤ (Real.exp s2 + 1) / s :=
          div_le_div_of_nonneg_right h1 hs0.le
      _ ≤ (Real.exp s2 + 1) / s1 :=
          div_le_div_of_nonneg_left (by positivity) hs1 hs.1
  have hterm : ∀ i : Fin 7, ∀ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
      softExp s ⟪W i, W j⟫ ≤ (Real.exp s2 + 1) / s1 := by
    intro i j hj
    have ht : ⟪W i, W j⟫ ∈ Set.Icc (-1 : ℝ) 1 := by
      have h := abs_real_inner_le_norm (W i) (W j)
      rw [hW i, hW j, mul_one] at h
      exact abs_le.mp h
    have hb := hbound _ ht
    linarith [abs_le.mp hb]
  calc Energy (dot (softExp s)) W
      = ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
          softExp s ⟪W i, W j⟫ := rfl
    _ ≤ ∑ _i : Fin 7, ∑ _j ∈ Finset.univ.filter (fun j : Fin 7 => _i < j),
          (Real.exp s2 + 1) / s1 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hterm i j hj
    _ = 21 * ((Real.exp s2 + 1) / s1) := by
        have hcard : ∑ i : Fin 7, ((Finset.univ.filter (fun j : Fin 7 => i < j)).card : ℝ) = 21 := by
          have hc : ∑ i : Fin 7, (Finset.univ.filter (fun j : Fin 7 => i < j)).card = 21 := by decide
          exact_mod_cast hc
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [← Finset.sum_mul, hcard]
    _ = (Real.exp s2 + 1) / s1 * 21 := by ring

lemma uniform_eventually_exists_minimum_softExp {s1 s2 : ℝ} (hs1 : 0 < s1) (hs12 : s1 ≤ s2)
    {m c : ℝ} (hc : 0 < c) (hm_code : codeM ≤ m) (hm_quarter : m < 1 / 4) :
    ∀ᶠ H in atTop, ∀ s ∈ Set.Icc s1 s2,
      ∃ X : Points 7, Minimum (dot (cappedPot (softExp s) m c H)) X := by
  let W : Points 7 := Sphere.Proofs.M526Work.center m
  have hWconf : Configuration W := center_config hm_code hm_quarter
  have hWcap : MaxLe W m := Sphere.Proofs.M526Work.center_cap hm_code hm_quarter
  obtain ⟨BW, hBWpos, hBW⟩ := softExp_energy_upper_bound_uniform hs1 hs12 W hWconf.2
  let B0 : ℝ := -(21 / s1)
  let L : ℝ := c * (1 - m) ^ 2 / 4
  have hm_lt : m < 1 := by linarith [hm_quarter]
  have hL : 0 < L := by
    dsimp [L]
    have : 0 < 1 - m := by linarith
    positivity
  let H0 : ℝ := max 1 ((BW - B0 + c * countPairs 7 + 1) / L)
  have hH0 : 1 ≤ H0 := le_max_left _ _
  have hHle : (BW - B0 + c * countPairs 7 + 1) / L ≤ H0 := le_max_right _ _
  filter_upwards [eventually_ge_atTop H0] with H hHge s hs
  have hs0 : 0 < s := lt_of_lt_of_le hs1 hs.1
  let K : Set (Points 7) := {X | ∀ i, ‖X i‖ = 1}
  have hsphere : IsCompact {x : E | ‖x‖ = 1} := by
    simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : E) 1
  have hK : IsCompact K :=
    isCompact_pi_infinite (s := fun _ : Fin 7 => {x : E | ‖x‖ = 1}) (fun _ => hsphere)
  have ha : 0 < 1 - m := by linarith
  have hHpos : 0 < H := by linarith
  let F : Points 7 → ℝ := fun X => Energy (dot (cappedPot (softExp s) m c H)) X
  have hcapcont : Continuous (cappedPot (softExp s) m c H) := by
    unfold cappedPot softExp
    fun_prop
  have hFcont : Continuous F := contE hcapcont
  obtain ⟨X, hXK, hXmin⟩ := hK.exists_isMinOn ⟨W, hWconf.2⟩ hFcont.continuousOn
  have hXinj : Function.Injective X := by
    intro i j hij
    by_contra hne
    have hpair : ∃ a b : Fin 7, a < b ∧ X a = X b := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨i, j, h, hij⟩
      · exact ⟨j, i, h, hij.symm⟩
    obtain ⟨a, b, hab, hXab⟩ := hpair
    have hlow : Real.exp (H * (1 - m)) ≤ expMass m H X := by
      have h := massLo (n := 7) (M := m) (H := H) (X := X) hab
      rw [hXab, real_inner_self_eq_norm_sq, hXK b, one_pow] at h
      exact h
    have hexp : (H * (1 - m)) ^ 2 / 4 ≤ Real.exp (H * (1 - m)) :=
      exp_ge_sq_div_four (H * (1 - m)) (mul_pos hHpos ha).le
    have hB : B0 ≤ Energy (dot (softExp s)) X :=
      softExp_energy_lower_bound_uniform hs1 s hs X hXK
    have hFX : B0 + c / H * Real.exp (H * (1 - m)) ≤ F X := by
      have hcoef : 0 ≤ c / H := div_nonneg hc.le hHpos.le
      dsimp only [F]
      rw [capSum]
      calc B0 + c / H * Real.exp (H * (1 - m))
          ≤ Energy (dot (softExp s)) X + c / H * Real.exp (H * (1 - m)) := by linarith
        _ ≤ Energy (dot (softExp s)) X + c / H * expMass m H X := by
            gcongr
    have hFW : F W ≤ Energy (dot (softExp s)) W + c / H * countPairs 7 := by
      have hcoef : 0 ≤ c / H := div_nonneg hc.le hHpos.le
      dsimp only [F]
      rw [capSum]
      gcongr
      exact massHi (n := 7) (M := m) (H := H) (X := W) hWcap hHpos
    have hle : F X ≤ F W := hXmin hWconf.2
    have hHleH : (BW - B0 + c * countPairs 7 + 1) / L ≤ H := le_trans hHle hHge
    have hHL : BW - B0 + c * countPairs 7 + 1 ≤ L * H := by
      have h1 := (div_le_iff₀ hL).mp hHleH
      rw [mul_comm] at h1
      linarith only [h1]
    have hcpn : 0 ≤ countPairs 7 := by
      unfold countPairs
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by norm_num
    have hcp : c / H * countPairs 7 ≤ c * countPairs 7 := by
      have hdiv : c / H ≤ c := by
        rw [div_le_iff₀ hHpos]
        nlinarith [hc.le, hH0]
      exact mul_le_mul_of_nonneg_right hdiv hcpn
    have hcexp : L * H ≤ c / H * Real.exp (H * (1 - m)) := by
      have hcoef : 0 ≤ c / H := div_nonneg hc.le hHpos.le
      have := mul_le_mul_of_nonneg_left hexp hcoef
      have heq : c / H * ((H * (1 - m)) ^ 2 / 4) = L * H := by
        dsimp [L]
        field_simp [hHpos.ne']
      linarith
    have hEW : Energy (dot (softExp s)) W ≤ BW := hBW s hs
    have h1 : B0 + c / H * Real.exp (H * (1 - m)) ≤ BW + c / H * countPairs 7 := by
      linarith only [hFX, hle, hFW, hEW]
    have h2 : BW - B0 + 1 ≤
        c / H * Real.exp (H * (1 - m)) - c / H * countPairs 7 := by
      linarith only [hHL, hcexp, hcp]
    linarith only [h1, h2]
  refine ⟨X, ⟨⟨hXinj, hXK⟩, fun Y hY => ?_⟩⟩
  exact hXmin (fun i => hY.2 i)

end Sphere.Proofs.M528Work.D1
