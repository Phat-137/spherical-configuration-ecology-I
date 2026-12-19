import SphereWork.M528.D1.Connectedness

/-!
# Bridge between global minima over configurations and minima over unit tuples

For a compact exponent interval and large penalty parameter, minimizers of the
capped energy are collision-free, so minimizers over configurations coincide
with minimizers over all unit seven-tuples.
-/

set_option maxHeartbeats 1200000

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Topology

namespace Sphere.Proofs.M528Work.D1

open Sphere Sphere.Tasks
open Sphere.Proofs.M528Work.PenaltyCompact

lemma expMass7_nonneg' {M H : ℝ} (X : Points 7) : 0 ≤ expMass M H X := by
  unfold expMass
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (Real.exp_pos _).le

lemma collision_free_uniform {s1 s2 : ℝ} (hs1 : 0 < s1) (hs12 : s1 ≤ s2)
    {m c : ℝ} (hc : 0 < c) (hm_code : codeM ≤ m) (hm_quarter : m < 1 / 4) :
    ∃ H0 : ℝ, 0 ≤ H0 ∧ ∀ H ≥ H0, ∀ s ∈ Set.Icc s1 s2, ∀ Y : Points 7,
      Y ∈ unitTuples7 → ¬ Function.Injective Y →
        Fcap m c H s Y > Fcap m c H s (Sphere.Proofs.M526Work.center m) := by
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
  have hH0nn : 0 ≤ H0 := le_trans zero_le_one (le_max_left _ _)
  refine ⟨H0, hH0nn, ?_⟩
  intro H hHge s hs Y hYK hYninj
  have hs0 : 0 < s := lt_of_lt_of_le hs1 hs.1
  have ha : 0 < 1 - m := by linarith
  have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hHge)
  have hpair : ∃ p q : Fin 7, p < q ∧ Y p = Y q := by
    simp only [Function.Injective, not_forall] at hYninj
    obtain ⟨a, b, h1, h2⟩ := hYninj
    rcases lt_or_gt_of_ne h2 with h | h
    · exact ⟨a, b, h, h1⟩
    · exact ⟨b, a, h, h1.symm⟩
  obtain ⟨p, q, hpq, hYpq⟩ := hpair
  have hlow : Real.exp (H * (1 - m)) ≤ expMass m H Y := by
    have h := massLo (n := 7) (M := m) (H := H) (X := Y) hpq
    rw [hYpq, real_inner_self_eq_norm_sq, hYK q, one_pow] at h
    exact h
  have hexp : (H * (1 - m)) ^ 2 / 4 ≤ Real.exp (H * (1 - m)) :=
    exp_ge_sq_div_four (H * (1 - m)) (mul_pos hHpos ha).le
  have hFYW : Fcap m c H s Y ≥ B0 + L * H := by
    have hB : B0 ≤ Energy (dot (softExp s)) Y :=
      softExp_energy_lower_bound_uniform hs1 s hs Y hYK
    have hcoef : 0 ≤ c / H := div_nonneg hc.le hHpos.le
    have h1 : c / H * Real.exp (H * (1 - m)) ≤ c / H * expMass m H Y :=
      mul_le_mul_of_nonneg_left hlow hcoef
    have h2 : c / H * ((H * (1 - m)) ^ 2 / 4) ≤ c / H * Real.exp (H * (1 - m)) :=
      mul_le_mul_of_nonneg_left hexp hcoef
    have heq : c / H * ((H * (1 - m)) ^ 2 / 4) = L * H := by
      dsimp [L]
      field_simp [hHpos.ne']
    dsimp [Fcap]
    rw [capSum]
    linarith
  have hFW : Fcap m c H s W ≤ BW + c / H * countPairs 7 := by
    have hEW : Energy (dot (softExp s)) W ≤ BW := hBW s hs
    have hcoef : 0 ≤ c / H := div_nonneg hc.le hHpos.le
    have hHi := massHi (n := 7) (M := m) (H := H) (X := W) hWcap hHpos
    have h8 := mul_le_mul_of_nonneg_left hHi hcoef
    dsimp [Fcap]
    rw [capSum]
    linarith
  have hHleH : (BW - B0 + c * countPairs 7 + 1) / L ≤ H := le_trans (le_max_right _ _) hHge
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
      have hH1 : (1 : ℝ) ≤ H := le_trans (le_max_left _ _) hHge
      nlinarith [hc.le, hH1]
    exact mul_le_mul_of_nonneg_right hdiv hcpn
  linarith only [hFYW, hFW, hHL, hcp]

lemma min_iff_kmin_uniform {s1 s2 : ℝ} (hs1 : 0 < s1) (hs12 : s1 ≤ s2)
    {m c : ℝ} (hc : 0 < c) (hm_code : codeM ≤ m) (hm_quarter : m < 1 / 4) :
    ∀ᶠ H in atTop, ∀ s ∈ Set.Icc s1 s2, ∀ X : Points 7,
      Minimum (dot (cappedPot (softExp s) m c H)) X ↔
        X ∈ unitTuples7 ∧
          ∀ Y ∈ unitTuples7, Fcap m c H s X ≤ Fcap m c H s Y := by
  obtain ⟨H0, -, hfree⟩ := collision_free_uniform hs1 hs12 hc hm_code hm_quarter
  let W : Points 7 := Sphere.Proofs.M526Work.center m
  have hWconf : Configuration W := center_config hm_code hm_quarter
  have hWmem : W ∈ unitTuples7 := hWconf.2
  have hfreeW : ∀ H ≥ H0, ∀ s ∈ Set.Icc s1 s2, ∀ Y : Points 7,
      Y ∈ unitTuples7 → ¬ Function.Injective Y → Fcap m c H s W < Fcap m c H s Y := by
    intro H hH s hs Y hY hni
    exact hfree H hH s hs Y hY hni
  filter_upwards [eventually_ge_atTop H0] with H hHge s hs X
  constructor
  · intro hX
    refine ⟨hX.1.2, fun Y hY => ?_⟩
    by_cases hinj : Function.Injective Y
    · exact hX.2 Y ⟨hinj, hY⟩
    · have hgt := hfreeW H hHge s hs Y hY hinj
      have hXleW : Fcap m c H s X ≤ Fcap m c H s W := hX.2 W hWconf
      exact le_trans hXleW (le_of_lt hgt)
  · rintro ⟨hXK, hXmin⟩
    have hXleW : Fcap m c H s X ≤ Fcap m c H s W := hXmin W hWmem
    have hXinj : Function.Injective X := by
      intro i j hij
      by_contra hne
      have hninj : ¬ Function.Injective X := fun h => hne (h hij)
      have hgt := hfreeW H hHge s hs X hXK hninj
      exact not_lt_of_ge hXleW hgt
    refine ⟨⟨hXinj, hXK⟩, fun Y hY => ?_⟩
    by_cases hinj : Function.Injective Y
    · exact hXmin Y hY.2
    · have hgt := hfreeW H hHge s hs Y hY.2 hinj
      exact le_trans hXleW (le_of_lt hgt)

end Sphere.Proofs.M528Work.D1
