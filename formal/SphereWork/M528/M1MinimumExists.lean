import SphereTasks.Part5
import SphereWork.M528.M1PenaltyCompact
import SphereWork.M528.M1CenterType

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter

namespace Sphere.Proofs
namespace M528Work
namespace MinimumExists
open Sphere Sphere.Tasks PenaltyCompact

/-- Global minimizers of the capped penalty exist eventually in the penalty
parameter, provided there is at least one feasible configuration and the
unpenalized energy is bounded below on the unit sphere product. -/
lemma eventually_exists_minimum_cappedPot {n : ℕ} {f : ℝ → ℝ} (hf : Continuous f)
    {M c : ℝ} (hc : 0 < c) (hM : M < 1) (W : Points n) (hW : Configuration W)
    (hw : MaxLe W M) (B : ℝ) (hB : ∀ X : Points n, (∀ i, ‖X i‖ = 1) → B ≤ Energy (dot f) X) :
    ∀ᶠ H in atTop, ∃ X : Points n, Minimum (dot (cappedPot f M c H)) X := by
  let K : Set (Points n) := {X | ∀ i, ‖X i‖ = 1}
  have hsphere : IsCompact {x : E | ‖x‖ = 1} := by
    simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : E) 1
  have hK : IsCompact K :=
    isCompact_pi_infinite (s := fun _ : Fin n => {x : E | ‖x‖ = 1}) (fun _ => hsphere)
  have ha : 0 < 1 - M := by linarith
  let L : ℝ := c * (1 - M) ^ 2 / 4
  have hL : 0 < L := by dsimp [L]; positivity
  let H0 : ℝ := max 1 ((Energy (dot f) W - B + c * countPairs n + 1) / L)
  have hH0 : 1 ≤ H0 := le_max_left _ _
  have hHle : (Energy (dot f) W - B + c * countPairs n + 1) / L ≤ H0 := le_max_right _ _
  filter_upwards [eventually_ge_atTop H0] with H hHge
  have hHpos : 0 < H := by linarith
  let F : Points n → ℝ := fun X => Energy (dot (cappedPot f M c H)) X
  have hcapcont : Continuous (cappedPot f M c H) := by
    unfold cappedPot
    exact hf.add (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))))
  have hFcont : Continuous F := contE hcapcont
  obtain ⟨X, hXK, hXmin⟩ := hK.exists_isMinOn ⟨W, hW.2⟩ hFcont.continuousOn
  have hXinj : Function.Injective X := by
    intro i j hij
    by_contra hne
    have hpair : ∃ a b : Fin n, a < b ∧ X a = X b := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨i, j, h, hij⟩
      · exact ⟨j, i, h, hij.symm⟩
    obtain ⟨a, b, hab, hXab⟩ := hpair
    have hlow : Real.exp (H * (1 - M)) ≤ expMass M H X := by
      have h := massLo (n := n) (M := M) (H := H) (X := X) hab
      rw [hXab, real_inner_self_eq_norm_sq, hXK b, one_pow] at h
      exact h
    have hexp : (H * (1 - M)) ^ 2 / 4 ≤ Real.exp (H * (1 - M)) :=
      exp_ge_sq_div_four (H * (1 - M)) (mul_pos hHpos ha).le
    have hFX : B + c / H * Real.exp (H * (1 - M)) ≤ F X := by
      have hE := hB X hXK
      have hcoef : 0 ≤ c / H := div_nonneg hc.le hHpos.le
      dsimp only [F]
      rw [capSum]
      calc B + c / H * Real.exp (H * (1 - M))
          ≤ Energy (dot f) X + c / H * Real.exp (H * (1 - M)) := by linarith
        _ ≤ Energy (dot f) X + c / H * expMass M H X := by
            gcongr
    have hFW : F W ≤ Energy (dot f) W + c / H * countPairs n := by
      have hcoef : 0 ≤ c / H := div_nonneg hc.le hHpos.le
      dsimp only [F]
      rw [capSum]
      gcongr
      exact massHi hw hHpos
    have hle : F X ≤ F W := hXmin hW.2
    have hHleH : (Energy (dot f) W - B + c * countPairs n + 1) / L ≤ H :=
      le_trans hHle hHge
    have hHL : Energy (dot f) W - B + c * countPairs n + 1 ≤ L * H := by
      have h1 := (div_le_iff₀ hL).mp hHleH
      rw [mul_comm] at h1
      linarith only [h1]
    have hH1 : 1 ≤ H := by linarith
    have hcpn : 0 ≤ countPairs n := by
      unfold countPairs
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by norm_num
    have hcp : c / H * countPairs n ≤ c * countPairs n := by
      have hdiv : c / H ≤ c := by
        rw [div_le_iff₀ hHpos]
        nlinarith [hc.le, hH1]
      exact mul_le_mul_of_nonneg_right hdiv hcpn
    have hcexp : L * H ≤ c / H * Real.exp (H * (1 - M)) := by
      have hcoef : 0 ≤ c / H := div_nonneg hc.le hHpos.le
      have := mul_le_mul_of_nonneg_left hexp hcoef
      have heq : c / H * ((H * (1 - M)) ^ 2 / 4) = L * H := by
        dsimp [L]
        field_simp [hHpos.ne']
      linarith
    have h1 : B + c / H * Real.exp (H * (1 - M)) ≤ Energy (dot f) W + c / H * countPairs n := by
      linarith only [hFX, hle, hFW]
    have h2 : Energy (dot f) W - B + 1 ≤
        c / H * Real.exp (H * (1 - M)) - c / H * countPairs n := by
      linarith only [hHL, hcexp, hcp]
    linarith only [h1, h2]
  refine ⟨X, ⟨⟨hXinj, hXK⟩, fun Y hY => ?_⟩⟩
  exact hXmin (fun i => hY.2 i)

/-- Explicit lower bound for the soft-exponential energy on seven points. -/
lemma softExp_energy_lower_bound {s : ℝ} (hs : 0 < s) (X : Points 7)
    (hX : ∀ i, ‖X i‖ = 1) : -(21 / s) ≤ Energy (dot (softExp s)) X := by
  have hle (i : Fin 7) (j : Fin 7) : -(1 / s) ≤ softExp s ⟪X i, X j⟫ := by
    unfold softExp
    rw [le_div_iff₀ hs]
    have h1 : -(1 / s) * s = -1 := by field_simp
    rw [h1]
    linarith [Real.exp_pos (s * ⟪X i, X j⟫)]
  have hcard : ∑ i : Fin 7, (Finset.univ.filter (fun j : Fin 7 => i < j)).card = 21 := by decide
  have hconst : (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
      (-(1 / s) : ℝ)) = -(21 / s) := by
    have hstep : (∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        (-(1 / s) : ℝ)) = ∑ i : Fin 7,
        ((Finset.univ.filter (fun j : Fin 7 => i < j)).card : ℝ) * (-(1 / s)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hstep, ← Finset.sum_mul]
    have hcardR : (∑ i : Fin 7, ((Finset.univ.filter (fun j : Fin 7 => i < j)).card : ℝ)) = 21 := by
      exact_mod_cast hcard
    rw [hcardR]
    ring
  rw [← hconst]
  unfold Energy dot
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j

/-- Eventual existence of a global minimum of `cappedPot (softExp s) M c H` on
seven points, for `codeM ≤ M < 1/4`. -/
lemma eventually_exists_minimum_cappedPot_softExp {s M c : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hMcode : codeM ≤ M) (hMquarter : M < 1 / 4) :
    ∀ᶠ H in atTop, ∃ X : Points 7, Minimum (dot (cappedPot (softExp s) M c H)) X := by
  have hM1 : M < 1 := by linarith
  have hconf : Configuration (Sphere.Proofs.M526Work.center M) := center_config hMcode hMquarter
  have hcap : MaxLe (Sphere.Proofs.M526Work.center M) M :=
    Sphere.Proofs.M526Work.center_cap hMcode hMquarter
  have hcont : Continuous (softExp s) := by unfold softExp; fun_prop
  exact eventually_exists_minimum_cappedPot hcont hc hM1
    (Sphere.Proofs.M526Work.center M) hconf hcap
    (-(21 / s)) (fun X hX => softExp_energy_lower_bound hs X hX)

end MinimumExists
end M528Work
end Sphere.Proofs
