import SphereWork.M528.D3.Helpers
import Mathlib.LinearAlgebra.Projection

/-!
# Quadratic coercivity on `ker J`

Finite-dimensional matrix fact used in the exponential-penalty local criterion:
if a continuous bilinear form `A` is positive definite on `ker J`, then
`½ A + K ‖J·‖²` is positive definite for some `K`.
-/

noncomputable section
open scoped BigOperators Topology
open Filter Set

namespace Sphere.Proofs.M528Work.D3
open Sphere Sphere.Tasks

private lemma scalar_coerc {c ca a b : ℝ} (hc : 0 < c) (hca : 0 ≤ ca)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    c * a ^ 2 - 2 * ca * a * b - ca * b ^ 2 ≥
      (c / 4) * (2 * a ^ 2 + 2 * b ^ 2) - (c / 2 + (2 * ca ^ 2 / c + ca)) * b ^ 2 := by
  have hsq : 0 ≤ (a - (2 * ca / c) * b) ^ 2 := sq_nonneg _
  have hcne : c ≠ 0 := hc.ne'
  field_simp [hcne] at hsq ⊢
  nlinarith [hsq]

/-- Explicit-constant version: with a complement `W` of `ker J`, an
antilipschitz bound `K0` for `J|W`, and a bilinear bound `CA` for `A`, the
coercivity constant is `((c1/2 + (2 CA²/c1 + CA)) K0²)`. -/
lemma quadratic_coercivity_explicit {d k : ℕ}
    (A : Vec d →L[ℝ] (Vec d →L[ℝ] ℝ))
    (J : Vec d →ₗ[ℝ] (Fin k → ℝ))
    (W : Submodule ℝ (Vec d)) (hcompl : IsCompl (LinearMap.ker J) W)
    {c1 CA K0 : ℝ} (hc1 : 0 < c1) (hCA : 0 ≤ CA) (hK0 : 0 < K0)
    (hAb : ∀ u w : Vec d, |A u w| ≤ CA * ‖u‖ * ‖w‖)
    (hanti : ∀ w : W, ‖(w : Vec d)‖ ≤ K0 * ‖J (w : Vec d)‖)
    (hpos : ∀ v : Vec d, J v = 0 → c1 * ‖v‖ ^ 2 ≤ A v v) :
    ∀ v : Vec d,
      (c1 / 8) * ‖v‖ ^ 2 ≤
        (1 / 2) * (A v v) + ((c1 / 2 + (2 * CA ^ 2 / c1 + CA)) * K0 ^ 2) * ‖J v‖ ^ 2 := by
  classical
  let T : Submodule ℝ (Vec d) := LinearMap.ker J
  have hcompl' : IsCompl T W := hcompl
  intro v
  have hv_mem : v ∈ T ⊔ W := by
    have htop : v ∈ (⊤ : Submodule ℝ (Vec d)) := Submodule.mem_top
    rwa [← hcompl'.sup_eq_top] at htop
  obtain ⟨u, huT, w, hwW, huw⟩ := Submodule.mem_sup.mp hv_mem
  have huJ : J u = 0 := by
    change J u = 0
    simpa [T] using huT
  have hJv : J v = J w := by rw [← huw, map_add, huJ, zero_add]
  have hwnorm : ‖w‖ ≤ K0 * ‖J v‖ := by
    rw [hJv]
    exact hanti ⟨w, hwW⟩
  have huv : v = u + w := huw.symm
  have hAv : A v v = A u u + A u w + A w u + A w w := by
    rw [huv]
    simp only [map_add, add_apply]
    ring
  have hAuu : c1 * ‖u‖ ^ 2 ≤ A u u := hpos u huJ
  have hAuw : |A u w| ≤ CA * ‖u‖ * ‖w‖ := hAb u w
  have hAwu : |A w u| ≤ CA * ‖w‖ * ‖u‖ := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hAb w u
  have hAww : -CA * ‖w‖ ^ 2 ≤ A w w := by
    have h := (abs_le.mp (hAb w w)).1
    nlinarith
  have hcross1 : -(CA * ‖u‖ * ‖w‖) ≤ A u w := by
    have := (abs_le.mp hAuw).1; linarith
  have hcross2 : -(CA * ‖u‖ * ‖w‖) ≤ A w u := by
    have := (abs_le.mp hAwu).1
    nlinarith [mul_comm ‖u‖ ‖w‖]
  let C1 : ℝ := 2 * CA ^ 2 / c1 + CA
  have hA_lower : (c1 / 4) * ‖v‖ ^ 2 - (c1 / 2 + C1) * ‖w‖ ^ 2 ≤ A v v := by
    rw [hAv]
    have hcancel := scalar_coerc (c := c1) (ca := CA) (a := ‖u‖) (b := ‖w‖) hc1 hCA
      (norm_nonneg u) (norm_nonneg w)
    have h1 : c1 * ‖u‖ ^ 2 - 2 * CA * ‖u‖ * ‖w‖ - CA * ‖w‖ ^ 2 ≤
        A u u + A u w + A w u + A w w := by
      have hsum : A u w + A w u ≥ -(2 * CA * ‖u‖ * ‖w‖) := by
        have := hcross1; have := hcross2
        nlinarith [mul_comm ‖w‖ ‖u‖]
      nlinarith [hAuu, hAww, hsum, sq_nonneg ‖u‖, sq_nonneg ‖w‖]
    change (c1 / 4) * ‖v‖ ^ 2 - (c1 / 2 + (2 * CA ^ 2 / c1 + CA)) * ‖w‖ ^ 2 ≤
      (A u) u + (A u) w + (A w) u + (A w) w
    have hvv : ‖v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
      have hle : ‖v‖ ≤ ‖u‖ + ‖w‖ := by rw [huv]; exact norm_add_le u w
      have h1 : ‖v‖ ^ 2 ≤ (‖u‖ + ‖w‖) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg v) hle 2
      nlinarith [sq_nonneg (‖u‖ - ‖w‖)]
    have hmul : (c1 / 4) * ‖v‖ ^ 2 ≤ (c1 / 4) * (2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2) := by
      gcongr
    have h2 : (c1 / 4) * (2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2) -
        (c1 / 2 + (2 * CA ^ 2 / c1 + CA)) * ‖w‖ ^ 2 ≤
        c1 * ‖u‖ ^ 2 - 2 * CA * ‖u‖ * ‖w‖ - CA * ‖w‖ ^ 2 := by
      simpa using hcancel
    linarith
  have hKterm : (c1 / 2 + C1) * ‖w‖ ^ 2 ≤
      ((c1 / 2 + C1) * K0 ^ 2) * ‖J v‖ ^ 2 := by
    have hcoef : 0 ≤ c1 / 2 + C1 := by dsimp [C1]; positivity
    have hwnn : 0 ≤ ‖w‖ := norm_nonneg w
    have hJnn : 0 ≤ ‖J v‖ := norm_nonneg (J v)
    have hsq : ‖w‖ ^ 2 ≤ K0 ^ 2 * ‖J v‖ ^ 2 := by
      have h1 : ‖w‖ * ‖w‖ ≤ (K0 * ‖J v‖) * (K0 * ‖J v‖) :=
        mul_le_mul hwnorm hwnorm hwnn (mul_nonneg hK0.le hJnn)
      nlinarith [h1]
    calc (c1 / 2 + C1) * ‖w‖ ^ 2 ≤ (c1 / 2 + C1) * (K0 ^ 2 * ‖J v‖ ^ 2) := by
          gcongr
      _ = ((c1 / 2 + C1) * K0 ^ 2) * ‖J v‖ ^ 2 := by ring
  have hfinal : (c1 / 8) * ‖v‖ ^ 2 ≤
      (1 / 2) * (A v v) + ((c1 / 2 + C1) * K0 ^ 2) * ‖J v‖ ^ 2 := by
    have h1 : (1 / 2) * A v v ≥ (c1 / 8) * ‖v‖ ^ 2 - (c1 / 4 + C1 / 2) * ‖w‖ ^ 2 := by
      have := hA_lower
      linarith
    have h2 : (c1 / 4 + C1 / 2) * ‖w‖ ^ 2 ≤
        ((c1 / 2 + C1) * K0 ^ 2) * ‖J v‖ ^ 2 := by
      have hcoef : c1 / 4 + C1 / 2 = (c1 / 2 + C1) / 2 := by ring
      rw [hcoef]
      have hcoefnn : 0 ≤ c1 / 2 + C1 := by dsimp [C1]; positivity
      have hw2 : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
      have hle : (c1 / 2 + C1) / 2 * ‖w‖ ^ 2 ≤ (c1 / 2 + C1) * ‖w‖ ^ 2 := by
        nlinarith only [hcoefnn, hw2]
      calc
        (c1 / 2 + C1) / 2 * ‖w‖ ^ 2 ≤ (c1 / 2 + C1) * ‖w‖ ^ 2 := hle
        _ ≤ ((c1 / 2 + C1) * K0 ^ 2) * ‖J v‖ ^ 2 := by
              simpa [mul_assoc] using hKterm
    linarith
  simpa [C1] using hfinal

lemma quadratic_coercivity {d k : ℕ}
    (A : Vec d →L[ℝ] (Vec d →L[ℝ] ℝ))
    (J : Vec d →ₗ[ℝ] (Fin k → ℝ)) {c1 : ℝ} (hc1 : 0 < c1)
    (hpos : ∀ v : Vec d, J v = 0 → c1 * ‖v‖ ^ 2 ≤ A v v) :
    ∃ K d0 : ℝ, 0 < K ∧ 0 < d0 ∧ ∀ v : Vec d,
      d0 * ‖v‖ ^ 2 ≤ (1 / 2) * (A v v) + K * ‖J v‖ ^ 2 := by
  classical
  let T : Submodule ℝ (Vec d) := LinearMap.ker J
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl T
  have hcompl' : IsCompl (LinearMap.ker J) W := hcompl
  have hkerW : (J.domRestrict W).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hx0 : (x : Vec d) = 0 := by
      have hxT : (x : Vec d) ∈ T := by
        change J (x : Vec d) = 0
        exact hx
      have hxboth : (x : Vec d) ∈ T ⊓ W := ⟨hxT, x.2⟩
      have hle : T ⊓ W ≤ ⊥ := disjoint_iff_inf_le.mp hcompl.disjoint
      have hmem : (x : Vec d) ∈ (⊥ : Submodule ℝ (Vec d)) := hle hxboth
      simpa using hmem
    exact Subtype.ext hx0
  obtain ⟨K0, hK0pos, hanti⟩ :=
    LinearMap.exists_antilipschitzWith (𝕜 := ℝ) (J.domRestrict W) hkerW
  let K0r : ℝ := (K0 : ℝ)
  have hK0rpos : 0 < K0r := by exact_mod_cast hK0pos
  have hanti' : ∀ w : W, ‖(w : Vec d)‖ ≤ K0r * ‖J (w : Vec d)‖ := by
    intro w
    have h := hanti.le_mul_dist (x := w) (y := 0)
    simpa [K0r, map_zero] using h
  let CA : ℝ := ‖A‖
  have hCAnn : 0 ≤ CA := norm_nonneg A
  have hAb : ∀ u w : Vec d, |A u w| ≤ CA * ‖u‖ * ‖w‖ := by
    intro u w
    calc |A u w| = ‖A u w‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖A u‖ * ‖w‖ := ContinuousLinearMap.le_opNorm (A u) w
      _ ≤ (CA * ‖u‖) * ‖w‖ := by
          gcongr
          exact A.le_opNorm u
      _ = CA * ‖u‖ * ‖w‖ := by ring
  refine ⟨(c1 / 2 + (2 * CA ^ 2 / c1 + CA)) * K0r ^ 2, c1 / 8, ?_, ?_, ?_⟩
  · have hC1nn : 0 ≤ 2 * CA ^ 2 / c1 + CA := by positivity
    positivity
  · positivity
  · intro v
    exact quadratic_coercivity_explicit A J W hcompl' hc1 hCAnn hK0rpos hAb hanti' hpos v

end Sphere.Proofs.M528Work.D3
