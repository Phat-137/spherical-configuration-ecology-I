import SphereWork.M728.HermiteData
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

namespace Sphere.Proofs.M728Work
set_option backward.isDefEq.respectTransparency false

noncomputable section

def lowPowerSlope (j : LowRow) (t : ℝ) : ℝ :=
  (lowExponent j : ℝ) * (3/4) * scaledDot t^(lowExponent j-1)

def cubicSlope (j : LowRow) (t : ℝ) : ℝ :=
  cubicCoeffs j 1+2*cubicCoeffs j 2*t+3*cubicCoeffs j 3*t^2

def remainderSlope (j : LowRow) (t : ℝ) : ℝ := lowPowerSlope j t-cubicSlope j t

def lossBound (j : LowRow) (c u : ℝ) : ℝ :=
  max 0 (cubicCoeffs j 2+cubicCoeffs j 3*(2*c+u))

theorem cubic_exact_increment (j : LowRow) (c t : ℝ) :
    cubic j t = cubic j c+cubicSlope j c*(t-c)+
      (cubicCoeffs j 2+cubicCoeffs j 3*(2*c+t))*(t-c)^2 := by
  unfold cubic cubicSlope
  ring

/-- The general centered leaf takes this explicit quadratic loss if an
    edge enclosure crosses below the upper interpolation node. -/
theorem remainder_tangent_with_loss (j : LowRow) {c t u : ℝ} (htu : t ≤ u)
    (hpow : scaledDot c^lowExponent j+lowPowerSlope j c*(t-c) ≤ scaledDot t^lowExponent j) :
    residue j c+remainderSlope j c*(t-c)-lossBound j c u*(t-c)^2 ≤ residue j t := by
  rw [Hermite_identity j c,Hermite_identity j t,cubic_exact_increment j c t] at hpow
  have h₃ := (cubic_coefficients_positive j).2.2.le
  have hc : cubicCoeffs j 2+cubicCoeffs j 3*(2*c+t) ≤ lossBound j c u := by
    have h := mul_le_mul_of_nonneg_left (add_le_add_right htu (2*c)) h₃
    exact (add_le_add_right h (cubicCoeffs j 2)).trans (le_max_right _ _)
  unfold remainderSlope
  nlinarith only [hpow,mul_le_mul_of_nonneg_right hc (sq_nonneg (t-c))]

private theorem scaled_hasDeriv (t : ℝ) : HasDerivAt scaledDot (3/4) t := by
  have h := ((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id t)).const_mul (3/4 : ℝ)
  simpa only [scaledDot, id_eq,zero_add,mul_one] using! h

private theorem power_hasDeriv (j : LowRow) (t : ℝ) :
    HasDerivAt (fun x : ℝ => scaledDot x ^ lowExponent j) (lowPowerSlope j t) t := by
  convert! (scaled_hasDeriv t).pow (lowExponent j) using 1
  unfold lowPowerSlope
  ring

private theorem cubic_hasDeriv (j : LowRow) (t : ℝ) : HasDerivAt (cubic j) (cubicSlope j t) t := by
  have h₀ := hasDerivAt_const t (cubicCoeffs j 0)
  have h₁ := (hasDerivAt_id t).const_mul (cubicCoeffs j 1)
  have h₂ := ((hasDerivAt_id t).pow 2).const_mul (cubicCoeffs j 2)
  have h₃ := ((hasDerivAt_id t).pow 3).const_mul (cubicCoeffs j 3)
  have H := ((h₀.add h₁).add h₂).add h₃
  change HasDerivAt (cubic j) _ t at H
  convert! H using 1 <;> simp only [cubicSlope,id_eq,Nat.cast_ofNat] <;> ring

private theorem remainder_hasDeriv (j : LowRow) (t : ℝ) :
    HasDerivAt (residue j) (remainderSlope j t) t := by
  have h : (fun x => scaledDot x^lowExponent j - cubic j x) = residue j := by
    funext x
    rw [Hermite_identity j x]
    ring
  have h' := (power_hasDeriv j t).sub (cubic_hasDeriv j t)
  change HasDerivAt (fun x => scaledDot x^lowExponent j - cubic j x) (remainderSlope j t) t at h'
  rwa [h] at h'

private structure PositiveJet (a : ℝ) (f df : ℝ → ℝ) : Prop where
  nonnegative : ∀ {t}, a ≤ t → 0 ≤ f t
  monotone : ∀ {c t}, a ≤ c → c ≤ t → f c ≤ f t
  bound : ∀ {c t}, a ≤ c → a ≤ t → f c+df c*(t-c) ≤ f t
  hasDeriv : ∀ t, HasDerivAt f (df t) t

private theorem constantJet {a k : ℝ} (hk : 0 ≤ k) :
    PositiveJet a (fun _ => k) (fun _ => 0) := by
  refine ⟨fun _ => hk,fun _ _ => le_rfl,?_,fun t => hasDerivAt_const t k⟩
  intros
  simp

private theorem scaleJet {a b : ℝ} (h : b ≤ scaledDot a) :
    PositiveJet a (fun y => scaledDot y-b) (fun _ => 3/4) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    unfold scaledDot at h ⊢
    linarith
  · intro c t _ hct
    unfold scaledDot
    linarith
  · intro c t _ _
    unfold scaledDot
    linarith
  · intro t
    simpa only [sub_zero] using! (scaled_hasDeriv t).sub (hasDerivAt_const t b)

private theorem jetAdd {a : ℝ} {f g df dg : ℝ → ℝ} (hf : PositiveJet a f df)
    (hg : PositiveJet a g dg) :
    PositiveJet a (fun t => f t+g t) (fun t => df t+dg t) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact fun h => add_nonneg (hf.nonnegative h) (hg.nonnegative h)
  · exact fun h h' => add_le_add (hf.monotone h h') (hg.monotone h h')
  · intro c t hc ht
    linarith only [hf.bound hc ht,hg.bound hc ht]
  · exact fun t => (hf.hasDeriv t).add (hg.hasDeriv t)

private theorem jetMul {a : ℝ} {f g df dg : ℝ → ℝ} (hf : PositiveJet a f df)
    (hg : PositiveJet a g dg) :
    PositiveJet a (fun t => f t*g t) (fun t => df t*g t+f t*dg t) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact fun h => mul_nonneg (hf.nonnegative h) (hg.nonnegative h)
  · intro c t hc hct
    exact mul_le_mul (hf.monotone hc hct) (hg.monotone hc hct)
      (hg.nonnegative hc) (hf.nonnegative (hc.trans hct))
  · intro c t hc ht
    have h₁ := mul_le_mul_of_nonneg_right (hf.bound hc ht) (hg.nonnegative hc)
    have h₂ := mul_le_mul_of_nonneg_left (hg.bound hc ht) (hf.nonnegative hc)
    have h₃ : 0 ≤ (f t-f c)*(g t-g c) := by
      rcases le_total c t with h|h
      · exact mul_nonneg (sub_nonneg.mpr (hf.monotone hc h)) (sub_nonneg.mpr (hg.monotone hc h))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf.monotone ht h))
          (sub_nonpos.mpr (hg.monotone ht h))
    nlinarith only [h₁,h₂,h₃]
  · exact fun t => (hf.hasDeriv t).mul (hg.hasDeriv t)

private def hornerD (cs : List ℝ) (t : ℝ) : ℝ :=
  match cs with
  | [] => 0
  | _::tail => (3/4)*horner tail (scaledDot t)+scaledDot t*hornerD tail t

private theorem hornerJet {a : ℝ} (ha : 0 ≤ scaledDot a) (cs : List ℝ)
    (hc : ∀ s ∈ cs, 0 ≤ s) :
    PositiveJet a (fun t => horner cs (scaledDot t)) (hornerD cs) := by
  induction cs with
  | nil => exact constantJet le_rfl
  | cons c tail ih =>
    have hc' : ∀ s ∈ tail, 0 ≤ s := fun s hs => hc s (by simp [hs])
    have hj : PositiveJet a scaledDot (fun _ => 3/4) := by
      simpa only [sub_zero] using! scaleJet (b := 0) ha
    have h := jetAdd (constantJet (hc c (by simp))) (jetMul hj (ih hc'))
    simpa only [hornerD,horner,zero_add] using! h

/-- Above the upper Hermite node the residue has a supporting tangent with no
    cubic-loss term, since it is a product of nonnegative increasing factors. -/
theorem remainder_tangent_above_node (j : LowRow) {c t : ℝ} (hc : 7/40 ≤ c) (ht : 7/40 ≤ t) :
    residue j c+remainderSlope j c*(t-c) ≤ residue j t := by
  let a : ℝ := 7/40
  have ha : (3/20 : ℝ) ≤ scaledDot a := by norm_num [a,scaledDot]
  have hb : (141/160 : ℝ) ≤ scaledDot a := by norm_num [a,scaledDot]
  have h₀ : 0 ≤ scaledDot a := by norm_num [a,scaledDot]
  have hA := scaleJet ha
  have hB := scaleJet hb
  have h0 := hornerJet h₀ (quotientCoeffs j) (quotient_coefficients_nonneg j)
  have H := jetMul (jetMul (jetMul hA hA) (jetMul hB hB)) h0
  have hev : (fun t => ((scaledDot t-3/20)*(scaledDot t-3/20))*
        ((scaledDot t-141/160)*(scaledDot t-141/160))*horner (quotientCoeffs j) (scaledDot t))
      = residue j := by funext x; unfold residue; ring
  rw [hev] at H
  have hs := (H.hasDeriv c).unique (remainder_hasDeriv j c)
  simpa only [hs] using! H.bound hc ht

end
end Sphere.Proofs.M728Work
