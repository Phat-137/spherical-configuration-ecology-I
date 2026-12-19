import SphereWork.M728.LowDirect
import SphereTasks.Part4

namespace Sphere.Proofs.M728Work

open Sphere Sphere.Tasks
open scoped BigOperators RealInnerProductSpace

noncomputable section

def lowerBaseline (j : LowRow) : ℝ :=
  28*cubicCoeffs j 0-4*cubicCoeffs j 1+(20/3)*cubicCoeffs j 2-4*cubicCoeffs j 3

def momentPenalty (j : LowRow) : ℝ :=
  (lowMu j)^2/(2*cubicCoeffs j 1)+(lowNu j)^2/(3*cubicCoeffs j 2)

def requiredResidue (j : LowRow) : ℝ :=
  normalizedJ (lowExponent j)-lowerBaseline j+momentPenalty j

def requiredSide (j : LowRow) : ℝ := (requiredResidue j-lowFixed j)/2

theorem square_center_penalty {p m x : ℝ} (hp : 0 < p) :
    m*x-m^2/(2*p) ≤ (p/2)*x^2 := by
  have h := sq_nonneg (p*x-m)
  have hd : 0 ≤ (p*x-m)^2/(2*p) := div_nonneg h (by positivity)
  have he : (p*x-m)^2/(2*p) = (p/2)*x^2-m*x+m^2/(2*p) := by
    field_simp [hp.ne'] <;> ring
  linarith only [hd,he]

theorem square_frame_penalty {p m x : ℝ} (hp : 0 < p) :
    m*x-m^2/(3*p) ≤ (3*p/4)*x^2 := by
  have h := square_center_penalty (p := 3*p/2) (m := m) (x := x) (by positivity)
  convert h using 1 <;> ring

theorem sumAllEdges_const (c : ℝ) : sumAllEdges (fun _ _ => c) = 28*c := by
  unfold sumAllEdges
  simp only [Finset.sum_filter,Fin.sum_univ_succ]
  norm_num <;> ring

theorem sumAllEdges_add (f g : EdgeWeight) :
    sumAllEdges (fun a b => f a b + g a b) = sumAllEdges f+sumAllEdges g := by
  simp only [sumAllEdges,Finset.sum_add_distrib]

theorem sumAllEdges_scale (c : ℝ) (f : EdgeWeight) :
    sumAllEdges (fun a b => c*f a b) = c*sumAllEdges f := by
  simp only [sumAllEdges,Finset.mul_sum]

theorem cubic_moments (j : LowRow) (f : EdgeWeight) :
    sumAllEdges (fun a b => cubic j (f a b)) =
      28*cubicCoeffs j 0+cubicCoeffs j 1*sumAllEdges f+
      cubicCoeffs j 2*sumAllEdges (fun a b => (f a b)^2)+
      cubicCoeffs j 3*sumAllEdges (fun a b => (f a b)^3) := by
  unfold cubic
  rw [sumAllEdges_add,sumAllEdges_add,sumAllEdges_add,sumAllEdges_const,
    sumAllEdges_scale,sumAllEdges_scale,sumAllEdges_scale]

/-- The two norm-square contributions are assigned to the centroid direction
    and axial frame direction, while the nonnegative third contribution is dropped. -/
theorem cubic_moment_lower (j : LowRow) (f : EdgeWeight) (s k : ℝ)
    (h1 : s^2/2-4 ≤ sumAllEdges f)
    (h2 : (3/4)*k^2+20/3 ≤ sumAllEdges (fun a b => (f a b)^2))
    (h3 : -4 ≤ sumAllEdges (fun a b => (f a b)^3)) :
    lowerBaseline j+lowMu j*s+lowNu j*k-momentPenalty j ≤
      sumAllEdges (fun a b => cubic j (f a b)) := by
  have hi := cubic_coefficients_positive j
  have h₁ := mul_le_mul_of_nonneg_left h1 hi.1.le
  have h₂ := mul_le_mul_of_nonneg_left h2 hi.2.1.le
  have h₃ := mul_le_mul_of_nonneg_left h3 hi.2.2.le
  have hS := square_center_penalty (m := lowMu j) (x := s) hi.1
  have hK := square_frame_penalty (m := lowNu j) (x := k) hi.2.1
  rw [cubic_moments]
  unfold lowerBaseline momentPenalty
  nlinarith only [h₁,h₂,h₃,hS,hK]

/-- The two equal side thresholds plus the separately verified fixed edge equal
    the required residue. The angle correction drops out exactly. -/
theorem low_join_thresholds (j : LowRow) (t xl xr l r f : ℝ)
    (hsum : t+xl+xr=2)
    (hF : lowFixed j < f+lowLambda j*t)
    (hL : requiredSide j < l+lowLambda j*(xl-1))
    (hR : requiredSide j < r+lowLambda j*(xr-1)) :
    requiredResidue j < f+l+r := by
  have hA : lowLambda j*t+lowLambda j*(xl-1)+lowLambda j*(xr-1)=0 := by
    calc
      _ = lowLambda j*(t+xl+xr-2) := by ring
      _ = _ := by rw [hsum]; ring
  unfold requiredSide at hL hR
  linarith only [hL,hR,hF,hA]

theorem scaled_energy_split (j : LowRow) (f : EdgeWeight) :
    sumAllEdges (fun a b => scaledDot (f a b)^lowExponent j) =
      sumAllEdges (fun a b => cubic j (f a b))+
      sumAllEdges (fun a b => residue j (f a b)) := by
  simp_rw [Hermite_identity]
  exact sumAllEdges_add _ _

theorem lower_residue_gives_comparison (j : LowRow) (f : EdgeWeight) (s k : ℝ)
    (h1 : s^2/2-4 ≤ sumAllEdges f)
    (h2 : (3/4)*k^2+20/3 ≤ sumAllEdges (fun a b => (f a b)^2))
    (h3 : -4 ≤ sumAllEdges (fun a b => (f a b)^3))
    (hres : requiredResidue j <
      sumAllEdges (fun a b => residue j (f a b))+lowMu j*s+lowNu j*k) :
    normalizedJ (lowExponent j) < sumAllEdges (fun a b => scaledDot (f a b)^lowExponent j) := by
  rw [scaled_energy_split]
  have h := cubic_moment_lower j f s k h1 h2 h3
  unfold requiredResidue at hres
  linarith only [h,hres]

end
end Sphere.Proofs.M728Work
