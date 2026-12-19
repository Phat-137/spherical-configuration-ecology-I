import SphereWork.M728.HighTangent

namespace Sphere.Work.M728
open scoped BigOperators
noncomputable section

def highWeight : Fin 4 → ℝ := ![1,1/2,2,2]

def highAngleWeight (k : ℝ) (j : Fin 4) : ℝ := if j.val < 2 then 0 else k

def highCenterSlope (n : ℕ) (vals : Fin 4 → ℝ) (G : Fin 4 → Fin 4 → ℝ)
    (k : ℝ) (j : Fin 4) : ℝ :=
  (∑ i, (highWeight i*highSlope n (vals i))*G i j)+highAngleWeight k j

private lemma highWeight_nonneg (i : Fin 4) : 0 ≤ highWeight i := by
  fin_cases i <;> norm_num [highWeight]

private lemma sideHighPower_sum (n : ℕ) (vals : Fin 4 → ℝ) :
    sideHighPower n vals = ∑ i, highWeight i*normalizedEdge (vals i)^n := by
  norm_num [sideHighPower,highWeight,Fin.sum_univ_succ] <;> ring

/-- The centered high-side lower bound used by the exact integer replay.
The local linear coefficients must be combined *before* their absolute values
are taken. The geometry supplies the four separate Taylor remainders. -/
theorem centered_side_lower (n : ℕ) (hn : 0 < n) (k p q : ℝ)
    (v c δ h R : Fin 4 → ℝ) (G : Fin 4 → Fin 4 → ℝ)
    (hv : ∀ i, -1 ≤ v i) (hc : ∀ i, -1 ≤ c i)
    (hδ : ∀ j, |δ j| ≤ h j)
    (hR : ∀ i, |v i-c i-(∑ j, G i j*δ j)| ≤ R i) :
    sideHighPower n c+k*(p+q-1)-
      (∑ i, |highWeight i*highSlope n (c i)| * R i)-
      (∑ j, |highCenterSlope n c G k j| * h j) ≤
    sideHighPower n v+k*(p+q-1+δ 2+δ 3) := by
  let M : Fin 4 → ℝ := fun i => highWeight i*highSlope n (c i)
  let S := highCenterSlope n c G k
  let T (i : Fin 4) : ℝ :=
    highWeight i*normalizedEdge (c i)^n+M i*(∑ j, G i j*δ j)-|M i| * R i
  have hf (i : Fin 4) : T i ≤ highWeight i*normalizedEdge (v i)^n :=
    high_tangent_with_error hn (highWeight_nonneg i) (hc i) (hv i) (hR i)
  have hg (j : Fin 4) : -(|S j| * h j) ≤ S j*δ j := by
    have h₀ := neg_abs_le (S j*δ j)
    rw [abs_mul] at h₀
    have hm := mul_le_mul_of_nonneg_left (hδ j) (abs_nonneg (S j))
    linarith
  have hG := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hg j)
  simp only [Finset.sum_neg_distrib] at hG
  have hF := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf i)
  have he :
      (∑ i, T i)+k*(p+q-1+δ 2+δ 3) =
      sideHighPower n c+k*(p+q-1)-
        (∑ i, |M i| * R i)+(∑ j, S j*δ j) := by
    rw [sideHighPower_sum]
    norm_num [T,M,S,highCenterSlope,highAngleWeight,Fin.sum_univ_succ] <;> ring
  have ho : (∑ i, T i)+k*(p+q-1+δ 2+δ 3) ≤
      sideHighPower n v+k*(p+q-1+δ 2+δ 3) := by rw [sideHighPower_sum]; linarith
  change sideHighPower n c+k*(p+q-1)-(∑ i, |M i| * R i)-(∑ j, |S j| * h j) ≤ _
  rw [he] at ho
  linarith

end
end Sphere.Work.M728
