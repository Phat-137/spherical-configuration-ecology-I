import SphereWork.M712.Power
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
noncomputable section
namespace Sphere.M712Bridge.Fx
open Sphere.Tasks Real

private theorem chord_power {n j k : ℕ} (hn : 0 < n) (hj : n ≤ j) (hk : j ≤ k)
    {z : ℝ} (hz : 0 ≤ z) :
    ((k:ℝ)-n)*z^j ≤ ((k:ℝ)-j)*z^n + ((j:ℝ)-n)*z^k := by
  rcases hz.eq_or_lt with h|h
  · subst z
    simp [zero_pow (show j ≠ 0 by omega),zero_pow (show k ≠ 0 by omega),zero_pow hn.ne']
  rcases (hj.trans hk).eq_or_lt with he|he
  · have h' : n = j := by omega
    subst k; subst j; simp
  have l : (n:ℝ) ≤ j := by exact_mod_cast hj
  have u : (j:ℝ) ≤ k := by exact_mod_cast hk
  have p : 0 < (k:ℝ)-n := sub_pos.mpr (by exact_mod_cast he)
  have eq : ((k:ℝ)-j)/(k-n)+((j:ℝ)-n)/(k-n) = 1 := by field_simp; ring
  have q := convexOn_exp.2 (Set.mem_univ ((n:ℝ)*log z)) (Set.mem_univ ((k:ℝ)*log z))
    (div_nonneg (sub_nonneg.mpr u) p.le) (div_nonneg (sub_nonneg.mpr l) p.le) eq
  simp only [smul_eq_mul] at q
  have a : ((k:ℝ)-j)/(k-n)*(n*log z)+((j:ℝ)-n)/(k-n)*(k*log z)=j*log z := by
    field_simp; ring
  rw [a,exp_nat_mul,exp_nat_mul,exp_nat_mul,exp_log h,div_mul_eq_mul_div,
    div_mul_eq_mul_div,← add_div,le_div_iff₀ p,mul_comm] at q
  exact q

def zref (i : Fin 12) := scale*(1+edges reference7 i)

theorem ref_sum (j : ℕ) :
    ref j = ∑ i, (unit * weight i)*zref i ^ j := by
  unfold ref zref
  rw [ref_eq,← scaled,Finset.mul_sum]
  simp only [mul_assoc]

theorem zref_range (href : M320) (i : Fin 12) : zref i ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨edges_lower _ href.1 i,?_⟩
  have bound (u v : Fin 7) (hu : u < v) : dGram reference7 u v ≤ qRef :=
    href.2.2.2.1.1 u v hu
  have he : edges reference7 i ≤ qRef := by
    unfold dGram at bound
    fin_cases i <;> simp only [edges] <;> apply bound <;> decide
  unfold zref scale
  linarith [href.2.2.2.2.2.1]

private theorem wp (i : Fin 12) : 0 ≤ unit * weight i := by
  apply mul_nonneg pos.le
  unfold weight; split <;> norm_num

theorem ref_tail (href : M320) {j n : ℕ} (h : n ≤ j) : ref j ≤ ref n := by
  rw [ref_sum,ref_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (zref_range href i).1 (zref_range href i).2 h) (wp i)

theorem ref_chord (href : M320) {n j k : ℕ} (hn : 0 < n) (hj : n ≤ j) (hk : j ≤ k) :
    ((k:ℝ)-n)*ref j ≤ ((k:ℝ)-j)*ref n + ((j:ℝ)-n)*ref k := by
  simp only [ref_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm,mul_left_comm ((k:ℝ)-j),mul_left_comm ((j:ℝ)-n),← mul_add]
  exact mul_le_mul_of_nonneg_left (chord_power hn hj hk (zref_range href i).1) (wp i)

theorem tail_endpoint (href : M320) {n j : ℕ} {s c u : ℤ} (hj : n+1 ≤ j)
    (ok : Sphere.Numerics.tail s c (n+1 : ℕ) u = true)
    (hu : (refI (n+1)).2 ≤ u) : EndpointComparison j n s c :=
  Or.inl ⟨u,ok,(ref_tail href hj).trans ((ref_ok _).trans (by exact_mod_cast hu))⟩

theorem chord_endpoint (href : M320) {n j k : ℕ} {s c u v : ℤ} (hj : n+1 ≤ j) (hk : j ≤ k)
    (ok : Sphere.Numerics.chord s c (n+1 : ℕ) k u v = true)
    (hu : (refI (n+1)).2 ≤ u) (hv : (refI k).2 ≤ v) : EndpointComparison j n s c := by
  have hl : ref (n+1) ≤ u := (ref_ok _).trans (by exact_mod_cast hu)
  have hr : ref k ≤ v := (ref_ok _).trans (by exact_mod_cast hv)
  refine Or.inr ⟨k,u,v,ok,by exact_mod_cast hk,fun _ => (ref_tail href hj).trans hl,?_⟩
  rw [Int.cast_natCast]
  exact (ref_chord href (by omega) hj hk).trans (add_le_add
    (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (by exact_mod_cast hk)))
    (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr (by exact_mod_cast hj))))
end Sphere.M712Bridge.Fx

