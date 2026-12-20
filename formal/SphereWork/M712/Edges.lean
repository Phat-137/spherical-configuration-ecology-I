import SphereWork.M712.Degree
import Mathlib.Tactic.FinCases
noncomputable section
namespace Sphere.M712Bridge
open Sphere.Tasks
open scoped RealInnerProductSpace

private theorem xyzDot (a b c x y z : ℝ) :
    ⟪xyz a b c,xyz x y z⟫ = a*x+b*y+c*z := by
  have inner3 (p q : E) : ⟪p,q⟫ = p 0*q 0+p 1*q 1+p 2*q 2 := by
    rw [PiLp.inner_apply,Fin.sum_univ_three]
    simp [RCLike.inner_apply,conj_trivial,mul_comm]
  exact inner3 _ _

def edges (X : Points 7) : Fin 12 → ℝ :=
  ![⟪X 0,X 1⟫, ⟪X 0,X 3⟫, ⟪X 0,X 5⟫,
    ⟪X 1,X 2⟫, ⟪X 3,X 4⟫, ⟪X 5,X 6⟫,
    ⟪X 1,X 3⟫, ⟪X 1,X 5⟫, ⟪X 3,X 5⟫,
    ⟪X 1,X 4⟫, ⟪X 1,X 6⟫, ⟪X 3,X 6⟫]

variable (a b m h k d : ℝ)
local notation "X" => oneFixed a b m h k d

set_option maxHeartbeats 1400000 in
theorem weighted (f : ℝ → ℝ) :
    Energy (dot f) X = ∑ i, weight i * f (edges X i) := by
  norm_num [Energy,Finset.sum_filter,Fin.sum_univ_succ,Fin.succ,weight]
  simp [dot,edges,oneFixed,pairPoint,pairBack,xyzDot]
  ring

theorem scaled (scale : ℝ) (j : ℕ) :
    (∑ i, weight i * (scale * (1+edges X i))^j) = scale^j * shiftSum X j := by
  rw [shiftSum,weighted,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow,mul_left_comm]

set_option maxHeartbeats 2400000 in
theorem side_bound {t : ℝ} (ht : ∀ i : Fin 12, i ≠ 3 → edges X i ≤ t) :
    sevenOtherEdges X t := by
  have h0 := ht 0 (by decide)
  have h1 := ht 1 (by decide)
  have h2 := ht 2 (by decide)
  have h4 := ht 4 (by decide)
  have h5 := ht 5 (by decide)
  have h6 := ht 6 (by decide)
  have h7 := ht 7 (by decide)
  have h8 := ht 8 (by decide)
  have h9 := ht 9 (by decide)
  have h10 := ht 10 (by decide)
  have h11 := ht 11 (by decide)
  simp [edges,oneFixed,pairPoint,pairBack,xyzDot] at h0 h1 h2 h4 h5 h6 h7 h8 h9 h10 h11
  intro i j hij hne
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | exact False.elim (hne (by decide))
    | simp [oneFixed,pairPoint,pairBack,xyzDot]; assumption

theorem small (hx : sortedSeven a b m h k d)
    (ht : ∀ i, edges X i ≤ 0.30) (ha : 0.62 ≤ a) (hb : 0 ≤ b)
    (hm : 0.55 ≤ m) (hh : h ≤ 0.26) (hk : |k| ≤ 0.20) (hd : |d| ≤ 0.20) :
    sevenRegion a b m h k d 0.28 :=
  ⟨hx.1, Or.inl ⟨ht 3, side_bound a b m h k d (fun i _ => ht i), ha, hb,
    hm, ⟨hx.2.1, hh⟩, hk, hd⟩⟩

theorem large (hx : sortedSeven a b m h k d)
    (hz : edges X 3 ≤ 0.52) (ht : ∀ i, i ≠ 3 → edges X i ≤ 0.42)
    (ha : a ∈ Set.Icc 0.70 0.87) (hb : b ∈ Set.Icc 0.07 0.28)
    (hm : m ∈ Set.Icc 0.62 0.80) (hh : h ≤ 0.16) (hk : |k| ≤ 0.12) (hd : |d| ≤ 0.12) :
    sevenRegion a b m h k d 0.28 :=
  ⟨hx.1, Or.inr ⟨hz, side_bound a b m h k d ht, ha, hb,
    hm, ⟨hx.2.1, hh⟩, hk, hd⟩⟩

end Sphere.M712Bridge
