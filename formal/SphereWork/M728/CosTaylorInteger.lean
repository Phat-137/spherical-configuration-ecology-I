import SphereWork.M728.HighIntervalOps
import SphereWork.M728.CosPoly

namespace Sphere.Proofs.M728Work
open Sphere.Work.M728
open scoped Nat BigOperators

def cosTaylorDim (j : ℕ) : ℕ := (2*j+1)*(2*j+2)

structure CosIntegerState where
  term : DInterval
  total : DInterval

def cosIntegerState (y : DInterval) : ℕ → CosIntegerState
  | 0 => ⟨DInterval.singleton grid,DInterval.singleton grid⟩
  | j+1 =>
      let prev := cosIntegerState y j
      let term := DInterval.divInt (DInterval.mul prev.term y) (cosTaylorDim j : Int)
      let total := if j%2=0 then DInterval.sub prev.total term else DInterval.add prev.total term
      ⟨term,total⟩

noncomputable def cosTaylorTerm (j : ℕ) (x : ℝ) : ℝ :=
  x^(2*j)/(((2*j)!:ℕ):ℝ)

private lemma cosTaylorTerm_succ (x : ℝ) (j : ℕ) :
    cosTaylorTerm (j+1) x = (cosTaylorTerm j x*x^2)/(cosTaylorDim j:ℝ) := by
  unfold cosTaylorTerm cosTaylorDim
  rw [show 2*(j+1)=2*j+2 by omega, pow_add,
    show ((2*j+2)!:ℕ)=(2*j+2)*(2*j+1)*((2*j)!) by
      rw [show 2*j+2=(2*j+1)+1 by omega,Nat.factorial_succ (2*j+1),
        Nat.factorial_succ (2*j)]; ring]
  push_cast
  have hF : 0 < (((2*j)!:ℕ):ℝ) := by positivity
  have h₁ : 0 < (2:ℝ)*(j:ℝ)+1 := by positivity
  have h₂ : 0 < (2:ℝ)*(j:ℝ)+2 := by positivity
  field_simp [hF.ne',h₁.ne',h₂.ne'] <;> ring

private lemma cosPoly_succ' (x : ℝ) (j : ℕ) :
    cosPoly (j+1) x = cosPoly j x + (-1:ℝ)^(j+1)*cosTaylorTerm (j+1) x := by
  unfold cosPoly cosTaylorTerm
  rw [Finset.sum_range_succ]
  ring

private lemma pow_neg_one_step (j : ℕ) :
    (-1:ℝ)^(j+1) = if j%2=0 then -1 else 1 := by
  have h : j+1=j%2+1+2*(j/2) := by omega
  conv_lhs => rw [h,pow_add,pow_mul]
  norm_num
  by_cases he : j%2=0
  · simp [he]
  · have he' : j%2=1 := by omega
    simp [he,he']

theorem cosIntegerState_sound {A : DInterval} {x : ℝ} (hx : Contains A x) (j : ℕ) :
    let s := cosIntegerState (DInterval.squareI A) j
    Contains s.term (cosTaylorTerm j x) ∧ Contains s.total (cosPoly j x) := by
  induction j with
  | zero =>
    have h : Contains (DInterval.singleton grid) (1:ℝ) := by
      simpa only [div_self cast_grid_pos.ne'] using DInterval.contains_singleton grid
    simpa [cosIntegerState,cosTaylorTerm,cosPoly] using (And.intro h h)
  | succ j ih =>
    dsimp only at ih ⊢
    rw [cosIntegerState]
    dsimp only
    have hy := DInterval.contains_squareI hx
    have hd : (0:Int) < (cosTaylorDim j:Int) := by
      have h : 0 < cosTaylorDim j := by unfold cosTaylorDim; positivity
      exact_mod_cast h
    have ht := DInterval.contains_divInt (DInterval.contains_mul ih.1 hy) hd
    rw [Int.cast_natCast,← cosTaylorTerm_succ x j] at ht
    refine ⟨ht,?_⟩
    rw [cosPoly_succ',pow_neg_one_step]
    by_cases hp : j%2=0
    · simp only [if_pos hp,neg_one_mul,← sub_eq_add_neg]
      exact DInterval.contains_sub ih.2 ht
    · simp only [if_neg hp,one_mul]
      exact DInterval.contains_add ih.2 ht

/-- Same bounds as the reference 18-step integer Taylor table evaluation,
including the extra 1 unit for the analytic error, followed by clamping. -/
def cosineTaylorI (A : DInterval) : DInterval :=
  let V := (cosIntegerState (DInterval.squareI A) 18).total
  ⟨max (-grid) (V.lo-1),min grid (V.hi+1)⟩

theorem cosineTaylorI_sound {A : DInterval} {x : ℝ} (hx : Contains A x)
    (hx0 : 0 ≤ x) (hx4 : x ≤ 4) : Contains (cosineTaylorI A) (Real.cos x) := by
  let V := (cosIntegerState (DInterval.squareI A) 18).total
  have hv : Contains V (cosPoly 18 x) := (cosIntegerState_sound hx 18).2
  have hE := abs_le.mp (cos_poly18_error hx0 hx4)
  have hl := mul_le_mul_of_nonneg_left hE.1 cast_grid_pos.le
  have hr := mul_le_mul_of_nonneg_left hE.2 cast_grid_pos.le
  have h₀ : -(grid:ℝ) ≤ (grid:ℝ)*Real.cos x := by
    simpa using mul_le_mul_of_nonneg_left (Real.neg_one_le_cos x) cast_grid_pos.le
  have h₁ : (grid:ℝ)*Real.cos x ≤ (grid:ℝ) := by
    simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one x) cast_grid_pos.le
  have hε : (grid:ℝ)*((1:ℝ)/2^45) ≤ 1 := by norm_num [grid]
  have hV₀ : (V.lo:ℝ)-1 ≤ (grid:ℝ)*Real.cos x := by linarith [hv.1]
  have hV₁ : (grid:ℝ)*Real.cos x ≤ (V.hi:ℝ)+1 := by linarith [hv.2]
  change ((max (-grid) (V.lo-1):Int):ℝ) ≤ (grid:ℝ)*Real.cos x ∧
    (grid:ℝ)*Real.cos x ≤ ((min grid (V.hi+1):Int):ℝ)
  exact ⟨by
    rcases le_total (-grid) (V.lo-1) with h|h
    · simpa [max_eq_right h] using hV₀
    · simpa [max_eq_left h] using h₀,
    by
    rcases le_total grid (V.hi+1) with h|h
    · simpa [min_eq_left h] using h₁
    · simpa [min_eq_right h] using hV₁⟩

end Sphere.Proofs.M728Work
