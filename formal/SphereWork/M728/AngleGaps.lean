import SphereTasks.Part7
import SphereWork.M728.EdgeSlots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace Sphere.Proofs.M728Work

open Sphere Sphere.Tasks
open scoped BigOperators RealInnerProductSpace

noncomputable section

def adjacentRep (a : Fin 5 → ℝ) (z : Fin 3 → ℝ) : Points 8 :=
  ![polar 0 (a 0),polar 0 (a 1),polar (z 0) (a 2),polar (-z 0) (a 2),
    polar (z 1) (a 3),polar (-z 1) (a 3),polar (z 2) (a 4),polar (-z 2) (a 4)]

def leftX (a : Fin 5 → ℝ) : ℝ := (a 2-a 1)/Real.pi
def leftY (a : Fin 5 → ℝ) : ℝ := (a 3-a 2)/Real.pi
def rightX (a : Fin 5 → ℝ) : ℝ := (a 0+2*Real.pi-a 4)/Real.pi
def rightY (a : Fin 5 → ℝ) : ℝ := (a 4-a 3)/Real.pi
def fixedGap (a : Fin 5 → ℝ) : ℝ := (a 1-a 0)/Real.pi

theorem gaps_cover (a : Fin 5 → ℝ)
    (h : ∀ i : Fin 4, a i.succ-a i.castSucc ∈ Set.Icc 0 Real.pi)
    (hwrap : a 0+2*Real.pi-a 4 ∈ Set.Icc 0 Real.pi) :
    leftX a ∈ Set.Icc 0 1 ∧ leftY a ∈ Set.Icc 0 1 ∧
      rightX a ∈ Set.Icc 0 1 ∧ rightY a ∈ Set.Icc 0 1 ∧ fixedGap a ∈ Set.Icc 0 1 := by
  have hdiv (x : ℝ) (hx : x ∈ Set.Icc 0 Real.pi) : x/Real.pi ∈ Set.Icc 0 1 :=
    ⟨div_nonneg hx.1 Real.pi_pos.le, (div_le_iff₀ Real.pi_pos).mpr (by simpa only [one_mul] using hx.2)⟩
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  change a 1-a 0 ∈ Set.Icc 0 Real.pi at h₀
  change a 2-a 1 ∈ Set.Icc 0 Real.pi at h₁
  change a 3-a 2 ∈ Set.Icc 0 Real.pi at h₂
  change a 4-a 3 ∈ Set.Icc 0 Real.pi at h₃
  exact ⟨hdiv _ h₁,hdiv _ h₂,hdiv _ hwrap,hdiv _ h₃,hdiv _ h₀⟩

theorem gaps_sum (a : Fin 5 → ℝ) :
    fixedGap a + (leftX a+leftY a) + (rightX a+rightY a) = 2 := by
  unfold fixedGap leftX leftY rightX rightY
  field_simp [Real.pi_ne_zero] <;> ring

theorem vectorInner (v w : E) : ⟪v,w⟫ = ∑ j : Fin 3, v j*w j := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp [RCLike.inner_apply,conj_trivial,mul_comm]

theorem polar_inner (z w a b : ℝ) :
    ⟪polar z a,polar w b⟫ =
      Real.sqrt (1-z^2)*Real.sqrt (1-w^2)*Real.cos (a-b)+z*w := by
  rw [vectorInner,Fin.sum_univ_three,Real.cos_sub]
  simp [polar,xyz] <;> ring

def angularCos (t : ℝ) : ℝ := Real.cos (Real.pi*t)
def angularSin (t : ℝ) : ℝ := Real.sin (Real.pi*t)
def inclination (z : ℝ) : ℝ := Real.arcsin z / Real.pi

theorem inclination_ground {z : ℝ} (hz : z ∈ Set.Icc (-1:ℝ) 1) :
    angularSin (inclination z) = z ∧ angularCos (inclination z) = Real.sqrt (1-z^2) := by
  have ht : Real.pi * inclination z = Real.arcsin z := by
    unfold inclination
    field_simp [Real.pi_ne_zero]
  unfold angularSin angularCos
  rw [ht]
  exact ⟨Real.sin_arcsin hz.1 hz.2,Real.cos_arcsin z⟩

theorem left_angles (a : Fin 5 → ℝ) :
    Real.pi*leftX a = a 2-a 1 ∧ Real.pi*leftY a = a 3-a 2 ∧
      Real.pi*(leftX a+leftY a) = a 3-a 1 := by
  unfold leftX leftY
  constructor
  · field_simp [Real.pi_ne_zero]
  constructor <;> field_simp [Real.pi_ne_zero] <;> ring

theorem right_angles (a : Fin 5 → ℝ) :
    Real.pi*rightX a = a 0+2*Real.pi-a 4 ∧ Real.pi*rightY a = a 4-a 3 ∧
      Real.pi*(rightX a+rightY a) = a 0+2*Real.pi-a 3 := by
  unfold rightX rightY
  constructor
  · field_simp [Real.pi_ne_zero]
  constructor <;> field_simp [Real.pi_ne_zero] <;> ring

theorem fixed_dot (a : Fin 5 → ℝ) (z : Fin 3 → ℝ) :
    ⟪adjacentRep a z 0,adjacentRep a z 1⟫ = angularCos (fixedGap a) := by
  have h : Real.pi*fixedGap a = a 1-a 0 := by unfold fixedGap; field_simp [Real.pi_ne_zero]
  unfold angularCos
  rw [h]
  change ⟪polar 0 (a 0),polar 0 (a 1)⟫ = _
  rw [polar_inner, show a 0-a 1 = -(a 1-a 0) by ring,Real.cos_neg]
  norm_num

/-- The six physical edge classes. The weights of classes 0 through 5 are
    one, one half, two, two, two, and two. -/
def sideDot (a b x y : ℝ) : Fin 6 → ℝ :=
  ![angularCos (2*a),angularCos (2*b),angularCos a*angularCos x,
    angularCos a*angularCos b*angularCos y+angularSin a*angularSin b,
    angularCos a*angularCos b*angularCos y-angularSin a*angularSin b,
    angularCos b*angularCos (x+y)]

def sideCentroid (a b x y : ℝ) : ℝ :=
  angularCos (x+y) + 2*angularCos a*angularCos y + angularCos b

def sideAxialMoment (a b : ℝ) : ℝ :=
  1/6-angularCos (2*a)-angularCos (2*b)/2

end
end Sphere.Proofs.M728Work
