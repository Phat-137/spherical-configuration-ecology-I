import SphereTasks.Part3
import SphereTasks.Part7
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The 28-edge ledger for the M721 numerical certificate.
The explicit coordinates and the unordered-pair decomposition are adapted
from the upstream M722 contribution by qq290637843, pinned at the current
base (M722/Edges.lean, blob 84fa72ca3da4f79df96df75cee7af7cc558c3766).
This module extends the ledger to all 28 edges; it does not depend on M722. -/
namespace Sphere.Proofs.M721Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators
noncomputable section

private lemma inner_xyz (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪xyz x₁ y₁ z₁, xyz x₂ y₂ z₂⟫ = x₁*x₂+y₁*y₂+z₁*z₂ := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [RCLike.inner_apply,conj_trivial,xyz] <;> ring

def explicitCube (a b u v x y z : ℝ) : Points 8 :=
  ![xyz a 0 (rimRadius a), xyz a 0 (-rimRadius a),
    xyz (-b*Real.cos z) (-b*Real.sin z) (rimRadius b),
    xyz (-b*Real.cos z) (-b*Real.sin z) (-rimRadius b),
    xyz (u*Real.cos x-rimRadius u*Real.sin x) (u*Real.sin x+rimRadius u*Real.cos x) 0,
    xyz (u*Real.cos x+rimRadius u*Real.sin x) (u*Real.sin x-rimRadius u*Real.cos x) 0,
    xyz (-v*Real.cos y-rimRadius v*Real.sin y) (-v*Real.sin y+rimRadius v*Real.cos y) 0,
    xyz (-v*Real.cos y+rimRadius v*Real.sin y) (-v*Real.sin y-rimRadius v*Real.cos y) 0]

lemma fourFixed_explicit (a b u v x y z : ℝ) :
    fourFixed a b u v x y z = explicitCube a b u v x y z := by
  funext i
  ext j
  fin_cases i <;> fin_cases j <;> simp [fourFixed,explicitCube,turn,xyz] <;> ring

def tableBase (a b u v : ℝ) : Fin 6 → ℝ :=
  ![u*a,-v*a,-u*b,v*b,rimRadius u*rimRadius v-u*v,-rimRadius u*rimRadius v-u*v]

def tableAmp (a b u v : ℝ) : Fin 6 → ℝ :=
  ![rimRadius u*a,rimRadius v*a,rimRadius u*b,rimRadius v*b,
    u*rimRadius v+v*rimRadius u,v*rimRadius u-u*rimRadius v]

def tableAngle (x y z : ℝ) : Fin 6 → ℝ := ![x,y,x-z,y-z,x-y,x-y]

def tablePlus (a b u v x y z : ℝ) (i : Fin 6) : ℝ :=
  tableBase a b u v i*Real.cos (tableAngle x y z i)+
    tableAmp a b u v i*Real.sin (tableAngle x y z i)

def tableMinus (a b u v x y z : ℝ) (i : Fin 6) : ℝ :=
  tableBase a b u v i*Real.cos (tableAngle x y z i)-
    tableAmp a b u v i*Real.sin (tableAngle x y z i)

lemma sum_pairs_eight (F : Fin 8 → Fin 8 → ℝ) :
    (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j), F i j) =
      F 0 1 + F 0 2 + F 0 3 + F 0 4 + F 0 5 + F 0 6 + F 0 7 + F 1 2 + F 1 3 + F 1 4 + F 1 5 + F 1 6 + F 1 7 + F 2 3 + F 2 4 + F 2 5 + F 2 6 + F 2 7 + F 3 4 + F 3 5 + F 3 6 + F 3 7 + F 4 5 + F 4 6 + F 4 7 + F 5 6 + F 5 7 + F 6 7 := by
  simp only [Fin.sum_univ_eight,Finset.sum_filter,Fin.lt_def,Fin.isValue,
    Fin.val_zero,Fin.val_one,Fin.val_two,
    show (3 : Fin 8).val = 3 from rfl,show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl,show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl]
  norm_num <;> ring

private lemma edge_01 (a b u v x y z : ℝ) (h : a^2≤1) :
    dGram (fourFixed a b u v x y z) 0 1 = 2*a^2-1 := by
  have hr : rimRadius a^2 = 1-a^2 := Real.sq_sqrt (sub_nonneg.mpr h)
  have hs : Real.sin z^2+Real.cos z^2=1 := Real.sin_sq_add_cos_sq _
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub]
  nlinarith only [hr]

private lemma edge_02 (a b u v x y z : ℝ) :
    dGram (fourFixed a b u v x y z) 0 2 = -a*b*Real.cos z+rimRadius a*rimRadius b := by
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub] <;> ring

private lemma edge_03 (a b u v x y z : ℝ) :
    dGram (fourFixed a b u v x y z) 0 3 = -a*b*Real.cos z-rimRadius a*rimRadius b := by
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub] <;> ring

private lemma edge_04 (a b u v x y z : ℝ) :
    dGram (fourFixed a b u v x y z) 0 4 = tableMinus a b u v x y z 0 := by
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub] <;> ring

private lemma edge_05 (a b u v x y z : ℝ) :
    dGram (fourFixed a b u v x y z) 0 5 = tablePlus a b u v x y z 0 := by
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub] <;> ring

private lemma edge_06 (a b u v x y z : ℝ) :
    dGram (fourFixed a b u v x y z) 0 6 = tableMinus a b u v x y z 1 := by
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub] <;> ring

private lemma edge_07 (a b u v x y z : ℝ) :
    dGram (fourFixed a b u v x y z) 0 7 = tablePlus a b u v x y z 1 := by
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub] <;> ring

private lemma edge_12 (a b u v x y z : ℝ) :
    dGram (fourFixed a b u v x y z) 1 2 = -a*b*Real.cos z-rimRadius a*rimRadius b := by
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub] <;> ring

private lemma edge_13 (a b u v x y z : ℝ) :
    dGram (fourFixed a b u v x y z) 1 3 = -a*b*Real.cos z+rimRadius a*rimRadius b := by
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub] <;> ring

private lemma edge_14 (a b u v x y z : ℝ) :
    dGram (fourFixed a b u v x y z) 1 4 = tableMinus a b u v x y z 0 := by
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub] <;> ring

private lemma edge_15 (a b u v x y z : ℝ) :
    dGram (fourFixed a b u v x y z) 1 5 = tablePlus a b u v x y z 0 := by
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub] <;> ring

private lemma edge_16 (a b u v x y z : ℝ) :
    dGram (fourFixed a b u v x y z) 1 6 = tableMinus a b u v x y z 1 := by
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub] <;> ring

private lemma edge_17 (a b u v x y z : ℝ) :
    dGram (fourFixed a b u v x y z) 1 7 = tablePlus a b u v x y z 1 := by
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub] <;> ring

private lemma edge_23 (a b u v x y z : ℝ) (h : b^2≤1) :
    dGram (fourFixed a b u v x y z) 2 3 = 2*b^2-1 := by
  have hr : rimRadius b^2 = 1-b^2 := Real.sq_sqrt (sub_nonneg.mpr h)
  have hs : Real.sin z^2+Real.cos z^2=1 := Real.sin_sq_add_cos_sq _
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub]
  linear_combination b^2*hs-hr

private lemma edge_24 (a b u v x y z : ℝ) :
    dGram (fourFixed a b u v x y z) 2 4 = tablePlus a b u v x y z 2 := by
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub] <;> ring

private lemma edge_25 (a b u v x y z : ℝ) :
    dGram (fourFixed a b u v x y z) 2 5 = tableMinus a b u v x y z 2 := by
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub] <;> ring

private lemma edge_26 (a b u v x y z : ℝ) :
    dGram (fourFixed a b u v x y z) 2 6 = tablePlus a b u v x y z 3 := by
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub] <;> ring

private lemma edge_27 (a b u v x y z : ℝ) :
    dGram (fourFixed a b u v x y z) 2 7 = tableMinus a b u v x y z 3 := by
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub] <;> ring

private lemma edge_34 (a b u v x y z : ℝ) :
    dGram (fourFixed a b u v x y z) 3 4 = tablePlus a b u v x y z 2 := by
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub] <;> ring

private lemma edge_35 (a b u v x y z : ℝ) :
    dGram (fourFixed a b u v x y z) 3 5 = tableMinus a b u v x y z 2 := by
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub] <;> ring

private lemma edge_36 (a b u v x y z : ℝ) :
    dGram (fourFixed a b u v x y z) 3 6 = tablePlus a b u v x y z 3 := by
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub] <;> ring

private lemma edge_37 (a b u v x y z : ℝ) :
    dGram (fourFixed a b u v x y z) 3 7 = tableMinus a b u v x y z 3 := by
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub] <;> ring

private lemma edge_45 (a b u v x y z : ℝ) (h : u^2≤1) :
    dGram (fourFixed a b u v x y z) 4 5 = 2*u^2-1 := by
  have hr : rimRadius u^2 = 1-u^2 := Real.sq_sqrt (sub_nonneg.mpr h)
  have hs : Real.sin x^2+Real.cos x^2=1 := Real.sin_sq_add_cos_sq _
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub]
  linear_combination (u^2-rimRadius u^2)*hs-hr

private lemma edge_46 (a b u v x y z : ℝ) :
    dGram (fourFixed a b u v x y z) 4 6 = tablePlus a b u v x y z 4 := by
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub] <;> ring

private lemma edge_47 (a b u v x y z : ℝ) :
    dGram (fourFixed a b u v x y z) 4 7 = tablePlus a b u v x y z 5 := by
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub] <;> ring

private lemma edge_56 (a b u v x y z : ℝ) :
    dGram (fourFixed a b u v x y z) 5 6 = tableMinus a b u v x y z 5 := by
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub] <;> ring

private lemma edge_57 (a b u v x y z : ℝ) :
    dGram (fourFixed a b u v x y z) 5 7 = tableMinus a b u v x y z 4 := by
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub] <;> ring

private lemma edge_67 (a b u v x y z : ℝ) (h : v^2≤1) :
    dGram (fourFixed a b u v x y z) 6 7 = 2*v^2-1 := by
  have hr : rimRadius v^2 = 1-v^2 := Real.sq_sqrt (sub_nonneg.mpr h)
  have hs : Real.sin y^2+Real.cos y^2=1 := Real.sin_sq_add_cos_sq _
  rw [dGram,fourFixed_explicit]
  simp [explicitCube,inner_xyz,tablePlus,tableMinus,tableAngle,tableBase,tableAmp,Real.sin_sub,Real.cos_sub]
  linear_combination (v^2-rimRadius v^2)*hs-hr

/-- The multiplicities in the C++ table account for every unordered edge,
including the four singleton within-pair contributions. -/
theorem cube_edge_ledger (G : ℝ → ℝ) (a b u v x y z : ℝ)
    (ha : a^2≤1) (hb : b^2≤1) (hu : u^2≤1) (hv : v^2≤1) :
    (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i<j),
      G (dGram (fourFixed a b u v x y z) i j)) =
    2*(G (tablePlus a b u v x y z 0)+G (tableMinus a b u v x y z 0))+
    2*(G (tablePlus a b u v x y z 1)+G (tableMinus a b u v x y z 1))+
    2*(G (tablePlus a b u v x y z 2)+G (tableMinus a b u v x y z 2))+
    2*(G (tablePlus a b u v x y z 3)+G (tableMinus a b u v x y z 3))+
    (G (tablePlus a b u v x y z 4)+G (tableMinus a b u v x y z 4))+
    (G (tablePlus a b u v x y z 5)+G (tableMinus a b u v x y z 5))+
    2*G (-a*b*Real.cos z+rimRadius a*rimRadius b)+
    2*G (-a*b*Real.cos z-rimRadius a*rimRadius b)+
    G (2*a^2-1)+G (2*b^2-1)+G (2*u^2-1)+G (2*v^2-1) := by
  rw [sum_pairs_eight]
  rw [edge_01 _ _ _ _ _ _ _ ha,edge_23 _ _ _ _ _ _ _ hb,
      edge_45 _ _ _ _ _ _ _ hu,edge_67 _ _ _ _ _ _ _ hv]
  simp only [edge_02,edge_03,edge_04,edge_05,edge_06,edge_07,edge_12,edge_13,edge_14,edge_15,edge_16,edge_17,edge_24,edge_25,edge_26,edge_27,edge_34,edge_35,edge_36,edge_37,edge_46,edge_47,edge_56,edge_57]
  ring

end
end Sphere.Proofs.M721Work
