import SphereWork.M721.WeightedPhysical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two mirror-height rows and the four within-pair edges in the
same weighted derivative ledger as the six paired rows. -/
noncomputable section
namespace Sphere.Proofs.M721Work
open Sphere.Tasks
open scoped RealInnerProductSpace

private lemma inner_xyz_special (x y z x' y' z' : ℝ) :
    ⟪xyz x y z,xyz x' y' z'⟫=x*x'+y*y'+z*z' := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [RCLike.inner_apply,conj_trivial,xyz] <;> ring

lemma two_mirror_values (a b u v x y z : ℝ) :
    let X := fourFixed a b u v x y z
    dGram X 0 2 = -a*b*Real.cos z+rimRadius a*rimRadius b ∧
    dGram X 0 3 = -a*b*Real.cos z-rimRadius a*rimRadius b := by
  dsimp only
  rw [dGram,dGram,fourFixed_explicit]
  constructor <;> simp [explicitCube,inner_xyz_special] <;> ring

lemma within_values_234567 (a b u v x y z : ℝ) (hb : b^2≤1) (hu : u^2≤1) (hv : v^2≤1) :
    let X := fourFixed a b u v x y z
    dGram X 2 3 = 2*b^2-1 ∧ dGram X 4 5 = 2*u^2-1 ∧ dGram X 6 7 = 2*v^2-1 := by
  have H (p : ℝ) (hp : p^2≤1) : rimRadius p^2=1-p^2 := Real.sq_sqrt (sub_nonneg.mpr hp)
  dsimp only
  rw [dGram,dGram,dGram,fourFixed_explicit]
  refine ⟨?_,?_,?_⟩
  · simp [explicitCube,inner_xyz_special]
    linear_combination b^2*Real.sin_sq_add_cos_sq z-H b hb
  · simp [explicitCube,inner_xyz_special]
    linear_combination (u^2-rimRadius u^2)*Real.sin_sq_add_cos_sq x-H u hu
  · simp [explicitCube,inner_xyz_special]
    linear_combination (v^2-rimRadius v^2)*Real.sin_sq_add_cos_sq y-H v hv

theorem special_weighted_sum (n : ℕ) (a b u v x y z omega X Y Z db du dv : ℝ)
    (hb : b^2<1) (hu : u^2<1) (hv : v^2<1) :
    let F := cubeWeightedEdge n a b u v x y z omega X Y Z db du dv
    let S6 := (1-a*b*Real.cos z+rimRadius a*rimRadius b)^n
    let S7 := (1-a*b*Real.cos z-rimRadius a*rimRadius b)^n
    let S8 := (2*u^2)^n
    let S9 := (2*v^2)^n
    let S10 := (2*b^2)^n
    2*(F 0 2+F 0 3)+F 0 1+F 2 3+F 4 5+F 6 7 =
      2*((S6+S7)*(a*b*Real.sin z*(Z-omega)-a*Real.cos z*db)-
        (S6-S7)*(b*rimRadius a/rimRadius b)*db+
        2*b*S10*db+2*u*S8*du+2*v*S9*dv) := by
  obtain ⟨h02,h03⟩ := two_mirror_values a b u v x y z
  obtain ⟨h23,h45,h67⟩ := within_values_234567 a b u v x y z hb.le hu.le hv.le
  obtain ⟨d02,d03,_,_⟩ := extreme_pair_speed a b u v x y z omega X Y Z db du dv
  obtain ⟨d01,d23,d45,d67⟩ := within_pair_speeds a b u v x y z omega X Y Z db du dv hb hu hv
  change edgeD (fourFixed a b u v x y z) (cubeVelocity b u v x y z omega X Y Z db du dv a) 0 2=
    a*b*Real.sin z*(Z-omega)+(-a*Real.cos z-1*(b*rimRadius a/rimRadius b))*db at d02
  change edgeD (fourFixed a b u v x y z) (cubeVelocity b u v x y z omega X Y Z db du dv a) 0 3=
    a*b*Real.sin z*(Z-omega)+(-a*Real.cos z-(-1)*(b*rimRadius a/rimRadius b))*db at d03
  dsimp only [cubeWeightedEdge]
  rw [h02,h03,h23,h45,h67,d02,d03,d01,d23,d45,d67,mul_zero]
  have hA : 1+(-a*b*Real.cos z+rimRadius a*rimRadius b)=1-a*b*Real.cos z+rimRadius a*rimRadius b := by ring
  have hB : 1+(-a*b*Real.cos z-rimRadius a*rimRadius b)=1-a*b*Real.cos z-rimRadius a*rimRadius b := by ring
  have hs (t : ℝ) : 1+(2*t^2-1)=2*t^2 := by ring
  rw [hA,hB,hs,hs,hs]
  ring

end Sphere.Proofs.M721Work
