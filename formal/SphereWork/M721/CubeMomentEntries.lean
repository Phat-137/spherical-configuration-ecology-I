import SphereWork.M721.FirstMomentTrace
import SphereWork.M721.NearMomentBound
import Mathlib.Tactic.LinearCombination

/-! Exact (real) second-moment entries of the four-fixed-point family.
The xz and yz terms cancel by the mirrored pairs. -/
noncomputable section
namespace Sphere.Proofs.M721Work
open Sphere.Tasks

theorem cube_moment_entries_raw (a b u v x y z : ℝ) :
    let X := fourFixed a b u v x y z
    let A := rimRadius a
    let B := rimRadius b
    let U := rimRadius u
    let V := rimRadius v
    let sx := Real.sin x
    let sy := Real.sin y
    let sz := Real.sin z
    let cx := Real.cos x
    let cy := Real.cos y
    let cz := Real.cos z
    momentEntry X 0 0=2*(a^2+b^2*cz^2+u^2*cx^2+U^2*sx^2+v^2*cy^2+V^2*sy^2) ∧
    momentEntry X 1 1=2*(b^2*sz^2+u^2*sx^2+U^2*cx^2+v^2*sy^2+V^2*cy^2) ∧
    momentEntry X 2 2=2*(A^2+B^2) ∧
    momentEntry X 0 1=2*(b^2*cz*sz+(u^2-U^2)*cx*sx+(v^2-V^2)*cy*sy) ∧
    momentEntry X 0 2=0 ∧ momentEntry X 1 2=0 := by
  dsimp only
  rw [fourFixed_explicit]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    simp [momentEntry,explicitCube,Fin.sum_univ_eight,xyz] <;> ring

private lemma radius_square (p : ℝ) (h : p^2≤1) : rimRadius p^2=1-p^2 :=
  Real.sq_sqrt (sub_nonneg.mpr h)

theorem cube_moment_entries_main (a b u v x y z : ℝ)
    (ha : a^2≤1) (hb : b^2≤1) (hu : u^2≤1) (hv : v^2≤1) :
    let X := fourFixed a b u v x y z
    let s := Real.sin x
    let t := Real.sin y
    let w := Real.sin z
    let i := 1-2*u^2
    let j := 1-2*v^2
    momentEntry X 0 0-momentEntry X 1 1=nearMomentG a b u v s t w ∧
    momentEntry X 2 2-momentEntry X 1 1=
      2*(u^2+v^2-a^2-b^2+i*s^2+j*t^2-b^2*w^2) ∧
    momentEntry X 0 1/2=-i*Real.cos x*s-j*Real.cos y*t+b^2*Real.cos z*w := by
  dsimp only
  obtain ⟨h0,h1,h2,h3,_,_⟩ := cube_moment_entries_raw a b u v x y z
  rw [h0,h1,h2,h3]
  simp only [radius_square a ha,radius_square b hb,radius_square u hu,radius_square v hv,nearMomentG]
  constructor
  · linear_combination (-2+4*u^2)*Real.sin_sq_add_cos_sq x +
      (-2+4*v^2)*Real.sin_sq_add_cos_sq y + 2*b^2*Real.sin_sq_add_cos_sq z
  · constructor
    · linear_combination (-2+2*u^2)*Real.sin_sq_add_cos_sq x +
        (-2+2*v^2)*Real.sin_sq_add_cos_sq y
    · ring

end Sphere.Proofs.M721Work
