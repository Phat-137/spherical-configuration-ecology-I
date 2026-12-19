import SphereWork.M721.CubeMomentEntries
import SphereWork.M721.PairedForceExact
import Mathlib.Tactic.Ring

/-! Explicit velocity entries of the same second moment, computed from
the actual mirror-preserving tangent. Off-diagonal xz and yz terms
cancel in the coordinate pairs. -/
noncomputable section
namespace Sphere.Proofs.M721Work
open Sphere.Tasks

private def rotatedComp (t X Y dX dY dz w : ℝ) : E :=
  xyz (dX*Real.cos t-dY*Real.sin t-w*(X*Real.sin t+Y*Real.cos t))
      (dX*Real.sin t+dY*Real.cos t+w*(X*Real.cos t-Y*Real.sin t)) dz

def cubeVelocityCoords (b u v x y z w X Y Z db du dv a : ℝ) : Points 8 :=
  let dB := -(b*db/rimRadius b)
  let dU := -(u*du/rimRadius u)
  let dV := -(v*dv/rimRadius v)
  ![rotatedComp 0 a 0 0 0 0 w,rotatedComp 0 a 0 0 0 0 w,
    rotatedComp z (-b) 0 (-db) 0 dB Z,rotatedComp z (-b) 0 (-db) 0 (-dB) Z,
    rotatedComp x u (rimRadius u) du dU 0 X,rotatedComp x u (-rimRadius u) du (-dU) 0 X,
    rotatedComp y (-v) (rimRadius v) (-dv) dV 0 Y,
    rotatedComp y (-v) (-rimRadius v) (-dv) (-dV) 0 Y]

lemma cube_velocity_coords (b u v x y z w X Y Z db du dv a : ℝ) :
    cubeVelocity b u v x y z w X Y Z db du dv a=
      cubeVelocityCoords b u v x y z w X Y Z db du dv a := rfl

theorem cube_moment_speeds_raw (a b u v x y z w X Y Z db du dv : ℝ) :
    let P := fourFixed a b u v x y z
    let S := cubeVelocity b u v x y z w X Y Z db du dv a
    let A := rimRadius b
    let U := rimRadius u
    let V := rimRadius v
    let dA := -(b*db/A)
    let dU := -(u*du/U)
    let dV := -(v*dv/V)
    let sx := Real.sin x
    let sy := Real.sin y
    let sz := Real.sin z
    let cx := Real.cos x
    let cy := Real.cos y
    let cz := Real.cos z
    momentSpeedEntry P S 0 0 =
      4*(b*db*cz^2-b^2*cz*sz*Z+u*du*cx^2+U*dU*sx^2+(U^2-u^2)*cx*sx*X+
        v*dv*cy^2+V*dV*sy^2+(V^2-v^2)*cy*sy*Y) ∧
    momentSpeedEntry P S 2 2=4*A*dA ∧
    momentSpeedEntry P S 0 1=
      2*(a^2*w+2*b*db*cz*sz+b^2*(cz^2-sz^2)*Z+
        2*(u*du-U*dU)*cx*sx+(u^2-U^2)*(cx^2-sx^2)*X+
        2*(v*dv-V*dV)*cy*sy+(v^2-V^2)*(cy^2-sy^2)*Y) ∧
    momentSpeedEntry P S 0 2=0 ∧ momentSpeedEntry P S 1 2=0 := by
  dsimp only
  rw [fourFixed_explicit,cube_velocity_coords]
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp [momentSpeedEntry,explicitCube,cubeVelocityCoords,rotatedComp,Fin.sum_univ_eight,xyz] <;> ring

end Sphere.Proofs.M721Work
