import SphereWork.M721.VelocityGeometry
import SphereWork.M721.Spectral
import Mathlib.Tactic.Linarith

/-! Reduction of M721 to the checked numerical force witness. This is the
interface the interval replay must discharge; it is not the final theorem
and no existence claim about the certificate is assumed by the task. -/
noncomputable section
namespace Sphere.Proofs.M721Work
open Sphere.Tasks

def prescribedSpeed (a b u v x y z P N db : ℝ) : Points 8 :=
  let X := Real.sin x/Real.cos x
  let Y := Real.sin y/Real.cos y
  let Z := Real.sin z/Real.cos z
  let ω := (N*Y-P*X+db*Real.sin z)/a
  cubeVelocity b u v x y z ω X Y Z db (P/Real.cos x) (N/Real.cos y) a

def CubeForceCertificate : Prop :=
  ∀ a b u v x y z : ℝ, fourCriticalRegion a b u v x y z →
    Configuration (fourFixed a b u v x y z) →
    ¬ (x=0 ∧ y=0 ∧ z=0) →
    ∃ P N db : ℝ,
      let X := fourFixed a b u v x y z
      let v := prescribedSpeed a b u v x y z P N db
      (∀ n, 0 ≤ edgePowerD X v n) ∧ 0 < edgePowerD X v 1

private lemma radius_sq_lt_one {x : ℝ} (hx : 0<x) (h1 : x<1) : x^2<1 := by
  have h := mul_pos (sub_pos.mpr h1) (show 0<1+x from add_pos (by norm_num) hx)
  nlinarith only [h]

theorem m721_reduces_to_force_certificate (hM401 : M401) (hcert : CubeForceCertificate) : M721 := by
  intro f a b u v x y z hf hreg hX hstationary
  by_contra hangle
  obtain ⟨P,N,db,hproof⟩ := hcert a b u v x y z hreg hX hangle
  dsimp only at hproof
  have hb := radius_sq_lt_one hreg.1 (hreg.2.1.trans hreg.2.2.1)
  have hu := radius_sq_lt_one hreg.2.2.2.1 hreg.2.2.2.2.1
  have hv := radius_sq_lt_one hreg.2.2.2.2.2.1 hreg.2.2.2.2.2.2.1
  let V := prescribedSpeed a b u v x y z P N db
  have ht : Tangent (fourFixed a b u v x y z) V := by
    unfold V prescribedSpeed
    apply cubeVelocity_tangent <;> assumption
  have hm := cubeVelocity_mirror hX
    ((N*(Real.sin y/Real.cos y)-P*(Real.sin x/Real.cos x)+db*Real.sin z)/a)
    (Real.sin x/Real.cos x) (Real.sin y/Real.cos y) (Real.sin z/Real.cos z)
    db (P/Real.cos x) (N/Real.cos y)
  have hvm : ∀ i j, reflection mirrorNormal (fourFixed a b u v x y z i)=
      fourFixed a b u v x y z j → reflection mirrorNormal (V i)=V j := by
    simpa only [V,prescribedSpeed] using hm
  have hs : firstVar f (fourFixed a b u v x y z) V = 0 := hstationary V ht hvm
  have hp : 0 < firstVar f (fourFixed a b u v x y z) V :=
    firstVar_pos_of_power_certificate hM401 hf hX hproof.1 ⟨1,hproof.2⟩
  rw [hs] at hp
  exact (lt_irrefl _ hp).elim

end Sphere.Proofs.M721Work
