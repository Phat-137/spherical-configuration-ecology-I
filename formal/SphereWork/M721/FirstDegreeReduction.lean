import SphereWork.M721.CubeMomentSpeeds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Trace reduction for a mirror configuration. The two mixed entries
against the mirror normal vanish, and tangency supplies the zero trace
of the differential second moment. -/
noncomputable section
namespace Sphere.Proofs.M721Work
open Sphere.Tasks
open scoped BigOperators RealInnerProductSpace

lemma momentEntry_symm (X : Points 8) (p q : Fin 3) :
    momentEntry X p q=momentEntry X q p := by
  unfold momentEntry
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma momentSpeedEntry_symm (X V : Points 8) (p q : Fin 3) :
    momentSpeedEntry X V p q=momentSpeedEntry X V q p := by
  unfold momentSpeedEntry
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma momentSpeed_trace_zero (X V : Points 8) (hV : Tangent X V) :
    momentSpeedEntry X V 0 0+momentSpeedEntry X V 1 1+momentSpeedEntry X V 2 2=0 := by
  have h : (∑ p : Fin 3,momentSpeedEntry X V p p)=0 := by
    unfold momentSpeedEntry
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i hi
    have he : (∑ p : Fin 3, X i p*V i p)=0 := by
      have hv := hV i
      rw [PiLp.inner_apply] at hv
      simpa [RCLike.inner_apply,conj_trivial,mul_comm] using hv
    have h' : (∑ p : Fin 3, (V i p*X i p+X i p*V i p))=2*(∑ p : Fin 3, X i p*V i p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    rw [h',he,mul_zero]
  rw [Fin.sum_univ_three] at h
  exact h

theorem firstDegree_mirror_formula (X V : Points 8) (hV : Tangent X V)
    (h02 : momentEntry X 0 2=0) (h12 : momentEntry X 1 2=0)
    {b db : ℝ} (h22 : momentSpeedEntry X V 2 2=-4*b*db) :
    let G := momentEntry X 0 0-momentEntry X 1 1
    let Gz := momentEntry X 2 2-momentEntry X 1 1
    let M := momentSpeedEntry X V 0 0/4
    let J := momentEntry X 0 1/2
    let Jd := momentSpeedEntry X V 0 1/2
    edgePowerD X V 1/2=edgePowerD X V 0/2+G*M-Gz*b*db+2*J*Jd := by
  have h21 : momentEntry X 2 1=0 := (momentEntry_symm X 2 1).trans h12
  have h20 : momentEntry X 2 0=0 := (momentEntry_symm X 2 0).trans h02
  have h11 : momentSpeedEntry X V 1 1= -momentSpeedEntry X V 0 0-momentSpeedEntry X V 2 2 := by
    linarith only [momentSpeed_trace_zero X V hV]
  have ht : (∑ p : Fin 3, ∑ q : Fin 3, momentEntry X p q*momentSpeedEntry X V p q) =
    momentEntry X 0 0*momentSpeedEntry X V 0 0+momentEntry X 1 1*momentSpeedEntry X V 1 1+
      momentEntry X 2 2*momentSpeedEntry X V 2 2+2*momentEntry X 0 1*momentSpeedEntry X V 0 1 := by
    simp only [Fin.sum_univ_three]
    rw [h02,h12,h20,h21,momentEntry_symm X 1 0,momentSpeedEntry_symm X V 1 0]
    ring
  dsimp only
  rw [exact_force_degree_one X V hV,ht,h11,h22]
  ring

end Sphere.Proofs.M721Work
