import SphereWork.M721.ActualForceMatrix
import SphereWork.M721.StreamingForces
import SphereWork.M721.TailSuperposition

/-! Scaling every row by the same positive power does not change the
certificate conclusion. This bridge uses the actual signed amplitudes,
including pairs with exactly coincident edge values. -/
noncomputable section
namespace Sphere.Proofs.M721Work
open Sphere.Tasks

theorem actual_row_scaled_tick_sound {G T W : Dyadic} {g a b u v x y z : ℝ}
    (hg : G.encloses g) (hg' : 0<G.lo) (hxg : g≠0) (i : Fin 6) (n : ℕ)
    (ht : T.encloses (1+tableBase a b u v i*Real.cos (tableAngle x y z i)))
    (hw : W.encloses ((tableAmp a b u v i*Real.sin (tableAngle x y z i))^2)) :
    let F := forcePairTicks G T W n
    let V := actualRowState n a b u v x y z i
    F.S.encloses (V.1/g^n) ∧ F.L.encloses (V.2/g^n) := by
  have h := forcePairTicks_sound hg hg' ht hw n
  dsimp only at h ⊢
  rw [scaledPair_exact hxg] at h
  exact h

theorem scaled_actual_form_nonnegative {g : ℝ} (hg : 0<g) (n : ℕ)
    (T : ForceTerms) (P N B : Mat6) (X W D : ℝ)
    (h : 0≤RealForcePacket.value T ((RealForcePacket.actual T).scale (1/g^n))
      X W D (P.eval X W D) (N.eval X W D) (B.eval X W D) 1) :
    0≤(T.fullForceMat P N B).eval X W D := by
  rw [RealForcePacket.value_scale,RealForcePacket.actual_value] at h
  exact scaled_nonnegative hg n (by simpa only [one_div,div_eq_mul_inv,mul_comm,mul_one] using h)

theorem scaled_actual_form_positive {g : ℝ} (hg : 0<g) (n : ℕ)
    (T : ForceTerms) (P N B : Mat6) (X W D : ℝ)
    (h : 0<RealForcePacket.value T ((RealForcePacket.actual T).scale (1/g^n))
      X W D (P.eval X W D) (N.eval X W D) (B.eval X W D) 1) :
    0<(T.fullForceMat P N B).eval X W D := by
  rw [RealForcePacket.value_scale,RealForcePacket.actual_value] at h
  exact scaled_positive hg n (by simpa only [one_div,div_eq_mul_inv,mul_comm,mul_one] using h)

end Sphere.Proofs.M721Work
