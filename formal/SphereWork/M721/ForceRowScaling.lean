import SphereWork.M721.LowerPacketSound
import SphereWork.M721.ScaledForceReduction

/-! The finite verifier scales all eleven powers and their row
derivatives by the same positive factor. Radial and angular force
assembly are linear in those row values, not in the geometry. -/
noncomputable section
namespace Sphere.Proofs.M721Work.ForceTerms

def scaleRows (T : ForceTerms) (s : ℝ) : ForceTerms :=
  {T with
    S := fun i => s*T.S i
    C := fun i => s*T.C i
    J := fun i => s*T.J i
    lat2 := s*T.lat2
    lat3 := s*T.lat3}

lemma angular_scaleRows (T : ForceTerms) (s : ℝ) :
    (T.scaleRows s).angularH=s*T.angularH := by
  simp only [angularH,scaleRows,div_eq_mul_inv]
  ring

lemma radialP_scaleRows (T : ForceTerms) (s : ℝ) :
    (T.scaleRows s).radialP=s*T.radialP := by
  simp only [radialP]
  rw [angular_scaleRows]
  simp only [scaleRows,div_eq_mul_inv]
  ring

lemma radialN_scaleRows (T : ForceTerms) (s : ℝ) :
    (T.scaleRows s).radialN=s*T.radialN := by
  simp only [radialN]
  rw [angular_scaleRows]
  simp only [scaleRows,div_eq_mul_inv]
  ring

lemma radialB_scaleRows (T : ForceTerms) (s : ℝ) :
    (T.scaleRows s).radialB=s*T.radialB := by
  simp only [radialB]
  rw [angular_scaleRows]
  simp only [scaleRows,div_eq_mul_inv]
  ring

theorem full_eval_scaleRows (T : ForceTerms) (s : ℝ) (P N B : Mat6) (X W D : ℝ) :
    ((T.scaleRows s).fullForceMat P N B).eval X W D=s*(T.fullForceMat P N B).eval X W D := by
  rw [full_force_matrix_exact,full_force_matrix_exact]
  rw [radialP_scaleRows,radialN_scaleRows,radialB_scaleRows]
  simp only [scaleRows,div_eq_mul_inv]
  ring

theorem finite_scaled_rows_correct (T : ForceTerms) (P N B : Mat6) (X W D : ℝ)
    (g : ℝ) (n : ℕ) :
    ((T.scaleRows ((g^n)⁻¹)).fullForceMat P N B).eval X W D=
      (T.fullForceMat P N B).eval X W D/g^n := by
  rw [full_eval_scaleRows,div_eq_mul_inv,mul_comm]

end Sphere.Proofs.M721Work.ForceTerms
