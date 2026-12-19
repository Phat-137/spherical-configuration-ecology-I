import SphereWork.M721.RadialCoordinates
import SphereWork.M721.RootBoxes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Connect the precise theorem-side parameter hypotheses to the checker
roots. The first family's endpoint at d = 0 is in the closed grid but no
actual input has d = 0; the normalized ratios are used only for real d > 0. -/
noncomputable section
namespace Sphere.Proofs.M721Work
open Sphere.Tasks

def middlePoint (a b u v : ℝ) : CubePoint :=
  ![radialGap a b,radialD0 a b,radialU a b u,radialV a b v]

def outerPoint (a b u v : ℝ) : CubePoint :=
  ![a,b,u,v]

lemma tiny_theorem_in_roots {a b u v x y z : ℝ} (h : fourSmall a b u v x y z) :
    ∃ i : Fin 20, (nearRoot i).encloses (radialGap a b) ∧
      (band1000 (-900) 900).encloses (radialD0 a b) := by
  unfold fourSmall at h
  dsimp only at h
  have hgap : 0<radialGap a b := h.1
  have hab : b<a := sub_pos.mp hgap
  have had : |radialD0 a b| ≤ 0.9 := radial_abs_normalize hab h.2.2.1
  have hdu : radialGap a b≤(1:ℝ)/10 := by
    simpa only [radialGap,show (0.10:ℝ)=1/10 by norm_num] using h.2.1
  obtain ⟨i,hi⟩ := near_roots_cover hgap.le hdu
  refine ⟨i,hi,band_sound ?_ ?_⟩
  · have hz := (abs_le.mp had).1
    norm_num at *
    exact hz
  · have hz := (abs_le.mp had).2
    norm_num at *
    exact hz

lemma middle_theorem_in_roots {a b u v x y z : ℝ} (h : fourMiddle a b u v x y z) :
    ∃ i : Fin 12, (middleRoot i).Contains (middlePoint a b u v) := by
  unfold fourMiddle at h
  dsimp only at h
  have hgap : 0<radialGap a b := by
    have h1 : (0:ℝ)<0.10 := by norm_num
    exact h1.trans_le h.1
  have hsq : 0<(radialGap a b)^2 := sq_pos_of_ne_zero hgap.ne'
  have h0 : (1:ℝ)/4≤radialD0 a b := by
    apply (le_div_iff₀ hsq).mpr
    simpa only [radialGap,show (0.25:ℝ)=1/4 by norm_num] using h.2.2.1.1
  have h0' : radialD0 a b≤(3:ℝ)/4 := by
    apply (div_le_iff₀ hsq).mpr
    simpa only [radialGap,show (0.75:ℝ)=3/4 by norm_num] using h.2.2.1.2
  have hU : |radialU a b u|≤0.20 := radial_abs_normalize (sub_pos.mp hgap) h.2.2.2.2.1
  have hV : |radialV a b v|≤0.20 := radial_abs_normalize (sub_pos.mp hgap) h.2.2.2.2.2.1
  have hdl : (1:ℝ)/10 ≤ radialGap a b := by
    simpa only [radialGap,show (0.10:ℝ)=1/10 by norm_num] using h.1
  have hdu : radialGap a b ≤ (2:ℝ)/5 := by
    simpa only [radialGap,show (0.40:ℝ)=2/5 by norm_num] using h.2.1
  obtain ⟨i,hi⟩ := middle_d_cover hdl hdu
  refine ⟨i,?_⟩
  intro j
  have h₂ : (band1000 250 750).encloses (radialD0 a b) :=
    band_sound (by norm_num; exact h0) (by norm_num; exact h0')
  have h₃ : (band1000 (-200) 200).encloses (radialU a b u) :=
    band_sound (by norm_num at *; exact (abs_le.mp hU).1)
      (by norm_num at *; exact (abs_le.mp hU).2)
  have h₄ : (band1000 (-200) 200).encloses (radialV a b v) :=
    band_sound (by norm_num at *; exact (abs_le.mp hV).1)
      (by norm_num at *; exact (abs_le.mp hV).2)
  fin_cases j
  · exact hi
  · exact h₂
  · exact h₃
  · exact h₄

lemma outer_theorem_in_roots {a b u v x y z : ℝ} (h : fourLarge a b u v x y z) :
    ∃ i : Fin 6, (outerRoot i).Contains (outerPoint a b u v) := by
  have hb := h.2.2.1
  have hu := h.2.2.2.1
  have hv := h.2.1
  have hdl : (746:ℝ)/1000 ≤ a := by
    simpa only [show (0.746:ℝ)=746/1000 by norm_num] using h.1.1
  have hdu : a ≤ (817:ℝ)/1000 := by
    simpa only [show (0.817:ℝ)=817/1000 by norm_num] using h.1.2
  obtain ⟨i,hi⟩ := outer_a_cover hdl hdu
  refine ⟨i,?_⟩
  intro j
  have h₂ : (band1000 312 425).encloses b :=
    band_sound (by norm_num at *; exact hb.1) (by norm_num at *; exact hb.2)
  have h₃ : (band1000 312 425).encloses u :=
    band_sound (by norm_num at *; exact hu.1) (by norm_num at *; exact hu.2)
  have h₄ : (band1000 746 817).encloses v :=
    band_sound (by norm_num at *; exact hv.1) (by norm_num at *; exact hv.2)
  fin_cases j
  · exact hi
  · exact h₂
  · exact h₃
  · exact h₄

end Sphere.Proofs.M721Work
