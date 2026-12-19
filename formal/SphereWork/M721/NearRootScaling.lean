import SphereWork.M721.NearMomentBound
import SphereWork.M721.RootBoxes
import SphereWork.M721.CheckedBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The near-degree-one penalty divides by a strictly positive lower
ratio obtained from the *upper* squared radius of the current cell.
The calculation remains valid on the first cell, whose lower endpoint
is zero; the actual parameter has strictly positive radial gap. -/
noncomputable section
namespace Sphere.Proofs.M721Work

def nearRatioFloor (D : ℝ) : ℝ :=
  2*((3:ℝ)/5-5*((501:ℝ)/1000)^2*D)/(((501:ℝ)/1000)^2*D)

def rootUpperSquare (i : Fin 20) : ℝ :=
  Dyadic.tickValue (nearRoot i).squareInterval.hi

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
lemma near_root_upper_square_tick : ∀ i : Fin 20,
    1000*(nearRoot i).squareInterval.hi≤11*Dyadic.S := by
  decide +kernel

lemma rootUpperSquare_le (i : Fin 20) : rootUpperSquare i≤(11:ℝ)/1000 := by
  have h : (1000:ℝ)*((nearRoot i).squareInterval.hi:ℝ)≤11*Dyadic.scale := by
    unfold Dyadic.scale
    exact_mod_cast near_root_upper_square_tick i
  unfold rootUpperSquare Dyadic.tickValue
  apply (div_le_iff₀ Dyadic.scale_pos).mpr
  nlinarith only [h]

theorem near_ratio_floor_pos {D : ℝ} (hD : 0<D) (hUp : D≤(11:ℝ)/1000) :
    0<nearRatioFloor D := by
  unfold nearRatioFloor
  have hp : 0<(3:ℝ)/5-5*((501:ℝ)/1000)^2*D := by
    norm_num at hUp ⊢
    linarith only [hUp]
  exact div_pos (mul_pos (by norm_num) hp) (mul_pos (by norm_num) hD)

theorem near_root_force_scaling {G d : ℝ} {i : Fin 20} (hd : 0<d)
    (hI : (nearRoot i).encloses d)
    (hG : 2*((3:ℝ)/5*d^2-5*((501:ℝ)/1000*d^2)^2)≤G) :
    0<nearRatioFloor (rootUpperSquare i) ∧
    ((501:ℝ)/1000*d^2)^2*nearRatioFloor (rootUpperSquare i)≤G ∧ 0<G := by
  have hdU : d^2≤rootUpperSquare i :=
    Dyadic.upper_value (Dyadic.squareInterval_sound hI)
  have hd2 : 0<d^2 := pow_pos hd _
  have hratio := near_ratio_floor_pos (hd2.trans_le hdU) (rootUpperSquare_le i)
  have hp : 0<((501:ℝ)/1000*d^2)^2 :=
    pow_pos (mul_pos (by norm_num) hd2) _
  have hLo : nearRatioFloor (rootUpperSquare i)≤G/((501:ℝ)/1000*d^2)^2 :=
    nearMoment_ratio_lower hd (by norm_num : (0:ℝ)<501/1000) hdU hG
  have H := (le_div_iff₀ hp).mp hLo
  rw [mul_comm] at H
  exact ⟨hratio,H,(mul_pos hp hratio).trans_le H⟩

end Sphere.Proofs.M721Work
