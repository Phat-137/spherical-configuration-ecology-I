import SphereWork.M721.PrincipalAngles
import SphereWork.M721.NearMomentBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Analytic bounds used in the first near-region force error. They use
only the upper bound d≤.1, so the first root's zero lower endpoint is
never used as a divisor. -/
noncomputable section
namespace Sphere.Proofs.M721Work

lemma near_tangent_bound {d x : ℝ} (hd : 0≤d) (hdu : d≤(1:ℝ)/10)
    (hx : |x|<Real.pi/2) (hs : |Real.sin x|≤(1:ℝ)/2*d^2) :
    |Real.sin x/Real.cos x|≤(501:ℝ)/1000*d^2 := by
  have hd2 : d^2≤(1:ℝ)/100 := by
    have h := (sq_le_sq₀ hd (by norm_num)).mpr hdu
    norm_num at h
    exact h
  have hs1 : |Real.sin x|≤(1:ℝ)/200 := by linarith only [hs,hd2]
  have hs2 := (sq_le_sq₀ (abs_nonneg (Real.sin x)) (by norm_num)).mpr hs1
  rw [sq_abs] at hs2
  have hc := principal_cos_pos hx
  have hc0 : (500:ℝ)/501≤Real.cos x := by
    apply (sq_le_sq₀ (by norm_num) hc.le).mp
    nlinarith only [hs2,Real.sin_sq_add_cos_sq x]
  rw [abs_div,abs_of_pos hc]
  apply (div_le_iff₀ hc).mpr
  have hh := mul_le_mul_of_nonneg_left hc0 (mul_nonneg (by norm_num : (0:ℝ)≤501/1000) (sq_nonneg d))
  have he : (501:ℝ)/1000*d^2*(500/501)=1/2*d^2 := by ring
  rw [he] at hh
  exact hs.trans hh

theorem near_shifted_square_sum_abs {a b u v d : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hu : 0≤u) (hv : 0≤v) (hd : 0≤d) (hdu : d≤(1:ℝ)/10)
    (hs : a+b≤(117:ℝ)/100)
    (hu0 : |u-b|≤(1:ℝ)/2*d^2) (hv0 : |v-a|≤(1:ℝ)/2*d^2) :
    |u^2+v^2-a^2-b^2|≤(118:ℝ)/100*d^2 := by
  have hd2 : d^2≤(1:ℝ)/100 := by
    have h := (sq_le_sq₀ hd (by norm_num)).mpr hdu
    norm_num at h
    exact h
  have h1 := mul_le_mul_of_nonneg_right hu0 (add_nonneg hu hb)
  have h2 := mul_le_mul_of_nonneg_right hv0 (add_nonneg hv ha)
  have hu1 := (abs_le.mp hu0).2
  have hv1 := (abs_le.mp hv0).2
  have hRange : u+b+(v+a)≤(236:ℝ)/100 := by linarith only [hu1,hv1,hd2,hs]
  have hR := mul_le_mul_of_nonneg_left hRange (mul_nonneg (by norm_num : (0:ℝ)≤1/2) (sq_nonneg d))
  have hEq : u^2+v^2-a^2-b^2=(u-b)*(u+b)+(v-a)*(v+a) := by ring
  rw [hEq]
  have hh := abs_add_le ((u-b)*(u+b)) ((v-a)*(v+a))
  rw [abs_mul,abs_mul,abs_of_nonneg (add_nonneg hu hb),abs_of_nonneg (add_nonneg hv ha)] at hh
  nlinarith only [h1,h2,hR,hh]

theorem near_vertical_term_dominated {G Gz B i j sx sy sz delta d : ℝ}
    (hb : 0≤B) (hb1 : B≤1/2) (hi : |i|≤1) (hj : |j|≤1)
    (hsx : sx^2≤((501:ℝ)/1000*d^2)^2)
    (hsy : sy^2≤((501:ℝ)/1000*d^2)^2)
    (hsz : sz^2≤((501:ℝ)/1000*d^2)^2)
    (hd : 0≤d) (hdu : d≤(1:ℝ)/10)
    (hdiff : |delta|≤(118:ℝ)/100*d^2)
    (hG : 2*((3:ℝ)/5*d^2-5*((501:ℝ)/1000*d^2)^2)≤G)
    (hZ : Gz=2*(delta+i*sx^2+j*sy^2-B*sz^2)) : -(3*G)≤Gz := by
  have hd2 : d^2≤(1:ℝ)/100 := by
    have h := (sq_le_sq₀ hd (by norm_num)).mpr hdu
    norm_num at h
    exact h
  have gamma : ((501:ℝ)/1000*d^2)^2≤(3:ℝ)/1000*d^2 := by
    have h := mul_le_mul_of_nonneg_right hd2 (sq_nonneg d)
    ring_nf at h ⊢
    linarith only [h,sq_nonneg d]
  have hi0 : (-1:ℝ) ≤ i := (abs_le.mp hi).1
  have hj0 : (-1:ℝ) ≤ j := (abs_le.mp hj).1
  have hδ := (abs_le.mp hdiff).1
  have h1 := mul_le_mul_of_nonneg_right hi0 (sq_nonneg sx)
  have h2 := mul_le_mul_of_nonneg_right hj0 (sq_nonneg sy)
  have h3 := mul_le_mul_of_nonneg_right hb1 (sq_nonneg sz)
  rw [hZ]
  nlinarith only [gamma,hsx,hsy,hsz,hδ,h1,h2,h3,hG,sq_nonneg d]

end Sphere.Proofs.M721Work
