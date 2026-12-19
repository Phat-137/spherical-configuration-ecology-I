import SphereWork.M721.ForceMatrix
import SphereWork.M721.QuadraticTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Elementary absolute row-sum bounds for the error remainder in the
near first-degree force. All estimates include the vanishing-angle case. -/
noncomputable section
namespace Sphere.Proofs.M721Work

private lemma two_cross_abs (x y c : ℝ) :
    |2*c*x*y| ≤ |c| * (x^2+y^2) := by
  have h : 2*|x| * |y|≤x^2+y^2 := by
    nlinarith only [sq_nonneg (|x| - |y|),sq_abs x,sq_abs y]
  have he : |2*c*x*y|= |c| * (2*|x| * |y|) := by rw [abs_mul,abs_mul,abs_mul]; norm_num; ring
  rw [he]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg c)

theorem quad3_abs_row_bound {a b c d e f r : ℝ}
    (h1 : |a| + |d| + |e|≤r) (h2 : |b| + |d| + |f|≤r)
    (h3 : |c| + |e| + |f|≤r) (x y z : ℝ) :
    |quad3 a b c d e f x y z|≤r*(x^2+y^2+z^2) := by
  have hd := two_cross_abs x y d
  have he := two_cross_abs x z e
  have hf := two_cross_abs y z f
  have hA :
      |a*x^2+b*y^2+c*z^2+2*d*x*y+2*e*x*z+2*f*y*z|≤
        |a*x^2| + |b*y^2| + |c*z^2| + |2*d*x*y| + |2*e*x*z| + |2*f*y*z| := by
    let A := a*x^2
    let B := b*y^2
    let C := c*z^2
    let D := 2*d*x*y
    let E := 2*e*x*z
    let F := 2*f*y*z
    have h1 := abs_add_le A B
    have h2 := (abs_add_le (A+B) C).trans (add_le_add_left h1 |C|)
    have h3 := (abs_add_le (A+B+C) D).trans (add_le_add_left h2 |D|)
    have h4 := (abs_add_le (A+B+C+D) E).trans (add_le_add_left h3 |E|)
    exact (abs_add_le (A+B+C+D+E) F).trans (add_le_add_left h4 |F|)
  rw [abs_mul a,abs_mul b,abs_mul c,abs_of_nonneg (sq_nonneg x),
    abs_of_nonneg (sq_nonneg y),abs_of_nonneg (sq_nonneg z)] at hA
  have hx := mul_le_mul_of_nonneg_right h1 (sq_nonneg x)
  have hy := mul_le_mul_of_nonneg_right h2 (sq_nonneg y)
  have hz := mul_le_mul_of_nonneg_right h3 (sq_nonneg z)
  have heq : quad3 a b c d e f x y z=
      a*x^2+b*y^2+c*z^2+2*d*x*y+2*e*x*z+2*f*y*z := by
    unfold quad3
    ring
  rw [heq]
  nlinarith only [hA,hd,he,hf,hx,hy,hz]

lemma tangent_norm_near {gamma X Y Z : ℝ} (hgamma : 0≤gamma)
    (hx : |X|≤gamma) (hy : |Y|≤gamma) (hz : |Z|≤gamma) :
    let W := Y-Z
    let D := X-Y
    let R := X^2+W^2+D^2
    let s := Real.sqrt R
    |X|≤s ∧ |Y|≤(3/2:ℝ)*s ∧ |Z|≤2*s ∧ s≤3*gamma ∧ R≤3*gamma*s := by
  dsimp only
  let R := X^2+(Y-Z)^2+(X-Y)^2
  let s := Real.sqrt R
  have hR : 0≤R := add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hs : 0≤s := Real.sqrt_nonneg R
  have hr : s^2=R := Real.sq_sqrt hR
  have hSq (a b : ℝ) (hb : 0≤b) (h : a^2≤b^2) : |a|≤b := by
    apply (sq_le_sq₀ (abs_nonneg a) hb).mp
    simpa only [sq_abs] using h
  have ha : |X|≤s := hSq X s hs (by rw [hr]; dsimp only [R]; nlinarith only [sq_nonneg (Y-Z),sq_nonneg (X-Y)])
  have hy' : |Y|≤(3/2:ℝ)*s := by
    apply hSq Y _ (mul_nonneg (by norm_num) hs)
    have hz := sq_nonneg (X+(X-Y))
    have hW := sq_nonneg (Y-Z)
    rw [mul_pow,hr]
    dsimp only [R]
    nlinarith only [hz,hW,sq_nonneg X,sq_nonneg (X-Y)]
  have hz' : |Z|≤2*s := by
    apply hSq Z _ (mul_nonneg (by norm_num) hs)
    have he : Z=X-(X-Y)-(Y-Z) := by ring
    have h3 := three_square_bound X (-(X-Y)) (-(Y-Z))
    rw [mul_pow,hr]
    have hEq : Z=X+(-(X-Y))+(-(Y-Z)) := by ring
    rw [← hEq] at h3
    simp only [neg_sq] at h3
    dsimp only [R]
    nlinarith only [h3,sq_nonneg X,sq_nonneg (Y-Z),sq_nonneg (X-Y)]
  have hW : |Y-Z|≤2*gamma := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg,two_mul]; exact add_le_add hy hz)
  have hD : |X-Y|≤2*gamma := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg,two_mul]; exact add_le_add hx hy)
  have hg : s≤3*gamma := by
    apply (sq_le_sq₀ hs (mul_nonneg (by norm_num) hgamma)).mp
    rw [hr]
    have h0 := (sq_le_sq₀ (abs_nonneg X) hgamma).mpr hx
    have h1 := (sq_le_sq₀ (abs_nonneg (Y-Z)) (mul_nonneg (by norm_num) hgamma)).mpr hW
    have h2 := (sq_le_sq₀ (abs_nonneg (X-Y)) (mul_nonneg (by norm_num) hgamma)).mpr hD
    simp only [sq_abs] at h0 h1 h2
    dsimp only [R]
    nlinarith only [h0,h1,h2]
  have hg' : R≤3*gamma*s := by
    rw [←hr,pow_two]
    exact mul_le_mul_of_nonneg_right hg hs
  exact ⟨ha,hy',hz',hg,hg'⟩

end Sphere.Proofs.M721Work
