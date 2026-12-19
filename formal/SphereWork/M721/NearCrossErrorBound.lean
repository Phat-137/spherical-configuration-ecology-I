import SphereWork.M721.PrescribedFirstDegree
import SphereWork.M721.NearErrorNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise absolute control of all six terms of the near Q1 remainder.
The norm comes from the actual three tangent coordinates, so this proof
also applies to arbitrarily small positive radial gaps. -/
noncomputable section
namespace Sphere.Proofs.M721Work

private lemma abs_six_add (a b c d e f : ℝ) :
    |a+b+c+d+e+f|≤|a| + |b| + |c| + |d| + |e| + |f| := by
  have h1 := abs_add_le a b
  have h2 := (abs_add_le (a+b) c).trans (add_le_add_left h1 |c|)
  have h3 := (abs_add_le (a+b+c) d).trans (add_le_add_left h2 |d|)
  have h4 := (abs_add_le (a+b+c+d) e).trans (add_le_add_left h3 |e|)
  exact (abs_add_le (a+b+c+d+e) f).trans (add_le_add_left h4 |f|)

private lemma abs_quad_angle_bound {gamma eta A s t : ℝ} (hg : 0≤gamma) (hs : |s|≤gamma)
    (ht : |t|≤eta) : |A*s^2*t|≤|A| * gamma^2*eta := by
  have hp : s^2≤gamma^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg s) hg).mpr hs
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg s)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hp (abs_nonneg A)) ht
    (abs_nonneg t) (mul_nonneg (abs_nonneg A) (sq_nonneg gamma))

private lemma abs_linear_angle_bound {gamma R s A w q F : ℝ}
    (hg : 0≤gamma) (hR : 0≤R) (hw : 0≤w) (hq : 0≤q)
    (hA : |A|≤w) (hs : |s|≤gamma) (hF : |F|≤q*R) :
    |A*s*F|≤w*gamma*q*R := by
  rw [abs_mul,abs_mul]
  have h := mul_le_mul (mul_le_mul hA hs (abs_nonneg s) hw) hF (abs_nonneg F)
    (mul_nonneg hw hg)
  simpa only [mul_assoc] using h

set_option maxHeartbeats 650000 in
theorem bounded_first_cross_error
    {a b u v x y z X Y Z P N db gamma pStar nStar : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hu : 0≤u) (hv : 0≤v)
    (hx : |x|<Real.pi/2) (hy : |y|<Real.pi/2) (hz : |z|<Real.pi/2)
    (h0 : 0≤gamma) (hX : |X|≤gamma) (hY : |Y|≤gamma) (hZ : |Z|≤gamma)
    (hsx : |Real.sin x|≤gamma) (hsy : |Real.sin y|≤gamma) (hsz : |Real.sin z|≤gamma)
    (hp0 : 0≤pStar) (hn0 : 0≤nStar)
    (hp : |P|≤pStar*(X^2+(Y-Z)^2+(X-Y)^2))
    (hn : |N|≤nStar*(X^2+(Y-Z)^2+(X-Y)^2))
    (hdb : db=-(X^2+(Y-Z)^2+(X-Y)^2)/100) :
    let R := X^2+(Y-Z)^2+(X-Y)^2
    let C := 2*|1-2*u^2| + 3*|1-2*v^2| + 4*b^2+
       3*((4*u+a/Real.cos x)*pStar+(4*v+a/Real.cos y)*nStar+(2*b+a)/100)
    (firstCrossError a b u v x y z X Y Z P N db)^2≤C^2*gamma^4*R := by
  let R := X^2+(Y-Z)^2+(X-Y)^2
  let t := Real.sqrt R
  let A := 4*u+a/Real.cos x
  let B := 4*v+a/Real.cos y
  let D := 2*b+a
  let i := 1-2*u^2
  let j := 1-2*v^2
  let C := 2*|i| + 3*|j| + 4*b^2+3*(A*pStar+B*nStar+D/100)
  have hR : 0≤R := add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have ht : 0≤t := Real.sqrt_nonneg R
  have ht2 : t^2=R := Real.sq_sqrt hR
  obtain ⟨hx0,hy0,hz0,_,hR0⟩ := tangent_norm_near h0 hX hY hZ
  have haCx : 0≤a/Real.cos x := div_nonneg ha (principal_cos_pos hx).le
  have haCy : 0≤a/Real.cos y := div_nonneg ha (principal_cos_pos hy).le
  have hA : 0≤A := add_nonneg (mul_nonneg (by norm_num) hu) haCx
  have hB : 0≤B := add_nonneg (mul_nonneg (by norm_num) hv) haCy
  have hD : 0≤D := add_nonneg (mul_nonneg (by norm_num) hb) ha
  have haX : |4*u-a/Real.cos x|≤A := by
    have hu' : 0≤4*u := mul_nonneg (by norm_num) hu
    rw [sub_eq_add_neg]
    calc
      _ ≤ |4*u| + |-(a/Real.cos x)| := abs_add_le _ _
      _ = _ := by rw [abs_neg,abs_of_nonneg hu',abs_of_nonneg haCx]
  have haY : |4*v+a/Real.cos y|≤B := le_of_eq (abs_of_nonneg hB)
  have haZ : |2*b*Real.cos z+a|≤D := by
    have hb' : 0≤2*b := mul_nonneg (by norm_num) hb
    rw [abs_of_nonneg (add_nonneg (mul_nonneg hb' (principal_cos_pos hz).le) ha)]
    exact add_le_add_left (mul_le_of_le_one_right hb' (Real.cos_le_one z)) _
  have hbDb : |db|≤((1:ℝ)/100)*R := by
    have hdb' : db= -R/100 := hdb
    rw [hdb',neg_div,abs_neg,abs_of_nonneg (div_nonneg hR (by norm_num))]
    exact le_of_eq (by ring)
  let t1 := i*Real.sin x^2*X
  let t2 := j*Real.sin y^2*Y
  let t3 := (-(b^2))*Real.sin z^2*Z
  let t4 := (4*u-a/Real.cos x)*Real.sin x*P
  let t5 := (4*v+a/Real.cos y)*Real.sin y*N
  let t6 := (2*b*Real.cos z+a)*Real.sin z*db
  have hform : firstCrossError a b u v x y z X Y Z P N db = t1+t2+t3+t4+t5+t6 := by
    simp only [firstCrossError,t1,t2,t3,t4,t5,t6,i,j,sub_eq_add_neg,neg_mul]
  have q1 : |t1|≤|i| * gamma^2*t := abs_quad_angle_bound (A:=i) h0 hsx hx0
  have q2 : |t2|≤|j| * gamma^2*(3/2*t) := abs_quad_angle_bound (A:=j) h0 hsy hy0
  have q3 : |t3|≤b^2*gamma^2*(2*t) := by
    have q := abs_quad_angle_bound (A := -(b^2)) h0 hsz hz0
    have hb2 : |b^2|=b^2 := abs_of_nonneg (sq_nonneg b)
    rw [abs_neg,hb2] at q
    exact q
  have q4 : |t4|≤A*gamma*pStar*R := abs_linear_angle_bound h0 hR hA hp0 haX hsx hp
  have q5 : |t5|≤B*gamma*nStar*R := abs_linear_angle_bound h0 hR hB hn0 haY hsy hn
  have q6 : |t6|≤D*gamma*(1/100)*R :=
    abs_linear_angle_bound h0 hR hD (by norm_num : (0:ℝ)≤1/100) haZ hsz hbDb
  have pBound : A*gamma*pStar*R≤A*gamma*pStar*(3*gamma*t) :=
    mul_le_mul_of_nonneg_left hR0 (mul_nonneg (mul_nonneg hA h0) hp0)
  have nBound : B*gamma*nStar*R≤B*gamma*nStar*(3*gamma*t) :=
    mul_le_mul_of_nonneg_left hR0 (mul_nonneg (mul_nonneg hB h0) hn0)
  have bBound : D*gamma*(1/100)*R≤D*gamma*(1/100)*(3*gamma*t) :=
    mul_le_mul_of_nonneg_left hR0 (mul_nonneg (mul_nonneg hD h0) (by norm_num))
  have hi : 0≤|i| * (gamma^2*t) := mul_nonneg (abs_nonneg i) (mul_nonneg (sq_nonneg gamma) ht)
  have hj : 0≤|j| * (gamma^2*t) := mul_nonneg (abs_nonneg j) (mul_nonneg (sq_nonneg gamma) ht)
  have hb' : 0≤b^2*(gamma^2*t) := mul_nonneg (sq_nonneg b) (mul_nonneg (sq_nonneg gamma) ht)
  have eabs : |firstCrossError a b u v x y z X Y Z P N db|≤C*gamma^2*t := by
    rw [hform]
    refine (abs_six_add t1 t2 t3 t4 t5 t6).trans ?_
    refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      q1 q2) q3) (q4.trans pBound)) (q5.trans nBound)) (q6.trans bBound)).trans ?_
    unfold C
    linarith only [hi,hj,hb']
  have pos : 0≤C*gamma^2*t := (abs_nonneg _).trans eabs
  have hsquare := (sq_le_sq₀ (abs_nonneg _) pos).mpr eabs
  rw [sq_abs,mul_pow,mul_pow,ht2] at hsquare
  change (firstCrossError a b u v x y z X Y Z P N db)^2≤C^2*gamma^4*R
  convert hsquare using 1 <;> ring

end Sphere.Proofs.M721Work
