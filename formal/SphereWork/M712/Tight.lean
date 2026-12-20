import SphereWork.M712.Batch
namespace Sphere.M712Bridge.Fx
open Sphere.Tasks Real
open scoped RealInnerProductSpace

def broaden (I : R) := cosine (absR (cap I))

theorem broaden_ok {I : R} {x : ℝ} (h : Fits I x) (hx : |x| ≤ 1) :
    Fits (broaden I) (cos (π*x)) := by
  have hh := h.cap hx
  have hu : (absR (cap I)).2 ≤ S := by
    have hv : (cap I).1 ≤ (cap I).2 := by exact_mod_cast hh.1.trans hh.2
    simp only [cap,absR,max_le_iff,abs_le] at hv ⊢
    omega
  rw [show cos (π*x) = cos (π*|x|) by
    rcases le_total 0 x with hz|hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_nonpos hz,mul_neg,cos_neg]]
  exact cosine_ok (abs_ok hh) (le_max_left _ _) hu

private theorem ip (a b c x y z : ℝ) :
    ⟪xyz a b c,xyz x y z⟫ = a*x+b*y+c*z := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [xyz,conj_trivial,mul_comm]

structure Axis (x y α β : ℝ) : Prop where
  hx : x = cos α*cos β
  hy : y = cos α*sin β
  hz : sqrt (1-x^2-y^2) = sin α

theorem axis {x y α β : ℝ} (hx : x = cos α*cos β) (hy : y = cos α*sin β)
    (h : 0 ≤ sin α) : Axis x y α β := by
  refine ⟨hx,hy,?_⟩
  rw [hx,hy]
  have e : 1-(cos α*cos β)^2-(cos α*sin β)^2 = sin α^2 := by
    linarith only [sin_sq_add_cos_sq α,congrArg (fun z : ℝ => cos α^2*z) (sin_sq_add_cos_sq β)]
  rw [e,sqrt_sq h]

variable {x y z t α β γ δ : ℝ}

theorem Axis.self (p : Axis x y α β) :
    ⟪pairPoint x y,pairBack x y⟫ = cos (2*α) := by
  simp only [pairPoint,pairBack,ip,p.hz,cos_two_mul]
  rw [p.hx,p.hy]
  nlinarith only [sin_sq_add_cos_sq α,congrArg (fun z : ℝ => cos α^2*z) (sin_sq_add_cos_sq β)]

theorem Axis.cross (p : Axis x y α β) (q : Axis z t γ δ)
    {c d s u g : R} (hc : Fits c (cos α)) (hd : Fits d (cos γ))
    (hs : Fits s (sin α)) (hu : Fits u (sin γ)) (hg : Fits g (cos (β-δ))) :
    Fits (add (mul (mul g c) d) (mul s u)) ⟪pairPoint x y,pairPoint z t⟫ ∧
    Fits (sub (mul (mul g c) d) (mul s u)) ⟪pairPoint x y,pairBack z t⟫ := by
  have eq : x*z+y*t = cos (β-δ)*cos α*cos γ := by
    rw [p.hx,p.hy,q.hx,q.hy,cos_sub]; ring
  simp only [pairPoint,pairBack,ip,p.hz,q.hz,eq,mul_neg,← sub_eq_add_neg]
  exact ⟨((hg.mul hc).mul hd).add (hs.mul hu),((hg.mul hc).mul hd).sub (hs.mul hu)⟩

def tight (B : Box) : Row :=
  let r := row B
  let c := fun i => cosine (B i)
  let s := fun i => sine (B i)
  let d := fun i => cosine (add (B i) (B i))
  let f := fun g i j => mul (mul (neg (broaden g)) (c i)) (c j)
  let p := f (add (B 3) (B 4)) 0 1
  let q := f (sub (B 5) (B 3)) 0 2
  let z := f (sub (add (B 4) (B 5)) Ione) 1 2
  let v := fun i j => mul (s i) (s j)
  { r with T := ![r.T 0,r.T 1,r.T 2,d 0,d 1,d 2,add p (v 0 1),add q (v 0 2),add z (v 1 2),sub p (v 0 1),sub q (v 0 2),sub z (v 1 2)] }

private theorem fits12 {t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 : R} {e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 : ℝ}
    (h0 : Fits t0 e0)
    (h1 : Fits t1 e1)
    (h2 : Fits t2 e2)
    (h3 : Fits t3 e3)
    (h4 : Fits t4 e4)
    (h5 : Fits t5 e5)
    (h6 : Fits t6 e6)
    (h7 : Fits t7 e7)
    (h8 : Fits t8 e8)
    (h9 : Fits t9 e9)
    (h10 : Fits t10 e10)
    (h11 : Fits t11 e11) : ∀ i, Fits (![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11] i) (![e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11] i) := by
  intro i
  fin_cases i <;> assumption

private theorem Fits.eq {I : R} {u v : ℝ} (h : Fits I v) (e : u = v) : Fits I u := e.symm ▸ h

attribute [local irreducible] cosine sine cp cosT mul add neg sub broaden
set_option maxHeartbeats 650000 in
theorem tight_ok {B : Box} {a b m h k d : ℝ} {p : Fin 6 → ℝ}
    (hc : chart p a b m h k d) (hm : contains B p) (hb : inside B = true) :
    Valid (tight B) a b m h k d := by
  have old := row_ok hc hm hb
  refine ⟨old.ha,old.hb,old.hm,old.hh,old.hk,old.hd,?_⟩
  have fit (i : Fin 6) : Fits (B i) (p i/unit) := by
    unfold Fits; rw [mul_div_cancel₀ _ pos.ne']; exact hm i
  have hv (i : Fin 6) : 0 ≤ (B i).1 ∧ (B i).2 ≤ S := by
    obtain ⟨hl,hu⟩ := (of_decide_eq_true (show decide (∀ j, (initial j).1 ≤ (B j).1 ∧ (B j).2 ≤ (initial j).2) = true from hb)) i
    fin_cases i <;> norm_num [initial,S] at hl hu ⊢ <;> omega
  have co (i : Fin 6) : Fits (cosine (B i)) (cos (angle p i)) :=
    cosine_ok (fit i) (hv i).1 (hv i).2
  have si (i : Fin 6) : Fits (sine (B i)) (sin (angle p i)) :=
    sine_ok (fit i) (hv i).1 (hv i).2
  have bound (i : Fin 6) : 0 ≤ p i / unit ∧ p i / unit ≤ 1 := by
    have l : (0:ℝ) ≤ (B i).1 := by exact_mod_cast (hv i).1
    have u : ((B i).2:ℝ) ≤ unit := by unfold unit; exact_mod_cast (hv i).2
    exact ⟨div_nonneg (l.trans (hm i).1) pos.le,(div_le_one pos).mpr ((hm i).2.trans u)⟩
  have sn (i : Fin 6) := sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg pi_pos.le (bound i).1) (mul_le_of_le_one_right pi_pos.le (bound i).2)
  have dbl (i : Fin 6) (hu : (B i).2 ≤ 549755813888) :
      Fits (cosine (add (B i) (B i))) (cos (2*angle p i)) := by
    rw [show 2*angle p i = π*(p i/unit+p i/unit) by unfold angle; ring]
    exact cosine_ok ((fit i).add (fit i)) (by simp only [add]; exact add_nonneg (hv i).1 (hv i).1)
      (by simp only [add,S]; omega)
  obtain ⟨h1,h2,e0,e1,e2,e3,e4,e5⟩ := hc
  have U := axis (α := angle p 0) (β := π-angle p 3) (x := -a) (y := h)
    (by rw [cos_pi_sub,mul_neg,e0]) (by rw [sin_pi_sub,e1]) (sn 0)
  have V := axis (α := angle p 1) (β := angle p 4) e2 e3 (sn 1)
  have W := axis (α := angle p 2) (β := -angle p 5) (x := b-d) (y := -m-k)
    (by rw [cos_neg,e4]) (by rw [sin_neg,mul_neg,e5]) (sn 2)
  have P := U.cross V (co 0) (co 1) (si 0) (si 1) (g := neg (broaden (add (B 3) (B 4)))) (by
    rw [show π-angle p 3-angle p 4 = π-(angle p 3+angle p 4) by ring,cos_pi_sub,angle,angle,← mul_add]
    apply Fits.neg; apply broaden_ok ((fit 3).add (fit 4))
    rw [abs_of_nonneg (add_nonneg (bound 3).1 (bound 4).1),← add_div]
    exact (div_le_one pos).mpr (by linarith only [h1]))
  have Q := U.cross W (co 0) (co 2) (si 0) (si 2) (g := neg (broaden (sub (B 5) (B 3)))) (by
    rw [show π-angle p 3- -angle p 5 = π+(angle p 5-angle p 3) by ring,add_comm,cos_add_pi,angle,angle,← mul_sub]
    apply Fits.neg; apply broaden_ok ((fit 5).sub (fit 3))
    rw [abs_le]; constructor <;> linarith only [(bound 3).1,(bound 3).2,(bound 5).1,(bound 5).2])
  have Z := V.cross W (co 1) (co 2) (si 1) (si 2) (g := neg (broaden (sub (add (B 4) (B 5)) Ione))) (by
    rw [sub_neg_eq_add,angle,angle,← mul_add,show cos (π*(p 4/unit+p 5/unit)) = -cos (π*(p 4/unit+p 5/unit-1)) by rw [mul_sub,mul_one,cos_sub_pi,neg_neg]]
    apply Fits.neg; apply broaden_ok (((fit 4).add (fit 5)).sub one_ok)
    rw [abs_le]; constructor <;> linarith only [(bound 4).1,(bound 4).2,(bound 5).1,(bound 5).2])
  have lim := of_decide_eq_true (show decide (∀ j, (initial j).1 ≤ (B j).1 ∧ (B j).2 ≤ (initial j).2) = true from hb)
  have cert := fits12 (old.ht 0) (old.ht 1) (old.ht 2)
    ((dbl 0 (lim 0).2).eq U.self) ((dbl 1 (lim 1).2).eq V.self) ((dbl 2 (lim 2).2).eq W.self)
    P.1 Q.1 Z.1 P.2 Q.2 Z.2
  exact cert

theorem byTight {B : Box} (ws : Windows) (ar : Arithmetic 2 ws)
    (ok : (inside B && delta (tight B).T 2 ws) = true) : Closed B := by
  obtain ⟨hi,h⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ha,hb⟩ := delta_ok ar h
  intro href a b m h k d p hc _ hm
  have valid := tight_ok hc hm hi
  have hbnd := bound_of_cover (cover_ok href (fun _ _ => natural_ok valid.ht) ha hb)
  exact ⟨B,hm,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hbnd))))⟩

def tightTag (B : Box) (tag : ℕ) :=
  inside B && match tag with
    | 3 => tag3 (tight B)
    | 4 => tag4 (tight B)
    | 5 => tag5 (tight B)
    | _ => false

theorem byTightTag {B : Box} (tag : ℕ) (ok : tightTag B tag = true) : Closed B := by
  intro href a b m h k d p hc _ hm
  unfold tightTag at ok
  obtain ⟨hi,h⟩ := Bool.and_eq_true_iff.mp ok
  have valid := tight_ok hc hm hi
  refine ⟨B,hm,?_⟩
  split at h
  · exact leaf3 valid h
  · exact leaf4 valid h
  · exact leaf5 valid h
  · contradiction

end Sphere.M712Bridge.Fx
