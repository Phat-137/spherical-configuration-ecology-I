import SphereWork.M712.Arc
namespace Sphere.M712Bridge.Fx
open Sphere.Tasks Real Taylor

structure Trig where
  c : R
  s : R

def trig (i : R) : Trig := ⟨circ i,sinc i⟩
def Trig.turn (i : Trig) : Trig := ⟨neg i.s,i.c⟩
def Trig.Ok (i : Trig) (x : ℝ) : Prop := Fits i.c (cos x) ∧ Fits i.s (sin x)
theorem trig_ok {I : R} {x : ℝ} (h : Fits I x) : (trig I).Ok (π*x) := ⟨circ_ok h,sinc_ok h⟩
theorem Trig.Ok.turn {i : Trig} {x : ℝ} (h : i.Ok x) : i.turn.Ok (x+π/2) := by
  rw [Trig.Ok,cos_add_pi_div_two,sin_add_pi_div_two]
  exact ⟨h.2.neg,h.1⟩

def dotR (s t : R) (v w u : Trig) :=
  add (mul (mul (mul t v.c) w.c) u.c) (mul (mul s v.s) w.s)

theorem dot_ok {s t : R} {v w u : Trig} {a b c d e : ℝ}
    (hs : Fits s a) (ht : Fits t b) (hv : v.Ok c) (hw : w.Ok d) (hu : u.Ok e) :
    Fits (dotR s t v w u) (angleDot a b c d e) :=
  (((ht.mul hv.1).mul hw.1).mul hu.1).add ((hs.mul hv.2).mul hw.2)

def upperR (a : R) := point (max 0 a.2)
noncomputable def upper (a : R) : ℝ := (↑(max 0 a.2):ℝ)/unit
theorem upper_fit (a : R) : Fits (upperR a) (upper a) := point_ok _
theorem upper_pos (a : R) : 0 ≤ upper a := div_nonneg (by simp) pos.le
theorem Fits.upper {a : R} {x : ℝ} (h : Fits a x) : x ≤ Fx.upper a :=
  (le_div_iff₀ pos).mpr (by rw [mul_comm]; exact h.2.trans (by exact_mod_cast le_max_right 0 a.2))

def remainder (x y z a b c d e : R) :=
  add (add (add (divN (add (mul (add (power x 2) (power y 2)) (upperR a))
    (mul (power z 2) (upperR b))) 2) (mul (mul x y) (upperR (absR c))))
    (mul (mul x z) (upperR (absR d)))) (mul (mul y z) (upperR (absR e)))

theorem rem_ok {x y z : R} {X Y Z : ℝ} (hx : Fits x X) (hy : Fits y Y) (hz : Fits z Z)
    (a b c d e : R) : Fits (remainder x y z a b c d e)
    (((X^2+Y^2)*upper a + Z^2*upper b)/2 + X*Y*upper (absR c) + X*Z*upper (absR d) + Y*Z*upper (absR e)) := by
  have diag := (((power_ok hx 2).add (power_ok hy 2)).mul (upper_fit a)).add ((power_ok hz 2).mul (upper_fit b))
  have h := diag.divN 2 (by decide)
  rw [Int.cast_ofNat] at h
  exact ((h.add ((hx.mul hy).mul (upper_fit _))).add ((hx.mul hz).mul (upper_fit _))).add
    ((hy.mul hz).mul (upper_fit _))

theorem dot_bound {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) (v w u : ℝ) :
    |angleDot s t v w u| ≤ 1 := by
  unfold angleDot
  apply (abs_add_le _ _).trans
  simp only [abs_mul]
  have L : |t| * |cos v| * |cos w| * |cos u| ≤ |cos v| * |cos w| := by
    apply (mul_le_of_le_one_right (by positivity) (abs_cos_le_one u)).trans
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) ht) (abs_nonneg _)
  have H : |s| * |sin v| * |sin w| ≤ |sin v| * |sin w| :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) hs) (abs_nonneg _)
  apply (add_le_add L H).trans
  have q := sq_nonneg (|sin v| - |sin w|)
  have p := sq_nonneg (|cos v| - |cos w|)
  rw [sub_sq,sq_abs,sq_abs] at q p
  linarith only [p,q,sin_sq_add_cos_sq v,sin_sq_add_cos_sq w]

def err (s t : R) (v w u : Arc) :=
  let V := trig v.span
  let W := trig w.span
  let U := trig u.span
  remainder v.rad w.rad u.rad (cap (dotR s t V W U)) (dotR (point 0) t V W U)
    (dotR s t V.turn W.turn U) (dotR (point 0) t V.turn W U.turn)
    (dotR (point 0) t V W.turn U.turn)

theorem along {I : R} {a b h : ℝ} (ha : Fits I a) (hb : Fits I b)
    (ht : h ∈ Set.Icc (0:ℝ) 1) : (trig I).Ok (π*a+h*(π*(b-a))) := by
  rw [show π*a+h*(π*(b-a)) = π*(a+h*(b-a)) by ring]
  exact trig_ok (seg_fit ha hb ht)

attribute [local irreducible] trig circ dotR Fits upper
set_option maxHeartbeats 650000 in
theorem err_ok {v w u : Arc} {s t : R} {S' T' a b c A B C : ℝ}
    (hs : Fits s S') (ht : Fits t T') (hs0 : |S'| ≤ 1) (ht0 : |T'| ≤ 1) (ha : Fits v.span a) (hb : Fits w.span b) (hc : Fits u.span c)
    (hA : Fits v.span A) (hB : Fits w.span B) (hC : Fits u.span C)
    (hva : Fits v.centre a) (hwb : Fits w.centre b) (huc : Fits u.centre c) :
    ∃ e : ℝ, Fits (err s t v w u) e ∧
      angleDot S' T' (π*a) (π*b) (π*c) +
      velocity S' T' (π*a) (π*b) (π*c) (π*(A-a)) (π*(B-b)) (π*(C-c)) 0 - e ≤
      angleDot S' T' (π*A) (π*B) (π*C) := by
  let V := trig v.span
  let W := trig w.span
  let U := trig u.span
  let p := cap (dotR s t V W U)
  let q := dotR (point 0) t V W U
  let r := dotR s t V.turn W.turn U
  let j := dotR (point 0) t V.turn W U.turn
  let k := dotR (point 0) t V W.turn U.turn
  have rx := abs_ok (pi_ok.mul (hA.sub hva))
  have ry := abs_ok (pi_ok.mul (hB.sub hwb))
  have rz := abs_ok (pi_ok.mul (hC.sub huc))
  refine ⟨_,rem_ok rx ry rz p q r j k,?_⟩
  have M := minorant S' T' (π*a) (π*b) (π*c) (π*(A-a)) (π*(B-b)) (π*(C-c)) _ _ _
    (upper p) (upper q) (upper (absR r)) (upper (absR j)) (upper (absR k))
    le_rfl le_rfl le_rfl (upper_pos _) (upper_pos _) (by
      intro h hh
      have v' := along ha hA hh
      have w' := along hb hB hh
      have u' := along hc hC hh
      unfold path
      rw [show π*a+π/2+h*(π*(A-a)) = π*a+h*(π*(A-a))+π/2 by ring,
        show π*b+π/2+h*(π*(B-b)) = π*b+h*(π*(B-b))+π/2 by ring,
        show π*c+π/2+h*(π*(C-c)) = π*c+h*(π*(C-c))+π/2 by ring]
      exact ⟨((dot_ok hs ht v' w' u').cap (dot_bound hs0 ht0 _ _ _)).upper,(dot_ok zero_fit ht v' w' u').upper,
        (abs_ok (dot_ok hs ht v'.turn w'.turn u')).upper,
        (abs_ok (dot_ok zero_fit ht v'.turn w' u'.turn)).upper,
        (abs_ok (dot_ok zero_fit ht v' w'.turn u'.turn)).upper⟩)
  unfold path at M
  rw [zero_mul,zero_mul,zero_mul,add_zero,add_zero,add_zero,one_mul,one_mul,one_mul,
    show π*a+π*(A-a)=π*A by ring,show π*b+π*(B-b)=π*B by ring,show π*c+π*(C-c)=π*C by ring] at M
  exact M

end Sphere.M712Bridge.Fx
