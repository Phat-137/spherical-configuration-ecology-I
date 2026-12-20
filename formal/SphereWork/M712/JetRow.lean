import SphereWork.M712.Jet
namespace Sphere.M712Bridge.Fx
open Sphere.Tasks Real
open scoped RealInnerProductSpace

private theorem ip (a b c x y z : ℝ) :
    ⟪xyz a b c,xyz x y z⟫ = a*x+b*y+c*z := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [xyz,conj_trivial,mul_comm]

private theorem Axis.crossEq {x y z t α β γ δ κ : ℝ} (p : Axis x y α β) (q : Axis z t γ δ)
    (he : cos (β-δ) = -cos κ) :
    ⟪pairPoint x y,pairPoint z t⟫ = angleDot 1 (-1) α γ κ ∧
    ⟪pairPoint x y,pairBack z t⟫ = angleDot (-1) (-1) α γ κ := by
  have eq : x*z+y*t = cos (β-δ)*cos α*cos γ := by
    rw [p.hx,p.hy,q.hx,q.hy,cos_sub]; ring
  simp only [pairPoint,pairBack,ip,p.hz,q.hz,eq,he,angleDot]
  constructor <;> ring

def jets (B : Box) : Fin 12 → Jet :=
  let r := Arc.axis B
  let z := Arc.fixed (point 0)
  let o := Arc.fixed Ione
  let p := (r 3).plus (r 4)
  let q := (r 5).minus (r 3)
  let m := ((r 4).plus (r 5)).minus o
  ![jet (point 0) (neg Ione) (r 0) (r 3) z,
    jet (point 0) Ione (r 1) (r 4) z,
    jet (point 0) Ione (r 2) (r 5) z,
    jet (point 0) Ione ((r 0).plus (r 0)) z z,
    jet (point 0) Ione ((r 1).plus (r 1)) z z,
    jet (point 0) Ione ((r 2).plus (r 2)) z z,
    jet Ione (neg Ione) (r 0) (r 1) p,
    jet Ione (neg Ione) (r 0) (r 2) q,
    jet Ione (neg Ione) (r 1) (r 2) m,
    jet (neg Ione) (neg Ione) (r 0) (r 1) p,
    jet (neg Ione) (neg Ione) (r 0) (r 2) q,
    jet (neg Ione) (neg Ione) (r 1) (r 2) m]

private theorem allJet {x : Fin 6 → ℝ} {t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 : Jet} {e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 : ℝ}
    (h0 : Jet.Ok t0 x e0)
    (h1 : Jet.Ok t1 x e1)
    (h2 : Jet.Ok t2 x e2)
    (h3 : Jet.Ok t3 x e3)
    (h4 : Jet.Ok t4 x e4)
    (h5 : Jet.Ok t5 x e5)
    (h6 : Jet.Ok t6 x e6)
    (h7 : Jet.Ok t7 x e7)
    (h8 : Jet.Ok t8 x e8)
    (h9 : Jet.Ok t9 x e9)
    (h10 : Jet.Ok t10 x e10)
    (h11 : Jet.Ok t11 x e11) :
    ∀ i, Jet.Ok (![t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11] i) x (![e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11] i) := by
  intro i
  fin_cases i <;> assumption

private theorem Jet.Ok.eq {j : Jet} {x : Fin 6 → ℝ} {a b : ℝ} (h : j.Ok x b) (e : a = b) :
    j.Ok x a := e.symm ▸ h

private theorem twice (y : ℝ) :
    cos (2*(π*y)) = angleDot 0 1 (π*(y+y)) (π*0) (π*0) := by
  rw [show 2*(π*y) = π*(y+y) by ring];simp [angleDot]

attribute [local irreducible] jet
set_option maxHeartbeats 500000 in
theorem jets_ok {B : Box} {a b m h k d : ℝ} {p : Fin 6 → ℝ}
    (hc : chart p a b m h k d) (hm : contains B p) (hr : contains initial p) :
    ∀ i, (jets B i).Ok (offset B p) (edges (oneFixed a b m h k d) i) := by
  have sn (i : Fin 6) : 0 ≤ sin (angle p i) := by
    have hx : 0 ≤ p i ∧ p i ≤ unit := by
      have H := hr i
      fin_cases i <;> norm_num [initial,unit] at H ⊢ <;> constructor <;> linarith only [H.1,H.2]
    exact sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le (div_nonneg hx.1 pos.le))
      (mul_le_of_le_one_right pi_pos.le ((div_le_one pos).mpr hx.2))
  obtain ⟨_,_,e0,e1,e2,e3,e4,e5⟩ := hc
  have U := axis (α := angle p 0) (β := π-angle p 3) (x := -a) (y := h)
    (by rw [cos_pi_sub,mul_neg,e0]) (by rw [sin_pi_sub,e1]) (sn 0)
  have V := axis (α := angle p 1) (β := angle p 4) e2 e3 (sn 1)
  have W := axis (α := angle p 2) (β := -angle p 5) (x := b-d) (y := -m-k)
    (by rw [cos_neg,e4]) (by rw [sin_neg,mul_neg,e5]) (sn 2)
  have P := U.crossEq V (κ:=π*(p 3/unit+p 4/unit))
    (by rw [show π-angle p 3-angle p 4 = π-(angle p 3+angle p 4) by ring,cos_pi_sub,angle,angle,mul_add])
  have Q := U.crossEq W (κ:=π*(p 5/unit-p 3/unit))
    (by rw [show π-angle p 3- -angle p 5 = π+(angle p 5-angle p 3) by ring,add_comm,cos_add_pi,angle,angle,mul_sub])
  have Z := V.crossEq W (κ:=π*(p 4/unit+p 5/unit-1))
    (by rw [sub_neg_eq_add,angle,angle,mul_sub,mul_one,cos_sub_pi,neg_neg,mul_add])
  have r := Arc.axis_ok hm
  have z := Arc.const_ok (x:=offset B p) zero_fit
  have o := Arc.const_ok (x:=offset B p) one_ok
  have J0 := (jet_ok zero_fit one_ok.neg (by norm_num) (by norm_num) (r 0) (r 3) z).eq
    (a:=⟪xyz 1 0 0,pairPoint (-a) h⟫) (by simp [pairPoint,ip,angleDot,e0,angle])
  have J1 := (jet_ok zero_fit one_ok (by norm_num) (by norm_num) (r 1) (r 4) z).eq
    (a:=⟪xyz 1 0 0,pairPoint (b+d) (m-k)⟫) (by simp [pairPoint,ip,angleDot,e2,angle])
  have J2 := (jet_ok zero_fit one_ok (by norm_num) (by norm_num) (r 2) (r 5) z).eq
    (a:=⟪xyz 1 0 0,pairPoint (b-d) (-m-k)⟫) (by simp [pairPoint,ip,angleDot,e4,angle])
  have J3 := (jet_ok zero_fit one_ok (by norm_num) (by norm_num) ((r 0).plus (r 0)) z z).eq (U.self.trans (twice _))
  have J4 := (jet_ok zero_fit one_ok (by norm_num) (by norm_num) ((r 1).plus (r 1)) z z).eq (V.self.trans (twice _))
  have J5 := (jet_ok zero_fit one_ok (by norm_num) (by norm_num) ((r 2).plus (r 2)) z z).eq (W.self.trans (twice _))
  have e := (r 3).plus (r 4)
  have f := (r 5).minus (r 3)
  have g := ((r 4).plus (r 5)).minus o
  have cert := allJet J0 J1 J2 J3 J4 J5
    ((jet_ok one_ok one_ok.neg (by norm_num) (by norm_num) (r 0) (r 1) e).eq P.1)
    ((jet_ok one_ok one_ok.neg (by norm_num) (by norm_num) (r 0) (r 2) f).eq Q.1)
    ((jet_ok one_ok one_ok.neg (by norm_num) (by norm_num) (r 1) (r 2) g).eq Z.1)
    ((jet_ok one_ok.neg one_ok.neg (by norm_num) (by norm_num) (r 0) (r 1) e).eq P.2)
    ((jet_ok one_ok.neg one_ok.neg (by norm_num) (by norm_num) (r 0) (r 2) f).eq Q.2)
    ((jet_ok one_ok.neg one_ok.neg (by norm_num) (by norm_num) (r 1) (r 2) g).eq Z.2)
  exact cert

end Sphere.M712Bridge.Fx
