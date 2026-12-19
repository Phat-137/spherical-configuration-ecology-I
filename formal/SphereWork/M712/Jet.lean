import SphereWork.M712.JetError
namespace Sphere.M712Bridge.Fx
open Sphere.Tasks Real Taylor
structure Jet where
  b : R
  g : Fin 6 → R

def Jet.Ok (j : Jet) (x : Fin 6 → ℝ) (v : ℝ) : Prop :=
  |v| ≤ 1 ∧ ∃ y : ℝ, ∃ d : Fin 6 → ℝ, Fits j.b y ∧ (∀ i, Fits (j.g i) (d i)) ∧ y + ∑ i, d i * x i ≤ v

def jet (s t : R) (v w u : Arc) : Jet :=
  let V := trig v.centre
  let W := trig w.centre
  let U := trig u.centre
  let dv := dotR s t V.turn W U
  let dw := dotR s t V W.turn U
  let du := dotR (point 0) t V W U.turn
  ⟨sub (dotR s t V W U) (err s t v w u),
    fun i => add (add (mul (v.g i) dv) (mul (w.g i) dw)) (mul (u.g i) du)⟩

private theorem gradient (x d f g : Fin 6 → ℝ) (a b c : ℝ) :
    (∑ i, (d i*a + f i*b + g i*c)*x i) =
    (∑ i, d i*x i)*a + (∑ i, f i*x i)*b + (∑ i, g i*x i)*c := by
  rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

attribute [local irreducible] trig circ dotR Fits upper
theorem jet_ok {x : Fin 6 → ℝ} {v w u : Arc} {s t : R} {S' T' A B C : ℝ}
    (hs : Fits s S') (ht : Fits t T') (hs0 : |S'| ≤ 1) (ht0 : |T'| ≤ 1) (hv : v.Ok x A) (hw : w.Ok x B) (hu : u.Ok x C) :
    (jet s t v w u).Ok x (angleDot S' T' (π*A) (π*B) (π*C)) := by
  refine ⟨dot_bound hs0 ht0 _ _ _,?_⟩
  obtain ⟨a,d,hA,ha,hva,hd,ed⟩ := hv
  obtain ⟨b,f,hB,hb,hwb,hf,ef⟩ := hw
  obtain ⟨c,g,hC,hc,huc,hg,eg⟩ := hu
  obtain ⟨e,he,hm⟩ := err_ok (v:=v) (w:=w) (u:=u) hs ht hs0 ht0 ha hb hc hA hB hC hva hwb huc
  have V := trig_ok hva
  have W := trig_ok hwb
  have U := trig_ok huc
  have dy := (dot_ok hs ht V W U).sub he
  have dv := dot_ok hs ht V.turn W U
  have dw := dot_ok hs ht V W.turn U
  have du := dot_ok zero_fit ht V W U.turn
  refine ⟨_,_,dy,fun i => (((hd i).mul dv).add ((hf i).mul dw)).add ((hg i).mul du),?_⟩
  rw [gradient,← ed,← ef,← eg]
  simp only [velocity,path,zero_mul,add_zero] at hm
  linarith only [hm]

end Sphere.M712Bridge.Fx
