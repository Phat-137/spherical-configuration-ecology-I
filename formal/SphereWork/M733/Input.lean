import SphereWork.M733.Window

namespace Sphere.M733Proof.Mid
namespace QJet
def fixed (c : ℚ) : QJet := ⟨c,fun _ => 0,0⟩
def sub (a b : QJet) := a.add (b.scale (-1))
def sq (a : QJet) := a.mul a
def sqr (a : QJet) (p : ℚ × ℚ) := a.root p.1 p.2
def rootOK (a : QJet) (p : ℚ × ℚ) : Bool := decide (0 < p.1 ∧ 0 < p.2 ∧ p.2^2 ≤ a.lo)
def invOK (a : QJet) : Bool := decide (0 < a.lo ∧ 0 < a.c)

variable {a b : QJet} {x : Coord} {v w : ℝ}
lemma fixed_ok (c : ℚ) (x : Coord) : (fixed c).Fits x c := by
  simpa [Fits,real,fixed,Jet.fixed] using Jet.I.fixed c x
lemma Fits.sub (h : a.Fits x v) (k : b.Fits x w) : (a.sub b).Fits x (v-w) := by
  simpa [QJet.sub,sub_eq_add_neg] using h.add (k.scale (-1))
lemma Fits.sq (h : a.Fits x v) (hx : ∀ i, |x i| ≤ 1) : a.sq.Fits x (v^2) := by
  simpa [QJet.sq,pow_two] using h.mul h hx
lemma Fits.sqr (h : a.Fits x v) (hx : ∀ i, |x i| ≤ 1) {p : ℚ × ℚ}
    (ok : a.rootOK p = true) : (a.sqr p).Fits x (Real.sqrt v) := by
  obtain ⟨hc,hl,hlow⟩ := of_decide_eq_true ok
  have e : 0 ≤ v := le_trans (show 0 ≤ (a.lo:ℝ) by exact_mod_cast (sq_nonneg _).trans hlow) (h.lo_le hx)
  have hv : a.Fits x ((Real.sqrt v)^2) := by rwa [Real.sq_sqrt e]
  exact hv.root hx (Real.sqrt_nonneg _) hc hl hlow
lemma Fits.inv' (h : a.Fits x v) (hx : ∀ i, |x i| ≤ 1) (ok : a.invOK = true) :
    a.inv.Fits x (1/v) := by
  obtain ⟨l,c⟩ := of_decide_eq_true ok
  exact h.inv hx l c
end QJet

structure Input where
  o : Window
  roots : Fin 5 → ℚ × ℚ

namespace Input
open QJet
variable (a : Input)
def b := a.o.var 0
def c := (a.b.add (a.o.var 2)).add (a.o.var 1)
def baseA := (a.b.add (a.o.var 2)).sub (a.o.var 1)
def m2 := ((QJet.fixed 1).sub a.b.sq).scale (1/2)
def m := (a.m2.sqr (a.roots 0)).add (a.o.var 3)
def h := a.o.var 4
def k := a.o.var 5
def z := a.o.var 6
def d := (a.z.sub (a.m.mul a.k)).mul a.b.inv
def s2 := (QJet.fixed 1).sub a.c.sq
def r2 := ((QJet.fixed 1).sub a.baseA.sq).sub a.h.sq
def s := a.s2.sqr (a.roots 1)
def r := a.r2.sqr (a.roots 2)
def v := ((((QJet.fixed 1).sub a.b.sq).sub a.m.sq).sub a.d.sq).sub a.k.sq
def plus := a.v.add (a.z.scale 2)
def minus := a.v.sub (a.z.scale 2)
def u := ((a.plus.sqr (a.roots 3)).add (a.minus.sqr (a.roots 4))).scale (1/2)
def e := a.z.mul a.u.inv
def ok := a.m2.rootOK (a.roots 0) && a.b.invOK && a.s2.rootOK (a.roots 1) &&
  a.r2.rootOK (a.roots 2) && a.plus.rootOK (a.roots 3) && a.minus.rootOK (a.roots 4) && a.u.invOK

structure Fits (x : Coord) (p : Pose) (t : ℝ) : Prop where
  B : a.b.Fits x p.b
  C : a.c.Fits x p.c
  A : a.baseA.Fits x p.a
  M : a.m.Fits x p.m
  H : a.h.Fits x (t*p.h)
  K : a.k.Fits x (t*p.k)
  D : a.d.Fits x (t*p.d)
  S : a.s.Fits x p.s
  R : a.r.Fits x p.r
  U : a.u.Fits x p.u
  E : a.e.Fits x (t*p.e)

set_option maxHeartbeats 1600000 in
lemma sound {p : Pose} {t : ℝ} {x : Coord} (ht : t=1 ∨ t= -1)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, (a.o.var i).Fits x (coords p t i))
    (ok : a.ok = true) : a.Fits x p t := by
  simp only [Input.ok,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨om,ob⟩,os⟩,or'⟩,op⟩,on'⟩,ou⟩ := ok
  obtain ⟨ec,ea,em,ed,ee,eu⟩ := p.lift ht
  have one : (QJet.fixed 1).Fits x 1 := by simpa using fixed_ok 1 x
  have hb : a.b.Fits x p.b := hy 0
  have hc : a.c.Fits x p.c := by rw [ec]; exact (hb.add (hy 2)).add (hy 1)
  have ha : a.baseA.Fits x p.a := by rw [ea];exact (hb.add (hy 2)).sub (hy 1)
  have hm2 : a.m2.Fits x ((1-p.b^2)/2) := by
    simpa [m2,div_eq_mul_inv,mul_comm] using (one.sub (hb.sq hx)).scale (1/2)
  have hm : a.m.Fits x p.m := by rw [em];exact (hm2.sqr hx om).add (hy 3)
  have hh : a.h.Fits x (t*p.h) := hy 4
  have hk : a.k.Fits x (t*p.k) := hy 5
  have hd : a.d.Fits x (t*p.d) := by
    rw [ed,div_eq_mul_one_div]
    exact ((hy 6).sub (hm.mul hk hx)).mul (hb.inv' hx ob) hx
  have hs := (one.sub (hc.sq hx)).sqr hx os
  rw [← p.s2,Real.sqrt_sq p.hs] at hs
  have hh2 := hh.sq hx
  rw [mul_pow,show t^2 = 1 by rcases ht with rfl|rfl <;> norm_num,one_mul] at hh2
  have hr := ((one.sub (ha.sq hx)).sub hh2).sqr hx or'
  rw [← p.r2,Real.sqrt_sq p.hr] at hr
  have hv := (((one.sub (hb.sq hx)).sub (hm.sq hx)).sub (hd.sq hx)).sub (hk.sq hx)
  have hz : (a.z.scale 2).Fits x (2*coords p t 6) := by simpa [z] using (hy 6).scale 2
  have hu : a.u.Fits x p.u := by
    rw [eu]
    simpa only [u,plus,minus,v,Rat.cast_div,Rat.cast_inv,Rat.cast_one,Rat.cast_ofNat,
      div_eq_mul_inv,one_mul,mul_comm] using
      (((hv.add hz).sqr hx op).add ((hv.sub hz).sqr hx on')).scale (1/2)
  refine ⟨hb,hc,ha,hm,hh,hk,hd,hs,hr,hu,?_⟩
  rw [ee,div_eq_mul_one_div]
  exact (hy 6).mul (hu.inv' hx ou) hx
#print axioms sound
end Input
end Sphere.M733Proof.Mid
