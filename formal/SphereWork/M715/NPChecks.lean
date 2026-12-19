import SphereWork.M715.Lower
namespace Sphere.M715

structure NI where
  H : R
  B : R
  B0 : R
  B1 : R
  Np : R
  Nm : R
  c : R
  nb : R
  D1 : R
  D : R
  a : R
  Y : R
  Yl : R
  Pm : R

structure NI.Has (t : NI) (q : Packet) (B0 B1 : ℝ) : Prop where
  H : t.H.Has q.H
  B : t.B.Has q.B
  h0 : t.B0.Has B0
  h1 : t.B1.Has B1
  Np : t.Np.Has q.Np
  Nm : t.Nm.Has q.Nm
  c : t.c.Has q.c
  nb : t.nb.Has q.nb
  D1 : t.D1.Has q.D1
  D : t.D.Has q.D
  a : t.a.Has q.a
  Y : t.Y.Has q.Y
  Yl : t.Yl.Has q.Yl
  Pm : t.Pm.Has q.Pm

def NI.complement (t : NI) :=
  let b := t.B1.sub (t.Np.mul t.B0)
  let d := (R.two.mul t.D1).mul (t.Np.sub t.D).pos
  let a := ((RV 4).mul t.B).mul (t.Np.add t.a).pos
  let n := ((RV 4).mul t.nb).mul t.c.pos
  ((b.add d).add a).add n

def NI.check (t : NI) (direct other order alt : ℤ) :=
  npCheck direct other order alt && decide
   (other ≤ 4*(t.nb.mul t.c.neg.pos).lo ∧
    order ≤ min t.Y.lo (min t.Yl.lo t.Pm.lo) - t.Np.hi ∧
    (0 ≤ order → alt ≤ t.complement.lo))

theorem NI.sound {t : NI} {q : Packet} {B0 B1 L : ℝ} {direct other order alt : ℤ}
    (h : t.Has q B0 B1) (hd : decode direct ≤ L)
    (ok : t.check direct other order alt = true) :
    0 ≤ L+4*q.nb*max 0 (-q.c) ∨
      (q.Np ≤ q.Y ∧ q.Np ≤ q.Yl ∧ q.Np ≤ q.Pm ∧
        0 ≤ B1-q.Np*B0+2*q.D1*max 0 (q.Np-q.D)+4*q.B*max 0 (q.Np+q.a)+4*q.nb*max 0 q.c) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨ok,other',order',alt'⟩ := ok
  apply np_sound ok hd
  · have y := (h.nb.mul h.c.neg.pos).1
    have e : (other:ℝ) ≤ 4*((t.nb.mul t.c.neg.pos).lo:ℝ) := by exact_mod_cast other'
    change (other:ℝ)/68719476736 ≤ _
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 68719476736)]
    linarith only [y,e]
  · have hy := h.Y.sub h.Np
    have hl := h.Yl.sub h.Np
    have hp := h.Pm.sub h.Np
    have y : decode order ≤ q.Y-q.Np := lower_decode hy (by simp only [R.sub,R.add,R.neg]; omega)
    have l : decode order ≤ q.Yl-q.Np := lower_decode hl (by simp only [R.sub,R.add,R.neg]; omega)
    have p : decode order ≤ q.Pm-q.Np := lower_decode hp (by simp only [R.sub,R.add,R.neg]; omega)
    exact le_sub_iff_add_le.mpr (le_min (le_sub_iff_add_le.mp y)
      (le_min (le_sub_iff_add_le.mp l) (le_sub_iff_add_le.mp p)))
  · intro ho
    have four : (RV 4).Has 4 := by simpa using rv_ok 4
    exact lower_decode ((((h.h1.sub (h.Np.mul h.h0)).add ((R.two_ok.mul h.D1).mul (h.Np.sub h.D).pos)).add
      ((four.mul h.B).mul (h.Np.add h.a).pos)).add ((four.mul h.nb).mul h.c.pos)) (alt' ho)

end Sphere.M715
