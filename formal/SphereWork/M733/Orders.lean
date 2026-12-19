import SphereWork.M733.Widths
import SphereWork.M733.Finite
noncomputable section
namespace Sphere.M733Proof.Mid
open Sphere.Proofs.M732Work
structure Coef where
  a : ℝ
  b : ℝ
  c : ℝ
namespace Trial
variable (t : Trial)
def zeroRow (_ : Trial) := Row.sq 0 0 0
lemma zeroRow_eval : t.eval t.zeroRow = 0 := by simp [eval,zeroRow,Row.sq_eval]
def part (v : Coef) (l d w : Row) := ((l.times v.a).plus (d.times v.b)).plus (w.times v.c)
lemma part_bound {p : Pulse} {v : Coef} {l d w : Row} {n : ℕ}
    (hl : t.eval l = p.L) (hd : t.eval d = p.D) (hw : t.eval w = p.w^2)
    (ok : Approx p n v.a v.b v.c) :
    t.eval (part v l d w) ≤ (4/5:ℝ)^n*p.total n := by
  unfold eval at *
  rw [part, Row.plus_eval,Row.plus_eval,Row.times_eval,Row.times_eval,Row.times_eval,hl,hd,hw]
  exact ok.lower
def component (v : Fin 10 → Coef) : Fin 10 → Row :=
  ![part (v 0) t.L0 t.D0 t.W0,
    part (v 1) t.L1 t.D1 t.W1,
    part (v 2) t.L2 t.zeroRow t.W2,
    part (v 3) t.L3 t.D3 t.W3,
    part (v 4) t.L4 t.D4 t.W4,
    part (v 5) t.L5 t.zeroRow t.W5,
    part (v 6) t.L6 t.zeroRow t.W6,
    part (v 7) t.L7 t.zeroRow t.W7,
    part (v 8) t.L8 t.D8 t.W8,
    part (v 9) t.L9 t.D9 t.W9]
def order (v : Fin 10 → Coef) : Row :=
  (((((((((((t.component v 0).times 4).plus
    ((t.component v 1).times 2)).plus
    ((t.component v 2).times 2)).plus
    ((t.component v 3).times 4)).plus
    ((t.component v 4).times 4)).plus
    ((t.component v 5).times 1)).plus
    ((t.component v 6).times 1)).plus
    ((t.component v 7).times 2)).plus
    ((t.component v 8).times 4)).plus
    ((t.component v 9).times 4))
structure Precise (n : ℕ) (v : Fin 10 → Coef) : Prop where
  h0 : Approx t.p0 n (v 0).a (v 0).b (v 0).c
  h1 : Approx t.p1 n (v 1).a (v 1).b (v 1).c
  h2 : Approx t.p2 n (v 2).a (v 2).b (v 2).c
  h3 : Approx t.p3 n (v 3).a (v 3).b (v 3).c
  h4 : Approx t.p4 n (v 4).a (v 4).b (v 4).c
  h5 : Approx t.p5 n (v 5).a (v 5).b (v 5).c
  h6 : Approx t.p6 n (v 6).a (v 6).b (v 6).c
  h7 : Approx t.p7 n (v 7).a (v 7).b (v 7).c
  h8 : Approx t.p8 n (v 8).a (v 8).b (v 8).c
  h9 : Approx t.p9 n (v 9).a (v 9).b (v 9).c
set_option maxHeartbeats 1800000 in
lemma order_pos {n : ℕ} {v : Fin 10 → Coef} (ok : t.Precise n v)
    (h : 0 < t.eval (t.order v)) : 0 < t.moment n := by
  have e : Estimates t n (fun i => t.eval (t.component v i)) := by
    constructor
    · exact t.part_bound (p:=t.p0) (v:=v 0) t.L0_eval t.D0_eval t.W0_eval ok.h0
    · exact t.part_bound (p:=t.p1) (v:=v 1) t.L1_eval t.D1_eval t.W1_eval ok.h1
    · exact t.part_bound (p:=t.p2) (v:=v 2) t.L2_eval t.zeroRow_eval t.W2_eval ok.h2
    · exact t.part_bound (p:=t.p3) (v:=v 3) t.L3_eval t.D3_eval t.W3_eval ok.h3
    · exact t.part_bound (p:=t.p4) (v:=v 4) t.L4_eval t.D4_eval t.W4_eval ok.h4
    · exact t.part_bound (p:=t.p5) (v:=v 5) t.L5_eval t.zeroRow_eval t.W5_eval ok.h5
    · exact t.part_bound (p:=t.p6) (v:=v 6) t.L6_eval t.zeroRow_eval t.W6_eval ok.h6
    · exact t.part_bound (p:=t.p7) (v:=v 7) t.L7_eval t.zeroRow_eval t.W7_eval ok.h7
    · exact t.part_bound (p:=t.p8) (v:=v 8) t.L8_eval t.D8_eval t.W8_eval ok.h8
    · exact t.part_bound (p:=t.p9) (v:=v 9) t.L9_eval t.D9_eval t.W9_eval ok.h9
  apply e.pos
  simp only [eval,order,Row.plus_eval,Row.times_eval,one_mul] at h ⊢
  exact h
#print axioms order_pos
end Trial
end Sphere.M733Proof.Mid
