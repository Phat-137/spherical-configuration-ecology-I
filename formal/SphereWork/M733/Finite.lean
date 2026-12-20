import SphereWork.M733.Rows

noncomputable section
namespace Sphere.M733Proof.Mid
open Sphere.Proofs.M732Work

lemma even_mono {p q : Pulse} (hp : p.Sound) (hq : q.Sound)
    (hv : p.v ≤ q.v) (hw : |p.w| ≤ |q.w|) (n : ℕ) :
    p.A n ≤ q.A n ∧ p.R n ≤ q.R n := by
  induction n with
  | zero => simp [Pulse.R]
  | succ n ih =>
    have hh : p.w^2 ≤ q.w^2 := by simpa using pow_le_pow_left₀ (abs_nonneg p.w) hw 2
    rw [Pulse.A_next,Pulse.A_next,Pulse.B_eq,Pulse.B_eq,Pulse.R,Pulse.R]
    constructor
    · linarith only [mul_le_mul hv ih.1 (hp.anonneg n) hq.v0,
        mul_le_mul hh ih.2 (hp.rnonneg n) (sq_nonneg q.w)]
    · exact add_le_add ih.1 (mul_le_mul hv ih.2 (hp.rnonneg n) hq.v0)

lemma odd_ratio {p : Pulse} (hp : p.Sound) (n : ℕ) :
    p.v*p.R n ≤ (n:ℝ)*p.A n := by
  induction n with
  | zero => simp [Pulse.R]
  | succ n ih =>
    rw [Pulse.R,Pulse.A_next,Pulse.B_eq,Nat.cast_succ]
    have hw := mul_nonneg (sq_nonneg p.w) (hp.rnonneg n)
    linarith only [mul_le_mul_of_nonneg_left ih hp.v0,hw,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hw]

lemma odd_cap {p : Pulse} (hp : p.Sound) {l y : ℝ} (hl : 0 < l) (hv : l ≤ p.v)
    (hw : |p.w| ≤ y) (n : ℕ) :
    |p.B n| ≤ p.A n*min 1 ((n:ℝ)*y/l) := by
  rw [mul_min_of_nonneg _ _ (hp.anonneg n),mul_one]
  refine le_min (hp.babs n) ?_
  rw [Pulse.B_eq,abs_mul,abs_of_nonneg (hp.rnonneg n),← mul_div_assoc,le_div_iff₀ hl]
  have e := mul_le_mul_of_nonneg_left (odd_ratio hp n) ((abs_nonneg p.w).trans hw)
  have h' := mul_le_mul_of_nonneg_right (mul_le_mul hw hv hl.le ((abs_nonneg p.w).trans hw)) (hp.rnonneg n)
  linarith only [e,h']

def Approx (p : Pulse) (n : ℕ) (a b c : ℝ) : Prop :=
  a = (4/5:ℝ)^n*p.A n ∧ b = (4/5:ℝ)^n*p.B n ∧ c ≤ (4/5:ℝ)^n*p.R n

lemma approx {p : Pulse} {n : ℕ} {l c : ℝ} (hp : p.Sound)
    (hl : 0 ≤ l) (hv : l ≤ p.v) (hc : c ≤ (4/5:ℝ)^n*n*l^(n-1)) :
    Approx p n ((4/5:ℝ)^n*p.A n) ((4/5:ℝ)^n*p.B n) c := by
  refine ⟨rfl,rfl,hc.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hv _)
    (Nat.cast_nonneg n)).trans (hp.rlow n)) (by positivity)

lemma Approx.lower {p : Pulse} {n : ℕ} {a b c : ℝ} (ok : Approx p n a b c) :
    a*p.L+b*p.D+c*p.w^2 ≤ (4/5:ℝ)^n*p.total n := by
  rw [ok.1,ok.2.1,Pulse.total]
  linarith only [mul_le_mul_of_nonneg_right ok.2.2 (sq_nonneg p.w)]

structure Estimates (t : Trial) (n : ℕ) (e : Fin 10 → ℝ) : Prop where
  h0 : e 0 ≤ (4/5:ℝ)^n*t.p0.total n
  h1 : e 1 ≤ (4/5:ℝ)^n*t.p1.total n
  h2 : e 2 ≤ (4/5:ℝ)^n*t.p2.total n
  h3 : e 3 ≤ (4/5:ℝ)^n*t.p3.total n
  h4 : e 4 ≤ (4/5:ℝ)^n*t.p4.total n
  h5 : e 5 ≤ (4/5:ℝ)^n*t.p5.total n
  h6 : e 6 ≤ (4/5:ℝ)^n*t.p6.total n
  h7 : e 7 ≤ (4/5:ℝ)^n*t.p7.total n
  h8 : e 8 ≤ (4/5:ℝ)^n*t.p8.total n
  h9 : e 9 ≤ (4/5:ℝ)^n*t.p9.total n

lemma Estimates.pos {t : Trial} {n : ℕ} {e : Fin 10 → ℝ} (h : Estimates t n e)
    (he : 0 < 4*e 0+2*e 1+2*e 2+4*e 3+4*e 4+e 5+e 6+2*e 7+4*e 8+4*e 9) :
    0 < t.moment n := by
  apply pos_of_mul_pos_right (a := (4/5:ℝ)^n) _ (by positivity)
  unfold Trial.moment
  linarith only [he,h.h0,h.h1,h.h2,h.h3,h.h4,h.h5,h.h6,h.h7,h.h8,h.h9]

end Sphere.M733Proof.Mid
