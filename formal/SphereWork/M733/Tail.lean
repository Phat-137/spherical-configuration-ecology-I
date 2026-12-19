import SphereWork.M733.Moments
import SphereWork.M732.Ratio
import SphereWork.M733.Sectors

noncomputable section
namespace Sphere.M733Proof.Mid
open Sphere.Tasks Sphere.Proofs.M732Work

/-- Lower bound on a pair valid at every degree from N onwards. -/
def Floor (p : Pulse) (N : ℕ) (f : ℝ) : Prop :=
  ∃ (q : Pulse) (s : ℝ), p.Sound ∧ q.Sound ∧ 0 < q.v ∧ p.v ≤ q.v ∧
    |p.w| ≤ |q.w| ∧ s*q.A N ≤ q.R N ∧ f ≤ p.L - |p.D| + s*p.w^2

lemma Floor.apply {p : Pulse} {N n : ℕ} {f : ℝ} (h : Floor p N f)
    (hn : N ≤ n) : p.A n*f ≤ p.total n := by
  obtain ⟨q,s,hp,hq,hv,ht,hw,hs,hf⟩ := h
  have hr := mul_le_mul_of_nonneg_right (hp.ratio hq hv ht hw hn hs) (sq_nonneg p.w)
  have hd := (neg_le_abs (p.B n*p.D)).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hp.babs n) (abs_nonneg p.D) :
    |p.B n*p.D| ≤ p.A n * |p.D|)
  unfold Pulse.total
  linarith only [mul_le_mul_of_nonneg_left hf (hp.anonneg n),hr,hd]

/-- The last five pair groups are paid from group zero at a geometric rate. -/
def Guard (p z : Pulse) (N : ℕ) (g : ℝ) : Prop :=
  ∃ r : ℝ, p.Sound ∧ z.Sound ∧ 0 ≤ r ∧ r ≤ 1 ∧
    p.v + |p.w| ≤ r*z.v ∧ r^N*(|p.L|+|p.D|) ≤ g

lemma Guard.apply {p z : Pulse} {N n : ℕ} {g : ℝ} (h : Guard p z N g)
    (hn : N ≤ n) : -(z.A n*g) ≤ p.total n := by
  obtain ⟨r,hp,hz,hr,hr',hu,hg⟩ := h
  have ha := hp.ahigh hu n
  rw [mul_pow] at ha
  have hq := mul_le_mul (pow_le_pow_of_le_one hr hr' hn) (hz.alow n)
    (pow_nonneg hz.v0 n) (pow_nonneg hr N)
  have hu' := mul_le_mul_of_nonneg_right (ha.trans hq) (add_nonneg (abs_nonneg p.L) (abs_nonneg p.D))
  have hl := mul_le_mul_of_nonneg_left (neg_le_abs p.L) (hp.anonneg n)
  have hd := neg_le_abs (p.B n*p.D)
  rw [abs_mul] at hd
  unfold Pulse.total
  linarith only [hu',hl,hd,mul_le_mul_of_nonneg_right (hp.babs n) (abs_nonneg p.D),
    mul_le_mul_of_nonneg_left hg (hz.anonneg n),mul_nonneg (hp.rnonneg n) (sq_nonneg p.w)]

def Borrow (p : Pulse) (N : ℕ) (v r : ℝ) :=
  Floor p N 0 ∨ (Floor p N (-(r/2)) ∧ p.v+|p.w| ≤ v)

lemma Borrow.apply {p : Pulse} {N n : ℕ} {v r : ℝ} (h : Borrow p N v r)
    (hn : N ≤ n) (hv : 0 ≤ v) (hr : 0 ≤ r) : -(v^n*r/2) ≤ p.total n := by
  rcases h with h|⟨h,hu⟩
  · linarith only [h.apply hn,mul_nonneg (pow_nonneg hv n) hr]
  · have hp : p.Sound := by obtain ⟨_,_,hp,_⟩ := h; exact hp
    linarith only [h.apply hn,mul_le_mul_of_nonneg_right (hp.ahigh hu n) hr]

structure Tail (t : Trial) (N : ℕ) where
  v : ℝ
  r : ℝ
  g : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  g5 : ℝ
  g6 : ℝ
  g7 : ℝ
  g8 : ℝ
  g9 : ℝ
  hv : 0 < v
  hr : 0 < r
  h0 : Floor t.p0 N (a+g)
  h1 : Borrow t.p1 N v r
  h2 : Borrow t.p2 N v r
  h3 : Floor t.p3 N b
  h4 : Floor t.p4 N c
  h5 : Guard t.p5 t.p0 N g5
  h6 : Guard t.p6 t.p0 N g6
  h7 : Guard t.p7 t.p0 N g7
  h8 : Guard t.p8 t.p0 N g8
  h9 : Guard t.p9 t.p0 N g9
  paid : g5+g6+2*g7+4*g8+4*g9 ≤ 4*g
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  dest : (v ≤ t.p0.v ∧ r ≤ a) ∨ (v ≤ t.p3.v ∧ r ≤ b) ∨ (v ≤ t.p4.v ∧ r ≤ c)

lemma Floor.sound {p : Pulse} {N : ℕ} {f : ℝ} (h : Floor p N f) : p.Sound := by
  obtain ⟨_,_,hp,_⟩ := h
  exact hp

set_option maxHeartbeats 1400000 in
lemma Tail.pos {t : Trial} {N n : ℕ} (u : Tail t N) (hn : N ≤ n) : 0 < t.moment n := by
  have h0 := u.h0.sound.anonneg n
  have h3 := u.h3.sound.anonneg n
  have h4 := u.h4.sound.anonneg n
  have aux {p : Pulse} {a : ℝ} (hp : p.Sound) (h : u.v ≤ p.v ∧ u.r ≤ a) :
      u.v^n*u.r ≤ p.A n*a :=
    mul_le_mul ((pow_le_pow_left₀ u.hv.le h.1 n).trans (hp.alow n)) h.2 u.hr.le (hp.anonneg n)
  have h : u.v^n*u.r ≤ t.p0.A n*u.a+t.p3.A n*u.b+t.p4.A n*u.c := by
    rcases u.dest with e|e|e
    · linarith only [aux u.h0.sound e,mul_nonneg h3 u.hb,mul_nonneg h4 u.hc]
    · linarith only [aux u.h3.sound e,mul_nonneg h0 u.ha,mul_nonneg h4 u.hc]
    · linarith only [aux u.h4.sound e,mul_nonneg h0 u.ha,mul_nonneg h3 u.hb]
  unfold Trial.moment
  linarith only [h,u.h0.apply hn,u.h1.apply hn u.hv.le u.hr.le,u.h2.apply hn u.hv.le u.hr.le,
    u.h3.apply hn,u.h4.apply hn,u.h5.apply hn,u.h6.apply hn,u.h7.apply hn,u.h8.apply hn,
    u.h9.apply hn,mul_le_mul_of_nonneg_left u.paid h0,mul_pos (pow_pos u.hv n) u.hr]

end Sphere.M733Proof.Mid
