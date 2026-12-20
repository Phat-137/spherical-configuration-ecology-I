import SphereWork.M733.ArchiveBound
import SphereWork.M733.Budget
namespace Sphere.M733Proof.Mid.Archive
open Sphere.Proofs.M732Work

def QTriple.same (a b : QTriple) := decide (a.x = b.x ∧ a.y = b.y ∧ a.z = b.z)
lemma QTriple.same_ok {a b : QTriple} (h : a.same b = true) : a.real = b.real := by
  obtain ⟨hx,hy,hz⟩ := of_decide_eq_true h
  simp [real,hx,hy,hz]

def Sample.join (z : Sample) (a b : QTriple) (lower : ℚ) :=
  ((z.a.same a && z.b.same b) || (z.a.same b && z.b.same a)) && decide (lower ≤ z.L)
def QTriple.cap (a : QTriple) := decide (|a.x| ≤ 20 ∧ |a.y| ≤ 20 ∧ |a.z| ≤ 20)
def QTriple.face (a : QTriple) (k d : ℚ) := decide (1 ≤ a.x+k*a.y+d*a.z)

structure Cell where
  aa : Sample
  bb : Sample
  cc : Sample
  ab : Sample
  bc : Sample
  ca : Sample
  sx : ℚ
  sy : ℚ
  sz : ℚ
  kSign : ℚ
  dSign : ℚ

namespace Cell
def a (c : Cell) := c.aa.a
def b (c : Cell) := c.bb.a
def u (c : Cell) := c.cc.a
noncomputable def rates (c : Cell) : Rates :=
  ⟨c.aa.v.real,c.bb.v.real,c.cc.v.real,c.ab.v.real,c.bc.v.real,c.ca.v.real⟩

def pairs (c : Cell) :=
  c.aa.join c.a c.a (c.sx*c.sx) && c.bb.join c.b c.b (c.sy*c.sy) &&
  c.cc.join c.u c.u (c.sz*c.sz) && c.ab.join c.a c.b (-(c.sx*c.sy)/2) &&
  c.bc.join c.b c.u (-(c.sy*c.sz)/2) && c.ca.join c.u c.a (-(c.sz*c.sx)/2)
def box (c : Cell) :=
  c.aa.v.cap && c.bb.v.cap && c.cc.v.cap && c.ab.v.cap && c.bc.v.cap && c.ca.v.cap
def face (c : Cell) :=
  decide (|c.kSign| ≤ 1 ∧ |c.dSign| ≤ 1) && c.a.face c.kSign c.dSign &&
    c.b.face c.kSign c.dSign && c.u.face c.kSign c.dSign

def valid (c : Cell) := c.pairs && c.box && c.face

structure Proved (t : Table) (c : Cell) : Prop where
  ok : c.valid = true
  aa : Bound t c.aa
  bb : Bound t c.bb
  cc : Bound t c.cc
  ab : Bound t c.ab
  bc : Bound t c.bc
  ca : Bound t c.ca

def On (c : Cell) (z : Trial) (i j k : ℝ) :=
  0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k ∧ 0 < i+j+k ∧
  direction c.a.real c.b.real c.u.real i j k = ⟨z.h,z.k,z.d⟩ ∧
  c.rates.atPoint i j k = ⟨z.B,z.C,z.M⟩

private lemma pair {z : Sample} {a b : QTriple} {l : ℚ} {w : Row}
    (h : z.join a b l = true) (p : (z.L:ℝ) < w.atPair z.a.real z.b.real z.v.real) :
    (l:ℝ) < w.atPair a.real b.real z.v.real := by
  simp only [Sample.join,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  apply (Rat.cast_le.mpr h.2).trans_lt
  rcases h.1 with ⟨u,v⟩|⟨u,v⟩
  · rwa [← QTriple.same_ok u,← QTriple.same_ok v]
  · rw [← QTriple.same_ok u,← QTriple.same_ok v]
    convert p using 1
    simp only [Row.atPair]
    ring

variable {c : Cell} {t : Table} {z : Trial} {i j k : ℝ}

lemma Proved.positive (h : Proved t c) (onCell : c.On z i j k)
    {n : ℕ} {x : ℕ → ℝ} {q : QForm} (hn : n < t.n) (hx : ∀ l, |x l| ≤ 1)
    (hm : t.matches n q = true) : Input.Positive q (fun l => x (l.val+1)) z := by
  intro w hw
  have hp := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.ok).1).1
  simp only [pairs,Bool.and_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨aa,bb⟩,cc⟩,ab⟩,bc⟩,ca⟩ := hp
  have cert : Certified w c.a.real c.b.real c.u.real c.rates c.sx c.sy c.sz := by
    constructor
    · simpa only [rates,Rat.cast_mul] using pair aa (h.aa hn hx hw hm)
    · simpa only [rates,Rat.cast_mul] using pair bb (h.bb hn hx hw hm)
    · simpa only [rates,Rat.cast_mul] using pair cc (h.cc hn hx hw hm)
    · simpa only [rates,Rat.cast_div,Rat.cast_neg,Rat.cast_mul,Rat.cast_ofNat] using pair ab (h.ab hn hx hw hm)
    · simpa only [rates,Rat.cast_div,Rat.cast_neg,Rat.cast_mul,Rat.cast_ofNat] using pair bc (h.bc hn hx hw hm)
    · simpa only [rates,Rat.cast_div,Rat.cast_neg,Rat.cast_mul,Rat.cast_ofNat] using pair ca (h.ca hn hx hw hm)
  obtain ⟨hi,hj,hk,hs,e,f⟩ := onCell
  have hpos := cert.pos hi hj hk hs
  rw [e,f] at hpos
  exact hpos

end Cell
end Sphere.M733Proof.Mid.Archive
