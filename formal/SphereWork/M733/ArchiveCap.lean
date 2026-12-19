import SphereWork.M733.ArchiveCell
namespace Sphere.M733Proof.Mid.Archive
open Sphere.Proofs.M732Work

lemma QTriple.cap_ok {a : QTriple} (h : a.cap = true) :
    |a.real.x| ≤ 20 ∧ |a.real.y| ≤ 20 ∧ |a.real.z| ≤ 20 := by
  simp only [real]
  exact_mod_cast of_decide_eq_true h

lemma QTriple.face_ok {a : QTriple} {p q : ℚ} (h : a.face p q = true) :
    1 ≤ a.real.x+(p:ℝ)*a.real.y+(q:ℝ)*a.real.z := by
  simp only [real]
  exact_mod_cast of_decide_eq_true h

namespace Cell
variable {c : Cell} {t : Table} {z : Trial} {i j k : ℝ}
private lemma coef {a : ℚ} (h : |a| ≤ 1) (x : ℝ) : (a:ℝ)*x ≤ |x| := by
  have l : |(a:ℝ)| ≤ 1 := by exact_mod_cast h
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) l

set_option maxHeartbeats 1000000 in
lemma Proved.size (h : Proved t c) (onCell : c.On z i j k) : i+j+k ≤ z.totalSize := by
  have hf := (Bool.and_eq_true_iff.mp h.ok).2
  simp only [face,Bool.and_eq_true,decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨h1,h2⟩,ha⟩,hb⟩,hu⟩ := hf
  obtain ⟨hi,hj,hk,_,e,_⟩ := onCell
  have he := congrArg (fun v : Triple => v.x+(c.kSign:ℝ)*v.y+(c.dSign:ℝ)*v.z) e
  simp only [direction] at he
  unfold Trial.totalSize
  linarith only [he, le_abs_self z.h,coef h1 z.k,coef h2 z.d,
    mul_le_mul_of_nonneg_left (QTriple.face_ok ha) hi,
    mul_le_mul_of_nonneg_left (QTriple.face_ok hb) hj,
    mul_le_mul_of_nonneg_left (QTriple.face_ok hu) hk]

set_option maxHeartbeats 1500000 in
private lemma quad {a b c d e f s : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hs : i+j+k ≤ s) (ha : |a| ≤ 20) (hb : |b| ≤ 20) (hc : |c| ≤ 20)
    (hd : |d| ≤ 20) (he : |e| ≤ 20) (hf : |f| ≤ 20) :
    |i^2*a+j^2*b+k^2*c+2*(i*j*d+j*k*e+k*i*f)| ≤ 20*s^2 := by
  have hl := pow_le_pow_left₀ (show 0 ≤ i+j+k by positivity) hs 2
  rw [abs_le]
  constructor
  · linarith only [hl,
    mul_le_mul_of_nonneg_left (abs_le.mp ha).1 (sq_nonneg i),
    mul_le_mul_of_nonneg_left (abs_le.mp hb).1 (sq_nonneg j),
    mul_le_mul_of_nonneg_left (abs_le.mp hc).1 (sq_nonneg k),
    mul_le_mul_of_nonneg_left (abs_le.mp hd).1 (mul_nonneg hi hj),
    mul_le_mul_of_nonneg_left (abs_le.mp he).1 (mul_nonneg hj hk),
    mul_le_mul_of_nonneg_left (abs_le.mp hf).1 (mul_nonneg hk hi)]
  · linarith only [hl,
    mul_le_mul_of_nonneg_left (abs_le.mp ha).2 (sq_nonneg i),
    mul_le_mul_of_nonneg_left (abs_le.mp hb).2 (sq_nonneg j),
    mul_le_mul_of_nonneg_left (abs_le.mp hc).2 (sq_nonneg k),
    mul_le_mul_of_nonneg_left (abs_le.mp hd).2 (mul_nonneg hi hj),
    mul_le_mul_of_nonneg_left (abs_le.mp he).2 (mul_nonneg hj hk),
    mul_le_mul_of_nonneg_left (abs_le.mp hf).2 (mul_nonneg hk hi)]

lemma Proved.rateCap (h : Proved t c) (onCell : c.On z i j k) : z.RateCap := by
  have hs := h.size onCell
  have hp := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.ok).1).2
  simp only [box,Bool.and_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨aa,bb⟩,cc⟩,ab⟩,bc⟩,ca⟩ := hp
  obtain ⟨hi,hj,hk,_,_,f⟩ := onCell
  refine ⟨?_,?_,?_⟩
  · have eq := congrArg Triple.x f
    change (c.rates.atPoint i j k).x = z.B at eq
    rw [← eq]
    exact quad hi hj hk hs (QTriple.cap_ok aa).1 (QTriple.cap_ok bb).1 (QTriple.cap_ok cc).1 (QTriple.cap_ok ab).1 (QTriple.cap_ok bc).1 (QTriple.cap_ok ca).1
  · have eq := congrArg Triple.y f
    change (c.rates.atPoint i j k).y = z.C at eq
    rw [← eq]
    exact quad hi hj hk hs (QTriple.cap_ok aa).2.1 (QTriple.cap_ok bb).2.1 (QTriple.cap_ok cc).2.1 (QTriple.cap_ok ab).2.1 (QTriple.cap_ok bc).2.1 (QTriple.cap_ok ca).2.1
  · have eq := congrArg Triple.z f
    change (c.rates.atPoint i j k).z = z.M at eq
    rw [← eq]
    exact quad hi hj hk hs (QTriple.cap_ok aa).2.2 (QTriple.cap_ok bb).2.2 (QTriple.cap_ok cc).2.2 (QTriple.cap_ok ab).2.2 (QTriple.cap_ok bc).2.2 (QTriple.cap_ok ca).2.2
end Cell
end Sphere.M733Proof.Mid.Archive
