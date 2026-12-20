import SphereWork.M712.Fixed
import SphereWork.M712.Cosine

namespace Sphere.M712Bridge.Fx
open Cosine Real
def series (a : R) : ℕ → R × R
  | 0 => (point S, point S)
  | n+1 =>
    let p := series a n
    let q := divN (mul p.1 (mul a a)) ((2*(n:ℤ)+1)*(2*(n:ℤ)+2))
    (q, if n%2 = 0 then sub p.2 q else add p.2 q)

theorem series_ok {a : R} {x : ℝ} (ha : Fits a x) (n : ℕ) :
    Fits (series a n).1 (P (2*n) x) ∧ Fits (series a n).2 (C n x) := by
  induction n with
  | zero => norm_num [series,Fits,P,C,point,S,unit]
  | succ n ih =>
    let p := series a n
    let q := divN (mul p.1 (mul a a)) ((2*(n:ℤ)+1)*(2*(n:ℤ)+2))
    have hq : Fits q (P (2*n+2) x) := by
      have h := (ih.1.mul (ha.mul ha)).divN ((2*(n:ℤ)+1)*(2*(n:ℤ)+2)) (by positivity)
      rw [step,pow_two]
      push_cast at h ⊢
      exact h
    rw [show 2*(n+1) = 2*n+2 by omega,C]
    refine ⟨hq,?_⟩
    change Fits (if n%2=0 then sub p.2 q else add p.2 q) (C n x + (-1:ℝ)^(n+1)*P (2*n+2) x)
    split
    next h =>
      have eq : (-1:ℝ)^n = 1 := by
        rw [show n=2*(n/2) by omega,pow_mul]; norm_num
      rw [pow_succ,eq,one_mul,neg_one_mul,← sub_eq_add_neg]
      exact ih.2.sub hq
    next h =>
      have eq : (-1:ℝ)^(n+1) = 1 := by
        rw [show n+1=2*((n+1)/2) by omega,pow_mul]; norm_num
      rw [eq,one_mul]
      exact ih.2.add hq

def cosT (a : R) : R := cap (add (series a 18).2 (-1,1))

theorem cosT_ok {a : R} {x : ℝ} (ha : Fits a x) (h : x ∈ Set.Icc (0:ℝ) 4) :
    Fits (cosT a) (cos x) := by
  have he : Fits (-1,1) (cos x - C 18 x) := by
    have h0 := mul_le_mul_of_nonneg_left (table_error h) pos.le
    rw [mul_div_cancel₀ _ pos.ne',← abs_of_pos pos,← abs_mul] at h0
    simpa [Fits] using abs_le.mp h0
  have H := (series_ok ha 18).2.add he
  rw [add_sub_cancel] at H
  exact H.cap (abs_cos_le_one x)

def piBound : R := (3454217652260,3454217652456)

theorem pi_ok : Fits piBound π := by
  have hp : 2 ≤ π := by
    by_contra! h
    exact (sin_pos_of_pos_of_le_two pi_pos h.le).ne' sin_pi
  let l : ℝ := 1727108826130 / unit
  let u : ℝ := 1727108826228 / unit
  have hl : Fits (point 1727108826130) l := by norm_num [Fits,point,l,unit]
  have hu : Fits (point 1727108826228) u := by norm_num [Fits,point,u,unit]
  have h1 := (cosT_ok hl (by norm_num [Set.mem_Icc,l,unit])).1
  have h2 := (cosT_ok hu (by norm_num [Set.mem_Icc,u,unit])).2
  have c1 : 0 < (cosT (point 1727108826130)).1 := by decide +kernel
  have c2 : (cosT (point 1727108826228)).2 < 0 := by decide +kernel
  have e1 : l ≤ π/2 := by
    by_contra! h
    have bad := cos_le_cos_of_nonneg_of_le_pi (half_pos pi_pos).le
      (show l ≤ π from le_trans (by norm_num [l,unit]) hp) h.le
    rw [cos_pi_div_two] at bad
    exact not_lt.mpr (h1.trans (mul_nonpos_of_nonneg_of_nonpos pos.le bad))
      (by exact_mod_cast c1)
  have e2 : π/2 ≤ u := by
    by_contra! h
    have bad := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ u by norm_num [u,unit])
      (by linarith [pi_pos]) h.le
    rw [cos_pi_div_two] at bad
    exact not_lt.mpr ((mul_nonneg pos.le bad).trans h2) (by exact_mod_cast c2)
  norm_num [Fits,piBound,unit,l,u] at e1 e2 ⊢
  constructor <;> linarith
end Sphere.M712Bridge.Fx

