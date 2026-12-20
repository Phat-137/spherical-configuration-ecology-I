import SphereWork.M715.Ordinary

noncomputable section
namespace Sphere.M715.Packet
open Sphere.Tasks Sphere.SevenSlope

variable (q : Packet)

-- Beyond both N knots, the N pair contributes zero and the D and
-- fixed-point terms are nonnegative.
theorem beyond {w : ℝ} (hn : q.Np ≤ w) (hm : q.Nm ≤ w)
    (hB : 0 ≤ q.B) (hH : 0 < q.H) (hD : 0 ≤ q.D1) (h : 0 ≤ q.base w) :
    0 ≤ truncPower q.g q.t 1 w := by
  simp [truncPower,Fin.sum_univ_succ,g,t,max_eq_left (sub_nonpos.mpr hn),max_eq_left (sub_nonpos.mpr hm)]
  have d := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hH.le) hD)
    (le_max_left (0:ℝ) (q.D-w))
  have b := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hH.le) hB)
    (le_max_left (0:ℝ) (-q.a-w))
  unfold base at h
  ring_nf at d b h ⊢
  linarith only [d,b,h]

structure Checks (q : Packet) (B0 B1 A : ℝ) : Prop where
  H : 0 < q.H
  B : 0 ≤ q.B
  sign : 0 ≤ q.e ∧ q.yb ≤ 0 ∧ q.pb ≤ 0 ∧ q.nb ≤ 0
  D1 : 0 ≤ q.D1
  mass : ∑ j, q.g j = q.H*B0
  moment : ∑ j, q.g j*q.t j = q.H*B1
  nonneg : 0 ≤ B0
  strict : 0 < B1-q.D*B0
  within : ∀ j, q.t j ∈ Set.Icc (-1:ℝ) 1
  least : ∀ i, q.g i ≠ 0 → q.D ≤ q.t i
  fixed : q.B = 0 ∨ 0 ≤ B1 ∧ 0 ≤ q.a ∧ ∀ j, q.g j < 0 → -q.a ≤ q.t j
  gap : q.Nm = q.Np-2*q.H*q.c
  extra : q.W1 = 0 ∨ max q.Np q.Nm ≤ q.W ∧ 0 ≤ q.base q.W
  high : ∀ w ∈ ({q.Yh,q.Pp,q.Z,q.X} : Set ℝ), max q.Np q.Nm ≤ w ∧ 0 ≤ q.base w
  direct : q.H*A ≤ q.base q.Np
  np : 0 ≤ A+4*q.nb*max 0 (-q.c) ∨
      (q.Np ≤ q.Y ∧ q.Np ≤ q.Yl ∧ q.Np ≤ q.Pm ∧
        0 ≤ B1-q.Np*B0+2*q.D1*max 0 (q.Np-q.D)+4*q.B*max 0 (q.Np+q.a)+4*q.nb*max 0 q.c)

theorem packet_moments (old : M404) {B0 B1 A : ℝ} (h : q.Checks B0 B1 A) :
    0 ≤ ∑ i, q.g i ∧ 0 < ∑ i, q.g i*(1+q.t i) ∧ Breaks q.g q.t := by
  have mass := h.mass
  have moment := h.moment
  refine ⟨by rw [mass]; exact mul_nonneg h.H.le h.nonneg,?_,?_⟩
  · simp only [mul_add,mul_one,Finset.sum_add_distrib,mass,moment]
    rw [← mul_add]
    have hd : -1 ≤ q.D := (h.within 7).1
    exact mul_pos h.H (by linarith [h.strict,mul_le_mul_of_nonneg_right hd h.nonneg])
  have all (w : ℝ) (hw : w ∈ ({q.Yh,q.Pp,q.Z,q.X} : Set ℝ)) :
      0 ≤ truncPower q.g q.t 1 w := by
    obtain ⟨he,hb⟩ := h.high w hw
    exact q.beyond (max_le_iff.mp he).1 (max_le_iff.mp he).2 h.B h.H h.D1 hb
  have hd0 : 0 ≤ truncPower q.g q.t 1 q.D := by
    have he : truncPower q.g q.t 1 q.D = ∑ j, q.g j*(q.t j-q.D) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases e : q.g j = 0
      · simp [e]
      · rw [max_eq_right (sub_nonneg.mpr (h.least j e)),pow_one]
    rw [he]
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,mass,moment]
    linarith only [mul_pos h.H h.strict]
  have split (x : ℝ) :
      truncPower q.g q.t 1 x =
        (∑ j, q.g j*(q.t j-x)) + truncPower q.g (-q.t) 1 (-x) := by
    rw [(old _ q.g q.t).2.1 1 le_rfl]
    simp
  have hw : q.W1 = 0 ∨ q.Np ≤ q.W := h.extra.imp_right fun v => (max_le_iff.mp v.1).1
  have high (w) (hw : w ∈ ({q.Yh,q.Pp,q.Z,q.X} : Set ℝ)) :=
    (max_le_iff.mp (h.high w hw).1).1
  have hn := q.atNp h.gap h.B h.H h.D1 mass moment
    (high _ (by simp : q.X ∈ ({q.Yh,q.Pp,q.Z,q.X} : Set ℝ)))
    (high _ (by simp : q.Yh ∈ ({q.Yh,q.Pp,q.Z,q.X} : Set ℝ)))
    (high _ (by simp : q.Pp ∈ ({q.Yh,q.Pp,q.Z,q.X} : Set ℝ)))
    (high _ (by simp : q.Z ∈ ({q.Yh,q.Pp,q.Z,q.X} : Set ℝ))) hw h.direct h.np
  rw [← split] at hn
  intro i _ jump
  obtain ⟨j,hj,gj⟩ : ∃ j, q.t j = q.t i ∧ 0 < q.g j := by
    by_contra! he
    exact jump.not_ge (Finset.sum_nonpos fun j hj => he j (Finset.mem_filter.mp hj).2)
  left
  rw [← hj]
  obtain ⟨he,hy,hp,hnb⟩ := h.sign
  fin_cases j
  · change 0 ≤ truncPower q.g q.t 1 (-q.a)
    rw [split]
    rcases h.fixed with hb|⟨h1,ha,hb⟩
    · change 0 < 4*q.H*q.B at gj
      simp [hb] at gj
    apply add_nonneg
    · simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,mass,moment]
      exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h.H.le h.nonneg)
        (neg_nonpos.mpr ha)).trans (mul_nonneg h.H.le h1))
    apply Finset.sum_nonneg
    intro i _
    rcases le_or_gt 0 (q.g i) with hi|hi
    · exact mul_nonneg hi (pow_nonneg (le_max_left _ _) _)
    · have hx : (-q.t) i ≤ - -q.a := neg_le_neg (hb i hi)
      rw [max_eq_left (sub_nonpos.mpr hx),pow_one,mul_zero]
  · exact all q.X (by simp)
  · change 0 < 2*(-q.e-q.H*q.B) at gj
    linarith [mul_nonneg h.H.le h.B]
  · rcases h.extra with e|⟨he,hb⟩
    · change 0 < q.H*q.W1 at gj
      simp [e] at gj
    · exact q.beyond (max_le_iff.mp he).1 (max_le_iff.mp he).2 h.B h.H h.D1 hb
  · exact all q.Yh (by simp)
  · exact (hy.not_gt gj).elim
  · exact all q.Z (by simp)
  · exact hd0
  · exact all q.Pp (by simp)
  · change 0 < 2*q.pb at gj
    linarith
  · exact hn.elim id id
  · change 0 < 2*q.nb at gj
    linarith

end Sphere.M715.Packet

