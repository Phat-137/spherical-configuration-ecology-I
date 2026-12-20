import SphereWork.M715.Hinges
noncomputable section
namespace Sphere.M715
open Sphere.Tasks Sphere.SevenSlope

/-- The two edges have opposite displacements about p. With H positive, the
    expression is H times the line used by the interval checker. -/
def edgePair (p c i j H w : ℝ) :=
  (H*i+j)*max 0 (p+H*c-w)+(H*i-j)*max 0 (p-H*c-w)

theorem edgePair_lower {p c i j H w v : ℝ}
    (hH : 0 < H) (hc : 0 ≤ c) (hp : 0 ≤ H*i+j)
    (h : (p-H*c ≥ w ∧ v ≤ 2*(i*(p-w)+j*c)) ∨
         (p+H*c ≤ w ∧ v ≤ 0) ∨
         (H*v ≤ (p+H*c-w)*(H*i+j) ∧ (p-H*c ≤ w ∨ v ≤ 2*(i*(p-w)+j*c))) ∨
         (v ≤ 0 ∧ v ≤ 2*(i*(p-w)+j*c))) : H*v ≤ edgePair p c i j H w := by
  unfold edgePair
  have hn := mul_nonneg hH.le hc
  rcases le_total w (p-H*c) with h1|h1
  · rw [max_eq_right (by linarith : 0 ≤ p+H*c-w),max_eq_right (by linarith : 0 ≤ p-H*c-w)]
    rcases h with h|h|⟨h,h2|h2⟩|h
    · linarith [mul_le_mul_of_nonneg_left h.2 hH.le]
    · have e1 : p+H*c-w = 0 := by linarith
      have e2 : p-H*c-w = 0 := by linarith
      rw [e1,e2,mul_zero,mul_zero,add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hH.le h.2
    · rw [show p-H*c-w=0 by linarith,mul_zero,add_zero,mul_comm (H*i+j)]
      exact h
    · linarith [mul_le_mul_of_nonneg_left h2 hH.le]
    · linarith [mul_le_mul_of_nonneg_left h.2 hH.le]
  · rw [max_eq_left (by linarith : p-H*c-w ≤ 0),mul_zero,add_zero]
    rcases h with h|h|h|h
    · rw [max_eq_right (by linarith : 0 ≤ p+H*c-w)]
      have e := congrArg (fun q => (H*i-j)*q) (show p-H*c-w = 0 by linarith)
      linarith [mul_le_mul_of_nonneg_left h.2 hH.le]
    · exact (mul_nonpos_of_nonneg_of_nonpos hH.le h.2).trans (mul_nonneg hp (le_max_left _ _))
    · exact h.1.trans (by rw [mul_comm (p+H*c-w)]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) hp)
    · exact (mul_nonpos_of_nonneg_of_nonpos hH.le h.1).trans (mul_nonneg hp (le_max_left _ _))

/-- N+ branch. The signed separation c can be negative. The companion
    edge contributes only on the side selected by its sign. -/
theorem np_split {m : ℕ} {b t : Fin m → ℝ} {u H c nb A B0 B1 D1 D B a : ℝ}
    (hH : 0 < H)
    (mass : ∑ j, b j = H*B0) (moment : ∑ j, b j*t j = H*B1)
    (direct : H*A + 2*nb*max 0 (-2*H*c) ≤ truncPower b t 1 u)
    (complement : A + 4*nb*max 0 (-c) < 0 → H*(2*D1*max 0 (u-D)+4*B*max 0 (u+a)) +
        2*nb*max 0 (2*H*c) ≤ truncPower b (-t) 1 (-u))
    (ok : 0 ≤ A + 4*nb*max 0 (-c) ∨
       0 ≤ B1-u*B0+2*D1*max 0 (u-D)+4*B*max 0 (u+a)+4*nb*max 0 c) :
    0 ≤ truncPower b t 1 u ∨ 0 ≤ (∑ j, b j*(t j-u)) + truncPower b (-t) 1 (-u) := by
  have hh : 0 ≤ 2*H := by positivity
  have scale (x : ℝ) : max 0 (2*H*x) = 2*H*max 0 x := by
    rw [mul_max_of_nonneg _ _ hh,mul_zero]
  by_cases h : 0 ≤ A + 4*nb*max 0 (-c)
  · left
    rw [show -2*H*c=2*H*(-c) by ring,scale] at direct
    linarith only [direct,mul_nonneg hH.le h]
  · right
    have hc := complement (not_le.mp h)
    have ho := ok.resolve_left h
    simp only [mul_sub, Finset.sum_sub_distrib,← Finset.sum_mul,mass,moment]
    rw [scale] at hc
    linarith only [hc,mul_nonneg hH.le ho]

/-- Pair ordering agrees with the signs chosen at the leaf. The N
    pair is signed. Its endpoints need not be sorted. -/
structure Packet where
  H : ℝ
  a : ℝ
  B : ℝ
  W : ℝ
  W1 : ℝ
  Z : ℝ
  Z1 : ℝ
  D : ℝ
  D1 : ℝ
  X : ℝ
  Y : ℝ
  e : ℝ
  Yh : ℝ
  Yl : ℝ
  ya : ℝ
  yb : ℝ
  Pp : ℝ
  Pm : ℝ
  pa : ℝ
  pb : ℝ
  Np : ℝ
  Nm : ℝ
  na : ℝ
  nb : ℝ
  c : ℝ

namespace Packet
variable (q : Packet)

def t : Fin 12 → ℝ :=
  ![-q.a,q.X,q.Y,q.W,q.Yh,q.Yl,q.Z,q.D,q.Pp,q.Pm,q.Np,q.Nm]

def g : Fin 12 → ℝ :=
  ![4*q.H*q.B,2*(q.e-q.H*q.B),2*(-q.e-q.H*q.B),q.H*q.W1,q.ya,q.yb,
    2*q.H*q.Z1,2*q.H*q.D1,2*q.pa,2*q.pb,2*q.na,2*q.nb]

def base (w : ℝ) :=
  q.H*q.W1*max 0 (q.W-w)+2*q.H*q.Z1*max 0 (q.Z-w)+
  2*(q.e-q.H*q.B)*max 0 (q.X-w)+2*(-q.e-q.H*q.B)*max 0 (q.Y-w)+
  q.ya*max 0 (q.Yh-w)+q.yb*max 0 (q.Yl-w)+
  2*q.pa*max 0 (q.Pp-w)+2*q.pb*max 0 (q.Pm-w)

theorem direct (h : q.Nm = q.Np-2*q.H*q.c)
    (hB : 0 ≤ q.B) (hH : 0 < q.H) (hD : 0 ≤ q.D1) :
    q.base q.Np + 2*q.nb*max 0 (-2*q.H*q.c) ≤ truncPower q.g q.t 1 q.Np := by
  simp [truncPower,Fin.sum_univ_succ,g,t,base,h]
  have d := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hH.le) hD)
    (le_max_left (0:ℝ) (q.D-q.Np))
  have b := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hH.le) hB)
    (le_max_left (0:ℝ) (-q.a-q.Np))
  ring_nf at d b ⊢
  linarith only [d,b]

theorem complement (h : q.Nm = q.Np-2*q.H*q.c)
    (hX : q.Np ≤ q.X) (hY : q.Np ≤ q.Y)
    (hh : q.Np ≤ q.Yh) (hl : q.Np ≤ q.Yl)
    (hp : q.Np ≤ q.Pp) (hm : q.Np ≤ q.Pm) (hz : q.Np ≤ q.Z)
    (hw : q.W1 = 0 ∨ q.Np ≤ q.W) :
    q.H*(2*q.D1*max 0 (q.Np-q.D)+4*q.B*max 0 (q.Np+q.a)) +
        2*q.nb*max 0 (2*q.H*q.c) = truncPower q.g (-q.t) 1 (-q.Np) := by
  have z : q.H*q.W1*max 0 (q.Np-q.W) = 0 := by
    rcases hw with e|e
    · rw [e,mul_zero,zero_mul]
    · rw [max_eq_left (sub_nonpos.mpr e),mul_zero]
  simp [truncPower,Fin.sum_univ_succ,g,t,h]
  ring_nf
  simp only [
    max_eq_left (sub_nonpos.mpr hX),max_eq_left (sub_nonpos.mpr hY),
    max_eq_left (sub_nonpos.mpr hh),max_eq_left (sub_nonpos.mpr hl),
    max_eq_left (sub_nonpos.mpr hp),max_eq_left (sub_nonpos.mpr hm),
    max_eq_left (sub_nonpos.mpr hz),z]
  ring

/-- The direct test alone suffices if the lower member of a pair lies below
    N+. The complementary alternative needs all three extra order bounds. -/
theorem atNp {A B0 B1 : ℝ} (h : q.Nm = q.Np-2*q.H*q.c)
    (hB : 0 ≤ q.B) (hH : 0 < q.H) (hD : 0 ≤ q.D1)
    (hmass : ∑ j, q.g j = q.H*B0) (hmoment : ∑ j, q.g j*q.t j = q.H*B1)
    (hX : q.Np ≤ q.X) (hh : q.Np ≤ q.Yh) (hp : q.Np ≤ q.Pp) (hz : q.Np ≤ q.Z)
    (hw : q.W1 = 0 ∨ q.Np ≤ q.W)
    (low : q.H*A ≤ q.base q.Np)
    (ok : 0 ≤ A+4*q.nb*max 0 (-q.c) ∨
      (q.Np ≤ q.Y ∧ q.Np ≤ q.Yl ∧ q.Np ≤ q.Pm ∧
        0 ≤ B1-q.Np*B0+2*q.D1*max 0 (q.Np-q.D)+4*q.B*max 0 (q.Np+q.a)+4*q.nb*max 0 q.c)) :
    0 ≤ truncPower q.g q.t 1 q.Np ∨
      0 ≤ (∑ j, q.g j*(q.t j-q.Np)) + truncPower q.g (-q.t) 1 (-q.Np) := by
  apply np_split (A := A) (nb := q.nb) (c := q.c) (D1 := q.D1) (D := q.D) (B := q.B)
      (a := q.a) hH hmass hmoment
  · exact (add_le_add_left low _).trans (q.direct h hB hH hD)
  · intro hn
    obtain ⟨hy,hl,hm,_⟩ := ok.resolve_left hn.not_ge
    exact (q.complement h hX hy hh hl hp hm hz hw).le
  · exact ok.imp_right fun v => v.2.2.2

end Packet
end Sphere.M715

