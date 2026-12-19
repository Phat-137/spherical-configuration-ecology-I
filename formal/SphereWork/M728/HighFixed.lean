import SphereWork.M728.HighBridge
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Sphere.Work.M728
open Sphere.Tasks
noncomputable section

private def ff (n : ℕ) (lam C l r : ℝ) : Prop :=
  ∀ t : ℝ, l ≤ t → t ≤ r → 0 ≤ t → Real.cos (Real.pi*t) ≤ 23/50 →
    C < normalizedEdge (Real.cos (Real.pi*t))^n+lam*t

private lemma cos_step {x v w : ℝ} (hv : 0 ≤ v) (h : v ≤ Real.cos x)
    (hw : w ≤ 2*v^2-1) : w ≤ Real.cos (2*x) := by
  rw [Real.cos_two_mul]
  have ht := pow_le_pow_left₀ hv h 2
  linarith

private lemma cos_lower {t r c₀ c₁ c₂ c₃ c₄ : ℝ} (ht : 0 ≤ t) (htr : t ≤ r)
    (n₀ : 0 ≤ c₀) (n₁ : 0 ≤ c₁) (n₂ : 0 ≤ c₂) (n₃ : 0 ≤ c₃)
    (p₀ : c₀ ≤ 1-(3.1416*r/16)^2/2) (p₁ : c₁ ≤ 2*c₀^2-1) (p₂ : c₂ ≤ 2*c₁^2-1)
    (p₃ : c₃ ≤ 2*c₂^2-1) (p₄ : c₄ ≤ 2*c₃^2-1) : c₄ ≤ Real.cos (Real.pi*t) := by
  have hp := Real.pi_lt_d4.le
  have hm₁ := mul_le_mul_of_nonneg_right hp ht
  have hm₂ := mul_le_mul_of_nonneg_left htr (by norm_num : (0:ℝ) ≤ 3.1416)
  have harg : Real.pi*t/16 ≤ 3.1416*r/16 := by linarith
  have hn : 0 ≤ Real.pi*t/16 := by positivity
  have hs := pow_le_pow_left₀ hn harg 2
  have h₀ : c₀ ≤ Real.cos (Real.pi*t/16) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := Real.pi*t/16)
    linarith
  have h₁ := cos_step n₀ h₀ p₁
  have h₂ := cos_step n₁ h₁ p₂
  have h₃ := cos_step n₂ h₂ p₃
  have h₄ := cos_step n₃ h₃ p₄
  rwa [show 2*(2*(2*(2*(Real.pi*t/16)))) = Real.pi*t by ring] at h₄

private lemma ff_join {n : ℕ} {lam C l m r : ℝ}
    (hL : ff n lam C l m) (hR : ff n lam C m r) : ff n lam C l r := by
  intro t hl hr ht hc
  by_cases hm : t ≤ m
  · exact hL t hl hm ht hc
  · exact hR t (le_of_not_ge hm) hr ht hc

private lemma ff_excluded {n : ℕ} {lam C l r c₀ c₁ c₂ c₃ c₄ : ℝ}
    (n₀ : 0 ≤ c₀) (n₁ : 0 ≤ c₁) (n₂ : 0 ≤ c₂) (n₃ : 0 ≤ c₃)
    (p₀ : c₀ ≤ 1-(3.1416*r/16)^2/2) (p₁ : c₁ ≤ 2*c₀^2-1) (p₂ : c₂ ≤ 2*c₁^2-1)
    (p₃ : c₃ ≤ 2*c₂^2-1) (p₄ : c₄ ≤ 2*c₃^2-1) (hc₄ : 23/50 < c₄) :
    ff n lam C l r := by
  intro t _ hr ht hc
  have h := cos_lower ht hr n₀ n₁ n₂ n₃ p₀ p₁ p₂ p₃ p₄
  linarith

private lemma ff_leaf {n : ℕ} {lam C l r c₀ c₁ c₂ c₃ c₄ : ℝ}
    (n₀ : 0 ≤ c₀) (n₁ : 0 ≤ c₁) (n₂ : 0 ≤ c₂) (n₃ : 0 ≤ c₃)
    (p₀ : c₀ ≤ 1-(3.1416*r/16)^2/2) (p₁ : c₁ ≤ 2*c₀^2-1) (p₂ : c₂ ≤ 2*c₁^2-1)
    (p₃ : c₃ ≤ 2*c₂^2-1) (p₄ : c₄ ≤ 2*c₃^2-1) (hbase : 0 ≤ normalizedEdge c₄)
    (hlam : 0 ≤ lam) (hL : C < normalizedEdge c₄ ^ n+lam*l) : ff n lam C l r := by
  intro t hl hr ht _
  have h := cos_lower ht hr n₀ n₁ n₂ n₃ p₀ p₁ p₂ p₃ p₄
  have ha : normalizedEdge c₄ ≤ normalizedEdge (Real.cos (Real.pi*t)) := by
    unfold normalizedEdge
    linarith
  have hpow := pow_le_pow_left₀ hbase ha n
  exact hL.trans_le (add_le_add hpow (mul_le_mul_of_nonneg_left hl hlam))

private lemma ff_final {n : ℕ} {lam C r : ℝ} (hr : (0.42:ℝ) ≤ r)
    (hlam : 0 ≤ lam) (h₀ : C < lam*0.42) (h : ff n lam C 0 r) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Real.cos (Real.pi*t) ≤ 23/50 →
      C < normalizedEdge (Real.cos (Real.pi*t))^n+lam*t := by
  intro t ht _ hc
  by_cases htr : t ≤ r
  · exact h t ht htr ht hc
  · have ht' : (0.42:ℝ) ≤ t := hr.trans (le_of_not_ge htr)
    have hmul := mul_le_mul_of_nonneg_left ht' hlam
    have hp : 0 ≤ normalizedEdge (Real.cos (Real.pi*t))^n := by
      apply pow_nonneg
      unfold normalizedEdge
      linarith [Real.neg_one_le_cos (Real.pi*t)]
    linarith

/- The fixed-fixed edge certificates use 24-bit outward rounding.
A leaf stores five cosine lower bounds from four angle-doubling steps.
The partition and every arithmetic inequality are checked by Lean. -/
set_option maxHeartbeats 3000000 in
theorem fixed24 :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Real.cos (Real.pi*t) ≤ 23/50 →
      (1691/100 : ℝ) < normalizedEdge (Real.cos (Real.pi*t))^24+(204/5 : ℝ)*t := by
  apply ff_final (r := (7046431/16777216 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  apply ff_join (m := (3523215/16777216 : ℝ))
  · apply ff_excluded (c₀ := (16762953/16777216 : ℝ)) (c₁ := (4180047/4194304 : ℝ)) (c₂ := (16549491/16777216 : ℝ)) (c₃ := (7936249/8388608 : ℝ)) (c₄ := (6627959/8388608 : ℝ)) <;> norm_num [normalizedEdge]
  · apply ff_join (m := (5284823/16777216 : ℝ))
    · apply ff_excluded (c₀ := (16745125/16777216 : ℝ)) (c₁ := (8324487/8388608 : ℝ)) (c₂ := (508319/524288 : ℝ)) (c₃ := (14764313/16777216 : ℝ)) (c₄ := (9208613/16777216 : ℝ)) <;> norm_num [normalizedEdge]
    · apply ff_join (m := (6165627/16777216 : ℝ))
      · apply ff_join (m := (5725225/16777216 : ℝ))
        · apply ff_excluded (c₀ := (8369777/8388608 : ℝ)) (c₁ := (16626737/16777216 : ℝ)) (c₂ := (16177999/16777216 : ℝ)) (c₃ := (14423151/16777216 : ℝ)) (c₄ := (125337/262144 : ℝ)) <;> norm_num [normalizedEdge]
        · apply ff_leaf (c₀ := (16733537/16777216 : ℝ)) (c₁ := (16602727/16777216 : ℝ)) (c₂ := (16082889/16777216 : ℝ)) (c₃ := (14057377/16777216 : ℝ)) (c₄ := (6779713/16777216 : ℝ)) <;> norm_num [normalizedEdge]
      · apply ff_join (m := (6606029/16777216 : ℝ))
        · apply ff_join (m := (1596457/4194304 : ℝ))
          · apply ff_join (m := (6275727/16777216 : ℝ))
            · apply ff_leaf (c₀ := (16731963/16777216 : ℝ)) (c₁ := (518639/524288 : ℝ)) (c₂ := (16058039/16777216 : ℝ)) (c₃ := (3490541/4194304 : ℝ)) (c₄ := (1615421/4194304 : ℝ)) <;> norm_num [normalizedEdge]
            · apply ff_leaf (c₀ := (8365181/8388608 : ℝ)) (c₁ := (16590061/16777216 : ℝ)) (c₂ := (16032771/16777216 : ℝ)) (c₃ := (13865501/16777216 : ℝ)) (c₄ := (3070511/8388608 : ℝ)) <;> norm_num [normalizedEdge]
          · apply ff_join (m := (811991/2097152 : ℝ))
            · apply ff_join (m := (3220439/8388608 : ℝ))
              · apply ff_leaf (c₀ := (8364775/8388608 : ℝ)) (c₁ := (8293411/8388608 : ℝ)) (c₂ := (16019961/16777216 : ℝ)) (c₃ := (6908277/8388608 : ℝ)) (c₄ := (5979499/16777216 : ℝ)) <;> norm_num [normalizedEdge]
              · apply ff_leaf (c₀ := (4182183/4194304 : ℝ)) (c₁ := (2072945/2097152 : ℝ)) (c₂ := (8003531/8388608 : ℝ)) (c₃ := (13767307/16777216 : ℝ)) (c₄ := (2908781/8388608 : ℝ)) <;> norm_num [normalizedEdge]
            · apply ff_join (m := (3275489/8388608 : ℝ))
              · apply ff_join (m := (6523453/16777216 : ℝ))
                · apply ff_leaf (c₀ := (65345/65536 : ℝ)) (c₁ := (16581917/16777216 : ℝ)) (c₂ := (8000283/8388608 : ℝ)) (c₃ := (13742521/16777216 : ℝ)) (c₄ := (2868139/8388608 : ℝ)) <;> norm_num [normalizedEdge]
                · apply ff_leaf (c₀ := (16727907/16777216 : ℝ)) (c₁ := (16580269/16777216 : ℝ)) (c₂ := (15994051/16777216 : ℝ)) (c₃ := (1714709/2097152 : ℝ)) (c₄ := (5654935/16777216 : ℝ)) <;> norm_num [normalizedEdge]
              · apply ff_join (m := (6578503/16777216 : ℝ))
                · apply ff_leaf (c₀ := (16727491/16777216 : ℝ)) (c₁ := (8289305/8388608 : ℝ)) (c₂ := (7993747/8388608 : ℝ)) (c₃ := (6846337/8388608 : ℝ)) (c₄ := (1393313/4194304 : ℝ)) <;> norm_num [normalizedEdge]
                · apply ff_join (m := (3296133/8388608 : ℝ))
                  · apply ff_leaf (c₀ := (16727283/16777216 : ℝ)) (c₁ := (16577781/16777216 : ℝ)) (c₂ := (15984217/16777216 : ℝ)) (c₃ := (1710023/2097152 : ℝ)) (c₄ := (345781/1048576 : ℝ)) <;> norm_num [normalizedEdge]
                  · apply ff_leaf (c₀ := (16727075/16777216 : ℝ)) (c₁ := (16576951/16777216 : ℝ)) (c₂ := (15980937/16777216 : ℝ)) (c₃ := (13667685/16777216 : ℝ)) (c₄ := (1372937/4194304 : ℝ)) <;> norm_num [normalizedEdge]
        · apply ff_join (m := (3413115/8388608 : ℝ))
          · apply ff_join (m := (6716129/16777216 : ℝ))
            · apply ff_join (m := (6661079/16777216 : ℝ))
              · apply ff_join (m := (3316777/8388608 : ℝ))
                · apply ff_join (m := (6619791/16777216 : ℝ))
                  · apply ff_leaf (c₀ := (16726865/16777216 : ℝ)) (c₁ := (8288057/8388608 : ℝ)) (c₂ := (15977629/16777216 : ℝ)) (c₃ := (13655083/16777216 : ℝ)) (c₄ := (2725351/8388608 : ℝ)) <;> norm_num [normalizedEdge]
                  · apply ff_leaf (c₀ := (130677/131072 : ℝ)) (c₁ := (1035955/1048576 : ℝ)) (c₂ := (15974333/16777216 : ℝ)) (c₃ := (426329/524288 : ℝ)) (c₄ := (2704923/8388608 : ℝ)) <;> norm_num [normalizedEdge]
                · apply ff_join (m := (1661829/4194304 : ℝ))
                  · apply ff_leaf (c₀ := (8363223/8388608 : ℝ)) (c₁ := (16574443/16777216 : ℝ)) (c₂ := (15971025/16777216 : ℝ)) (c₃ := (13629931/16777216 : ℝ)) (c₄ := (1342223/4194304 : ℝ)) <;> norm_num [normalizedEdge]
                  · apply ff_leaf (c₀ := (16726235/16777216 : ℝ)) (c₁ := (16573601/16777216 : ℝ)) (c₂ := (7983849/8388608 : ℝ)) (c₃ := (851079/1048576 : ℝ)) (c₄ := (1331937/4194304 : ℝ)) <;> norm_num [normalizedEdge]
              · apply ff_join (m := (1672151/4194304 : ℝ))
                · apply ff_join (m := (6674841/16777216 : ℝ))
                  · apply ff_leaf (c₀ := (2090753/2097152 : ℝ)) (c₁ := (2071595/2097152 : ℝ)) (c₂ := (15964375/16777216 : ℝ)) (c₃ := (6802307/8388608 : ℝ)) (c₄ := (5286697/16777216 : ℝ)) <;> norm_num [normalizedEdge]
                  · apply ff_leaf (c₀ := (16725813/16777216 : ℝ)) (c₁ := (8285959/8388608 : ℝ)) (c₂ := (1995131/2097152 : ℝ)) (c₃ := (849497/1048576 : ℝ)) (c₄ := (2622823/8388608 : ℝ)) <;> norm_num [normalizedEdge]
                · apply ff_join (m := (3351183/8388608 : ℝ))
                  · apply ff_leaf (c₀ := (16725601/16777216 : ℝ)) (c₁ := (16571073/16777216 : ℝ)) (c₂ := (15957709/16777216 : ℝ)) (c₃ := (13579247/16777216 : ℝ)) (c₄ := (2602247/8388608 : ℝ)) <;> norm_num [normalizedEdge]
                  · apply ff_leaf (c₀ := (16725389/16777216 : ℝ)) (c₁ := (4142557/4194304 : ℝ)) (c₂ := (15954371/16777216 : ℝ)) (c₃ := (13566549/16777216 : ℝ)) (c₄ := (2581701/8388608 : ℝ)) <;> norm_num [normalizedEdge]
            · apply ff_join (m := (6771179/16777216 : ℝ))
              · apply ff_join (m := (3371827/8388608 : ℝ))
                · apply ff_join (m := (6729891/16777216 : ℝ))
                  · apply ff_leaf (c₀ := (16725177/16777216 : ℝ)) (c₁ := (8284691/8388608 : ℝ)) (c₂ := (15951029/16777216 : ℝ)) (c₃ := (6776919/8388608 : ℝ)) (c₄ := (1280577/4194304 : ℝ)) <;> norm_num [normalizedEdge]
                  · apply ff_leaf (c₀ := (4181241/4194304 : ℝ)) (c₁ := (16568533/16777216 : ℝ)) (c₂ := (15947675/16777216 : ℝ)) (c₃ := (3385271/4194304 : ℝ)) (c₄ := (5081113/16777216 : ℝ)) <;> norm_num [normalizedEdge]
                · apply ff_leaf (c₀ := (2090567/2097152 : ℝ)) (c₁ := (8283413/8388608 : ℝ)) (c₂ := (3985233/4194304 : ℝ)) (c₃ := (13515451/16777216 : ℝ)) (c₄ := (1249609/4194304 : ℝ)) <;> norm_num [normalizedEdge]
              · apply ff_join (m := (424919/1048576 : ℝ))
                · apply ff_leaf (c₀ := (16724107/16777216 : ℝ)) (c₁ := (4141279/4194304 : ℝ)) (c₂ := (7967089/8388608 : ℝ)) (c₃ := (13489787/16777216 : ℝ)) (c₄ := (4915817/16777216 : ℝ)) <;> norm_num [normalizedEdge]
                · apply ff_leaf (c₀ := (4180919/4194304 : ℝ)) (c₁ := (16563397/16777216 : ℝ)) (c₂ := (7963695/8388608 : ℝ)) (c₃ := (13464005/16777216 : ℝ)) (c₄ := (302061/1048576 : ℝ)) <;> norm_num [normalizedEdge]
          · apply ff_join (m := (3468165/8388608 : ℝ))
            · apply ff_join (m := (105/256 : ℝ))
              · apply ff_leaf (c₀ := (16722809/16777216 : ℝ)) (c₁ := (4139985/4194304 : ℝ)) (c₂ := (15913739/16777216 : ℝ)) (c₃ := (13412189/16777216 : ℝ)) (c₄ := (4666963/16777216 : ℝ)) <;> norm_num [normalizedEdge]
              · apply ff_leaf (c₀ := (16721935/16777216 : ℝ)) (c₁ := (2069557/2097152 : ℝ)) (c₂ := (15899985/16777216 : ℝ)) (c₃ := (13360027/16777216 : ℝ)) (c₄ := (562561/2097152 : ℝ)) <;> norm_num [normalizedEdge]
            · apply ff_leaf (c₀ := (8360083/8388608 : ℝ)) (c₁ := (16549403/16777216 : ℝ)) (c₂ := (7936075/8388608 : ℝ)) (c₃ := (13254601/16777216 : ℝ)) (c₄ := (2083001/8388608 : ℝ)) <;> norm_num [normalizedEdge]

set_option maxHeartbeats 3000000 in
theorem fixed40 :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Real.cos (Real.pi*t) ≤ 23/50 →
      (55/2 : ℝ) < normalizedEdge (Real.cos (Real.pi*t))^40+68*t := by
  apply ff_final (r := (7046431/16777216 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  apply ff_join (m := (3523215/16777216 : ℝ))
  · apply ff_excluded (c₀ := (16762953/16777216 : ℝ)) (c₁ := (4180047/4194304 : ℝ)) (c₂ := (16549491/16777216 : ℝ)) (c₃ := (7936249/8388608 : ℝ)) (c₄ := (6627959/8388608 : ℝ)) <;> norm_num [normalizedEdge]
  · apply ff_join (m := (5284823/16777216 : ℝ))
    · apply ff_excluded (c₀ := (16745125/16777216 : ℝ)) (c₁ := (8324487/8388608 : ℝ)) (c₂ := (508319/524288 : ℝ)) (c₃ := (14764313/16777216 : ℝ)) (c₄ := (9208613/16777216 : ℝ)) <;> norm_num [normalizedEdge]
    · apply ff_join (m := (6165627/16777216 : ℝ))
      · apply ff_leaf (c₀ := (16733537/16777216 : ℝ)) (c₁ := (16602727/16777216 : ℝ)) (c₂ := (16082889/16777216 : ℝ)) (c₃ := (14057377/16777216 : ℝ)) (c₄ := (6779713/16777216 : ℝ)) <;> norm_num [normalizedEdge]
      · apply ff_join (m := (6606029/16777216 : ℝ))
        · apply ff_join (m := (1596457/4194304 : ℝ))
          · apply ff_leaf (c₀ := (8365181/8388608 : ℝ)) (c₁ := (16590061/16777216 : ℝ)) (c₂ := (16032771/16777216 : ℝ)) (c₃ := (13865501/16777216 : ℝ)) (c₄ := (3070511/8388608 : ℝ)) <;> norm_num [normalizedEdge]
          · apply ff_join (m := (811991/2097152 : ℝ))
            · apply ff_join (m := (3220439/8388608 : ℝ))
              · apply ff_leaf (c₀ := (8364775/8388608 : ℝ)) (c₁ := (8293411/8388608 : ℝ)) (c₂ := (16019961/16777216 : ℝ)) (c₃ := (6908277/8388608 : ℝ)) (c₄ := (5979499/16777216 : ℝ)) <;> norm_num [normalizedEdge]
              · apply ff_leaf (c₀ := (4182183/4194304 : ℝ)) (c₁ := (2072945/2097152 : ℝ)) (c₂ := (8003531/8388608 : ℝ)) (c₃ := (13767307/16777216 : ℝ)) (c₄ := (2908781/8388608 : ℝ)) <;> norm_num [normalizedEdge]
            · apply ff_join (m := (3275489/8388608 : ℝ))
              · apply ff_join (m := (6523453/16777216 : ℝ))
                · apply ff_leaf (c₀ := (65345/65536 : ℝ)) (c₁ := (16581917/16777216 : ℝ)) (c₂ := (8000283/8388608 : ℝ)) (c₃ := (13742521/16777216 : ℝ)) (c₄ := (2868139/8388608 : ℝ)) <;> norm_num [normalizedEdge]
                · apply ff_leaf (c₀ := (16727907/16777216 : ℝ)) (c₁ := (16580269/16777216 : ℝ)) (c₂ := (15994051/16777216 : ℝ)) (c₃ := (1714709/2097152 : ℝ)) (c₄ := (5654935/16777216 : ℝ)) <;> norm_num [normalizedEdge]
              · apply ff_join (m := (6578503/16777216 : ℝ))
                · apply ff_leaf (c₀ := (16727491/16777216 : ℝ)) (c₁ := (8289305/8388608 : ℝ)) (c₂ := (7993747/8388608 : ℝ)) (c₃ := (6846337/8388608 : ℝ)) (c₄ := (1393313/4194304 : ℝ)) <;> norm_num [normalizedEdge]
                · apply ff_join (m := (3296133/8388608 : ℝ))
                  · apply ff_leaf (c₀ := (16727283/16777216 : ℝ)) (c₁ := (16577781/16777216 : ℝ)) (c₂ := (15984217/16777216 : ℝ)) (c₃ := (1710023/2097152 : ℝ)) (c₄ := (345781/1048576 : ℝ)) <;> norm_num [normalizedEdge]
                  · apply ff_leaf (c₀ := (16727075/16777216 : ℝ)) (c₁ := (16576951/16777216 : ℝ)) (c₂ := (15980937/16777216 : ℝ)) (c₃ := (13667685/16777216 : ℝ)) (c₄ := (1372937/4194304 : ℝ)) <;> norm_num [normalizedEdge]
        · apply ff_join (m := (3413115/8388608 : ℝ))
          · apply ff_join (m := (6716129/16777216 : ℝ))
            · apply ff_join (m := (6661079/16777216 : ℝ))
              · apply ff_join (m := (3316777/8388608 : ℝ))
                · apply ff_join (m := (6619791/16777216 : ℝ))
                  · apply ff_leaf (c₀ := (16726865/16777216 : ℝ)) (c₁ := (8288057/8388608 : ℝ)) (c₂ := (15977629/16777216 : ℝ)) (c₃ := (13655083/16777216 : ℝ)) (c₄ := (2725351/8388608 : ℝ)) <;> norm_num [normalizedEdge]
                  · apply ff_leaf (c₀ := (130677/131072 : ℝ)) (c₁ := (1035955/1048576 : ℝ)) (c₂ := (15974333/16777216 : ℝ)) (c₃ := (426329/524288 : ℝ)) (c₄ := (2704923/8388608 : ℝ)) <;> norm_num [normalizedEdge]
                · apply ff_leaf (c₀ := (16726235/16777216 : ℝ)) (c₁ := (16573601/16777216 : ℝ)) (c₂ := (7983849/8388608 : ℝ)) (c₃ := (851079/1048576 : ℝ)) (c₄ := (1331937/4194304 : ℝ)) <;> norm_num [normalizedEdge]
              · apply ff_join (m := (1672151/4194304 : ℝ))
                · apply ff_leaf (c₀ := (16725813/16777216 : ℝ)) (c₁ := (8285959/8388608 : ℝ)) (c₂ := (1995131/2097152 : ℝ)) (c₃ := (849497/1048576 : ℝ)) (c₄ := (2622823/8388608 : ℝ)) <;> norm_num [normalizedEdge]
                · apply ff_leaf (c₀ := (16725389/16777216 : ℝ)) (c₁ := (4142557/4194304 : ℝ)) (c₂ := (15954371/16777216 : ℝ)) (c₃ := (13566549/16777216 : ℝ)) (c₄ := (2581701/8388608 : ℝ)) <;> norm_num [normalizedEdge]
            · apply ff_join (m := (6771179/16777216 : ℝ))
              · apply ff_leaf (c₀ := (2090567/2097152 : ℝ)) (c₁ := (8283413/8388608 : ℝ)) (c₂ := (3985233/4194304 : ℝ)) (c₃ := (13515451/16777216 : ℝ)) (c₄ := (1249609/4194304 : ℝ)) <;> norm_num [normalizedEdge]
              · apply ff_leaf (c₀ := (4180919/4194304 : ℝ)) (c₁ := (16563397/16777216 : ℝ)) (c₂ := (7963695/8388608 : ℝ)) (c₃ := (13464005/16777216 : ℝ)) (c₄ := (302061/1048576 : ℝ)) <;> norm_num [normalizedEdge]
          · apply ff_leaf (c₀ := (8360083/8388608 : ℝ)) (c₁ := (16549403/16777216 : ℝ)) (c₂ := (7936075/8388608 : ℝ)) (c₃ := (13254601/16777216 : ℝ)) (c₄ := (2083001/8388608 : ℝ)) <;> norm_num [normalizedEdge]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem fixed80 :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Real.cos (Real.pi*t) ≤ 23/50 →
      54 < normalizedEdge (Real.cos (Real.pi*t))^80+136*t := by
  apply ff_final (r := (7046431/16777216 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  apply ff_join (m := (3523215/16777216 : ℝ))
  · apply ff_excluded (c₀ := (16762953/16777216 : ℝ)) (c₁ := (4180047/4194304 : ℝ)) (c₂ := (16549491/16777216 : ℝ)) (c₃ := (7936249/8388608 : ℝ)) (c₄ := (6627959/8388608 : ℝ)) <;> norm_num [normalizedEdge]
  · apply ff_join (m := (5284823/16777216 : ℝ))
    · apply ff_excluded (c₀ := (16745125/16777216 : ℝ)) (c₁ := (8324487/8388608 : ℝ)) (c₂ := (508319/524288 : ℝ)) (c₃ := (14764313/16777216 : ℝ)) (c₄ := (9208613/16777216 : ℝ)) <;> norm_num [normalizedEdge]
    · apply ff_join (m := (6165627/16777216 : ℝ))
      · apply ff_leaf (c₀ := (16733537/16777216 : ℝ)) (c₁ := (16602727/16777216 : ℝ)) (c₂ := (16082889/16777216 : ℝ)) (c₃ := (14057377/16777216 : ℝ)) (c₄ := (6779713/16777216 : ℝ)) <;> norm_num [normalizedEdge]
      · apply ff_join (m := (6606029/16777216 : ℝ))
        · apply ff_join (m := (1596457/4194304 : ℝ))
          · apply ff_leaf (c₀ := (8365181/8388608 : ℝ)) (c₁ := (16590061/16777216 : ℝ)) (c₂ := (16032771/16777216 : ℝ)) (c₃ := (13865501/16777216 : ℝ)) (c₄ := (3070511/8388608 : ℝ)) <;> norm_num [normalizedEdge]
          · apply ff_join (m := (811991/2097152 : ℝ))
            · apply ff_join (m := (3220439/8388608 : ℝ))
              · apply ff_leaf (c₀ := (8364775/8388608 : ℝ)) (c₁ := (8293411/8388608 : ℝ)) (c₂ := (16019961/16777216 : ℝ)) (c₃ := (6908277/8388608 : ℝ)) (c₄ := (5979499/16777216 : ℝ)) <;> norm_num [normalizedEdge]
              · apply ff_leaf (c₀ := (4182183/4194304 : ℝ)) (c₁ := (2072945/2097152 : ℝ)) (c₂ := (8003531/8388608 : ℝ)) (c₃ := (13767307/16777216 : ℝ)) (c₄ := (2908781/8388608 : ℝ)) <;> norm_num [normalizedEdge]
            · apply ff_join (m := (3275489/8388608 : ℝ))
              · apply ff_join (m := (6523453/16777216 : ℝ))
                · apply ff_leaf (c₀ := (65345/65536 : ℝ)) (c₁ := (16581917/16777216 : ℝ)) (c₂ := (8000283/8388608 : ℝ)) (c₃ := (13742521/16777216 : ℝ)) (c₄ := (2868139/8388608 : ℝ)) <;> norm_num [normalizedEdge]
                · apply ff_leaf (c₀ := (16727907/16777216 : ℝ)) (c₁ := (16580269/16777216 : ℝ)) (c₂ := (15994051/16777216 : ℝ)) (c₃ := (1714709/2097152 : ℝ)) (c₄ := (5654935/16777216 : ℝ)) <;> norm_num [normalizedEdge]
              · apply ff_join (m := (6578503/16777216 : ℝ))
                · apply ff_leaf (c₀ := (16727491/16777216 : ℝ)) (c₁ := (8289305/8388608 : ℝ)) (c₂ := (7993747/8388608 : ℝ)) (c₃ := (6846337/8388608 : ℝ)) (c₄ := (1393313/4194304 : ℝ)) <;> norm_num [normalizedEdge]
                · apply ff_leaf (c₀ := (16727075/16777216 : ℝ)) (c₁ := (16576951/16777216 : ℝ)) (c₂ := (15980937/16777216 : ℝ)) (c₃ := (13667685/16777216 : ℝ)) (c₄ := (1372937/4194304 : ℝ)) <;> norm_num [normalizedEdge]
        · apply ff_join (m := (3413115/8388608 : ℝ))
          · apply ff_join (m := (6716129/16777216 : ℝ))
            · apply ff_join (m := (6661079/16777216 : ℝ))
              · apply ff_join (m := (3316777/8388608 : ℝ))
                · apply ff_leaf (c₀ := (130677/131072 : ℝ)) (c₁ := (1035955/1048576 : ℝ)) (c₂ := (15974333/16777216 : ℝ)) (c₃ := (426329/524288 : ℝ)) (c₄ := (2704923/8388608 : ℝ)) <;> norm_num [normalizedEdge]
                · apply ff_leaf (c₀ := (16726235/16777216 : ℝ)) (c₁ := (16573601/16777216 : ℝ)) (c₂ := (7983849/8388608 : ℝ)) (c₃ := (851079/1048576 : ℝ)) (c₄ := (1331937/4194304 : ℝ)) <;> norm_num [normalizedEdge]
              · apply ff_leaf (c₀ := (16725389/16777216 : ℝ)) (c₁ := (4142557/4194304 : ℝ)) (c₂ := (15954371/16777216 : ℝ)) (c₃ := (13566549/16777216 : ℝ)) (c₄ := (2581701/8388608 : ℝ)) <;> norm_num [normalizedEdge]
            · apply ff_leaf (c₀ := (4180919/4194304 : ℝ)) (c₁ := (16563397/16777216 : ℝ)) (c₂ := (7963695/8388608 : ℝ)) (c₃ := (13464005/16777216 : ℝ)) (c₄ := (302061/1048576 : ℝ)) <;> norm_num [normalizedEdge]
          · apply ff_leaf (c₀ := (8360083/8388608 : ℝ)) (c₁ := (16549403/16777216 : ℝ)) (c₂ := (7936075/8388608 : ℝ)) (c₃ := (13254601/16777216 : ℝ)) (c₄ := (2083001/8388608 : ℝ)) <;> norm_num [normalizedEdge]


end
end Sphere.Work.M728
