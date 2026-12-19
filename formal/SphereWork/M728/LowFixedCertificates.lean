import SphereWork.M728.LowRows
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Sphere.Proofs.M728Work

noncomputable section

private def bracket (j : LowRow) (l r : ℝ) : Prop :=
  ∀ t : ℝ, l ≤ t → t ≤ r → 0 ≤ t → Real.cos (Real.pi*t) ≤ 121/200 →
    lowFixed j < residue j (Real.cos (Real.pi*t)) + lowLambda j*t

private theorem cosine_step {x a b : ℝ} (ha : 0 ≤ a) (hx : a ≤ Real.cos x)
    (hb : b ≤ 2*a^2-1) : b ≤ Real.cos (2*x) := by
  rw [Real.cos_two_mul]
  have h := pow_le_pow_left₀ ha hx 2
  linarith only [h,hb]

private theorem cosine_floor {t r c₀ c₁ c₂ c₃ c₄ : ℝ} (ht : 0 ≤ t) (htr : t ≤ r)
    (n₀ : 0 ≤ c₀) (n₁ : 0 ≤ c₁) (n₂ : 0 ≤ c₂) (n₃ : 0 ≤ c₃)
    (p₀ : c₀ ≤ 1-(3.1416*r/16)^2/2)
    (p₁ : c₁ ≤ 2*c₀^2-1) (p₂ : c₂ ≤ 2*c₁^2-1)
    (p₃ : c₃ ≤ 2*c₂^2-1) (p₄ : c₄ ≤ 2*c₃^2-1) :
    c₄ ≤ Real.cos (Real.pi*t) := by
  have hh := mul_le_mul_of_nonneg_right Real.pi_lt_d4.le ht
  have hh' := mul_le_mul_of_nonneg_left htr (by norm_num : (0:ℝ) ≤ 3.1416)
  have harg : Real.pi*t/16 ≤ 3.1416*r/16 := by linarith only [hh,hh']
  have harg0 : 0 ≤ Real.pi*t/16 := by positivity
  have hsq := pow_le_pow_left₀ harg0 harg 2
  have hcos := Real.one_sub_sq_div_two_le_cos (x := Real.pi*t/16)
  have h₀ : c₀ ≤ Real.cos (Real.pi*t/16) := by linarith only [hsq,hcos,p₀]
  have h₁ := cosine_step n₀ h₀ p₁
  have h₂ := cosine_step n₁ h₁ p₂
  have h₃ := cosine_step n₂ h₂ p₃
  have h₄ := cosine_step n₃ h₃ p₄
  rwa [show 2*(2*(2*(2*(Real.pi*t/16)))) = Real.pi*t by ring] at h₄

private theorem bracket_join {j : LowRow} {l m r : ℝ}
    (hl : bracket j l m) (hr : bracket j m r) : bracket j l r := by
  intro t ht ht' ht₀ htCap
  by_cases hm : t ≤ m
  · exact hl t ht hm ht₀ htCap
  · exact hr t (le_of_not_ge hm) ht' ht₀ htCap

private theorem bracket_cut {j : LowRow} {l r c₀ c₁ c₂ c₃ c₄ : ℝ}
    (n₀ : 0 ≤ c₀) (n₁ : 0 ≤ c₁) (n₂ : 0 ≤ c₂) (n₃ : 0 ≤ c₃)
    (p₀ : c₀ ≤ 1-(3.1416*r/16)^2/2)
    (p₁ : c₁ ≤ 2*c₀^2-1) (p₂ : c₂ ≤ 2*c₁^2-1)
    (p₃ : c₃ ≤ 2*c₂^2-1) (p₄ : c₄ ≤ 2*c₃^2-1)
    (h : 121/200 < c₄) : bracket j l r := by
  intro t _ ht ht₀ htCap
  have hcos := cosine_floor ht₀ ht n₀ n₁ n₂ n₃ p₀ p₁ p₂ p₃ p₄
  linarith only [h,hcos,htCap]

private theorem bracket_accept {j : LowRow} {l r c₀ c₁ c₂ c₃ c₄ : ℝ}
    (n₀ : 0 ≤ c₀) (n₁ : 0 ≤ c₁) (n₂ : 0 ≤ c₂) (n₃ : 0 ≤ c₃)
    (p₀ : c₀ ≤ 1-(3.1416*r/16)^2/2)
    (p₁ : c₁ ≤ 2*c₀^2-1) (p₂ : c₂ ≤ 2*c₁^2-1)
    (p₃ : c₃ ≤ 2*c₂^2-1) (p₄ : c₄ ≤ 2*c₃^2-1)
    (hb : 7/40 ≤ c₄) (h : lowFixed j < residue j c₄ + lowLambda j*l) :
    bracket j l r := by
  intro t hlt htr ht₀ _
  have hc := cosine_floor ht₀ htr n₀ n₁ n₂ n₃ p₀ p₁ p₂ p₃ p₄
  exact h.trans_le (add_le_add (residue_mono_from_second_node j hb hc)
    (mul_le_mul_of_nonneg_left hlt (lowLambda_pos j).le))

/- Exact 24-bit interval witnesses. Every accepted leaf lowers cosine by taking
   four angle doubles, and every excluded leaf contradicts the edge cap. -/
set_option maxHeartbeats 2500000 in
private theorem row5 : bracket (0 : LowRow) 0 (7046431/16777216 : ℝ) := by
  apply bracket_join (m := (3523215/16777216 : ℝ))
  · apply bracket_cut (c₀ := (16762953/16777216 : ℝ)) (c₁ := (16720188/16777216 : ℝ)) (c₂ := (16549491/16777216 : ℝ)) (c₃ := (15872498/16777216 : ℝ)) (c₄ := (13255918/16777216 : ℝ)) <;>
      norm_num
  · apply bracket_join (m := (5284823/16777216 : ℝ))
    · apply bracket_join (m := (4404019/16777216 : ℝ))
      · apply bracket_cut (c₀ := (16754931/16777216 : ℝ)) (c₁ := (16688135/16777216 : ℝ)) (c₂ := (16421837/16777216 : ℝ)) (c₃ := (15370755/16777216 : ℝ)) (c₄ := (11387183/16777216 : ℝ)) <;>
          norm_num
      · apply bracket_accept (c₀ := (16745125/16777216 : ℝ)) (c₁ := (16648974/16777216 : ℝ)) (c₂ := (16266208/16777216 : ℝ)) (c₃ := (14764313/16777216 : ℝ)) (c₄ := (9208613/16777216 : ℝ)) <;>
          norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
    · apply bracket_join (m := (6165627/16777216 : ℝ))
      · apply bracket_join (m := (5725225/16777216 : ℝ))
        · apply bracket_accept (c₀ := (16739554/16777216 : ℝ)) (c₁ := (16626737/16777216 : ℝ)) (c₂ := (16177999/16777216 : ℝ)) (c₃ := (14423151/16777216 : ℝ)) (c₄ := (8021568/16777216 : ℝ)) <;>
            norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
        · apply bracket_join (m := (5945426/16777216 : ℝ))
          · apply bracket_accept (c₀ := (16736601/16777216 : ℝ)) (c₁ := (16614952/16777216 : ℝ)) (c₂ := (16131298/16777216 : ℝ)) (c₃ := (14243279/16777216 : ℝ)) (c₄ := (7406891/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_accept (c₀ := (16733537/16777216 : ℝ)) (c₁ := (16602727/16777216 : ℝ)) (c₂ := (16082889/16777216 : ℝ)) (c₃ := (14057377/16777216 : ℝ)) (c₄ := (6779713/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
      · apply bracket_join (m := (6606029/16777216 : ℝ))
        · apply bracket_join (m := (6385828/16777216 : ℝ))
          · apply bracket_join (m := (6275727/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16731963/16777216 : ℝ)) (c₁ := (16596448/16777216 : ℝ)) (c₂ := (16058039/16777216 : ℝ)) (c₃ := (13962164/16777216 : ℝ)) (c₄ := (6461684/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16730362/16777216 : ℝ)) (c₁ := (16590061/16777216 : ℝ)) (c₂ := (16032771/16777216 : ℝ)) (c₃ := (13865501/16777216 : ℝ)) (c₄ := (6141022/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6495928/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16728732/16777216 : ℝ)) (c₁ := (16583560/16777216 : ℝ)) (c₂ := (16007062/16777216 : ℝ)) (c₃ := (13767307/16777216 : ℝ)) (c₄ := (5817562/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_join (m := (6550978/16777216 : ℝ))
              · apply bracket_accept (c₀ := (16727907/16777216 : ℝ)) (c₁ := (16580269/16777216 : ℝ)) (c₂ := (15994051/16777216 : ℝ)) (c₃ := (13717672/16777216 : ℝ)) (c₄ := (5654935/16777216 : ℝ)) <;>
                  norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
              · apply bracket_accept (c₀ := (16727075/16777216 : ℝ)) (c₁ := (16576951/16777216 : ℝ)) (c₂ := (15980937/16777216 : ℝ)) (c₃ := (13667685/16777216 : ℝ)) (c₄ := (5491748/16777216 : ℝ)) <;>
                  norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
        · apply bracket_join (m := (6826230/16777216 : ℝ))
          · apply bracket_join (m := (6716129/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16725389/16777216 : ℝ)) (c₁ := (16570228/16777216 : ℝ)) (c₂ := (15954371/16777216 : ℝ)) (c₃ := (13566549/16777216 : ℝ)) (c₄ := (5163402/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16723676/16777216 : ℝ)) (c₁ := (16563397/16777216 : ℝ)) (c₂ := (15927390/16777216 : ℝ)) (c₃ := (13464005/16777216 : ℝ)) (c₄ := (4832976/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_accept (c₀ := (16720166/16777216 : ℝ)) (c₁ := (16549403/16777216 : ℝ)) (c₂ := (15872150/16777216 : ℝ)) (c₃ := (13254601/16777216 : ℝ)) (c₄ := (4166002/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]

set_option maxHeartbeats 2500000 in
private theorem row6 : bracket (1 : LowRow) 0 (7046431/16777216 : ℝ) := by
  apply bracket_join (m := (3523215/16777216 : ℝ))
  · apply bracket_cut (c₀ := (16762953/16777216 : ℝ)) (c₁ := (16720188/16777216 : ℝ)) (c₂ := (16549491/16777216 : ℝ)) (c₃ := (15872498/16777216 : ℝ)) (c₄ := (13255918/16777216 : ℝ)) <;>
      norm_num
  · apply bracket_join (m := (5284823/16777216 : ℝ))
    · apply bracket_accept (c₀ := (16745125/16777216 : ℝ)) (c₁ := (16648974/16777216 : ℝ)) (c₂ := (16266208/16777216 : ℝ)) (c₃ := (14764313/16777216 : ℝ)) (c₄ := (9208613/16777216 : ℝ)) <;>
        norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
    · apply bracket_join (m := (6165627/16777216 : ℝ))
      · apply bracket_join (m := (5725225/16777216 : ℝ))
        · apply bracket_accept (c₀ := (16739554/16777216 : ℝ)) (c₁ := (16626737/16777216 : ℝ)) (c₂ := (16177999/16777216 : ℝ)) (c₃ := (14423151/16777216 : ℝ)) (c₄ := (8021568/16777216 : ℝ)) <;>
            norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
        · apply bracket_accept (c₀ := (16733537/16777216 : ℝ)) (c₁ := (16602727/16777216 : ℝ)) (c₂ := (16082889/16777216 : ℝ)) (c₃ := (14057377/16777216 : ℝ)) (c₄ := (6779713/16777216 : ℝ)) <;>
            norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
      · apply bracket_join (m := (6606029/16777216 : ℝ))
        · apply bracket_join (m := (6385828/16777216 : ℝ))
          · apply bracket_accept (c₀ := (16730362/16777216 : ℝ)) (c₁ := (16590061/16777216 : ℝ)) (c₂ := (16032771/16777216 : ℝ)) (c₃ := (13865501/16777216 : ℝ)) (c₄ := (6141022/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6495928/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16728732/16777216 : ℝ)) (c₁ := (16583560/16777216 : ℝ)) (c₂ := (16007062/16777216 : ℝ)) (c₃ := (13767307/16777216 : ℝ)) (c₄ := (5817562/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16727075/16777216 : ℝ)) (c₁ := (16576951/16777216 : ℝ)) (c₂ := (15980937/16777216 : ℝ)) (c₃ := (13667685/16777216 : ℝ)) (c₄ := (5491748/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
        · apply bracket_join (m := (6826230/16777216 : ℝ))
          · apply bracket_join (m := (6716129/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16725389/16777216 : ℝ)) (c₁ := (16570228/16777216 : ℝ)) (c₂ := (15954371/16777216 : ℝ)) (c₃ := (13566549/16777216 : ℝ)) (c₄ := (5163402/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16723676/16777216 : ℝ)) (c₁ := (16563397/16777216 : ℝ)) (c₂ := (15927390/16777216 : ℝ)) (c₃ := (13464005/16777216 : ℝ)) (c₄ := (4832976/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6936330/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16721935/16777216 : ℝ)) (c₁ := (16556456/16777216 : ℝ)) (c₂ := (15899985/16777216 : ℝ)) (c₃ := (13360027/16777216 : ℝ)) (c₄ := (4500488/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16720166/16777216 : ℝ)) (c₁ := (16549403/16777216 : ℝ)) (c₂ := (15872150/16777216 : ℝ)) (c₃ := (13254601/16777216 : ℝ)) (c₄ := (4166002/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]

set_option maxHeartbeats 2500000 in
private theorem row7 : bracket (2 : LowRow) 0 (7046431/16777216 : ℝ) := by
  apply bracket_join (m := (3523215/16777216 : ℝ))
  · apply bracket_cut (c₀ := (16762953/16777216 : ℝ)) (c₁ := (16720188/16777216 : ℝ)) (c₂ := (16549491/16777216 : ℝ)) (c₃ := (15872498/16777216 : ℝ)) (c₄ := (13255918/16777216 : ℝ)) <;>
      norm_num
  · apply bracket_join (m := (5284823/16777216 : ℝ))
    · apply bracket_accept (c₀ := (16745125/16777216 : ℝ)) (c₁ := (16648974/16777216 : ℝ)) (c₂ := (16266208/16777216 : ℝ)) (c₃ := (14764313/16777216 : ℝ)) (c₄ := (9208613/16777216 : ℝ)) <;>
        norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
    · apply bracket_join (m := (6165627/16777216 : ℝ))
      · apply bracket_join (m := (5725225/16777216 : ℝ))
        · apply bracket_accept (c₀ := (16739554/16777216 : ℝ)) (c₁ := (16626737/16777216 : ℝ)) (c₂ := (16177999/16777216 : ℝ)) (c₃ := (14423151/16777216 : ℝ)) (c₄ := (8021568/16777216 : ℝ)) <;>
            norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
        · apply bracket_accept (c₀ := (16733537/16777216 : ℝ)) (c₁ := (16602727/16777216 : ℝ)) (c₂ := (16082889/16777216 : ℝ)) (c₃ := (14057377/16777216 : ℝ)) (c₄ := (6779713/16777216 : ℝ)) <;>
            norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
      · apply bracket_join (m := (6606029/16777216 : ℝ))
        · apply bracket_join (m := (6385828/16777216 : ℝ))
          · apply bracket_accept (c₀ := (16730362/16777216 : ℝ)) (c₁ := (16590061/16777216 : ℝ)) (c₂ := (16032771/16777216 : ℝ)) (c₃ := (13865501/16777216 : ℝ)) (c₄ := (6141022/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_accept (c₀ := (16727075/16777216 : ℝ)) (c₁ := (16576951/16777216 : ℝ)) (c₂ := (15980937/16777216 : ℝ)) (c₃ := (13667685/16777216 : ℝ)) (c₄ := (5491748/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
        · apply bracket_join (m := (6826230/16777216 : ℝ))
          · apply bracket_join (m := (6716129/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16725389/16777216 : ℝ)) (c₁ := (16570228/16777216 : ℝ)) (c₂ := (15954371/16777216 : ℝ)) (c₃ := (13566549/16777216 : ℝ)) (c₄ := (5163402/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16723676/16777216 : ℝ)) (c₁ := (16563397/16777216 : ℝ)) (c₂ := (15927390/16777216 : ℝ)) (c₃ := (13464005/16777216 : ℝ)) (c₄ := (4832976/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6936330/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16721935/16777216 : ℝ)) (c₁ := (16556456/16777216 : ℝ)) (c₂ := (15899985/16777216 : ℝ)) (c₃ := (13360027/16777216 : ℝ)) (c₄ := (4500488/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16720166/16777216 : ℝ)) (c₁ := (16549403/16777216 : ℝ)) (c₂ := (15872150/16777216 : ℝ)) (c₃ := (13254601/16777216 : ℝ)) (c₄ := (4166002/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]

set_option maxHeartbeats 2500000 in
private theorem row8 : bracket (3 : LowRow) 0 (7046431/16777216 : ℝ) := by
  apply bracket_join (m := (3523215/16777216 : ℝ))
  · apply bracket_cut (c₀ := (16762953/16777216 : ℝ)) (c₁ := (16720188/16777216 : ℝ)) (c₂ := (16549491/16777216 : ℝ)) (c₃ := (15872498/16777216 : ℝ)) (c₄ := (13255918/16777216 : ℝ)) <;>
      norm_num
  · apply bracket_join (m := (5284823/16777216 : ℝ))
    · apply bracket_accept (c₀ := (16745125/16777216 : ℝ)) (c₁ := (16648974/16777216 : ℝ)) (c₂ := (16266208/16777216 : ℝ)) (c₃ := (14764313/16777216 : ℝ)) (c₄ := (9208613/16777216 : ℝ)) <;>
        norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
    · apply bracket_join (m := (6165627/16777216 : ℝ))
      · apply bracket_accept (c₀ := (16733537/16777216 : ℝ)) (c₁ := (16602727/16777216 : ℝ)) (c₂ := (16082889/16777216 : ℝ)) (c₃ := (14057377/16777216 : ℝ)) (c₄ := (6779713/16777216 : ℝ)) <;>
          norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
      · apply bracket_join (m := (6606029/16777216 : ℝ))
        · apply bracket_join (m := (6385828/16777216 : ℝ))
          · apply bracket_accept (c₀ := (16730362/16777216 : ℝ)) (c₁ := (16590061/16777216 : ℝ)) (c₂ := (16032771/16777216 : ℝ)) (c₃ := (13865501/16777216 : ℝ)) (c₄ := (6141022/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_accept (c₀ := (16727075/16777216 : ℝ)) (c₁ := (16576951/16777216 : ℝ)) (c₂ := (15980937/16777216 : ℝ)) (c₃ := (13667685/16777216 : ℝ)) (c₄ := (5491748/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
        · apply bracket_join (m := (6826230/16777216 : ℝ))
          · apply bracket_join (m := (6716129/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16725389/16777216 : ℝ)) (c₁ := (16570228/16777216 : ℝ)) (c₂ := (15954371/16777216 : ℝ)) (c₃ := (13566549/16777216 : ℝ)) (c₄ := (5163402/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16723676/16777216 : ℝ)) (c₁ := (16563397/16777216 : ℝ)) (c₂ := (15927390/16777216 : ℝ)) (c₃ := (13464005/16777216 : ℝ)) (c₄ := (4832976/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6936330/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16721935/16777216 : ℝ)) (c₁ := (16556456/16777216 : ℝ)) (c₂ := (15899985/16777216 : ℝ)) (c₃ := (13360027/16777216 : ℝ)) (c₄ := (4500488/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16720166/16777216 : ℝ)) (c₁ := (16549403/16777216 : ℝ)) (c₂ := (15872150/16777216 : ℝ)) (c₃ := (13254601/16777216 : ℝ)) (c₄ := (4166002/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]

set_option maxHeartbeats 2500000 in
private theorem row9 : bracket (4 : LowRow) 0 (7046431/16777216 : ℝ) := by
  apply bracket_join (m := (3523215/16777216 : ℝ))
  · apply bracket_cut (c₀ := (16762953/16777216 : ℝ)) (c₁ := (16720188/16777216 : ℝ)) (c₂ := (16549491/16777216 : ℝ)) (c₃ := (15872498/16777216 : ℝ)) (c₄ := (13255918/16777216 : ℝ)) <;>
      norm_num
  · apply bracket_join (m := (5284823/16777216 : ℝ))
    · apply bracket_accept (c₀ := (16745125/16777216 : ℝ)) (c₁ := (16648974/16777216 : ℝ)) (c₂ := (16266208/16777216 : ℝ)) (c₃ := (14764313/16777216 : ℝ)) (c₄ := (9208613/16777216 : ℝ)) <;>
        norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
    · apply bracket_join (m := (6165627/16777216 : ℝ))
      · apply bracket_accept (c₀ := (16733537/16777216 : ℝ)) (c₁ := (16602727/16777216 : ℝ)) (c₂ := (16082889/16777216 : ℝ)) (c₃ := (14057377/16777216 : ℝ)) (c₄ := (6779713/16777216 : ℝ)) <;>
          norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
      · apply bracket_join (m := (6606029/16777216 : ℝ))
        · apply bracket_join (m := (6385828/16777216 : ℝ))
          · apply bracket_accept (c₀ := (16730362/16777216 : ℝ)) (c₁ := (16590061/16777216 : ℝ)) (c₂ := (16032771/16777216 : ℝ)) (c₃ := (13865501/16777216 : ℝ)) (c₄ := (6141022/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_accept (c₀ := (16727075/16777216 : ℝ)) (c₁ := (16576951/16777216 : ℝ)) (c₂ := (15980937/16777216 : ℝ)) (c₃ := (13667685/16777216 : ℝ)) (c₄ := (5491748/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
        · apply bracket_join (m := (6826230/16777216 : ℝ))
          · apply bracket_join (m := (6716129/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16725389/16777216 : ℝ)) (c₁ := (16570228/16777216 : ℝ)) (c₂ := (15954371/16777216 : ℝ)) (c₃ := (13566549/16777216 : ℝ)) (c₄ := (5163402/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16723676/16777216 : ℝ)) (c₁ := (16563397/16777216 : ℝ)) (c₂ := (15927390/16777216 : ℝ)) (c₃ := (13464005/16777216 : ℝ)) (c₄ := (4832976/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6936330/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16721935/16777216 : ℝ)) (c₁ := (16556456/16777216 : ℝ)) (c₂ := (15899985/16777216 : ℝ)) (c₃ := (13360027/16777216 : ℝ)) (c₄ := (4500488/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16720166/16777216 : ℝ)) (c₁ := (16549403/16777216 : ℝ)) (c₂ := (15872150/16777216 : ℝ)) (c₃ := (13254601/16777216 : ℝ)) (c₄ := (4166002/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]

set_option maxHeartbeats 2500000 in
private theorem row10 : bracket (5 : LowRow) 0 (7046431/16777216 : ℝ) := by
  apply bracket_join (m := (3523215/16777216 : ℝ))
  · apply bracket_cut (c₀ := (16762953/16777216 : ℝ)) (c₁ := (16720188/16777216 : ℝ)) (c₂ := (16549491/16777216 : ℝ)) (c₃ := (15872498/16777216 : ℝ)) (c₄ := (13255918/16777216 : ℝ)) <;>
      norm_num
  · apply bracket_join (m := (5284823/16777216 : ℝ))
    · apply bracket_accept (c₀ := (16745125/16777216 : ℝ)) (c₁ := (16648974/16777216 : ℝ)) (c₂ := (16266208/16777216 : ℝ)) (c₃ := (14764313/16777216 : ℝ)) (c₄ := (9208613/16777216 : ℝ)) <;>
        norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
    · apply bracket_join (m := (6165627/16777216 : ℝ))
      · apply bracket_accept (c₀ := (16733537/16777216 : ℝ)) (c₁ := (16602727/16777216 : ℝ)) (c₂ := (16082889/16777216 : ℝ)) (c₃ := (14057377/16777216 : ℝ)) (c₄ := (6779713/16777216 : ℝ)) <;>
          norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
      · apply bracket_join (m := (6606029/16777216 : ℝ))
        · apply bracket_join (m := (6385828/16777216 : ℝ))
          · apply bracket_accept (c₀ := (16730362/16777216 : ℝ)) (c₁ := (16590061/16777216 : ℝ)) (c₂ := (16032771/16777216 : ℝ)) (c₃ := (13865501/16777216 : ℝ)) (c₄ := (6141022/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_accept (c₀ := (16727075/16777216 : ℝ)) (c₁ := (16576951/16777216 : ℝ)) (c₂ := (15980937/16777216 : ℝ)) (c₃ := (13667685/16777216 : ℝ)) (c₄ := (5491748/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
        · apply bracket_join (m := (6826230/16777216 : ℝ))
          · apply bracket_join (m := (6716129/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16725389/16777216 : ℝ)) (c₁ := (16570228/16777216 : ℝ)) (c₂ := (15954371/16777216 : ℝ)) (c₃ := (13566549/16777216 : ℝ)) (c₄ := (5163402/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16723676/16777216 : ℝ)) (c₁ := (16563397/16777216 : ℝ)) (c₂ := (15927390/16777216 : ℝ)) (c₃ := (13464005/16777216 : ℝ)) (c₄ := (4832976/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6936330/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16721935/16777216 : ℝ)) (c₁ := (16556456/16777216 : ℝ)) (c₂ := (15899985/16777216 : ℝ)) (c₃ := (13360027/16777216 : ℝ)) (c₄ := (4500488/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16720166/16777216 : ℝ)) (c₁ := (16549403/16777216 : ℝ)) (c₂ := (15872150/16777216 : ℝ)) (c₃ := (13254601/16777216 : ℝ)) (c₄ := (4166002/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]

set_option maxHeartbeats 2500000 in
private theorem row11 : bracket (6 : LowRow) 0 (7046431/16777216 : ℝ) := by
  apply bracket_join (m := (3523215/16777216 : ℝ))
  · apply bracket_cut (c₀ := (16762953/16777216 : ℝ)) (c₁ := (16720188/16777216 : ℝ)) (c₂ := (16549491/16777216 : ℝ)) (c₃ := (15872498/16777216 : ℝ)) (c₄ := (13255918/16777216 : ℝ)) <;>
      norm_num
  · apply bracket_join (m := (5284823/16777216 : ℝ))
    · apply bracket_accept (c₀ := (16745125/16777216 : ℝ)) (c₁ := (16648974/16777216 : ℝ)) (c₂ := (16266208/16777216 : ℝ)) (c₃ := (14764313/16777216 : ℝ)) (c₄ := (9208613/16777216 : ℝ)) <;>
        norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
    · apply bracket_join (m := (6165627/16777216 : ℝ))
      · apply bracket_accept (c₀ := (16733537/16777216 : ℝ)) (c₁ := (16602727/16777216 : ℝ)) (c₂ := (16082889/16777216 : ℝ)) (c₃ := (14057377/16777216 : ℝ)) (c₄ := (6779713/16777216 : ℝ)) <;>
          norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
      · apply bracket_join (m := (6606029/16777216 : ℝ))
        · apply bracket_join (m := (6385828/16777216 : ℝ))
          · apply bracket_accept (c₀ := (16730362/16777216 : ℝ)) (c₁ := (16590061/16777216 : ℝ)) (c₂ := (16032771/16777216 : ℝ)) (c₃ := (13865501/16777216 : ℝ)) (c₄ := (6141022/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_accept (c₀ := (16727075/16777216 : ℝ)) (c₁ := (16576951/16777216 : ℝ)) (c₂ := (15980937/16777216 : ℝ)) (c₃ := (13667685/16777216 : ℝ)) (c₄ := (5491748/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
        · apply bracket_join (m := (6826230/16777216 : ℝ))
          · apply bracket_join (m := (6716129/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16725389/16777216 : ℝ)) (c₁ := (16570228/16777216 : ℝ)) (c₂ := (15954371/16777216 : ℝ)) (c₃ := (13566549/16777216 : ℝ)) (c₄ := (5163402/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16723676/16777216 : ℝ)) (c₁ := (16563397/16777216 : ℝ)) (c₂ := (15927390/16777216 : ℝ)) (c₃ := (13464005/16777216 : ℝ)) (c₄ := (4832976/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6936330/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16721935/16777216 : ℝ)) (c₁ := (16556456/16777216 : ℝ)) (c₂ := (15899985/16777216 : ℝ)) (c₃ := (13360027/16777216 : ℝ)) (c₄ := (4500488/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16720166/16777216 : ℝ)) (c₁ := (16549403/16777216 : ℝ)) (c₂ := (15872150/16777216 : ℝ)) (c₃ := (13254601/16777216 : ℝ)) (c₄ := (4166002/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]

set_option maxHeartbeats 2500000 in
private theorem row12 : bracket (7 : LowRow) 0 (7046431/16777216 : ℝ) := by
  apply bracket_join (m := (3523215/16777216 : ℝ))
  · apply bracket_cut (c₀ := (16762953/16777216 : ℝ)) (c₁ := (16720188/16777216 : ℝ)) (c₂ := (16549491/16777216 : ℝ)) (c₃ := (15872498/16777216 : ℝ)) (c₄ := (13255918/16777216 : ℝ)) <;>
      norm_num
  · apply bracket_join (m := (5284823/16777216 : ℝ))
    · apply bracket_accept (c₀ := (16745125/16777216 : ℝ)) (c₁ := (16648974/16777216 : ℝ)) (c₂ := (16266208/16777216 : ℝ)) (c₃ := (14764313/16777216 : ℝ)) (c₄ := (9208613/16777216 : ℝ)) <;>
        norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
    · apply bracket_join (m := (6165627/16777216 : ℝ))
      · apply bracket_accept (c₀ := (16733537/16777216 : ℝ)) (c₁ := (16602727/16777216 : ℝ)) (c₂ := (16082889/16777216 : ℝ)) (c₃ := (14057377/16777216 : ℝ)) (c₄ := (6779713/16777216 : ℝ)) <;>
          norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
      · apply bracket_join (m := (6606029/16777216 : ℝ))
        · apply bracket_join (m := (6385828/16777216 : ℝ))
          · apply bracket_accept (c₀ := (16730362/16777216 : ℝ)) (c₁ := (16590061/16777216 : ℝ)) (c₂ := (16032771/16777216 : ℝ)) (c₃ := (13865501/16777216 : ℝ)) (c₄ := (6141022/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_accept (c₀ := (16727075/16777216 : ℝ)) (c₁ := (16576951/16777216 : ℝ)) (c₂ := (15980937/16777216 : ℝ)) (c₃ := (13667685/16777216 : ℝ)) (c₄ := (5491748/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
        · apply bracket_join (m := (6826230/16777216 : ℝ))
          · apply bracket_join (m := (6716129/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16725389/16777216 : ℝ)) (c₁ := (16570228/16777216 : ℝ)) (c₂ := (15954371/16777216 : ℝ)) (c₃ := (13566549/16777216 : ℝ)) (c₄ := (5163402/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16723676/16777216 : ℝ)) (c₁ := (16563397/16777216 : ℝ)) (c₂ := (15927390/16777216 : ℝ)) (c₃ := (13464005/16777216 : ℝ)) (c₄ := (4832976/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6936330/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16721935/16777216 : ℝ)) (c₁ := (16556456/16777216 : ℝ)) (c₂ := (15899985/16777216 : ℝ)) (c₃ := (13360027/16777216 : ℝ)) (c₄ := (4500488/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16720166/16777216 : ℝ)) (c₁ := (16549403/16777216 : ℝ)) (c₂ := (15872150/16777216 : ℝ)) (c₃ := (13254601/16777216 : ℝ)) (c₄ := (4166002/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]

set_option maxHeartbeats 2500000 in
private theorem row13 : bracket (8 : LowRow) 0 (7046431/16777216 : ℝ) := by
  apply bracket_join (m := (3523215/16777216 : ℝ))
  · apply bracket_cut (c₀ := (16762953/16777216 : ℝ)) (c₁ := (16720188/16777216 : ℝ)) (c₂ := (16549491/16777216 : ℝ)) (c₃ := (15872498/16777216 : ℝ)) (c₄ := (13255918/16777216 : ℝ)) <;>
      norm_num
  · apply bracket_join (m := (5284823/16777216 : ℝ))
    · apply bracket_accept (c₀ := (16745125/16777216 : ℝ)) (c₁ := (16648974/16777216 : ℝ)) (c₂ := (16266208/16777216 : ℝ)) (c₃ := (14764313/16777216 : ℝ)) (c₄ := (9208613/16777216 : ℝ)) <;>
        norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
    · apply bracket_join (m := (6165627/16777216 : ℝ))
      · apply bracket_accept (c₀ := (16733537/16777216 : ℝ)) (c₁ := (16602727/16777216 : ℝ)) (c₂ := (16082889/16777216 : ℝ)) (c₃ := (14057377/16777216 : ℝ)) (c₄ := (6779713/16777216 : ℝ)) <;>
          norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
      · apply bracket_join (m := (6606029/16777216 : ℝ))
        · apply bracket_join (m := (6385828/16777216 : ℝ))
          · apply bracket_accept (c₀ := (16730362/16777216 : ℝ)) (c₁ := (16590061/16777216 : ℝ)) (c₂ := (16032771/16777216 : ℝ)) (c₃ := (13865501/16777216 : ℝ)) (c₄ := (6141022/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_accept (c₀ := (16727075/16777216 : ℝ)) (c₁ := (16576951/16777216 : ℝ)) (c₂ := (15980937/16777216 : ℝ)) (c₃ := (13667685/16777216 : ℝ)) (c₄ := (5491748/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
        · apply bracket_join (m := (6826230/16777216 : ℝ))
          · apply bracket_join (m := (6716129/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16725389/16777216 : ℝ)) (c₁ := (16570228/16777216 : ℝ)) (c₂ := (15954371/16777216 : ℝ)) (c₃ := (13566549/16777216 : ℝ)) (c₄ := (5163402/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16723676/16777216 : ℝ)) (c₁ := (16563397/16777216 : ℝ)) (c₂ := (15927390/16777216 : ℝ)) (c₃ := (13464005/16777216 : ℝ)) (c₄ := (4832976/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6936330/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16721935/16777216 : ℝ)) (c₁ := (16556456/16777216 : ℝ)) (c₂ := (15899985/16777216 : ℝ)) (c₃ := (13360027/16777216 : ℝ)) (c₄ := (4500488/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16720166/16777216 : ℝ)) (c₁ := (16549403/16777216 : ℝ)) (c₂ := (15872150/16777216 : ℝ)) (c₃ := (13254601/16777216 : ℝ)) (c₄ := (4166002/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]

set_option maxHeartbeats 2500000 in
private theorem row14 : bracket (9 : LowRow) 0 (7046431/16777216 : ℝ) := by
  apply bracket_join (m := (3523215/16777216 : ℝ))
  · apply bracket_cut (c₀ := (16762953/16777216 : ℝ)) (c₁ := (16720188/16777216 : ℝ)) (c₂ := (16549491/16777216 : ℝ)) (c₃ := (15872498/16777216 : ℝ)) (c₄ := (13255918/16777216 : ℝ)) <;>
      norm_num
  · apply bracket_join (m := (5284823/16777216 : ℝ))
    · apply bracket_accept (c₀ := (16745125/16777216 : ℝ)) (c₁ := (16648974/16777216 : ℝ)) (c₂ := (16266208/16777216 : ℝ)) (c₃ := (14764313/16777216 : ℝ)) (c₄ := (9208613/16777216 : ℝ)) <;>
        norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
    · apply bracket_join (m := (6165627/16777216 : ℝ))
      · apply bracket_accept (c₀ := (16733537/16777216 : ℝ)) (c₁ := (16602727/16777216 : ℝ)) (c₂ := (16082889/16777216 : ℝ)) (c₃ := (14057377/16777216 : ℝ)) (c₄ := (6779713/16777216 : ℝ)) <;>
          norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
      · apply bracket_join (m := (6606029/16777216 : ℝ))
        · apply bracket_join (m := (6385828/16777216 : ℝ))
          · apply bracket_accept (c₀ := (16730362/16777216 : ℝ)) (c₁ := (16590061/16777216 : ℝ)) (c₂ := (16032771/16777216 : ℝ)) (c₃ := (13865501/16777216 : ℝ)) (c₄ := (6141022/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6495928/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16728732/16777216 : ℝ)) (c₁ := (16583560/16777216 : ℝ)) (c₂ := (16007062/16777216 : ℝ)) (c₃ := (13767307/16777216 : ℝ)) (c₄ := (5817562/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16727075/16777216 : ℝ)) (c₁ := (16576951/16777216 : ℝ)) (c₂ := (15980937/16777216 : ℝ)) (c₃ := (13667685/16777216 : ℝ)) (c₄ := (5491748/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
        · apply bracket_join (m := (6826230/16777216 : ℝ))
          · apply bracket_join (m := (6716129/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16725389/16777216 : ℝ)) (c₁ := (16570228/16777216 : ℝ)) (c₂ := (15954371/16777216 : ℝ)) (c₃ := (13566549/16777216 : ℝ)) (c₄ := (5163402/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16723676/16777216 : ℝ)) (c₁ := (16563397/16777216 : ℝ)) (c₂ := (15927390/16777216 : ℝ)) (c₃ := (13464005/16777216 : ℝ)) (c₄ := (4832976/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6936330/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16721935/16777216 : ℝ)) (c₁ := (16556456/16777216 : ℝ)) (c₂ := (15899985/16777216 : ℝ)) (c₃ := (13360027/16777216 : ℝ)) (c₄ := (4500488/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16720166/16777216 : ℝ)) (c₁ := (16549403/16777216 : ℝ)) (c₂ := (15872150/16777216 : ℝ)) (c₃ := (13254601/16777216 : ℝ)) (c₄ := (4166002/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]

set_option maxHeartbeats 2500000 in
private theorem row15 : bracket (10 : LowRow) 0 (7046431/16777216 : ℝ) := by
  apply bracket_join (m := (3523215/16777216 : ℝ))
  · apply bracket_cut (c₀ := (16762953/16777216 : ℝ)) (c₁ := (16720188/16777216 : ℝ)) (c₂ := (16549491/16777216 : ℝ)) (c₃ := (15872498/16777216 : ℝ)) (c₄ := (13255918/16777216 : ℝ)) <;>
      norm_num
  · apply bracket_join (m := (5284823/16777216 : ℝ))
    · apply bracket_accept (c₀ := (16745125/16777216 : ℝ)) (c₁ := (16648974/16777216 : ℝ)) (c₂ := (16266208/16777216 : ℝ)) (c₃ := (14764313/16777216 : ℝ)) (c₄ := (9208613/16777216 : ℝ)) <;>
        norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
    · apply bracket_join (m := (6165627/16777216 : ℝ))
      · apply bracket_accept (c₀ := (16733537/16777216 : ℝ)) (c₁ := (16602727/16777216 : ℝ)) (c₂ := (16082889/16777216 : ℝ)) (c₃ := (14057377/16777216 : ℝ)) (c₄ := (6779713/16777216 : ℝ)) <;>
          norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
      · apply bracket_join (m := (6606029/16777216 : ℝ))
        · apply bracket_join (m := (6385828/16777216 : ℝ))
          · apply bracket_accept (c₀ := (16730362/16777216 : ℝ)) (c₁ := (16590061/16777216 : ℝ)) (c₂ := (16032771/16777216 : ℝ)) (c₃ := (13865501/16777216 : ℝ)) (c₄ := (6141022/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6495928/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16728732/16777216 : ℝ)) (c₁ := (16583560/16777216 : ℝ)) (c₂ := (16007062/16777216 : ℝ)) (c₃ := (13767307/16777216 : ℝ)) (c₄ := (5817562/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16727075/16777216 : ℝ)) (c₁ := (16576951/16777216 : ℝ)) (c₂ := (15980937/16777216 : ℝ)) (c₃ := (13667685/16777216 : ℝ)) (c₄ := (5491748/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
        · apply bracket_join (m := (6826230/16777216 : ℝ))
          · apply bracket_join (m := (6716129/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16725389/16777216 : ℝ)) (c₁ := (16570228/16777216 : ℝ)) (c₂ := (15954371/16777216 : ℝ)) (c₃ := (13566549/16777216 : ℝ)) (c₄ := (5163402/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16723676/16777216 : ℝ)) (c₁ := (16563397/16777216 : ℝ)) (c₂ := (15927390/16777216 : ℝ)) (c₃ := (13464005/16777216 : ℝ)) (c₄ := (4832976/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6936330/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16721935/16777216 : ℝ)) (c₁ := (16556456/16777216 : ℝ)) (c₂ := (15899985/16777216 : ℝ)) (c₃ := (13360027/16777216 : ℝ)) (c₄ := (4500488/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16720166/16777216 : ℝ)) (c₁ := (16549403/16777216 : ℝ)) (c₂ := (15872150/16777216 : ℝ)) (c₃ := (13254601/16777216 : ℝ)) (c₄ := (4166002/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]

set_option maxHeartbeats 2500000 in
private theorem row16 : bracket (11 : LowRow) 0 (7046431/16777216 : ℝ) := by
  apply bracket_join (m := (3523215/16777216 : ℝ))
  · apply bracket_cut (c₀ := (16762953/16777216 : ℝ)) (c₁ := (16720188/16777216 : ℝ)) (c₂ := (16549491/16777216 : ℝ)) (c₃ := (15872498/16777216 : ℝ)) (c₄ := (13255918/16777216 : ℝ)) <;>
      norm_num
  · apply bracket_join (m := (5284823/16777216 : ℝ))
    · apply bracket_accept (c₀ := (16745125/16777216 : ℝ)) (c₁ := (16648974/16777216 : ℝ)) (c₂ := (16266208/16777216 : ℝ)) (c₃ := (14764313/16777216 : ℝ)) (c₄ := (9208613/16777216 : ℝ)) <;>
        norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
    · apply bracket_join (m := (6165627/16777216 : ℝ))
      · apply bracket_accept (c₀ := (16733537/16777216 : ℝ)) (c₁ := (16602727/16777216 : ℝ)) (c₂ := (16082889/16777216 : ℝ)) (c₃ := (14057377/16777216 : ℝ)) (c₄ := (6779713/16777216 : ℝ)) <;>
          norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
      · apply bracket_join (m := (6606029/16777216 : ℝ))
        · apply bracket_join (m := (6385828/16777216 : ℝ))
          · apply bracket_accept (c₀ := (16730362/16777216 : ℝ)) (c₁ := (16590061/16777216 : ℝ)) (c₂ := (16032771/16777216 : ℝ)) (c₃ := (13865501/16777216 : ℝ)) (c₄ := (6141022/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6495928/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16728732/16777216 : ℝ)) (c₁ := (16583560/16777216 : ℝ)) (c₂ := (16007062/16777216 : ℝ)) (c₃ := (13767307/16777216 : ℝ)) (c₄ := (5817562/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16727075/16777216 : ℝ)) (c₁ := (16576951/16777216 : ℝ)) (c₂ := (15980937/16777216 : ℝ)) (c₃ := (13667685/16777216 : ℝ)) (c₄ := (5491748/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
        · apply bracket_join (m := (6826230/16777216 : ℝ))
          · apply bracket_join (m := (6716129/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16725389/16777216 : ℝ)) (c₁ := (16570228/16777216 : ℝ)) (c₂ := (15954371/16777216 : ℝ)) (c₃ := (13566549/16777216 : ℝ)) (c₄ := (5163402/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16723676/16777216 : ℝ)) (c₁ := (16563397/16777216 : ℝ)) (c₂ := (15927390/16777216 : ℝ)) (c₃ := (13464005/16777216 : ℝ)) (c₄ := (4832976/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6936330/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16721935/16777216 : ℝ)) (c₁ := (16556456/16777216 : ℝ)) (c₂ := (15899985/16777216 : ℝ)) (c₃ := (13360027/16777216 : ℝ)) (c₄ := (4500488/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16720166/16777216 : ℝ)) (c₁ := (16549403/16777216 : ℝ)) (c₂ := (15872150/16777216 : ℝ)) (c₃ := (13254601/16777216 : ℝ)) (c₄ := (4166002/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]

set_option maxHeartbeats 2500000 in
private theorem row17 : bracket (12 : LowRow) 0 (7046431/16777216 : ℝ) := by
  apply bracket_join (m := (3523215/16777216 : ℝ))
  · apply bracket_cut (c₀ := (16762953/16777216 : ℝ)) (c₁ := (16720188/16777216 : ℝ)) (c₂ := (16549491/16777216 : ℝ)) (c₃ := (15872498/16777216 : ℝ)) (c₄ := (13255918/16777216 : ℝ)) <;>
      norm_num
  · apply bracket_join (m := (5284823/16777216 : ℝ))
    · apply bracket_accept (c₀ := (16745125/16777216 : ℝ)) (c₁ := (16648974/16777216 : ℝ)) (c₂ := (16266208/16777216 : ℝ)) (c₃ := (14764313/16777216 : ℝ)) (c₄ := (9208613/16777216 : ℝ)) <;>
        norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
    · apply bracket_join (m := (6165627/16777216 : ℝ))
      · apply bracket_accept (c₀ := (16733537/16777216 : ℝ)) (c₁ := (16602727/16777216 : ℝ)) (c₂ := (16082889/16777216 : ℝ)) (c₃ := (14057377/16777216 : ℝ)) (c₄ := (6779713/16777216 : ℝ)) <;>
          norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
      · apply bracket_join (m := (6606029/16777216 : ℝ))
        · apply bracket_join (m := (6385828/16777216 : ℝ))
          · apply bracket_accept (c₀ := (16730362/16777216 : ℝ)) (c₁ := (16590061/16777216 : ℝ)) (c₂ := (16032771/16777216 : ℝ)) (c₃ := (13865501/16777216 : ℝ)) (c₄ := (6141022/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6495928/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16728732/16777216 : ℝ)) (c₁ := (16583560/16777216 : ℝ)) (c₂ := (16007062/16777216 : ℝ)) (c₃ := (13767307/16777216 : ℝ)) (c₄ := (5817562/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16727075/16777216 : ℝ)) (c₁ := (16576951/16777216 : ℝ)) (c₂ := (15980937/16777216 : ℝ)) (c₃ := (13667685/16777216 : ℝ)) (c₄ := (5491748/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
        · apply bracket_join (m := (6826230/16777216 : ℝ))
          · apply bracket_join (m := (6716129/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16725389/16777216 : ℝ)) (c₁ := (16570228/16777216 : ℝ)) (c₂ := (15954371/16777216 : ℝ)) (c₃ := (13566549/16777216 : ℝ)) (c₄ := (5163402/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16723676/16777216 : ℝ)) (c₁ := (16563397/16777216 : ℝ)) (c₂ := (15927390/16777216 : ℝ)) (c₃ := (13464005/16777216 : ℝ)) (c₄ := (4832976/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6936330/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16721935/16777216 : ℝ)) (c₁ := (16556456/16777216 : ℝ)) (c₂ := (15899985/16777216 : ℝ)) (c₃ := (13360027/16777216 : ℝ)) (c₄ := (4500488/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16720166/16777216 : ℝ)) (c₁ := (16549403/16777216 : ℝ)) (c₂ := (15872150/16777216 : ℝ)) (c₃ := (13254601/16777216 : ℝ)) (c₄ := (4166002/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]

set_option maxHeartbeats 2500000 in
private theorem row18 : bracket (13 : LowRow) 0 (7046431/16777216 : ℝ) := by
  apply bracket_join (m := (3523215/16777216 : ℝ))
  · apply bracket_cut (c₀ := (16762953/16777216 : ℝ)) (c₁ := (16720188/16777216 : ℝ)) (c₂ := (16549491/16777216 : ℝ)) (c₃ := (15872498/16777216 : ℝ)) (c₄ := (13255918/16777216 : ℝ)) <;>
      norm_num
  · apply bracket_join (m := (5284823/16777216 : ℝ))
    · apply bracket_accept (c₀ := (16745125/16777216 : ℝ)) (c₁ := (16648974/16777216 : ℝ)) (c₂ := (16266208/16777216 : ℝ)) (c₃ := (14764313/16777216 : ℝ)) (c₄ := (9208613/16777216 : ℝ)) <;>
        norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
    · apply bracket_join (m := (6165627/16777216 : ℝ))
      · apply bracket_accept (c₀ := (16733537/16777216 : ℝ)) (c₁ := (16602727/16777216 : ℝ)) (c₂ := (16082889/16777216 : ℝ)) (c₃ := (14057377/16777216 : ℝ)) (c₄ := (6779713/16777216 : ℝ)) <;>
          norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
      · apply bracket_join (m := (6606029/16777216 : ℝ))
        · apply bracket_join (m := (6385828/16777216 : ℝ))
          · apply bracket_accept (c₀ := (16730362/16777216 : ℝ)) (c₁ := (16590061/16777216 : ℝ)) (c₂ := (16032771/16777216 : ℝ)) (c₃ := (13865501/16777216 : ℝ)) (c₄ := (6141022/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6495928/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16728732/16777216 : ℝ)) (c₁ := (16583560/16777216 : ℝ)) (c₂ := (16007062/16777216 : ℝ)) (c₃ := (13767307/16777216 : ℝ)) (c₄ := (5817562/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16727075/16777216 : ℝ)) (c₁ := (16576951/16777216 : ℝ)) (c₂ := (15980937/16777216 : ℝ)) (c₃ := (13667685/16777216 : ℝ)) (c₄ := (5491748/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
        · apply bracket_join (m := (6826230/16777216 : ℝ))
          · apply bracket_join (m := (6716129/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16725389/16777216 : ℝ)) (c₁ := (16570228/16777216 : ℝ)) (c₂ := (15954371/16777216 : ℝ)) (c₃ := (13566549/16777216 : ℝ)) (c₄ := (5163402/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16723676/16777216 : ℝ)) (c₁ := (16563397/16777216 : ℝ)) (c₂ := (15927390/16777216 : ℝ)) (c₃ := (13464005/16777216 : ℝ)) (c₄ := (4832976/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6936330/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16721935/16777216 : ℝ)) (c₁ := (16556456/16777216 : ℝ)) (c₂ := (15899985/16777216 : ℝ)) (c₃ := (13360027/16777216 : ℝ)) (c₄ := (4500488/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16720166/16777216 : ℝ)) (c₁ := (16549403/16777216 : ℝ)) (c₂ := (15872150/16777216 : ℝ)) (c₃ := (13254601/16777216 : ℝ)) (c₄ := (4166002/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]

set_option maxHeartbeats 2500000 in
private theorem row19 : bracket (14 : LowRow) 0 (7046431/16777216 : ℝ) := by
  apply bracket_join (m := (3523215/16777216 : ℝ))
  · apply bracket_cut (c₀ := (16762953/16777216 : ℝ)) (c₁ := (16720188/16777216 : ℝ)) (c₂ := (16549491/16777216 : ℝ)) (c₃ := (15872498/16777216 : ℝ)) (c₄ := (13255918/16777216 : ℝ)) <;>
      norm_num
  · apply bracket_join (m := (5284823/16777216 : ℝ))
    · apply bracket_accept (c₀ := (16745125/16777216 : ℝ)) (c₁ := (16648974/16777216 : ℝ)) (c₂ := (16266208/16777216 : ℝ)) (c₃ := (14764313/16777216 : ℝ)) (c₄ := (9208613/16777216 : ℝ)) <;>
        norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
    · apply bracket_join (m := (6165627/16777216 : ℝ))
      · apply bracket_accept (c₀ := (16733537/16777216 : ℝ)) (c₁ := (16602727/16777216 : ℝ)) (c₂ := (16082889/16777216 : ℝ)) (c₃ := (14057377/16777216 : ℝ)) (c₄ := (6779713/16777216 : ℝ)) <;>
          norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
      · apply bracket_join (m := (6606029/16777216 : ℝ))
        · apply bracket_join (m := (6385828/16777216 : ℝ))
          · apply bracket_accept (c₀ := (16730362/16777216 : ℝ)) (c₁ := (16590061/16777216 : ℝ)) (c₂ := (16032771/16777216 : ℝ)) (c₃ := (13865501/16777216 : ℝ)) (c₄ := (6141022/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6495928/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16728732/16777216 : ℝ)) (c₁ := (16583560/16777216 : ℝ)) (c₂ := (16007062/16777216 : ℝ)) (c₃ := (13767307/16777216 : ℝ)) (c₄ := (5817562/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16727075/16777216 : ℝ)) (c₁ := (16576951/16777216 : ℝ)) (c₂ := (15980937/16777216 : ℝ)) (c₃ := (13667685/16777216 : ℝ)) (c₄ := (5491748/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
        · apply bracket_join (m := (6826230/16777216 : ℝ))
          · apply bracket_join (m := (6716129/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16725389/16777216 : ℝ)) (c₁ := (16570228/16777216 : ℝ)) (c₂ := (15954371/16777216 : ℝ)) (c₃ := (13566549/16777216 : ℝ)) (c₄ := (5163402/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16723676/16777216 : ℝ)) (c₁ := (16563397/16777216 : ℝ)) (c₂ := (15927390/16777216 : ℝ)) (c₃ := (13464005/16777216 : ℝ)) (c₄ := (4832976/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6936330/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16721935/16777216 : ℝ)) (c₁ := (16556456/16777216 : ℝ)) (c₂ := (15899985/16777216 : ℝ)) (c₃ := (13360027/16777216 : ℝ)) (c₄ := (4500488/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16720166/16777216 : ℝ)) (c₁ := (16549403/16777216 : ℝ)) (c₂ := (15872150/16777216 : ℝ)) (c₃ := (13254601/16777216 : ℝ)) (c₄ := (4166002/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]

set_option maxHeartbeats 2500000 in
private theorem row20 : bracket (15 : LowRow) 0 (7046431/16777216 : ℝ) := by
  apply bracket_join (m := (3523215/16777216 : ℝ))
  · apply bracket_cut (c₀ := (16762953/16777216 : ℝ)) (c₁ := (16720188/16777216 : ℝ)) (c₂ := (16549491/16777216 : ℝ)) (c₃ := (15872498/16777216 : ℝ)) (c₄ := (13255918/16777216 : ℝ)) <;>
      norm_num
  · apply bracket_join (m := (5284823/16777216 : ℝ))
    · apply bracket_accept (c₀ := (16745125/16777216 : ℝ)) (c₁ := (16648974/16777216 : ℝ)) (c₂ := (16266208/16777216 : ℝ)) (c₃ := (14764313/16777216 : ℝ)) (c₄ := (9208613/16777216 : ℝ)) <;>
        norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
    · apply bracket_join (m := (6165627/16777216 : ℝ))
      · apply bracket_accept (c₀ := (16733537/16777216 : ℝ)) (c₁ := (16602727/16777216 : ℝ)) (c₂ := (16082889/16777216 : ℝ)) (c₃ := (14057377/16777216 : ℝ)) (c₄ := (6779713/16777216 : ℝ)) <;>
          norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
      · apply bracket_join (m := (6606029/16777216 : ℝ))
        · apply bracket_join (m := (6385828/16777216 : ℝ))
          · apply bracket_accept (c₀ := (16730362/16777216 : ℝ)) (c₁ := (16590061/16777216 : ℝ)) (c₂ := (16032771/16777216 : ℝ)) (c₃ := (13865501/16777216 : ℝ)) (c₄ := (6141022/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6495928/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16728732/16777216 : ℝ)) (c₁ := (16583560/16777216 : ℝ)) (c₂ := (16007062/16777216 : ℝ)) (c₃ := (13767307/16777216 : ℝ)) (c₄ := (5817562/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16727075/16777216 : ℝ)) (c₁ := (16576951/16777216 : ℝ)) (c₂ := (15980937/16777216 : ℝ)) (c₃ := (13667685/16777216 : ℝ)) (c₄ := (5491748/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
        · apply bracket_join (m := (6826230/16777216 : ℝ))
          · apply bracket_join (m := (6716129/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16725389/16777216 : ℝ)) (c₁ := (16570228/16777216 : ℝ)) (c₂ := (15954371/16777216 : ℝ)) (c₃ := (13566549/16777216 : ℝ)) (c₄ := (5163402/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16723676/16777216 : ℝ)) (c₁ := (16563397/16777216 : ℝ)) (c₂ := (15927390/16777216 : ℝ)) (c₃ := (13464005/16777216 : ℝ)) (c₄ := (4832976/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6936330/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16721935/16777216 : ℝ)) (c₁ := (16556456/16777216 : ℝ)) (c₂ := (15899985/16777216 : ℝ)) (c₃ := (13360027/16777216 : ℝ)) (c₄ := (4500488/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16720166/16777216 : ℝ)) (c₁ := (16549403/16777216 : ℝ)) (c₂ := (15872150/16777216 : ℝ)) (c₃ := (13254601/16777216 : ℝ)) (c₄ := (4166002/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]

set_option maxHeartbeats 2500000 in
private theorem row21 : bracket (16 : LowRow) 0 (7046431/16777216 : ℝ) := by
  apply bracket_join (m := (3523215/16777216 : ℝ))
  · apply bracket_cut (c₀ := (16762953/16777216 : ℝ)) (c₁ := (16720188/16777216 : ℝ)) (c₂ := (16549491/16777216 : ℝ)) (c₃ := (15872498/16777216 : ℝ)) (c₄ := (13255918/16777216 : ℝ)) <;>
      norm_num
  · apply bracket_join (m := (5284823/16777216 : ℝ))
    · apply bracket_accept (c₀ := (16745125/16777216 : ℝ)) (c₁ := (16648974/16777216 : ℝ)) (c₂ := (16266208/16777216 : ℝ)) (c₃ := (14764313/16777216 : ℝ)) (c₄ := (9208613/16777216 : ℝ)) <;>
        norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
    · apply bracket_join (m := (6165627/16777216 : ℝ))
      · apply bracket_accept (c₀ := (16733537/16777216 : ℝ)) (c₁ := (16602727/16777216 : ℝ)) (c₂ := (16082889/16777216 : ℝ)) (c₃ := (14057377/16777216 : ℝ)) (c₄ := (6779713/16777216 : ℝ)) <;>
          norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
      · apply bracket_join (m := (6606029/16777216 : ℝ))
        · apply bracket_join (m := (6385828/16777216 : ℝ))
          · apply bracket_accept (c₀ := (16730362/16777216 : ℝ)) (c₁ := (16590061/16777216 : ℝ)) (c₂ := (16032771/16777216 : ℝ)) (c₃ := (13865501/16777216 : ℝ)) (c₄ := (6141022/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6495928/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16728732/16777216 : ℝ)) (c₁ := (16583560/16777216 : ℝ)) (c₂ := (16007062/16777216 : ℝ)) (c₃ := (13767307/16777216 : ℝ)) (c₄ := (5817562/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16727075/16777216 : ℝ)) (c₁ := (16576951/16777216 : ℝ)) (c₂ := (15980937/16777216 : ℝ)) (c₃ := (13667685/16777216 : ℝ)) (c₄ := (5491748/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
        · apply bracket_join (m := (6826230/16777216 : ℝ))
          · apply bracket_join (m := (6716129/16777216 : ℝ))
            · apply bracket_join (m := (6661079/16777216 : ℝ))
              · apply bracket_accept (c₀ := (16726235/16777216 : ℝ)) (c₁ := (16573601/16777216 : ℝ)) (c₂ := (15967698/16777216 : ℝ)) (c₃ := (13617264/16777216 : ℝ)) (c₄ := (5327748/16777216 : ℝ)) <;>
                  norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
              · apply bracket_accept (c₀ := (16725389/16777216 : ℝ)) (c₁ := (16570228/16777216 : ℝ)) (c₂ := (15954371/16777216 : ℝ)) (c₃ := (13566549/16777216 : ℝ)) (c₄ := (5163402/16777216 : ℝ)) <;>
                  norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16723676/16777216 : ℝ)) (c₁ := (16563397/16777216 : ℝ)) (c₂ := (15927390/16777216 : ℝ)) (c₃ := (13464005/16777216 : ℝ)) (c₄ := (4832976/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6936330/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16721935/16777216 : ℝ)) (c₁ := (16556456/16777216 : ℝ)) (c₂ := (15899985/16777216 : ℝ)) (c₃ := (13360027/16777216 : ℝ)) (c₄ := (4500488/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16720166/16777216 : ℝ)) (c₁ := (16549403/16777216 : ℝ)) (c₂ := (15872150/16777216 : ℝ)) (c₃ := (13254601/16777216 : ℝ)) (c₄ := (4166002/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]

set_option maxHeartbeats 2500000 in
private theorem row22 : bracket (17 : LowRow) 0 (7046431/16777216 : ℝ) := by
  apply bracket_join (m := (3523215/16777216 : ℝ))
  · apply bracket_cut (c₀ := (16762953/16777216 : ℝ)) (c₁ := (16720188/16777216 : ℝ)) (c₂ := (16549491/16777216 : ℝ)) (c₃ := (15872498/16777216 : ℝ)) (c₄ := (13255918/16777216 : ℝ)) <;>
      norm_num
  · apply bracket_join (m := (5284823/16777216 : ℝ))
    · apply bracket_accept (c₀ := (16745125/16777216 : ℝ)) (c₁ := (16648974/16777216 : ℝ)) (c₂ := (16266208/16777216 : ℝ)) (c₃ := (14764313/16777216 : ℝ)) (c₄ := (9208613/16777216 : ℝ)) <;>
        norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
    · apply bracket_join (m := (6165627/16777216 : ℝ))
      · apply bracket_accept (c₀ := (16733537/16777216 : ℝ)) (c₁ := (16602727/16777216 : ℝ)) (c₂ := (16082889/16777216 : ℝ)) (c₃ := (14057377/16777216 : ℝ)) (c₄ := (6779713/16777216 : ℝ)) <;>
          norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
      · apply bracket_join (m := (6606029/16777216 : ℝ))
        · apply bracket_join (m := (6385828/16777216 : ℝ))
          · apply bracket_accept (c₀ := (16730362/16777216 : ℝ)) (c₁ := (16590061/16777216 : ℝ)) (c₂ := (16032771/16777216 : ℝ)) (c₃ := (13865501/16777216 : ℝ)) (c₄ := (6141022/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6495928/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16728732/16777216 : ℝ)) (c₁ := (16583560/16777216 : ℝ)) (c₂ := (16007062/16777216 : ℝ)) (c₃ := (13767307/16777216 : ℝ)) (c₄ := (5817562/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16727075/16777216 : ℝ)) (c₁ := (16576951/16777216 : ℝ)) (c₂ := (15980937/16777216 : ℝ)) (c₃ := (13667685/16777216 : ℝ)) (c₄ := (5491748/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
        · apply bracket_join (m := (6826230/16777216 : ℝ))
          · apply bracket_join (m := (6716129/16777216 : ℝ))
            · apply bracket_join (m := (6661079/16777216 : ℝ))
              · apply bracket_accept (c₀ := (16726235/16777216 : ℝ)) (c₁ := (16573601/16777216 : ℝ)) (c₂ := (15967698/16777216 : ℝ)) (c₃ := (13617264/16777216 : ℝ)) (c₄ := (5327748/16777216 : ℝ)) <;>
                  norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
              · apply bracket_accept (c₀ := (16725389/16777216 : ℝ)) (c₁ := (16570228/16777216 : ℝ)) (c₂ := (15954371/16777216 : ℝ)) (c₃ := (13566549/16777216 : ℝ)) (c₄ := (5163402/16777216 : ℝ)) <;>
                  norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_join (m := (6771179/16777216 : ℝ))
              · apply bracket_accept (c₀ := (16724536/16777216 : ℝ)) (c₁ := (16566826/16777216 : ℝ)) (c₂ := (15940932/16777216 : ℝ)) (c₃ := (13515451/16777216 : ℝ)) (c₄ := (4998436/16777216 : ℝ)) <;>
                  norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
              · apply bracket_accept (c₀ := (16723676/16777216 : ℝ)) (c₁ := (16563397/16777216 : ℝ)) (c₂ := (15927390/16777216 : ℝ)) (c₃ := (13464005/16777216 : ℝ)) (c₄ := (4832976/16777216 : ℝ)) <;>
                  norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6936330/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16721935/16777216 : ℝ)) (c₁ := (16556456/16777216 : ℝ)) (c₂ := (15899985/16777216 : ℝ)) (c₃ := (13360027/16777216 : ℝ)) (c₄ := (4500488/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16720166/16777216 : ℝ)) (c₁ := (16549403/16777216 : ℝ)) (c₂ := (15872150/16777216 : ℝ)) (c₃ := (13254601/16777216 : ℝ)) (c₄ := (4166002/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]

set_option maxHeartbeats 2500000 in
private theorem row23 : bracket (18 : LowRow) 0 (7046431/16777216 : ℝ) := by
  apply bracket_join (m := (3523215/16777216 : ℝ))
  · apply bracket_cut (c₀ := (16762953/16777216 : ℝ)) (c₁ := (16720188/16777216 : ℝ)) (c₂ := (16549491/16777216 : ℝ)) (c₃ := (15872498/16777216 : ℝ)) (c₄ := (13255918/16777216 : ℝ)) <;>
      norm_num
  · apply bracket_join (m := (5284823/16777216 : ℝ))
    · apply bracket_accept (c₀ := (16745125/16777216 : ℝ)) (c₁ := (16648974/16777216 : ℝ)) (c₂ := (16266208/16777216 : ℝ)) (c₃ := (14764313/16777216 : ℝ)) (c₄ := (9208613/16777216 : ℝ)) <;>
        norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
    · apply bracket_join (m := (6165627/16777216 : ℝ))
      · apply bracket_accept (c₀ := (16733537/16777216 : ℝ)) (c₁ := (16602727/16777216 : ℝ)) (c₂ := (16082889/16777216 : ℝ)) (c₃ := (14057377/16777216 : ℝ)) (c₄ := (6779713/16777216 : ℝ)) <;>
          norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
      · apply bracket_join (m := (6606029/16777216 : ℝ))
        · apply bracket_join (m := (6385828/16777216 : ℝ))
          · apply bracket_accept (c₀ := (16730362/16777216 : ℝ)) (c₁ := (16590061/16777216 : ℝ)) (c₂ := (16032771/16777216 : ℝ)) (c₃ := (13865501/16777216 : ℝ)) (c₄ := (6141022/16777216 : ℝ)) <;>
              norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6495928/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16728732/16777216 : ℝ)) (c₁ := (16583560/16777216 : ℝ)) (c₂ := (16007062/16777216 : ℝ)) (c₃ := (13767307/16777216 : ℝ)) (c₄ := (5817562/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16727075/16777216 : ℝ)) (c₁ := (16576951/16777216 : ℝ)) (c₂ := (15980937/16777216 : ℝ)) (c₃ := (13667685/16777216 : ℝ)) (c₄ := (5491748/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
        · apply bracket_join (m := (6826230/16777216 : ℝ))
          · apply bracket_join (m := (6716129/16777216 : ℝ))
            · apply bracket_join (m := (6661079/16777216 : ℝ))
              · apply bracket_accept (c₀ := (16726235/16777216 : ℝ)) (c₁ := (16573601/16777216 : ℝ)) (c₂ := (15967698/16777216 : ℝ)) (c₃ := (13617264/16777216 : ℝ)) (c₄ := (5327748/16777216 : ℝ)) <;>
                  norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
              · apply bracket_accept (c₀ := (16725389/16777216 : ℝ)) (c₁ := (16570228/16777216 : ℝ)) (c₂ := (15954371/16777216 : ℝ)) (c₃ := (13566549/16777216 : ℝ)) (c₄ := (5163402/16777216 : ℝ)) <;>
                  norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_join (m := (6771179/16777216 : ℝ))
              · apply bracket_accept (c₀ := (16724536/16777216 : ℝ)) (c₁ := (16566826/16777216 : ℝ)) (c₂ := (15940932/16777216 : ℝ)) (c₃ := (13515451/16777216 : ℝ)) (c₄ := (4998436/16777216 : ℝ)) <;>
                  norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
              · apply bracket_accept (c₀ := (16723676/16777216 : ℝ)) (c₁ := (16563397/16777216 : ℝ)) (c₂ := (15927390/16777216 : ℝ)) (c₃ := (13464005/16777216 : ℝ)) (c₄ := (4832976/16777216 : ℝ)) <;>
                  norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
          · apply bracket_join (m := (6936330/16777216 : ℝ))
            · apply bracket_accept (c₀ := (16721935/16777216 : ℝ)) (c₁ := (16556456/16777216 : ℝ)) (c₂ := (15899985/16777216 : ℝ)) (c₃ := (13360027/16777216 : ℝ)) (c₄ := (4500488/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]
            · apply bracket_accept (c₀ := (16720166/16777216 : ℝ)) (c₁ := (16549403/16777216 : ℝ)) (c₂ := (15872150/16777216 : ℝ)) (c₃ := (13254601/16777216 : ℝ)) (c₄ := (4166002/16777216 : ℝ)) <;>
                norm_num [lowFixed,residue,lowLambda,scaledDot,horner,quotientCoeffs]

private theorem low_fixed_bracket (j : LowRow) : bracket j 0 (7046431/16777216 : ℝ) := by
  fin_cases j
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23

theorem low_fixed_certified (j : LowRow) {t : ℝ} (h0 : 0 ≤ t)
    (hc : Real.cos (Real.pi*t) ≤ 121/200) :
    lowFixed j < residue j (Real.cos (Real.pi*t)) + lowLambda j*t := by
  by_cases ht : t ≤ (7046431/16777216 : ℝ)
  · exact low_fixed_bracket j t h0 ht h0 hc
  · exact lowFixed_far j ((by norm_num : (21/50 : ℝ) ≤ (7046431/16777216 : ℝ)).trans (le_of_not_ge ht))

end
end Sphere.Proofs.M728Work
