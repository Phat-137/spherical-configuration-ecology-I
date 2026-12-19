-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/CertSingle.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.CertRules

set_option maxHeartbeats 4000000

namespace Sphere.Work.M341.Far.CertRules
open Sphere.Work.M341.Far
open Sphere.Work.M341.Far.Cert
open Sphere.Work.M341.Far.ChkSound

/-! ### 1. Relation `g + f = d + W` (three cuts) -/

lemma cut_gf_f {dI WI gI fI : I} {d W g f : ℝ}
    (hd : Mem dI d) (hW : Mem WI W) (hg : Mem gI g) (hf : Mem fI f)
    (hrel : g + f = d + W) :
    ∃ C, cutOpt fI (sub (add dI WI) gI) = some C ∧ Mem C f := by
  have hB : Mem (sub (add dI WI) gI) (d + W - g) := sub_mem (add_mem hd hW) hg
  have heq : d + W - g = f := by linarith
  rw [heq] at hB
  obtain ⟨C, hC⟩ := cutOpt_isSome hf hB
  exact ⟨C, hC, cutOpt_sound hC hf hB⟩

lemma cut_gf_g {dI WI gI fI : I} {d W g f : ℝ}
    (hd : Mem dI d) (hW : Mem WI W) (hg : Mem gI g) (hf : Mem fI f)
    (hrel : g + f = d + W) :
    ∃ C, cutOpt gI (sub (add dI WI) fI) = some C ∧ Mem C g := by
  have hB : Mem (sub (add dI WI) fI) (d + W - f) := sub_mem (add_mem hd hW) hf
  have heq : d + W - f = g := by linarith
  rw [heq] at hB
  obtain ⟨C, hC⟩ := cutOpt_isSome hg hB
  exact ⟨C, hC, cutOpt_sound hC hg hB⟩

lemma cut_gf_W {dI WI gI fI : I} {d W g f : ℝ}
    (hd : Mem dI d) (hW : Mem WI W) (hg : Mem gI g) (hf : Mem fI f)
    (hrel : g + f = d + W) :
    ∃ C, cutOpt WI (sub (add fI gI) dI) = some C ∧ Mem C W := by
  have hB : Mem (sub (add fI gI) dI) (f + g - d) := sub_mem (add_mem hf hg) hd
  have heq : f + g - d = W := by linarith
  rw [heq] at hB
  obtain ⟨C, hC⟩ := cutOpt_isSome hW hB
  exact ⟨C, hC, cutOpt_sound hC hW hB⟩

/-! ### 2. Restriction of `g`: `2 b ≤ g ≤ f` -/

lemma restrictTo_g {gI bI fI : I} {g b f : ℝ}
    (hg : Mem gI g) (hb : Mem bI b) (hf : Mem fI f)
    (h2b : 2 * b ≤ g) (hgf : g ≤ f) :
    ∃ C, restrictTo gI (2 * bI.l) fI.r = some C ∧ Mem C g := by
  have ha : ((2 * bI.l : ℤ) : ℝ) ≤ D0R * g := by
    push_cast
    have h1 : (bI.l : ℝ) ≤ D0R * b := hb.1
    have h2 : D0R * (2 * b) ≤ D0R * g :=
      mul_le_mul_of_nonneg_left h2b D0_posR.le
    nlinarith
  have hbnd : D0R * g ≤ (fI.r : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hgf D0_posR.le) hf.2
  obtain ⟨C, hC⟩ := restrictTo_isSome hg ha hbnd
  exact ⟨C, hC, restrictTo_sound hC hg ha hbnd⟩

/-! ### 3. Restriction of `f`: `g ≤ f`, `2|c| ≤ f`, `2f ≤ 1+2d-g` -/

lemma restrictTo_f {dI gI cI fI : I} {d g c f : ℝ}
    (hd : Mem dI d) (hg : Mem gI g) (hc : Mem cI c) (hf : Mem fI f)
    (hgf : g ≤ f) (h2c : 2 * |c| ≤ f) (h2f : 2 * f ≤ 1 + 2 * d - g) :
    ∃ C,
      restrictTo fI (max gI.l (2 * ma cI))
        ((mul (add (add (point 1) (mul (point 2) dI)) (neg gI)) halfI).r) = some C ∧
      Mem C f := by
  have hlow1 : (gI.l : ℝ) ≤ D0R * f := by
    have h1 : (gI.l : ℝ) ≤ D0R * g := hg.1
    have h2 : D0R * g ≤ D0R * f :=
      mul_le_mul_of_nonneg_left hgf D0_posR.le
    linarith
  have hlow2 : ((2 * ma cI : ℤ) : ℝ) ≤ D0R * f := by
    push_cast
    have hma : (ma cI : ℝ) ≤ |D0R * c| := ma_le_abs hc
    have habs : |D0R * c| = D0R * |c| := by
      rw [abs_mul, abs_of_pos D0_posR]
    have h2 := mul_le_mul_of_nonneg_left h2c D0_posR.le
    nlinarith
  have hlow : ((max gI.l (2 * ma cI) : ℤ) : ℝ) ≤ D0R * f :=
    int_max_cast_le hlow1 hlow2
  have hE : Mem (mul (add (add (point 1) (mul (point 2) dI)) (neg gI)) halfI)
      ((1 + 2 * d - g) / 2) := by
    have h : Mem (add (add (point 1) (mul (point 2) dI)) (neg gI)) (1 + 2 * d - g) := by
      have h1 : Mem (point 1) (1 : ℝ) := by simpa using point_mem 1
      have h2 : Mem (point 2) (2 : ℝ) := by simpa using point_mem 2
      have h3 : Mem (mul (point 2) dI) (2 * d) := by
        simpa using mul_mem h2 hd
      have h4 := add_mem h1 h3
      have h5 : Mem (add (point 1) (mul (point 2) dI)) (1 + 2 * d) := by
        simpa using h4
      have h6 := add_mem h5 (neg_mem hg)
      simpa [sub_eq_add_neg] using h6
    have := mul_mem h halfI_mem
    convert this using 1
    ring
  have hup : D0R * f ≤
      ((mul (add (add (point 1) (mul (point 2) dI)) (neg gI)) halfI).r : ℝ) := by
    have hmath : f ≤ (1 + 2 * d - g) / 2 := by linarith
    have h1 : D0R * f ≤ D0R * ((1 + 2 * d - g) / 2) :=
      mul_le_mul_of_nonneg_left hmath D0_posR.le
    have h2 : D0R * ((1 + 2 * d - g) / 2) =
        D0R * ((1 + 2 * d - g) / 2) := rfl
    exact le_trans h1 hE.2
  obtain ⟨C, hC⟩ := restrictTo_isSome hf hlow hup
  exact ⟨C, hC, restrictTo_sound hC hf hlow hup⟩

/-! ### 4. `V = 1+d-f = 1-W+g` cut -/

lemma cut_V {dI WI gI fI VI : I} {d W g f V : ℝ}
    (hd : Mem dI d) (hW : Mem WI W) (hg : Mem gI g) (hf : Mem fI f)
    (hV1 : V = 1 + d - f) (hV2 : V = 1 - W + g) :
    ∃ C, cutOpt (sub (add (point 1) dI) fI) (add (sub (point 1) WI) gI) = some C ∧
      Mem C V := by
  have h1 : Mem (sub (add (point 1) dI) fI) (1 + d - f) := by
    have hp1 : Mem (point 1) (1 : ℝ) := by simpa using point_mem 1
    exact sub_mem (add_mem hp1 hd) hf
  have h2 : Mem (add (sub (point 1) WI) gI) (1 - W + g) := by
    have hp1 : Mem (point 1) (1 : ℝ) := by simpa using point_mem 1
    exact add_mem (sub_mem hp1 hW) hg
  rw [← hV1] at h1
  rw [← hV2] at h2
  obtain ⟨C, hC⟩ := cutOpt_isSome h1 h2
  exact ⟨C, hC, cutOpt_sound hC h1 h2⟩

/-! ### 5. Restriction of `W`: `a^2 / H ≤ W ≤ V` -/

lemma restrictTo_W {aI HI VI WI : I} {a H V W : ℝ}
    (ha : Mem aI a) (hH : Mem HI H) (hV : Mem VI V) (hW : Mem WI W)
    (hHpos : 0 < HI.l) (hlow : a ^ 2 / H ≤ W) (hWV : W ≤ V) :
    ∃ C, restrictTo WI (div (sq aI) HI).l VI.r = some C ∧ Mem C W := by
  have hHne : H ≠ 0 := by
    have : (0 : ℝ) < D0R * H := lt_of_lt_of_le (by exact_mod_cast hHpos) hH.1
    exact ne_of_gt (pos_of_mul_pos_right this D0_posR.le)
  have hdiv : Mem (div (sq aI) HI) (a ^ 2 / H) := by
    have := div_mem (sq_mem ha) hH hHpos
    simpa [pow_two] using this
  have hlow : ((div (sq aI) HI).l : ℝ) ≤ D0R * W :=
    le_trans hdiv.1 (mul_le_mul_of_nonneg_left hlow D0_posR.le)
  have hup : D0R * W ≤ (VI.r : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hWV D0_posR.le) hV.2
  obtain ⟨C, hC⟩ := restrictTo_isSome hW hlow hup
  exact ⟨C, hC, restrictTo_sound hC hW hlow hup⟩

/-! ### 6. Restriction of `a`: `0 ≤ a`, `2a ≤ 1+d-W`, `a^2 ≤ W H` -/

lemma cut_a {dI WI aI HI : I} {d W a H : ℝ}
    (hd : Mem dI d) (hW : Mem WI W) (ha : Mem aI a) (hH : Mem HI H)
    (ha0 : 0 ≤ a) (h2a : 2 * a ≤ 1 + d - W) (ha2 : a ^ 2 ≤ W * H) :
    ∃ C,
      restrictTo aI 0
        (min ((mul (sub (add (point 1) dI) WI) halfI).r) ((rt (mul WI HI)).r)) = some C ∧
      Mem C a := by
  have hE1 : Mem (mul (sub (add (point 1) dI) WI) halfI) ((1 + d - W) / 2) := by
    have hp1 : Mem (point 1) (1 : ℝ) := by simpa using point_mem 1
    have h1 := sub_mem (add_mem hp1 hd) hW
    have h2 := mul_mem h1 halfI_mem
    convert h2 using 1
    ring
  have hE2 : Mem (rt (mul WI HI)) (Real.sqrt (W * H)) :=
    rt_mem_any (mul_mem hW hH)
  have hlow : ((0 : ℤ) : ℝ) ≤ D0R * a := by
    rw [Int.cast_zero]; exact mul_nonneg D0_posR.le ha0
  have hle1 : D0R * a ≤ ((mul (sub (add (point 1) dI) WI) halfI).r : ℝ) := by
    have hmath : a ≤ (1 + d - W) / 2 := by linarith
    exact le_trans (mul_le_mul_of_nonneg_left hmath D0_posR.le) hE1.2
  have hle2 : D0R * a ≤ ((rt (mul WI HI)).r : ℝ) := by
    have hsqrt : a ≤ Real.sqrt (W * H) := Real.le_sqrt_of_sq_le ha2
    exact le_trans (mul_le_mul_of_nonneg_left hsqrt D0_posR.le) hE2.2
  have hup : D0R * a ≤
      ((min ((mul (sub (add (point 1) dI) WI) halfI).r) ((rt (mul WI HI)).r) : ℤ) : ℝ) :=
    int_min_cast_le hle1 hle2
  obtain ⟨C, hC⟩ := restrictTo_isSome ha hlow hup
  exact ⟨C, hC, restrictTo_sound hC ha hlow hup⟩

/-! ### 7. Restriction of `b`: `0 ≤ b`, `2b ≤ g` -/

lemma cut_b {gI bI : I} {g b : ℝ}
    (hg : Mem gI g) (hb : Mem bI b) (hb0 : 0 ≤ b) (h2b : 2 * b ≤ g) :
    ∃ C, cutOpt bI ⟨0, (gI.r + 1) / 2⟩ = some C ∧ Mem C b := by
  have hlow : ((0 : ℤ) : ℝ) ≤ D0R * b := by
    rw [Int.cast_zero]; exact mul_nonneg D0_posR.le hb0
  have hup : D0R * b ≤ (((gI.r + 1) / 2 : ℤ) : ℝ) := by
    have h2' : 2 * (D0R * b) ≤ (gI.r : ℝ) := by
      calc 2 * (D0R * b) = D0R * (2 * b) := by ring
        _ ≤ D0R * g := mul_le_mul_of_nonneg_left h2b D0_posR.le
        _ ≤ (gI.r : ℝ) := hg.2
    have hc' := cdiv_two_bound gI.r (D0R * b) h2'
    have hceil : ((cdiv gI.r 2 : ℤ) : ℝ) = (((gI.r + 1) / 2 : ℤ) : ℝ) := by
      rw [cdiv_two_eq]
    rw [hceil] at hc'
    exact hc'
  have hB : Mem (⟨0, (gI.r + 1) / 2⟩ : I) b := ⟨hlow, hup⟩
  obtain ⟨C, hC⟩ := cutOpt_isSome (A := bI) (B := ⟨0, (gI.r + 1) / 2⟩) hb hB
  exact ⟨C, hC, cutOpt_sound hC hb hB⟩

/-! ### 8. Restriction of `c`: `2|c| ≤ f` -/

lemma cut_c {fI cI : I} {f c : ℝ}
    (hf : Mem fI f) (hc : Mem cI c) (h2c : 2 * |c| ≤ f) :
    ∃ C, cutOpt cI ⟨-((fI.r + 1) / 2), (fI.r + 1) / 2⟩ = some C ∧ Mem C c := by
  have hbound : |D0R * c| ≤ (((fI.r + 1) / 2 : ℤ) : ℝ) := by
    have hc_abs : |D0R * c| = D0R * |c| := by
      rw [abs_mul, abs_of_pos D0_posR]
    have h2' : 2 * (D0R * |c|) ≤ (fI.r : ℝ) := by
      calc 2 * (D0R * |c|) = D0R * (2 * |c|) := by ring
        _ ≤ D0R * f := mul_le_mul_of_nonneg_left h2c D0_posR.le
        _ ≤ (fI.r : ℝ) := hf.2
    have hb1 := cdiv_two_bound fI.r (D0R * |c|) h2'
    have hceil : ((cdiv fI.r 2 : ℤ) : ℝ) = (((fI.r + 1) / 2 : ℤ) : ℝ) := by
      rw [cdiv_two_eq]
    rw [hceil] at hb1
    rw [hc_abs]
    exact hb1
  have hlow : ((-((fI.r + 1) / 2) : ℤ) : ℝ) ≤ D0R * c := by
    have h := (abs_le.mp hbound).1
    push_cast
    linarith
  have hup : D0R * c ≤ (((fI.r + 1) / 2 : ℤ) : ℝ) := (abs_le.mp hbound).2
  have hB : Mem (⟨-((fI.r + 1) / 2), (fI.r + 1) / 2⟩ : I) c := ⟨hlow, hup⟩
  obtain ⟨C, hC⟩ := cutOpt_isSome (A := cI)
    (B := ⟨-((fI.r + 1) / 2), (fI.r + 1) / 2⟩) hc hB
  exact ⟨C, hC, cutOpt_sound hC hc hB⟩

/-! ### 9. The `L = a^2+b^2+c^2` cut -/

lemma cut_L {aI bI cI LI : I} {a b c L : ℝ}
    (ha : Mem aI a) (hb : Mem bI b) (hc : Mem cI c) (hL : Mem LI L)
    (hLdef : L = a ^ 2 + b ^ 2 + c ^ 2) :
    ∃ C, cutOpt (add (add (sq aI) (sq bI)) (sq cI)) LI = some C ∧ Mem C L := by
  have h1 : Mem (add (add (sq aI) (sq bI)) (sq cI)) (a ^ 2 + b ^ 2 + c ^ 2) := by
    have hsq : ∀ {I} {x : ℝ}, Mem I x → Mem (sq I) (x * x) := fun h => sq_mem h
    have ha2 : Mem (sq aI) (a * a) := sq_mem ha
    have hb2 : Mem (sq bI) (b * b) := sq_mem hb
    have hc2 : Mem (sq cI) (c * c) := sq_mem hc
    have := add_mem (add_mem ha2 hb2) hc2
    simpa [pow_two] using this
  rw [← hLdef] at h1
  obtain ⟨C, hC⟩ := cutOpt_isSome h1 hL
  exact ⟨C, hC, cutOpt_sound hC h1 hL⟩

/-! ### 10. Square-root reconstruction of `a`, `b`, `c` from `L` -/

lemma cut_sqrt_a {bI cI LI aI : I} {a b c L : ℝ}
    (ha : Mem aI a) (hb : Mem bI b) (hc : Mem cI c) (hL : Mem LI L)
    (ha0 : 0 ≤ a) (hLdef : L = a ^ 2 + b ^ 2 + c ^ 2) :
    ∃ C, cutOpt aI (rt (sub (sub LI (sq bI)) (sq cI))) = some C ∧ Mem C a := by
  have hB : Mem (rt (sub (sub LI (sq bI)) (sq cI)))
      (Real.sqrt (L - b ^ 2 - c ^ 2)) := by
    apply rt_mem_any
    have h := sub_mem (sub_mem hL (sq_mem hb)) (sq_mem hc)
    simpa [pow_two] using h
  have heq : L - b ^ 2 - c ^ 2 = a ^ 2 := by rw [hLdef]; ring
  rw [heq] at hB
  have hsqrt : Real.sqrt (a ^ 2) = a := by
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg ha0]
  rw [hsqrt] at hB
  obtain ⟨C, hC⟩ := cutOpt_isSome ha hB
  exact ⟨C, hC, cutOpt_sound hC ha hB⟩

lemma cut_sqrt_b {aI cI LI bI : I} {a b c L : ℝ}
    (ha : Mem aI a) (hb : Mem bI b) (hc : Mem cI c) (hL : Mem LI L)
    (hb0 : 0 ≤ b) (hLdef : L = a ^ 2 + b ^ 2 + c ^ 2) :
    ∃ C, cutOpt bI (rt (sub (sub LI (sq aI)) (sq cI))) = some C ∧ Mem C b := by
  have hB : Mem (rt (sub (sub LI (sq aI)) (sq cI)))
      (Real.sqrt (L - a ^ 2 - c ^ 2)) := by
    apply rt_mem_any
    have h := sub_mem (sub_mem hL (sq_mem ha)) (sq_mem hc)
    simpa [pow_two] using h
  have heq : L - a ^ 2 - c ^ 2 = b ^ 2 := by rw [hLdef]; ring
  rw [heq] at hB
  have hsqrt : Real.sqrt (b ^ 2) = b := by
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hb0]
  rw [hsqrt] at hB
  obtain ⟨C, hC⟩ := cutOpt_isSome hb hB
  exact ⟨C, hC, cutOpt_sound hC hb hB⟩

/-- The sign split performed for `c`: nonnegative branch, nonpositive branch,
or symmetric fallback. -/
lemma cut_sqrt_c {aI bI cI LI : I} {a b c L : ℝ}
    (ha : Mem aI a) (hb : Mem bI b) (hc : Mem cI c) (hL : Mem LI L)
    (hLdef : L = a ^ 2 + b ^ 2 + c ^ 2) :
    ∃ C,
      cutOpt cI
        (if cI.l ≥ 0 then rt (sub (sub LI (sq aI)) (sq bI))
         else if cI.r ≤ 0 then neg (rt (sub (sub LI (sq aI)) (sq bI)))
         else ⟨-(rt (sub (sub LI (sq aI)) (sq bI))).r,
               (rt (sub (sub LI (sq aI)) (sq bI))).r⟩) = some C ∧
      Mem C c := by
  have hB : Mem (rt (sub (sub LI (sq aI)) (sq bI)))
      (Real.sqrt (L - a ^ 2 - b ^ 2)) := by
    apply rt_mem_any
    have h := sub_mem (sub_mem hL (sq_mem ha)) (sq_mem hb)
    simpa [pow_two] using h
  have heq : L - a ^ 2 - b ^ 2 = c ^ 2 := by rw [hLdef]; ring
  rw [heq] at hB
  have hsqrt : Real.sqrt (c ^ 2) = |c| := Real.sqrt_sq_eq_abs c
  rw [hsqrt] at hB
  by_cases hnl : cI.l ≥ 0
  · rw [if_pos hnl]
    have hc0 : 0 ≤ c := by
      have h1 : (0 : ℝ) ≤ (cI.l : ℝ) := by exact_mod_cast hnl
      have h2 : (0 : ℝ) ≤ D0R * c := le_trans h1 hc.1
      exact nonneg_of_mul_nonneg_right h2 D0_posR
    have hceq : |c| = c := abs_of_nonneg hc0
    have hB' : Mem (rt (sub (sub LI (sq aI)) (sq bI))) c := by
      rwa [hceq] at hB
    obtain ⟨C, hC⟩ := cutOpt_isSome hc hB'
    exact ⟨C, hC, cutOpt_sound hC hc hB'⟩
  · rw [if_neg hnl]
    by_cases hnp : cI.r ≤ 0
    · rw [if_pos hnp]
      have hc0 : c ≤ 0 := by
        have h1 : (cI.r : ℝ) ≤ 0 := by exact_mod_cast hnp
        have h2 : D0R * c ≤ 0 := le_trans hc.2 h1
        exact nonpos_of_mul_nonpos_right h2 D0_posR
      have hceq : |c| = -c := abs_of_nonpos hc0
      have hB' : Mem (neg (rt (sub (sub LI (sq aI)) (sq bI)))) c := by
        have := neg_mem hB
        rw [hceq] at this
        simpa [neg_neg] using this
      obtain ⟨C, hC⟩ := cutOpt_isSome hc hB'
      exact ⟨C, hC, cutOpt_sound hC hc hB'⟩
    · rw [if_neg hnp]
      have hmem : Mem (⟨-(rt (sub (sub LI (sq aI)) (sq bI))).r,
          (rt (sub (sub LI (sq aI)) (sq bI))).r⟩ : I) c := by
        change MemC (⟨-(rt (sub (sub LI (sq aI)) (sq bI))).r,
          (rt (sub (sub LI (sq aI)) (sq bI))).r⟩ : Cert.I) c
        rw [memC_iff]
        have h1 : 67108864 * |c| ≤ ((rt (sub (sub LI (sq aI)) (sq bI))).r : ℝ) := hB.2
        have h3 : 67108864 * |c| = |67108864 * c| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 67108864)]
        have h4 : |67108864 * c| ≤ ((rt (sub (sub LI (sq aI)) (sq bI))).r : ℝ) := by
          rw [← h3]; exact h1
        have h5 := (abs_le.mp h4)
        constructor
        · push_cast; linarith [h5.1]
        · linarith [h5.2]
      obtain ⟨C, hC⟩ := cutOpt_isSome hc hmem
      exact ⟨C, hC, cutOpt_sound hC hc hmem⟩


end Sphere.Work.M341.Far.CertRules
