import SphereWork.M728.AnchorLPBase

namespace Sphere.Proofs.M728Work.AnchorLP

open Sphere Sphere.Tasks Sphere.Work.M728
open scoped BigOperators RealInnerProductSpace

private theorem grid_7_c0 :
    checkRange 7 (nnRat 21 4) (nnRat 165195 100000) (nnRat 211416 62500) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 11013 25000) (nnRat 8809 15625) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (qRat (-33141) 1000000) (qRat (8553) 50000) (qRat (75553) 500000) (qRat (17106) 50000) (qRat (226659) 500000) (qRat (321) 204800) (qRat (12880125) 83886080000) (qRat (642) 204800) (qRat (-204479) 204800) 128 = true := by
  decide +kernel

private theorem grid_7_c1 :
    checkRange 7 (nnRat 21 4) (nnRat 165195 100000) (nnRat 211416 62500) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 11013 25000) (nnRat 8809 15625) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (qRat (-33141) 1000000) (qRat (8553) 50000) (qRat (75553) 500000) (qRat (17106) 50000) (qRat (226659) 500000) (qRat (321) 204800) (qRat (12880125) 83886080000) (qRat (642) 204800) (qRat (-122303) 204800) 128 = true := by
  decide +kernel

private theorem grid_7_c2 :
    checkRange 7 (nnRat 21 4) (nnRat 165195 100000) (nnRat 211416 62500) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 11013 25000) (nnRat 8809 15625) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (qRat (-33141) 1000000) (qRat (8553) 50000) (qRat (75553) 500000) (qRat (17106) 50000) (qRat (226659) 500000) (qRat (321) 204800) (qRat (12880125) 83886080000) (qRat (642) 204800) (qRat (-40127) 204800) 128 = true := by
  decide +kernel

private theorem grid_7_c3 :
    checkRange 7 (nnRat 21 4) (nnRat 165195 100000) (nnRat 211416 62500) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 11013 25000) (nnRat 8809 15625) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (qRat (-33141) 1000000) (qRat (8553) 50000) (qRat (75553) 500000) (qRat (17106) 50000) (qRat (226659) 500000) (qRat (321) 204800) (qRat (12880125) 83886080000) (qRat (642) 204800) (qRat (42049) 204800) 128 = true := by
  decide +kernel

theorem lp_7 {X : Points 8} (hX : Configuration X) (hcap : MaxLe X (121 / 200))
    (ha5 : normalizedJ 5 + 5/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 5))
    (ha8 : normalizedJ 8 + 22/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 8))
    (ha12 : normalizedJ 12 + 38/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 12))
    (ha17 : normalizedJ 17 + 70/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 17))
    (ha24 : normalizedJ 24 + 65/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 24)) :
    normalizedJ 7 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 7) := by
  apply anchor_step hX hcap (w0 := (11013 / 25000 : ℝ)) (w1 := (8809 / 15625 : ℝ))
    (w2 := (0 / 1 : ℝ)) (w3 := (0 / 1 : ℝ)) (w4 := (0 / 1 : ℝ))
    (c0 := (-33141 / 1000000 : ℝ)) (c2 := (8553 / 50000 : ℝ)) (c3 := (75553 / 500000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ha5 ha8 ha12 ha17 ha24 ?_
  · intro x hx1 hx2
    set h : ℝ := 321 / (204800 : ℝ)
    have hh_pos : 0 < h := by dsimp [h]; norm_num
    have h2h : (0 : ℝ) < 2 * h := by linarith
    set t := (x + 1) / (2 * h)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) h2h.le
    set j := min (Nat.floor t) (511)
    have hj_lt : j < 512 := lt_of_le_of_lt (min_le_right _ _) (by decide)
    set x0 : ℝ := -1 + (2 * (j : ℝ) + 1) * h
    have hxj : x ∈ Set.Icc (x0 - h) (x0 + h) := by
      dsimp [x0]
      by_cases hfl : Nat.floor t ≤ 511
      · have hj_eq : j = Nat.floor t := min_eq_left hfl
        rw [hj_eq]
        have ha : (Nat.floor t : ℝ) * (2 * h) ≤ x + 1 := (le_div_iff₀ h2h).mp (Nat.floor_le ht0)
        have hb : x + 1 ≤ ((Nat.floor t : ℝ) + 1) * (2 * h) := (div_le_iff₀ h2h).mp (Nat.lt_floor_add_one t).le
        constructor <;> linarith
      · have hj_eq : j = 511 := min_eq_right (Nat.le_of_not_le hfl)
        rw [hj_eq]
        have hfKN : 512 ≤ Nat.floor t := by omega
        have hfK : (512 : ℝ) ≤ t := (Nat.cast_le.mpr hfKN).trans (Nat.floor_le ht0)
        have ha : (512 : ℝ) * (2 * h) ≤ x + 1 := (le_div_iff₀ h2h).mp hfK
        have hKeq : (512 : ℝ) * (2 * h) = 321 / 200 := by dsimp [h]; norm_num
        have hKm : ((511 : Nat) : ℝ) = (512 : ℝ) - 1 := by norm_num
        rw [hKm]
        have hlo_eq : -1 + (2 * ((512 : ℝ) - 1) + 1) * h - h = -1 + (512 : ℝ) * (2 * h) - 2 * h := by ring
        have hhi_eq : -1 + (2 * ((512 : ℝ) - 1) + 1) * h + h = -1 + (512 : ℝ) * (2 * h) := by ring
        exact ⟨by rw [hlo_eq]; linarith, by rw [hhi_eq, hKeq]; linarith⟩
    have hx0_bd : -1 ≤ x0 - h ∧ x0 + h ≤ 121 / 200 := by
      dsimp [x0]
      have hjR : (j : ℝ) + 1 ≤ (512 : ℝ) := by exact_mod_cast (show j + 1 ≤ 512 by omega)
      have hKeq : (512 : ℝ) * (2 * h) = 321 / 200 := by dsimp [h]; norm_num
      constructor <;> nlinarith [hh_pos, (Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ))]
    have ⟨xjI, hxe, hxc⟩ : ∃ xjI : Q48, xjI.encl x0 ∧
        checkCell 7 (nnRat 21 4) (nnRat 165195 100000) (nnRat 211416 62500) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 11013 25000) (nnRat 8809 15625) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (qRat (-33141) 1000000) (qRat (8553) 50000) (qRat (75553) 500000) (qRat (17106) 50000) (qRat (226659) 500000) (qRat (321) 204800) (qRat (12880125) 83886080000) xjI = true := by
      have hstep : (qRat (642) 204800).encl (2 * h) := by convert qRat_sound 642 (by decide : 0 < 204800) using 1; try (dsimp [h]; norm_num)
      set c := j / 128
      set r := j % 128
      have hc_lt : c < 4 := by omega
      have hr_lt : r < 128 := Nat.mod_lt _ (by decide)
      have hj_eq : j = c * 128 + r := by omega
      have hdis : False ∨ c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
      rcases hdis with hfalse | hc0 | hc1 | hc2 | hc3
      · exact hfalse.elim
      · have hxstart : (qRat (-204479) 204800).encl (-1 + (2 * (0 : ℝ) + 1) * h) := by
          convert qRat_sound (-204479) (by decide : 0 < 204800) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_7_c0 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc0]; push_cast; ring
      · have hxstart : (qRat (-122303) 204800).encl (-1 + (2 * (128 : ℝ) + 1) * h) := by
          convert qRat_sound (-122303) (by decide : 0 < 204800) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_7_c1 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc1]; push_cast; ring
      · have hxstart : (qRat (-40127) 204800).encl (-1 + (2 * (256 : ℝ) + 1) * h) := by
          convert qRat_sound (-40127) (by decide : 0 < 204800) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_7_c2 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc2]; push_cast; ring
      · have hxstart : (qRat (42049) 204800).encl (-1 + (2 * (384 : ℝ) + 1) * h) := by
          convert qRat_sound (42049) (by decide : 0 < 204800) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_7_c3 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc3]; push_cast; ring
    exact checkCell_sound (n := 7) (M2 := (125 : ℝ)) (h := h) (x0 := x0)
      (by decide) (by decide) hh_pos.le (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (by convert nnRat_sound 21 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 165195 (by decide : 0 < 100000) using 1; try norm_num)
      (by convert nnRat_sound 211416 (by decide : 0 < 62500) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 11013 (by decide : 0 < 25000) using 1; try norm_num)
      (by convert nnRat_sound 8809 (by decide : 0 < 15625) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 1) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 1) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 1) using 1; try norm_num)
      (by convert qRat_sound (-33141) (by decide : 0 < 1000000) using 1; try norm_num)
      (by convert qRat_sound (8553) (by decide : 0 < 50000) using 1; try norm_num)
      (by convert qRat_sound (75553) (by decide : 0 < 500000) using 1; try norm_num)
      (by convert qRat_sound (17106) (by decide : 0 < 50000) using 1; try norm_num)
      (by convert qRat_sound (226659) (by decide : 0 < 500000) using 1; try norm_num)
      (by convert qRat_sound 321 (by decide : 0 < 204800) using 1; try (dsimp [h]; norm_num))
      (by convert qRat_sound (12880125) (by decide : 0 < 83886080000) using 1; try (dsimp [h]; norm_num))
      hxe hx0_bd.1 hx0_bd.2 hxc hxj
  · simp only [normalizedJ_eq_rad, reference_radical_rec]
    norm_num [referencePairRec]

private theorem grid_11_c0 :
    checkRange 11 (nnRat 33 4) (nnRat 0 4) (nnRat 24744 12500) (nnRat 24076764 4000000) (nnRat 0 4) (nnRat 0 4) (nnRat 0 1) (nnRat 1031 3125) (nnRat 668799 1000000) (nnRat 0 1) (nnRat 0 1) (qRat (-24757) 1000000) (qRat (60151) 500000) (qRat (6619) 62500) (qRat (120302) 500000) (qRat (19857) 62500) (qRat (321) 204800) (qRat (70067880) 83886080000) (qRat (642) 204800) (qRat (-204479) 204800) 128 = true := by
  decide +kernel

private theorem grid_11_c1 :
    checkRange 11 (nnRat 33 4) (nnRat 0 4) (nnRat 24744 12500) (nnRat 24076764 4000000) (nnRat 0 4) (nnRat 0 4) (nnRat 0 1) (nnRat 1031 3125) (nnRat 668799 1000000) (nnRat 0 1) (nnRat 0 1) (qRat (-24757) 1000000) (qRat (60151) 500000) (qRat (6619) 62500) (qRat (120302) 500000) (qRat (19857) 62500) (qRat (321) 204800) (qRat (70067880) 83886080000) (qRat (642) 204800) (qRat (-122303) 204800) 128 = true := by
  decide +kernel

private theorem grid_11_c2 :
    checkRange 11 (nnRat 33 4) (nnRat 0 4) (nnRat 24744 12500) (nnRat 24076764 4000000) (nnRat 0 4) (nnRat 0 4) (nnRat 0 1) (nnRat 1031 3125) (nnRat 668799 1000000) (nnRat 0 1) (nnRat 0 1) (qRat (-24757) 1000000) (qRat (60151) 500000) (qRat (6619) 62500) (qRat (120302) 500000) (qRat (19857) 62500) (qRat (321) 204800) (qRat (70067880) 83886080000) (qRat (642) 204800) (qRat (-40127) 204800) 128 = true := by
  decide +kernel

private theorem grid_11_c3 :
    checkRange 11 (nnRat 33 4) (nnRat 0 4) (nnRat 24744 12500) (nnRat 24076764 4000000) (nnRat 0 4) (nnRat 0 4) (nnRat 0 1) (nnRat 1031 3125) (nnRat 668799 1000000) (nnRat 0 1) (nnRat 0 1) (qRat (-24757) 1000000) (qRat (60151) 500000) (qRat (6619) 62500) (qRat (120302) 500000) (qRat (19857) 62500) (qRat (321) 204800) (qRat (70067880) 83886080000) (qRat (642) 204800) (qRat (42049) 204800) 128 = true := by
  decide +kernel

theorem lp_11 {X : Points 8} (hX : Configuration X) (hcap : MaxLe X (121 / 200))
    (ha5 : normalizedJ 5 + 5/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 5))
    (ha8 : normalizedJ 8 + 22/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 8))
    (ha12 : normalizedJ 12 + 38/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 12))
    (ha17 : normalizedJ 17 + 70/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 17))
    (ha24 : normalizedJ 24 + 65/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 24)) :
    normalizedJ 11 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 11) := by
  apply anchor_step hX hcap (w0 := (0 / 1 : ℝ)) (w1 := (1031 / 3125 : ℝ))
    (w2 := (668799 / 1000000 : ℝ)) (w3 := (0 / 1 : ℝ)) (w4 := (0 / 1 : ℝ))
    (c0 := (-24757 / 1000000 : ℝ)) (c2 := (60151 / 500000 : ℝ)) (c3 := (6619 / 62500 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ha5 ha8 ha12 ha17 ha24 ?_
  · intro x hx1 hx2
    set h : ℝ := 321 / (204800 : ℝ)
    have hh_pos : 0 < h := by dsimp [h]; norm_num
    have h2h : (0 : ℝ) < 2 * h := by linarith
    set t := (x + 1) / (2 * h)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) h2h.le
    set j := min (Nat.floor t) (511)
    have hj_lt : j < 512 := lt_of_le_of_lt (min_le_right _ _) (by decide)
    set x0 : ℝ := -1 + (2 * (j : ℝ) + 1) * h
    have hxj : x ∈ Set.Icc (x0 - h) (x0 + h) := by
      dsimp [x0]
      by_cases hfl : Nat.floor t ≤ 511
      · have hj_eq : j = Nat.floor t := min_eq_left hfl
        rw [hj_eq]
        have ha : (Nat.floor t : ℝ) * (2 * h) ≤ x + 1 := (le_div_iff₀ h2h).mp (Nat.floor_le ht0)
        have hb : x + 1 ≤ ((Nat.floor t : ℝ) + 1) * (2 * h) := (div_le_iff₀ h2h).mp (Nat.lt_floor_add_one t).le
        constructor <;> linarith
      · have hj_eq : j = 511 := min_eq_right (Nat.le_of_not_le hfl)
        rw [hj_eq]
        have hfKN : 512 ≤ Nat.floor t := by omega
        have hfK : (512 : ℝ) ≤ t := (Nat.cast_le.mpr hfKN).trans (Nat.floor_le ht0)
        have ha : (512 : ℝ) * (2 * h) ≤ x + 1 := (le_div_iff₀ h2h).mp hfK
        have hKeq : (512 : ℝ) * (2 * h) = 321 / 200 := by dsimp [h]; norm_num
        have hKm : ((511 : Nat) : ℝ) = (512 : ℝ) - 1 := by norm_num
        rw [hKm]
        have hlo_eq : -1 + (2 * ((512 : ℝ) - 1) + 1) * h - h = -1 + (512 : ℝ) * (2 * h) - 2 * h := by ring
        have hhi_eq : -1 + (2 * ((512 : ℝ) - 1) + 1) * h + h = -1 + (512 : ℝ) * (2 * h) := by ring
        exact ⟨by rw [hlo_eq]; linarith, by rw [hhi_eq, hKeq]; linarith⟩
    have hx0_bd : -1 ≤ x0 - h ∧ x0 + h ≤ 121 / 200 := by
      dsimp [x0]
      have hjR : (j : ℝ) + 1 ≤ (512 : ℝ) := by exact_mod_cast (show j + 1 ≤ 512 by omega)
      have hKeq : (512 : ℝ) * (2 * h) = 321 / 200 := by dsimp [h]; norm_num
      constructor <;> nlinarith [hh_pos, (Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ))]
    have ⟨xjI, hxe, hxc⟩ : ∃ xjI : Q48, xjI.encl x0 ∧
        checkCell 11 (nnRat 33 4) (nnRat 0 4) (nnRat 24744 12500) (nnRat 24076764 4000000) (nnRat 0 4) (nnRat 0 4) (nnRat 0 1) (nnRat 1031 3125) (nnRat 668799 1000000) (nnRat 0 1) (nnRat 0 1) (qRat (-24757) 1000000) (qRat (60151) 500000) (qRat (6619) 62500) (qRat (120302) 500000) (qRat (19857) 62500) (qRat (321) 204800) (qRat (70067880) 83886080000) xjI = true := by
      have hstep : (qRat (642) 204800).encl (2 * h) := by convert qRat_sound 642 (by decide : 0 < 204800) using 1; try (dsimp [h]; norm_num)
      set c := j / 128
      set r := j % 128
      have hc_lt : c < 4 := by omega
      have hr_lt : r < 128 := Nat.mod_lt _ (by decide)
      have hj_eq : j = c * 128 + r := by omega
      have hdis : False ∨ c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
      rcases hdis with hfalse | hc0 | hc1 | hc2 | hc3
      · exact hfalse.elim
      · have hxstart : (qRat (-204479) 204800).encl (-1 + (2 * (0 : ℝ) + 1) * h) := by
          convert qRat_sound (-204479) (by decide : 0 < 204800) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_11_c0 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc0]; push_cast; ring
      · have hxstart : (qRat (-122303) 204800).encl (-1 + (2 * (128 : ℝ) + 1) * h) := by
          convert qRat_sound (-122303) (by decide : 0 < 204800) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_11_c1 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc1]; push_cast; ring
      · have hxstart : (qRat (-40127) 204800).encl (-1 + (2 * (256 : ℝ) + 1) * h) := by
          convert qRat_sound (-40127) (by decide : 0 < 204800) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_11_c2 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc2]; push_cast; ring
      · have hxstart : (qRat (42049) 204800).encl (-1 + (2 * (384 : ℝ) + 1) * h) := by
          convert qRat_sound (42049) (by decide : 0 < 204800) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_11_c3 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc3]; push_cast; ring
    exact checkCell_sound (n := 11) (M2 := (680 : ℝ)) (h := h) (x0 := x0)
      (by decide) (by decide) hh_pos.le (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (by convert nnRat_sound 33 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 24744 (by decide : 0 < 12500) using 1; try norm_num)
      (by convert nnRat_sound 24076764 (by decide : 0 < 4000000) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 1) using 1; try norm_num)
      (by convert nnRat_sound 1031 (by decide : 0 < 3125) using 1; try norm_num)
      (by convert nnRat_sound 668799 (by decide : 0 < 1000000) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 1) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 1) using 1; try norm_num)
      (by convert qRat_sound (-24757) (by decide : 0 < 1000000) using 1; try norm_num)
      (by convert qRat_sound (60151) (by decide : 0 < 500000) using 1; try norm_num)
      (by convert qRat_sound (6619) (by decide : 0 < 62500) using 1; try norm_num)
      (by convert qRat_sound (120302) (by decide : 0 < 500000) using 1; try norm_num)
      (by convert qRat_sound (19857) (by decide : 0 < 62500) using 1; try norm_num)
      (by convert qRat_sound 321 (by decide : 0 < 204800) using 1; try (dsimp [h]; norm_num))
      (by convert qRat_sound (70067880) (by decide : 0 < 83886080000) using 1; try (dsimp [h]; norm_num))
      hxe hx0_bd.1 hx0_bd.2 hxc hxj
  · simp only [normalizedJ_eq_rad, reference_radical_rec]
    norm_num [referencePairRec]

private theorem grid_16_c0 :
    checkRange 16 (nnRat 48 4) (nnRat 0 4) (nnRat 0 4) (nnRat 4951836 2000000) (nnRat 36750039 4000000) (nnRat 0 4) (nnRat 0 1) (nnRat 0 1) (nnRat 137551 500000) (nnRat 720589 1000000) (nnRat 0 1) (qRat (-342) 15625) (qRat (87331) 1000000) (qRat (74173) 1000000) (qRat (174662) 1000000) (qRat (222519) 1000000) (qRat (321) 409600) (qRat (383621643) 335544320000) (qRat (642) 409600) (qRat (-409279) 409600) 128 = true := by
  decide +kernel

private theorem grid_16_c1 :
    checkRange 16 (nnRat 48 4) (nnRat 0 4) (nnRat 0 4) (nnRat 4951836 2000000) (nnRat 36750039 4000000) (nnRat 0 4) (nnRat 0 1) (nnRat 0 1) (nnRat 137551 500000) (nnRat 720589 1000000) (nnRat 0 1) (qRat (-342) 15625) (qRat (87331) 1000000) (qRat (74173) 1000000) (qRat (174662) 1000000) (qRat (222519) 1000000) (qRat (321) 409600) (qRat (383621643) 335544320000) (qRat (642) 409600) (qRat (-327103) 409600) 128 = true := by
  decide +kernel

private theorem grid_16_c2 :
    checkRange 16 (nnRat 48 4) (nnRat 0 4) (nnRat 0 4) (nnRat 4951836 2000000) (nnRat 36750039 4000000) (nnRat 0 4) (nnRat 0 1) (nnRat 0 1) (nnRat 137551 500000) (nnRat 720589 1000000) (nnRat 0 1) (qRat (-342) 15625) (qRat (87331) 1000000) (qRat (74173) 1000000) (qRat (174662) 1000000) (qRat (222519) 1000000) (qRat (321) 409600) (qRat (383621643) 335544320000) (qRat (642) 409600) (qRat (-244927) 409600) 128 = true := by
  decide +kernel

private theorem grid_16_c3 :
    checkRange 16 (nnRat 48 4) (nnRat 0 4) (nnRat 0 4) (nnRat 4951836 2000000) (nnRat 36750039 4000000) (nnRat 0 4) (nnRat 0 1) (nnRat 0 1) (nnRat 137551 500000) (nnRat 720589 1000000) (nnRat 0 1) (qRat (-342) 15625) (qRat (87331) 1000000) (qRat (74173) 1000000) (qRat (174662) 1000000) (qRat (222519) 1000000) (qRat (321) 409600) (qRat (383621643) 335544320000) (qRat (642) 409600) (qRat (-162751) 409600) 128 = true := by
  decide +kernel

private theorem grid_16_c4 :
    checkRange 16 (nnRat 48 4) (nnRat 0 4) (nnRat 0 4) (nnRat 4951836 2000000) (nnRat 36750039 4000000) (nnRat 0 4) (nnRat 0 1) (nnRat 0 1) (nnRat 137551 500000) (nnRat 720589 1000000) (nnRat 0 1) (qRat (-342) 15625) (qRat (87331) 1000000) (qRat (74173) 1000000) (qRat (174662) 1000000) (qRat (222519) 1000000) (qRat (321) 409600) (qRat (383621643) 335544320000) (qRat (642) 409600) (qRat (-80575) 409600) 128 = true := by
  decide +kernel

private theorem grid_16_c5 :
    checkRange 16 (nnRat 48 4) (nnRat 0 4) (nnRat 0 4) (nnRat 4951836 2000000) (nnRat 36750039 4000000) (nnRat 0 4) (nnRat 0 1) (nnRat 0 1) (nnRat 137551 500000) (nnRat 720589 1000000) (nnRat 0 1) (qRat (-342) 15625) (qRat (87331) 1000000) (qRat (74173) 1000000) (qRat (174662) 1000000) (qRat (222519) 1000000) (qRat (321) 409600) (qRat (383621643) 335544320000) (qRat (642) 409600) (qRat (1601) 409600) 128 = true := by
  decide +kernel

private theorem grid_16_c6 :
    checkRange 16 (nnRat 48 4) (nnRat 0 4) (nnRat 0 4) (nnRat 4951836 2000000) (nnRat 36750039 4000000) (nnRat 0 4) (nnRat 0 1) (nnRat 0 1) (nnRat 137551 500000) (nnRat 720589 1000000) (nnRat 0 1) (qRat (-342) 15625) (qRat (87331) 1000000) (qRat (74173) 1000000) (qRat (174662) 1000000) (qRat (222519) 1000000) (qRat (321) 409600) (qRat (383621643) 335544320000) (qRat (642) 409600) (qRat (83777) 409600) 128 = true := by
  decide +kernel

private theorem grid_16_c7 :
    checkRange 16 (nnRat 48 4) (nnRat 0 4) (nnRat 0 4) (nnRat 4951836 2000000) (nnRat 36750039 4000000) (nnRat 0 4) (nnRat 0 1) (nnRat 0 1) (nnRat 137551 500000) (nnRat 720589 1000000) (nnRat 0 1) (qRat (-342) 15625) (qRat (87331) 1000000) (qRat (74173) 1000000) (qRat (174662) 1000000) (qRat (222519) 1000000) (qRat (321) 409600) (qRat (383621643) 335544320000) (qRat (642) 409600) (qRat (165953) 409600) 128 = true := by
  decide +kernel

theorem lp_16 {X : Points 8} (hX : Configuration X) (hcap : MaxLe X (121 / 200))
    (ha5 : normalizedJ 5 + 5/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 5))
    (ha8 : normalizedJ 8 + 22/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 8))
    (ha12 : normalizedJ 12 + 38/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 12))
    (ha17 : normalizedJ 17 + 70/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 17))
    (ha24 : normalizedJ 24 + 65/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 24)) :
    normalizedJ 16 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 16) := by
  apply anchor_step hX hcap (w0 := (0 / 1 : ℝ)) (w1 := (0 / 1 : ℝ))
    (w2 := (137551 / 500000 : ℝ)) (w3 := (720589 / 1000000 : ℝ)) (w4 := (0 / 1 : ℝ))
    (c0 := (-342 / 15625 : ℝ)) (c2 := (87331 / 1000000 : ℝ)) (c3 := (74173 / 1000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ha5 ha8 ha12 ha17 ha24 ?_
  · intro x hx1 hx2
    set h : ℝ := 321 / (409600 : ℝ)
    have hh_pos : 0 < h := by dsimp [h]; norm_num
    have h2h : (0 : ℝ) < 2 * h := by linarith
    set t := (x + 1) / (2 * h)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) h2h.le
    set j := min (Nat.floor t) (1023)
    have hj_lt : j < 1024 := lt_of_le_of_lt (min_le_right _ _) (by decide)
    set x0 : ℝ := -1 + (2 * (j : ℝ) + 1) * h
    have hxj : x ∈ Set.Icc (x0 - h) (x0 + h) := by
      dsimp [x0]
      by_cases hfl : Nat.floor t ≤ 1023
      · have hj_eq : j = Nat.floor t := min_eq_left hfl
        rw [hj_eq]
        have ha : (Nat.floor t : ℝ) * (2 * h) ≤ x + 1 := (le_div_iff₀ h2h).mp (Nat.floor_le ht0)
        have hb : x + 1 ≤ ((Nat.floor t : ℝ) + 1) * (2 * h) := (div_le_iff₀ h2h).mp (Nat.lt_floor_add_one t).le
        constructor <;> linarith
      · have hj_eq : j = 1023 := min_eq_right (Nat.le_of_not_le hfl)
        rw [hj_eq]
        have hfKN : 1024 ≤ Nat.floor t := by omega
        have hfK : (1024 : ℝ) ≤ t := (Nat.cast_le.mpr hfKN).trans (Nat.floor_le ht0)
        have ha : (1024 : ℝ) * (2 * h) ≤ x + 1 := (le_div_iff₀ h2h).mp hfK
        have hKeq : (1024 : ℝ) * (2 * h) = 321 / 200 := by dsimp [h]; norm_num
        have hKm : ((1023 : Nat) : ℝ) = (1024 : ℝ) - 1 := by norm_num
        rw [hKm]
        have hlo_eq : -1 + (2 * ((1024 : ℝ) - 1) + 1) * h - h = -1 + (1024 : ℝ) * (2 * h) - 2 * h := by ring
        have hhi_eq : -1 + (2 * ((1024 : ℝ) - 1) + 1) * h + h = -1 + (1024 : ℝ) * (2 * h) := by ring
        exact ⟨by rw [hlo_eq]; linarith, by rw [hhi_eq, hKeq]; linarith⟩
    have hx0_bd : -1 ≤ x0 - h ∧ x0 + h ≤ 121 / 200 := by
      dsimp [x0]
      have hjR : (j : ℝ) + 1 ≤ (1024 : ℝ) := by exact_mod_cast (show j + 1 ≤ 1024 by omega)
      have hKeq : (1024 : ℝ) * (2 * h) = 321 / 200 := by dsimp [h]; norm_num
      constructor <;> nlinarith [hh_pos, (Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ))]
    have ⟨xjI, hxe, hxc⟩ : ∃ xjI : Q48, xjI.encl x0 ∧
        checkCell 16 (nnRat 48 4) (nnRat 0 4) (nnRat 0 4) (nnRat 4951836 2000000) (nnRat 36750039 4000000) (nnRat 0 4) (nnRat 0 1) (nnRat 0 1) (nnRat 137551 500000) (nnRat 720589 1000000) (nnRat 0 1) (qRat (-342) 15625) (qRat (87331) 1000000) (qRat (74173) 1000000) (qRat (174662) 1000000) (qRat (222519) 1000000) (qRat (321) 409600) (qRat (383621643) 335544320000) xjI = true := by
      have hstep : (qRat (642) 409600).encl (2 * h) := by convert qRat_sound 642 (by decide : 0 < 409600) using 1; try (dsimp [h]; norm_num)
      set c := j / 128
      set r := j % 128
      have hc_lt : c < 8 := by omega
      have hr_lt : r < 128 := Nat.mod_lt _ (by decide)
      have hj_eq : j = c * 128 + r := by omega
      have hdis : False ∨ c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
      rcases hdis with hfalse | hc0 | hc1 | hc2 | hc3 | hc4 | hc5 | hc6 | hc7
      · exact hfalse.elim
      · have hxstart : (qRat (-409279) 409600).encl (-1 + (2 * (0 : ℝ) + 1) * h) := by
          convert qRat_sound (-409279) (by decide : 0 < 409600) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_16_c0 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc0]; push_cast; ring
      · have hxstart : (qRat (-327103) 409600).encl (-1 + (2 * (128 : ℝ) + 1) * h) := by
          convert qRat_sound (-327103) (by decide : 0 < 409600) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_16_c1 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc1]; push_cast; ring
      · have hxstart : (qRat (-244927) 409600).encl (-1 + (2 * (256 : ℝ) + 1) * h) := by
          convert qRat_sound (-244927) (by decide : 0 < 409600) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_16_c2 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc2]; push_cast; ring
      · have hxstart : (qRat (-162751) 409600).encl (-1 + (2 * (384 : ℝ) + 1) * h) := by
          convert qRat_sound (-162751) (by decide : 0 < 409600) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_16_c3 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc3]; push_cast; ring
      · have hxstart : (qRat (-80575) 409600).encl (-1 + (2 * (512 : ℝ) + 1) * h) := by
          convert qRat_sound (-80575) (by decide : 0 < 409600) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_16_c4 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc4]; push_cast; ring
      · have hxstart : (qRat (1601) 409600).encl (-1 + (2 * (640 : ℝ) + 1) * h) := by
          convert qRat_sound (1601) (by decide : 0 < 409600) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_16_c5 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc5]; push_cast; ring
      · have hxstart : (qRat (83777) 409600).encl (-1 + (2 * (768 : ℝ) + 1) * h) := by
          convert qRat_sound (83777) (by decide : 0 < 409600) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_16_c6 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc6]; push_cast; ring
      · have hxstart : (qRat (165953) 409600).encl (-1 + (2 * (896 : ℝ) + 1) * h) := by
          convert qRat_sound (165953) (by decide : 0 < 409600) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_16_c7 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc7]; push_cast; ring
    exact checkCell_sound (n := 16) (M2 := (3723 : ℝ)) (h := h) (x0 := x0)
      (by decide) (by decide) hh_pos.le (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (by convert nnRat_sound 48 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 4951836 (by decide : 0 < 2000000) using 1; try norm_num)
      (by convert nnRat_sound 36750039 (by decide : 0 < 4000000) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 1) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 1) using 1; try norm_num)
      (by convert nnRat_sound 137551 (by decide : 0 < 500000) using 1; try norm_num)
      (by convert nnRat_sound 720589 (by decide : 0 < 1000000) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 1) using 1; try norm_num)
      (by convert qRat_sound (-342) (by decide : 0 < 15625) using 1; try norm_num)
      (by convert qRat_sound (87331) (by decide : 0 < 1000000) using 1; try norm_num)
      (by convert qRat_sound (74173) (by decide : 0 < 1000000) using 1; try norm_num)
      (by convert qRat_sound (174662) (by decide : 0 < 1000000) using 1; try norm_num)
      (by convert qRat_sound (222519) (by decide : 0 < 1000000) using 1; try norm_num)
      (by convert qRat_sound 321 (by decide : 0 < 409600) using 1; try (dsimp [h]; norm_num))
      (by convert qRat_sound (383621643) (by decide : 0 < 335544320000) using 1; try (dsimp [h]; norm_num))
      hxe hx0_bd.1 hx0_bd.2 hxc hxj
  · simp only [normalizedJ_eq_rad, reference_radical_rec]
    norm_num [referencePairRec]

private theorem grid_22_c0 :
    checkRange 22 (nnRat 66 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 21240939 4000000) (nnRat 41468904 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 416489 1000000) (nnRat 575957 1000000) (qRat (-32199) 1000000) (qRat (499) 4000) (qRat (9869) 100000) (qRat (998) 4000) (qRat (29607) 100000) (qRat (321) 819200) (qRat (2288540610) 1342177280000) (qRat (642) 819200) (qRat (-818879) 819200) 128 = true := by
  decide +kernel

private theorem grid_22_c1 :
    checkRange 22 (nnRat 66 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 21240939 4000000) (nnRat 41468904 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 416489 1000000) (nnRat 575957 1000000) (qRat (-32199) 1000000) (qRat (499) 4000) (qRat (9869) 100000) (qRat (998) 4000) (qRat (29607) 100000) (qRat (321) 819200) (qRat (2288540610) 1342177280000) (qRat (642) 819200) (qRat (-736703) 819200) 128 = true := by
  decide +kernel

private theorem grid_22_c2 :
    checkRange 22 (nnRat 66 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 21240939 4000000) (nnRat 41468904 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 416489 1000000) (nnRat 575957 1000000) (qRat (-32199) 1000000) (qRat (499) 4000) (qRat (9869) 100000) (qRat (998) 4000) (qRat (29607) 100000) (qRat (321) 819200) (qRat (2288540610) 1342177280000) (qRat (642) 819200) (qRat (-654527) 819200) 128 = true := by
  decide +kernel

private theorem grid_22_c3 :
    checkRange 22 (nnRat 66 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 21240939 4000000) (nnRat 41468904 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 416489 1000000) (nnRat 575957 1000000) (qRat (-32199) 1000000) (qRat (499) 4000) (qRat (9869) 100000) (qRat (998) 4000) (qRat (29607) 100000) (qRat (321) 819200) (qRat (2288540610) 1342177280000) (qRat (642) 819200) (qRat (-572351) 819200) 128 = true := by
  decide +kernel

private theorem grid_22_c4 :
    checkRange 22 (nnRat 66 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 21240939 4000000) (nnRat 41468904 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 416489 1000000) (nnRat 575957 1000000) (qRat (-32199) 1000000) (qRat (499) 4000) (qRat (9869) 100000) (qRat (998) 4000) (qRat (29607) 100000) (qRat (321) 819200) (qRat (2288540610) 1342177280000) (qRat (642) 819200) (qRat (-490175) 819200) 128 = true := by
  decide +kernel

private theorem grid_22_c5 :
    checkRange 22 (nnRat 66 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 21240939 4000000) (nnRat 41468904 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 416489 1000000) (nnRat 575957 1000000) (qRat (-32199) 1000000) (qRat (499) 4000) (qRat (9869) 100000) (qRat (998) 4000) (qRat (29607) 100000) (qRat (321) 819200) (qRat (2288540610) 1342177280000) (qRat (642) 819200) (qRat (-407999) 819200) 128 = true := by
  decide +kernel

private theorem grid_22_c6 :
    checkRange 22 (nnRat 66 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 21240939 4000000) (nnRat 41468904 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 416489 1000000) (nnRat 575957 1000000) (qRat (-32199) 1000000) (qRat (499) 4000) (qRat (9869) 100000) (qRat (998) 4000) (qRat (29607) 100000) (qRat (321) 819200) (qRat (2288540610) 1342177280000) (qRat (642) 819200) (qRat (-325823) 819200) 128 = true := by
  decide +kernel

private theorem grid_22_c7 :
    checkRange 22 (nnRat 66 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 21240939 4000000) (nnRat 41468904 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 416489 1000000) (nnRat 575957 1000000) (qRat (-32199) 1000000) (qRat (499) 4000) (qRat (9869) 100000) (qRat (998) 4000) (qRat (29607) 100000) (qRat (321) 819200) (qRat (2288540610) 1342177280000) (qRat (642) 819200) (qRat (-243647) 819200) 128 = true := by
  decide +kernel

private theorem grid_22_c8 :
    checkRange 22 (nnRat 66 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 21240939 4000000) (nnRat 41468904 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 416489 1000000) (nnRat 575957 1000000) (qRat (-32199) 1000000) (qRat (499) 4000) (qRat (9869) 100000) (qRat (998) 4000) (qRat (29607) 100000) (qRat (321) 819200) (qRat (2288540610) 1342177280000) (qRat (642) 819200) (qRat (-161471) 819200) 128 = true := by
  decide +kernel

private theorem grid_22_c9 :
    checkRange 22 (nnRat 66 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 21240939 4000000) (nnRat 41468904 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 416489 1000000) (nnRat 575957 1000000) (qRat (-32199) 1000000) (qRat (499) 4000) (qRat (9869) 100000) (qRat (998) 4000) (qRat (29607) 100000) (qRat (321) 819200) (qRat (2288540610) 1342177280000) (qRat (642) 819200) (qRat (-79295) 819200) 128 = true := by
  decide +kernel

private theorem grid_22_c10 :
    checkRange 22 (nnRat 66 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 21240939 4000000) (nnRat 41468904 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 416489 1000000) (nnRat 575957 1000000) (qRat (-32199) 1000000) (qRat (499) 4000) (qRat (9869) 100000) (qRat (998) 4000) (qRat (29607) 100000) (qRat (321) 819200) (qRat (2288540610) 1342177280000) (qRat (642) 819200) (qRat (2881) 819200) 128 = true := by
  decide +kernel

private theorem grid_22_c11 :
    checkRange 22 (nnRat 66 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 21240939 4000000) (nnRat 41468904 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 416489 1000000) (nnRat 575957 1000000) (qRat (-32199) 1000000) (qRat (499) 4000) (qRat (9869) 100000) (qRat (998) 4000) (qRat (29607) 100000) (qRat (321) 819200) (qRat (2288540610) 1342177280000) (qRat (642) 819200) (qRat (85057) 819200) 128 = true := by
  decide +kernel

private theorem grid_22_c12 :
    checkRange 22 (nnRat 66 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 21240939 4000000) (nnRat 41468904 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 416489 1000000) (nnRat 575957 1000000) (qRat (-32199) 1000000) (qRat (499) 4000) (qRat (9869) 100000) (qRat (998) 4000) (qRat (29607) 100000) (qRat (321) 819200) (qRat (2288540610) 1342177280000) (qRat (642) 819200) (qRat (167233) 819200) 128 = true := by
  decide +kernel

private theorem grid_22_c13 :
    checkRange 22 (nnRat 66 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 21240939 4000000) (nnRat 41468904 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 416489 1000000) (nnRat 575957 1000000) (qRat (-32199) 1000000) (qRat (499) 4000) (qRat (9869) 100000) (qRat (998) 4000) (qRat (29607) 100000) (qRat (321) 819200) (qRat (2288540610) 1342177280000) (qRat (642) 819200) (qRat (249409) 819200) 128 = true := by
  decide +kernel

private theorem grid_22_c14 :
    checkRange 22 (nnRat 66 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 21240939 4000000) (nnRat 41468904 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 416489 1000000) (nnRat 575957 1000000) (qRat (-32199) 1000000) (qRat (499) 4000) (qRat (9869) 100000) (qRat (998) 4000) (qRat (29607) 100000) (qRat (321) 819200) (qRat (2288540610) 1342177280000) (qRat (642) 819200) (qRat (331585) 819200) 128 = true := by
  decide +kernel

private theorem grid_22_c15 :
    checkRange 22 (nnRat 66 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 21240939 4000000) (nnRat 41468904 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 416489 1000000) (nnRat 575957 1000000) (qRat (-32199) 1000000) (qRat (499) 4000) (qRat (9869) 100000) (qRat (998) 4000) (qRat (29607) 100000) (qRat (321) 819200) (qRat (2288540610) 1342177280000) (qRat (642) 819200) (qRat (413761) 819200) 128 = true := by
  decide +kernel

theorem lp_22 {X : Points 8} (hX : Configuration X) (hcap : MaxLe X (121 / 200))
    (ha5 : normalizedJ 5 + 5/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 5))
    (ha8 : normalizedJ 8 + 22/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 8))
    (ha12 : normalizedJ 12 + 38/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 12))
    (ha17 : normalizedJ 17 + 70/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 17))
    (ha24 : normalizedJ 24 + 65/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 24)) :
    normalizedJ 22 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 22) := by
  apply anchor_step hX hcap (w0 := (0 / 1 : ℝ)) (w1 := (0 / 1 : ℝ))
    (w2 := (0 / 1 : ℝ)) (w3 := (416489 / 1000000 : ℝ)) (w4 := (575957 / 1000000 : ℝ))
    (c0 := (-32199 / 1000000 : ℝ)) (c2 := (499 / 4000 : ℝ)) (c3 := (9869 / 100000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ha5 ha8 ha12 ha17 ha24 ?_
  · intro x hx1 hx2
    set h : ℝ := 321 / (819200 : ℝ)
    have hh_pos : 0 < h := by dsimp [h]; norm_num
    have h2h : (0 : ℝ) < 2 * h := by linarith
    set t := (x + 1) / (2 * h)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) h2h.le
    set j := min (Nat.floor t) (2047)
    have hj_lt : j < 2048 := lt_of_le_of_lt (min_le_right _ _) (by decide)
    set x0 : ℝ := -1 + (2 * (j : ℝ) + 1) * h
    have hxj : x ∈ Set.Icc (x0 - h) (x0 + h) := by
      dsimp [x0]
      by_cases hfl : Nat.floor t ≤ 2047
      · have hj_eq : j = Nat.floor t := min_eq_left hfl
        rw [hj_eq]
        have ha : (Nat.floor t : ℝ) * (2 * h) ≤ x + 1 := (le_div_iff₀ h2h).mp (Nat.floor_le ht0)
        have hb : x + 1 ≤ ((Nat.floor t : ℝ) + 1) * (2 * h) := (div_le_iff₀ h2h).mp (Nat.lt_floor_add_one t).le
        constructor <;> linarith
      · have hj_eq : j = 2047 := min_eq_right (Nat.le_of_not_le hfl)
        rw [hj_eq]
        have hfKN : 2048 ≤ Nat.floor t := by omega
        have hfK : (2048 : ℝ) ≤ t := (Nat.cast_le.mpr hfKN).trans (Nat.floor_le ht0)
        have ha : (2048 : ℝ) * (2 * h) ≤ x + 1 := (le_div_iff₀ h2h).mp hfK
        have hKeq : (2048 : ℝ) * (2 * h) = 321 / 200 := by dsimp [h]; norm_num
        have hKm : ((2047 : Nat) : ℝ) = (2048 : ℝ) - 1 := by norm_num
        rw [hKm]
        have hlo_eq : -1 + (2 * ((2048 : ℝ) - 1) + 1) * h - h = -1 + (2048 : ℝ) * (2 * h) - 2 * h := by ring
        have hhi_eq : -1 + (2 * ((2048 : ℝ) - 1) + 1) * h + h = -1 + (2048 : ℝ) * (2 * h) := by ring
        exact ⟨by rw [hlo_eq]; linarith, by rw [hhi_eq, hKeq]; linarith⟩
    have hx0_bd : -1 ≤ x0 - h ∧ x0 + h ≤ 121 / 200 := by
      dsimp [x0]
      have hjR : (j : ℝ) + 1 ≤ (2048 : ℝ) := by exact_mod_cast (show j + 1 ≤ 2048 by omega)
      have hKeq : (2048 : ℝ) * (2 * h) = 321 / 200 := by dsimp [h]; norm_num
      constructor <;> nlinarith [hh_pos, (Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ))]
    have ⟨xjI, hxe, hxc⟩ : ∃ xjI : Q48, xjI.encl x0 ∧
        checkCell 22 (nnRat 66 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 21240939 4000000) (nnRat 41468904 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 416489 1000000) (nnRat 575957 1000000) (qRat (-32199) 1000000) (qRat (499) 4000) (qRat (9869) 100000) (qRat (998) 4000) (qRat (29607) 100000) (qRat (321) 819200) (qRat (2288540610) 1342177280000) xjI = true := by
      have hstep : (qRat (642) 819200).encl (2 * h) := by convert qRat_sound 642 (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
      set c := j / 128
      set r := j % 128
      have hc_lt : c < 16 := by omega
      have hr_lt : r < 128 := Nat.mod_lt _ (by decide)
      have hj_eq : j = c * 128 + r := by omega
      have hdis : False ∨ c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 := by omega
      rcases hdis with hfalse | hc0 | hc1 | hc2 | hc3 | hc4 | hc5 | hc6 | hc7 | hc8 | hc9 | hc10 | hc11 | hc12 | hc13 | hc14 | hc15
      · exact hfalse.elim
      · have hxstart : (qRat (-818879) 819200).encl (-1 + (2 * (0 : ℝ) + 1) * h) := by
          convert qRat_sound (-818879) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_22_c0 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc0]; push_cast; ring
      · have hxstart : (qRat (-736703) 819200).encl (-1 + (2 * (128 : ℝ) + 1) * h) := by
          convert qRat_sound (-736703) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_22_c1 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc1]; push_cast; ring
      · have hxstart : (qRat (-654527) 819200).encl (-1 + (2 * (256 : ℝ) + 1) * h) := by
          convert qRat_sound (-654527) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_22_c2 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc2]; push_cast; ring
      · have hxstart : (qRat (-572351) 819200).encl (-1 + (2 * (384 : ℝ) + 1) * h) := by
          convert qRat_sound (-572351) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_22_c3 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc3]; push_cast; ring
      · have hxstart : (qRat (-490175) 819200).encl (-1 + (2 * (512 : ℝ) + 1) * h) := by
          convert qRat_sound (-490175) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_22_c4 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc4]; push_cast; ring
      · have hxstart : (qRat (-407999) 819200).encl (-1 + (2 * (640 : ℝ) + 1) * h) := by
          convert qRat_sound (-407999) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_22_c5 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc5]; push_cast; ring
      · have hxstart : (qRat (-325823) 819200).encl (-1 + (2 * (768 : ℝ) + 1) * h) := by
          convert qRat_sound (-325823) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_22_c6 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc6]; push_cast; ring
      · have hxstart : (qRat (-243647) 819200).encl (-1 + (2 * (896 : ℝ) + 1) * h) := by
          convert qRat_sound (-243647) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_22_c7 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc7]; push_cast; ring
      · have hxstart : (qRat (-161471) 819200).encl (-1 + (2 * (1024 : ℝ) + 1) * h) := by
          convert qRat_sound (-161471) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_22_c8 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc8]; push_cast; ring
      · have hxstart : (qRat (-79295) 819200).encl (-1 + (2 * (1152 : ℝ) + 1) * h) := by
          convert qRat_sound (-79295) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_22_c9 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc9]; push_cast; ring
      · have hxstart : (qRat (2881) 819200).encl (-1 + (2 * (1280 : ℝ) + 1) * h) := by
          convert qRat_sound (2881) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_22_c10 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc10]; push_cast; ring
      · have hxstart : (qRat (85057) 819200).encl (-1 + (2 * (1408 : ℝ) + 1) * h) := by
          convert qRat_sound (85057) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_22_c11 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc11]; push_cast; ring
      · have hxstart : (qRat (167233) 819200).encl (-1 + (2 * (1536 : ℝ) + 1) * h) := by
          convert qRat_sound (167233) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_22_c12 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc12]; push_cast; ring
      · have hxstart : (qRat (249409) 819200).encl (-1 + (2 * (1664 : ℝ) + 1) * h) := by
          convert qRat_sound (249409) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_22_c13 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc13]; push_cast; ring
      · have hxstart : (qRat (331585) 819200).encl (-1 + (2 * (1792 : ℝ) + 1) * h) := by
          convert qRat_sound (331585) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_22_c14 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc14]; push_cast; ring
      · have hxstart : (qRat (413761) 819200).encl (-1 + (2 * (1920 : ℝ) + 1) * h) := by
          convert qRat_sound (413761) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_22_c15 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc15]; push_cast; ring
    exact checkCell_sound (n := 22) (M2 := (22210 : ℝ)) (h := h) (x0 := x0)
      (by decide) (by decide) hh_pos.le (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (by convert nnRat_sound 66 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 21240939 (by decide : 0 < 4000000) using 1; try norm_num)
      (by convert nnRat_sound 41468904 (by decide : 0 < 4000000) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 1) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 1) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 1) using 1; try norm_num)
      (by convert nnRat_sound 416489 (by decide : 0 < 1000000) using 1; try norm_num)
      (by convert nnRat_sound 575957 (by decide : 0 < 1000000) using 1; try norm_num)
      (by convert qRat_sound (-32199) (by decide : 0 < 1000000) using 1; try norm_num)
      (by convert qRat_sound (499) (by decide : 0 < 4000) using 1; try norm_num)
      (by convert qRat_sound (9869) (by decide : 0 < 100000) using 1; try norm_num)
      (by convert qRat_sound (998) (by decide : 0 < 4000) using 1; try norm_num)
      (by convert qRat_sound (29607) (by decide : 0 < 100000) using 1; try norm_num)
      (by convert qRat_sound 321 (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num))
      (by convert qRat_sound (2288540610) (by decide : 0 < 1342177280000) using 1; try (dsimp [h]; norm_num))
      hxe hx0_bd.1 hx0_bd.2 hxc hxj
  · simp only [normalizedJ_eq_rad, reference_radical_rec]
    norm_num [referencePairRec]
end Sphere.Proofs.M728Work.AnchorLP
