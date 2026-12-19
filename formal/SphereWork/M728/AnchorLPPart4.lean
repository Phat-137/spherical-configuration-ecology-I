import SphereWork.M728.AnchorLPBase

namespace Sphere.Proofs.M728Work.AnchorLP

open Sphere Sphere.Tasks Sphere.Work.M728
open scoped BigOperators RealInnerProductSpace

private theorem grid_9_c0 :
    checkRange 9 (nnRat 27 4) (nnRat 0 4) (nnRat 1235976 250000) (nnRat 63396 40000) (nnRat 0 4) (nnRat 0 4) (nnRat 0 1) (nnRat 51499 62500) (nnRat 1761 10000) (nnRat 0 1) (nnRat 0 1) (qRat (-4807) 200000) (qRat (1866) 15625) (qRat (841) 8000) (qRat (3732) 15625) (qRat (2523) 8000) (qRat (321) 204800) (qRat (32251833) 83886080000) (qRat (642) 204800) (qRat (-204479) 204800) 128 = true := by
  decide +kernel

private theorem grid_9_c1 :
    checkRange 9 (nnRat 27 4) (nnRat 0 4) (nnRat 1235976 250000) (nnRat 63396 40000) (nnRat 0 4) (nnRat 0 4) (nnRat 0 1) (nnRat 51499 62500) (nnRat 1761 10000) (nnRat 0 1) (nnRat 0 1) (qRat (-4807) 200000) (qRat (1866) 15625) (qRat (841) 8000) (qRat (3732) 15625) (qRat (2523) 8000) (qRat (321) 204800) (qRat (32251833) 83886080000) (qRat (642) 204800) (qRat (-122303) 204800) 128 = true := by
  decide +kernel

private theorem grid_9_c2 :
    checkRange 9 (nnRat 27 4) (nnRat 0 4) (nnRat 1235976 250000) (nnRat 63396 40000) (nnRat 0 4) (nnRat 0 4) (nnRat 0 1) (nnRat 51499 62500) (nnRat 1761 10000) (nnRat 0 1) (nnRat 0 1) (qRat (-4807) 200000) (qRat (1866) 15625) (qRat (841) 8000) (qRat (3732) 15625) (qRat (2523) 8000) (qRat (321) 204800) (qRat (32251833) 83886080000) (qRat (642) 204800) (qRat (-40127) 204800) 128 = true := by
  decide +kernel

private theorem grid_9_c3 :
    checkRange 9 (nnRat 27 4) (nnRat 0 4) (nnRat 1235976 250000) (nnRat 63396 40000) (nnRat 0 4) (nnRat 0 4) (nnRat 0 1) (nnRat 51499 62500) (nnRat 1761 10000) (nnRat 0 1) (nnRat 0 1) (qRat (-4807) 200000) (qRat (1866) 15625) (qRat (841) 8000) (qRat (3732) 15625) (qRat (2523) 8000) (qRat (321) 204800) (qRat (32251833) 83886080000) (qRat (642) 204800) (qRat (42049) 204800) 128 = true := by
  decide +kernel

theorem lp_9 {X : Points 8} (hX : Configuration X) (hcap : MaxLe X (121 / 200))
    (ha5 : normalizedJ 5 + 5/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 5))
    (ha8 : normalizedJ 8 + 22/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 8))
    (ha12 : normalizedJ 12 + 38/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 12))
    (ha17 : normalizedJ 17 + 70/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 17))
    (ha24 : normalizedJ 24 + 65/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 24)) :
    normalizedJ 9 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 9) := by
  apply anchor_step hX hcap (w0 := (0 / 1 : ℝ)) (w1 := (51499 / 62500 : ℝ))
    (w2 := (1761 / 10000 : ℝ)) (w3 := (0 / 1 : ℝ)) (w4 := (0 / 1 : ℝ))
    (c0 := (-4807 / 200000 : ℝ)) (c2 := (1866 / 15625 : ℝ)) (c3 := (841 / 8000 : ℝ))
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
        checkCell 9 (nnRat 27 4) (nnRat 0 4) (nnRat 1235976 250000) (nnRat 63396 40000) (nnRat 0 4) (nnRat 0 4) (nnRat 0 1) (nnRat 51499 62500) (nnRat 1761 10000) (nnRat 0 1) (nnRat 0 1) (qRat (-4807) 200000) (qRat (1866) 15625) (qRat (841) 8000) (qRat (3732) 15625) (qRat (2523) 8000) (qRat (321) 204800) (qRat (32251833) 83886080000) xjI = true := by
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
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_9_c0 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc0]; push_cast; ring
      · have hxstart : (qRat (-122303) 204800).encl (-1 + (2 * (128 : ℝ) + 1) * h) := by
          convert qRat_sound (-122303) (by decide : 0 < 204800) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_9_c1 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc1]; push_cast; ring
      · have hxstart : (qRat (-40127) 204800).encl (-1 + (2 * (256 : ℝ) + 1) * h) := by
          convert qRat_sound (-40127) (by decide : 0 < 204800) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_9_c2 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc2]; push_cast; ring
      · have hxstart : (qRat (42049) 204800).encl (-1 + (2 * (384 : ℝ) + 1) * h) := by
          convert qRat_sound (42049) (by decide : 0 < 204800) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_9_c3 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc3]; push_cast; ring
    exact checkCell_sound (n := 9) (M2 := (313 : ℝ)) (h := h) (x0 := x0)
      (by decide) (by decide) hh_pos.le (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (by convert nnRat_sound 27 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 1235976 (by decide : 0 < 250000) using 1; try norm_num)
      (by convert nnRat_sound 63396 (by decide : 0 < 40000) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 1) using 1; try norm_num)
      (by convert nnRat_sound 51499 (by decide : 0 < 62500) using 1; try norm_num)
      (by convert nnRat_sound 1761 (by decide : 0 < 10000) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 1) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 1) using 1; try norm_num)
      (by convert qRat_sound (-4807) (by decide : 0 < 200000) using 1; try norm_num)
      (by convert qRat_sound (1866) (by decide : 0 < 15625) using 1; try norm_num)
      (by convert qRat_sound (841) (by decide : 0 < 8000) using 1; try norm_num)
      (by convert qRat_sound (3732) (by decide : 0 < 15625) using 1; try norm_num)
      (by convert qRat_sound (2523) (by decide : 0 < 8000) using 1; try norm_num)
      (by convert qRat_sound 321 (by decide : 0 < 204800) using 1; try (dsimp [h]; norm_num))
      (by convert qRat_sound (32251833) (by decide : 0 < 83886080000) using 1; try (dsimp [h]; norm_num))
      hxe hx0_bd.1 hx0_bd.2 hxc hxj
  · simp only [normalizedJ_eq_rad, reference_radical_rec]
    norm_num [referencePairRec]

private theorem grid_13_c0 :
    checkRange 13 (nnRat 39 4) (nnRat 0 4) (nnRat 0 4) (nnRat 15565068 2000000) (nnRat 6777339 4000000) (nnRat 0 4) (nnRat 0 1) (nnRat 0 1) (nnRat 432363 500000) (nnRat 132889 1000000) (nnRat 0 1) (qRat (-19693) 1000000) (qRat (83687) 1000000) (qRat (35539) 500000) (qRat (167374) 1000000) (qRat (106617) 500000) (qRat (321) 204800) (qRat (145803015) 83886080000) (qRat (642) 204800) (qRat (-204479) 204800) 128 = true := by
  decide +kernel

private theorem grid_13_c1 :
    checkRange 13 (nnRat 39 4) (nnRat 0 4) (nnRat 0 4) (nnRat 15565068 2000000) (nnRat 6777339 4000000) (nnRat 0 4) (nnRat 0 1) (nnRat 0 1) (nnRat 432363 500000) (nnRat 132889 1000000) (nnRat 0 1) (qRat (-19693) 1000000) (qRat (83687) 1000000) (qRat (35539) 500000) (qRat (167374) 1000000) (qRat (106617) 500000) (qRat (321) 204800) (qRat (145803015) 83886080000) (qRat (642) 204800) (qRat (-122303) 204800) 128 = true := by
  decide +kernel

private theorem grid_13_c2 :
    checkRange 13 (nnRat 39 4) (nnRat 0 4) (nnRat 0 4) (nnRat 15565068 2000000) (nnRat 6777339 4000000) (nnRat 0 4) (nnRat 0 1) (nnRat 0 1) (nnRat 432363 500000) (nnRat 132889 1000000) (nnRat 0 1) (qRat (-19693) 1000000) (qRat (83687) 1000000) (qRat (35539) 500000) (qRat (167374) 1000000) (qRat (106617) 500000) (qRat (321) 204800) (qRat (145803015) 83886080000) (qRat (642) 204800) (qRat (-40127) 204800) 128 = true := by
  decide +kernel

private theorem grid_13_c3 :
    checkRange 13 (nnRat 39 4) (nnRat 0 4) (nnRat 0 4) (nnRat 15565068 2000000) (nnRat 6777339 4000000) (nnRat 0 4) (nnRat 0 1) (nnRat 0 1) (nnRat 432363 500000) (nnRat 132889 1000000) (nnRat 0 1) (qRat (-19693) 1000000) (qRat (83687) 1000000) (qRat (35539) 500000) (qRat (167374) 1000000) (qRat (106617) 500000) (qRat (321) 204800) (qRat (145803015) 83886080000) (qRat (642) 204800) (qRat (42049) 204800) 128 = true := by
  decide +kernel

theorem lp_13 {X : Points 8} (hX : Configuration X) (hcap : MaxLe X (121 / 200))
    (ha5 : normalizedJ 5 + 5/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 5))
    (ha8 : normalizedJ 8 + 22/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 8))
    (ha12 : normalizedJ 12 + 38/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 12))
    (ha17 : normalizedJ 17 + 70/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 17))
    (ha24 : normalizedJ 24 + 65/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 24)) :
    normalizedJ 13 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 13) := by
  apply anchor_step hX hcap (w0 := (0 / 1 : ℝ)) (w1 := (0 / 1 : ℝ))
    (w2 := (432363 / 500000 : ℝ)) (w3 := (132889 / 1000000 : ℝ)) (w4 := (0 / 1 : ℝ))
    (c0 := (-19693 / 1000000 : ℝ)) (c2 := (83687 / 1000000 : ℝ)) (c3 := (35539 / 500000 : ℝ))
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
        checkCell 13 (nnRat 39 4) (nnRat 0 4) (nnRat 0 4) (nnRat 15565068 2000000) (nnRat 6777339 4000000) (nnRat 0 4) (nnRat 0 1) (nnRat 0 1) (nnRat 432363 500000) (nnRat 132889 1000000) (nnRat 0 1) (qRat (-19693) 1000000) (qRat (83687) 1000000) (qRat (35539) 500000) (qRat (167374) 1000000) (qRat (106617) 500000) (qRat (321) 204800) (qRat (145803015) 83886080000) xjI = true := by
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
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_13_c0 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc0]; push_cast; ring
      · have hxstart : (qRat (-122303) 204800).encl (-1 + (2 * (128 : ℝ) + 1) * h) := by
          convert qRat_sound (-122303) (by decide : 0 < 204800) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_13_c1 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc1]; push_cast; ring
      · have hxstart : (qRat (-40127) 204800).encl (-1 + (2 * (256 : ℝ) + 1) * h) := by
          convert qRat_sound (-40127) (by decide : 0 < 204800) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_13_c2 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc2]; push_cast; ring
      · have hxstart : (qRat (42049) 204800).encl (-1 + (2 * (384 : ℝ) + 1) * h) := by
          convert qRat_sound (42049) (by decide : 0 < 204800) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_13_c3 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc3]; push_cast; ring
    exact checkCell_sound (n := 13) (M2 := (1415 : ℝ)) (h := h) (x0 := x0)
      (by decide) (by decide) hh_pos.le (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (by convert nnRat_sound 39 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 15565068 (by decide : 0 < 2000000) using 1; try norm_num)
      (by convert nnRat_sound 6777339 (by decide : 0 < 4000000) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 1) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 1) using 1; try norm_num)
      (by convert nnRat_sound 432363 (by decide : 0 < 500000) using 1; try norm_num)
      (by convert nnRat_sound 132889 (by decide : 0 < 1000000) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 1) using 1; try norm_num)
      (by convert qRat_sound (-19693) (by decide : 0 < 1000000) using 1; try norm_num)
      (by convert qRat_sound (83687) (by decide : 0 < 1000000) using 1; try norm_num)
      (by convert qRat_sound (35539) (by decide : 0 < 500000) using 1; try norm_num)
      (by convert qRat_sound (167374) (by decide : 0 < 1000000) using 1; try norm_num)
      (by convert qRat_sound (106617) (by decide : 0 < 500000) using 1; try norm_num)
      (by convert qRat_sound 321 (by decide : 0 < 204800) using 1; try (dsimp [h]; norm_num))
      (by convert qRat_sound (145803015) (by decide : 0 < 83886080000) using 1; try (dsimp [h]; norm_num))
      hxe hx0_bd.1 hx0_bd.2 hxc hxj
  · simp only [normalizedJ_eq_rad, reference_radical_rec]
    norm_num [referencePairRec]

private theorem grid_18_c0 :
    checkRange 18 (nnRat 54 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 23479023 2000000) (nnRat 5546376 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 460373 500000) (nnRat 77033 1000000) (qRat (-20713) 1000000) (qRat (13609) 200000) (qRat (10761) 200000) (qRat (27218) 200000) (qRat (32283) 200000) (qRat (321) 409600) (qRat (724996476) 335544320000) (qRat (642) 409600) (qRat (-409279) 409600) 128 = true := by
  decide +kernel

private theorem grid_18_c1 :
    checkRange 18 (nnRat 54 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 23479023 2000000) (nnRat 5546376 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 460373 500000) (nnRat 77033 1000000) (qRat (-20713) 1000000) (qRat (13609) 200000) (qRat (10761) 200000) (qRat (27218) 200000) (qRat (32283) 200000) (qRat (321) 409600) (qRat (724996476) 335544320000) (qRat (642) 409600) (qRat (-327103) 409600) 128 = true := by
  decide +kernel

private theorem grid_18_c2 :
    checkRange 18 (nnRat 54 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 23479023 2000000) (nnRat 5546376 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 460373 500000) (nnRat 77033 1000000) (qRat (-20713) 1000000) (qRat (13609) 200000) (qRat (10761) 200000) (qRat (27218) 200000) (qRat (32283) 200000) (qRat (321) 409600) (qRat (724996476) 335544320000) (qRat (642) 409600) (qRat (-244927) 409600) 128 = true := by
  decide +kernel

private theorem grid_18_c3 :
    checkRange 18 (nnRat 54 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 23479023 2000000) (nnRat 5546376 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 460373 500000) (nnRat 77033 1000000) (qRat (-20713) 1000000) (qRat (13609) 200000) (qRat (10761) 200000) (qRat (27218) 200000) (qRat (32283) 200000) (qRat (321) 409600) (qRat (724996476) 335544320000) (qRat (642) 409600) (qRat (-162751) 409600) 128 = true := by
  decide +kernel

private theorem grid_18_c4 :
    checkRange 18 (nnRat 54 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 23479023 2000000) (nnRat 5546376 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 460373 500000) (nnRat 77033 1000000) (qRat (-20713) 1000000) (qRat (13609) 200000) (qRat (10761) 200000) (qRat (27218) 200000) (qRat (32283) 200000) (qRat (321) 409600) (qRat (724996476) 335544320000) (qRat (642) 409600) (qRat (-80575) 409600) 128 = true := by
  decide +kernel

private theorem grid_18_c5 :
    checkRange 18 (nnRat 54 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 23479023 2000000) (nnRat 5546376 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 460373 500000) (nnRat 77033 1000000) (qRat (-20713) 1000000) (qRat (13609) 200000) (qRat (10761) 200000) (qRat (27218) 200000) (qRat (32283) 200000) (qRat (321) 409600) (qRat (724996476) 335544320000) (qRat (642) 409600) (qRat (1601) 409600) 128 = true := by
  decide +kernel

private theorem grid_18_c6 :
    checkRange 18 (nnRat 54 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 23479023 2000000) (nnRat 5546376 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 460373 500000) (nnRat 77033 1000000) (qRat (-20713) 1000000) (qRat (13609) 200000) (qRat (10761) 200000) (qRat (27218) 200000) (qRat (32283) 200000) (qRat (321) 409600) (qRat (724996476) 335544320000) (qRat (642) 409600) (qRat (83777) 409600) 128 = true := by
  decide +kernel

private theorem grid_18_c7 :
    checkRange 18 (nnRat 54 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 23479023 2000000) (nnRat 5546376 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 460373 500000) (nnRat 77033 1000000) (qRat (-20713) 1000000) (qRat (13609) 200000) (qRat (10761) 200000) (qRat (27218) 200000) (qRat (32283) 200000) (qRat (321) 409600) (qRat (724996476) 335544320000) (qRat (642) 409600) (qRat (165953) 409600) 128 = true := by
  decide +kernel

theorem lp_18 {X : Points 8} (hX : Configuration X) (hcap : MaxLe X (121 / 200))
    (ha5 : normalizedJ 5 + 5/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 5))
    (ha8 : normalizedJ 8 + 22/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 8))
    (ha12 : normalizedJ 12 + 38/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 12))
    (ha17 : normalizedJ 17 + 70/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 17))
    (ha24 : normalizedJ 24 + 65/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 24)) :
    normalizedJ 18 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 18) := by
  apply anchor_step hX hcap (w0 := (0 / 1 : ℝ)) (w1 := (0 / 1 : ℝ))
    (w2 := (0 / 1 : ℝ)) (w3 := (460373 / 500000 : ℝ)) (w4 := (77033 / 1000000 : ℝ))
    (c0 := (-20713 / 1000000 : ℝ)) (c2 := (13609 / 200000 : ℝ)) (c3 := (10761 / 200000 : ℝ))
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
        checkCell 18 (nnRat 54 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 23479023 2000000) (nnRat 5546376 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 460373 500000) (nnRat 77033 1000000) (qRat (-20713) 1000000) (qRat (13609) 200000) (qRat (10761) 200000) (qRat (27218) 200000) (qRat (32283) 200000) (qRat (321) 409600) (qRat (724996476) 335544320000) xjI = true := by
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
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_18_c0 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc0]; push_cast; ring
      · have hxstart : (qRat (-327103) 409600).encl (-1 + (2 * (128 : ℝ) + 1) * h) := by
          convert qRat_sound (-327103) (by decide : 0 < 409600) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_18_c1 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc1]; push_cast; ring
      · have hxstart : (qRat (-244927) 409600).encl (-1 + (2 * (256 : ℝ) + 1) * h) := by
          convert qRat_sound (-244927) (by decide : 0 < 409600) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_18_c2 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc2]; push_cast; ring
      · have hxstart : (qRat (-162751) 409600).encl (-1 + (2 * (384 : ℝ) + 1) * h) := by
          convert qRat_sound (-162751) (by decide : 0 < 409600) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_18_c3 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc3]; push_cast; ring
      · have hxstart : (qRat (-80575) 409600).encl (-1 + (2 * (512 : ℝ) + 1) * h) := by
          convert qRat_sound (-80575) (by decide : 0 < 409600) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_18_c4 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc4]; push_cast; ring
      · have hxstart : (qRat (1601) 409600).encl (-1 + (2 * (640 : ℝ) + 1) * h) := by
          convert qRat_sound (1601) (by decide : 0 < 409600) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_18_c5 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc5]; push_cast; ring
      · have hxstart : (qRat (83777) 409600).encl (-1 + (2 * (768 : ℝ) + 1) * h) := by
          convert qRat_sound (83777) (by decide : 0 < 409600) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_18_c6 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc6]; push_cast; ring
      · have hxstart : (qRat (165953) 409600).encl (-1 + (2 * (896 : ℝ) + 1) * h) := by
          convert qRat_sound (165953) (by decide : 0 < 409600) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_18_c7 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc7]; push_cast; ring
    exact checkCell_sound (n := 18) (M2 := (7036 : ℝ)) (h := h) (x0 := x0)
      (by decide) (by decide) hh_pos.le (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (by convert nnRat_sound 54 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 23479023 (by decide : 0 < 2000000) using 1; try norm_num)
      (by convert nnRat_sound 5546376 (by decide : 0 < 4000000) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 1) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 1) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 1) using 1; try norm_num)
      (by convert nnRat_sound 460373 (by decide : 0 < 500000) using 1; try norm_num)
      (by convert nnRat_sound 77033 (by decide : 0 < 1000000) using 1; try norm_num)
      (by convert qRat_sound (-20713) (by decide : 0 < 1000000) using 1; try norm_num)
      (by convert qRat_sound (13609) (by decide : 0 < 200000) using 1; try norm_num)
      (by convert qRat_sound (10761) (by decide : 0 < 200000) using 1; try norm_num)
      (by convert qRat_sound (27218) (by decide : 0 < 200000) using 1; try norm_num)
      (by convert qRat_sound (32283) (by decide : 0 < 200000) using 1; try norm_num)
      (by convert qRat_sound 321 (by decide : 0 < 409600) using 1; try (dsimp [h]; norm_num))
      (by convert qRat_sound (724996476) (by decide : 0 < 335544320000) using 1; try (dsimp [h]; norm_num))
      hxe hx0_bd.1 hx0_bd.2 hxc hxj
  · simp only [normalizedJ_eq_rad, reference_radical_rec]
    norm_num [referencePairRec]

private theorem grid_23_c0 :
    checkRange 23 (nnRat 69 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 11529519 4000000) (nnRat 55348776 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 226069 1000000) (nnRat 768733 1000000) (qRat (-22083) 1000000) (qRat (77241) 1000000) (qRat (12221) 200000) (qRat (154482) 1000000) (qRat (36663) 200000) (qRat (321) 819200) (qRat (2952639855) 1342177280000) (qRat (642) 819200) (qRat (-818879) 819200) 128 = true := by
  decide +kernel

private theorem grid_23_c1 :
    checkRange 23 (nnRat 69 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 11529519 4000000) (nnRat 55348776 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 226069 1000000) (nnRat 768733 1000000) (qRat (-22083) 1000000) (qRat (77241) 1000000) (qRat (12221) 200000) (qRat (154482) 1000000) (qRat (36663) 200000) (qRat (321) 819200) (qRat (2952639855) 1342177280000) (qRat (642) 819200) (qRat (-736703) 819200) 128 = true := by
  decide +kernel

private theorem grid_23_c2 :
    checkRange 23 (nnRat 69 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 11529519 4000000) (nnRat 55348776 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 226069 1000000) (nnRat 768733 1000000) (qRat (-22083) 1000000) (qRat (77241) 1000000) (qRat (12221) 200000) (qRat (154482) 1000000) (qRat (36663) 200000) (qRat (321) 819200) (qRat (2952639855) 1342177280000) (qRat (642) 819200) (qRat (-654527) 819200) 128 = true := by
  decide +kernel

private theorem grid_23_c3 :
    checkRange 23 (nnRat 69 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 11529519 4000000) (nnRat 55348776 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 226069 1000000) (nnRat 768733 1000000) (qRat (-22083) 1000000) (qRat (77241) 1000000) (qRat (12221) 200000) (qRat (154482) 1000000) (qRat (36663) 200000) (qRat (321) 819200) (qRat (2952639855) 1342177280000) (qRat (642) 819200) (qRat (-572351) 819200) 128 = true := by
  decide +kernel

private theorem grid_23_c4 :
    checkRange 23 (nnRat 69 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 11529519 4000000) (nnRat 55348776 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 226069 1000000) (nnRat 768733 1000000) (qRat (-22083) 1000000) (qRat (77241) 1000000) (qRat (12221) 200000) (qRat (154482) 1000000) (qRat (36663) 200000) (qRat (321) 819200) (qRat (2952639855) 1342177280000) (qRat (642) 819200) (qRat (-490175) 819200) 128 = true := by
  decide +kernel

private theorem grid_23_c5 :
    checkRange 23 (nnRat 69 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 11529519 4000000) (nnRat 55348776 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 226069 1000000) (nnRat 768733 1000000) (qRat (-22083) 1000000) (qRat (77241) 1000000) (qRat (12221) 200000) (qRat (154482) 1000000) (qRat (36663) 200000) (qRat (321) 819200) (qRat (2952639855) 1342177280000) (qRat (642) 819200) (qRat (-407999) 819200) 128 = true := by
  decide +kernel

private theorem grid_23_c6 :
    checkRange 23 (nnRat 69 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 11529519 4000000) (nnRat 55348776 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 226069 1000000) (nnRat 768733 1000000) (qRat (-22083) 1000000) (qRat (77241) 1000000) (qRat (12221) 200000) (qRat (154482) 1000000) (qRat (36663) 200000) (qRat (321) 819200) (qRat (2952639855) 1342177280000) (qRat (642) 819200) (qRat (-325823) 819200) 128 = true := by
  decide +kernel

private theorem grid_23_c7 :
    checkRange 23 (nnRat 69 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 11529519 4000000) (nnRat 55348776 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 226069 1000000) (nnRat 768733 1000000) (qRat (-22083) 1000000) (qRat (77241) 1000000) (qRat (12221) 200000) (qRat (154482) 1000000) (qRat (36663) 200000) (qRat (321) 819200) (qRat (2952639855) 1342177280000) (qRat (642) 819200) (qRat (-243647) 819200) 128 = true := by
  decide +kernel

private theorem grid_23_c8 :
    checkRange 23 (nnRat 69 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 11529519 4000000) (nnRat 55348776 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 226069 1000000) (nnRat 768733 1000000) (qRat (-22083) 1000000) (qRat (77241) 1000000) (qRat (12221) 200000) (qRat (154482) 1000000) (qRat (36663) 200000) (qRat (321) 819200) (qRat (2952639855) 1342177280000) (qRat (642) 819200) (qRat (-161471) 819200) 128 = true := by
  decide +kernel

private theorem grid_23_c9 :
    checkRange 23 (nnRat 69 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 11529519 4000000) (nnRat 55348776 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 226069 1000000) (nnRat 768733 1000000) (qRat (-22083) 1000000) (qRat (77241) 1000000) (qRat (12221) 200000) (qRat (154482) 1000000) (qRat (36663) 200000) (qRat (321) 819200) (qRat (2952639855) 1342177280000) (qRat (642) 819200) (qRat (-79295) 819200) 128 = true := by
  decide +kernel

private theorem grid_23_c10 :
    checkRange 23 (nnRat 69 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 11529519 4000000) (nnRat 55348776 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 226069 1000000) (nnRat 768733 1000000) (qRat (-22083) 1000000) (qRat (77241) 1000000) (qRat (12221) 200000) (qRat (154482) 1000000) (qRat (36663) 200000) (qRat (321) 819200) (qRat (2952639855) 1342177280000) (qRat (642) 819200) (qRat (2881) 819200) 128 = true := by
  decide +kernel

private theorem grid_23_c11 :
    checkRange 23 (nnRat 69 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 11529519 4000000) (nnRat 55348776 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 226069 1000000) (nnRat 768733 1000000) (qRat (-22083) 1000000) (qRat (77241) 1000000) (qRat (12221) 200000) (qRat (154482) 1000000) (qRat (36663) 200000) (qRat (321) 819200) (qRat (2952639855) 1342177280000) (qRat (642) 819200) (qRat (85057) 819200) 128 = true := by
  decide +kernel

private theorem grid_23_c12 :
    checkRange 23 (nnRat 69 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 11529519 4000000) (nnRat 55348776 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 226069 1000000) (nnRat 768733 1000000) (qRat (-22083) 1000000) (qRat (77241) 1000000) (qRat (12221) 200000) (qRat (154482) 1000000) (qRat (36663) 200000) (qRat (321) 819200) (qRat (2952639855) 1342177280000) (qRat (642) 819200) (qRat (167233) 819200) 128 = true := by
  decide +kernel

private theorem grid_23_c13 :
    checkRange 23 (nnRat 69 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 11529519 4000000) (nnRat 55348776 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 226069 1000000) (nnRat 768733 1000000) (qRat (-22083) 1000000) (qRat (77241) 1000000) (qRat (12221) 200000) (qRat (154482) 1000000) (qRat (36663) 200000) (qRat (321) 819200) (qRat (2952639855) 1342177280000) (qRat (642) 819200) (qRat (249409) 819200) 128 = true := by
  decide +kernel

private theorem grid_23_c14 :
    checkRange 23 (nnRat 69 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 11529519 4000000) (nnRat 55348776 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 226069 1000000) (nnRat 768733 1000000) (qRat (-22083) 1000000) (qRat (77241) 1000000) (qRat (12221) 200000) (qRat (154482) 1000000) (qRat (36663) 200000) (qRat (321) 819200) (qRat (2952639855) 1342177280000) (qRat (642) 819200) (qRat (331585) 819200) 128 = true := by
  decide +kernel

private theorem grid_23_c15 :
    checkRange 23 (nnRat 69 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 11529519 4000000) (nnRat 55348776 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 226069 1000000) (nnRat 768733 1000000) (qRat (-22083) 1000000) (qRat (77241) 1000000) (qRat (12221) 200000) (qRat (154482) 1000000) (qRat (36663) 200000) (qRat (321) 819200) (qRat (2952639855) 1342177280000) (qRat (642) 819200) (qRat (413761) 819200) 128 = true := by
  decide +kernel

theorem lp_23 {X : Points 8} (hX : Configuration X) (hcap : MaxLe X (121 / 200))
    (ha5 : normalizedJ 5 + 5/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 5))
    (ha8 : normalizedJ 8 + 22/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 8))
    (ha12 : normalizedJ 12 + 38/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 12))
    (ha17 : normalizedJ 17 + 70/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 17))
    (ha24 : normalizedJ 24 + 65/100 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 24)) :
    normalizedJ 23 < sumAllEdges (fun i j => scaledDot ⟪X i, X j⟫ ^ 23) := by
  apply anchor_step hX hcap (w0 := (0 / 1 : ℝ)) (w1 := (0 / 1 : ℝ))
    (w2 := (0 / 1 : ℝ)) (w3 := (226069 / 1000000 : ℝ)) (w4 := (768733 / 1000000 : ℝ))
    (c0 := (-22083 / 1000000 : ℝ)) (c2 := (77241 / 1000000 : ℝ)) (c3 := (12221 / 200000 : ℝ))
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
        checkCell 23 (nnRat 69 4) (nnRat 0 4) (nnRat 0 4) (nnRat 0 4) (nnRat 11529519 4000000) (nnRat 55348776 4000000) (nnRat 0 1) (nnRat 0 1) (nnRat 0 1) (nnRat 226069 1000000) (nnRat 768733 1000000) (qRat (-22083) 1000000) (qRat (77241) 1000000) (qRat (12221) 200000) (qRat (154482) 1000000) (qRat (36663) 200000) (qRat (321) 819200) (qRat (2952639855) 1342177280000) xjI = true := by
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
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_23_c0 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc0]; push_cast; ring
      · have hxstart : (qRat (-736703) 819200).encl (-1 + (2 * (128 : ℝ) + 1) * h) := by
          convert qRat_sound (-736703) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_23_c1 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc1]; push_cast; ring
      · have hxstart : (qRat (-654527) 819200).encl (-1 + (2 * (256 : ℝ) + 1) * h) := by
          convert qRat_sound (-654527) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_23_c2 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc2]; push_cast; ring
      · have hxstart : (qRat (-572351) 819200).encl (-1 + (2 * (384 : ℝ) + 1) * h) := by
          convert qRat_sound (-572351) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_23_c3 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc3]; push_cast; ring
      · have hxstart : (qRat (-490175) 819200).encl (-1 + (2 * (512 : ℝ) + 1) * h) := by
          convert qRat_sound (-490175) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_23_c4 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc4]; push_cast; ring
      · have hxstart : (qRat (-407999) 819200).encl (-1 + (2 * (640 : ℝ) + 1) * h) := by
          convert qRat_sound (-407999) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_23_c5 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc5]; push_cast; ring
      · have hxstart : (qRat (-325823) 819200).encl (-1 + (2 * (768 : ℝ) + 1) * h) := by
          convert qRat_sound (-325823) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_23_c6 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc6]; push_cast; ring
      · have hxstart : (qRat (-243647) 819200).encl (-1 + (2 * (896 : ℝ) + 1) * h) := by
          convert qRat_sound (-243647) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_23_c7 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc7]; push_cast; ring
      · have hxstart : (qRat (-161471) 819200).encl (-1 + (2 * (1024 : ℝ) + 1) * h) := by
          convert qRat_sound (-161471) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_23_c8 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc8]; push_cast; ring
      · have hxstart : (qRat (-79295) 819200).encl (-1 + (2 * (1152 : ℝ) + 1) * h) := by
          convert qRat_sound (-79295) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_23_c9 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc9]; push_cast; ring
      · have hxstart : (qRat (2881) 819200).encl (-1 + (2 * (1280 : ℝ) + 1) * h) := by
          convert qRat_sound (2881) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_23_c10 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc10]; push_cast; ring
      · have hxstart : (qRat (85057) 819200).encl (-1 + (2 * (1408 : ℝ) + 1) * h) := by
          convert qRat_sound (85057) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_23_c11 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc11]; push_cast; ring
      · have hxstart : (qRat (167233) 819200).encl (-1 + (2 * (1536 : ℝ) + 1) * h) := by
          convert qRat_sound (167233) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_23_c12 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc12]; push_cast; ring
      · have hxstart : (qRat (249409) 819200).encl (-1 + (2 * (1664 : ℝ) + 1) * h) := by
          convert qRat_sound (249409) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_23_c13 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc13]; push_cast; ring
      · have hxstart : (qRat (331585) 819200).encl (-1 + (2 * (1792 : ℝ) + 1) * h) := by
          convert qRat_sound (331585) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_23_c14 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc14]; push_cast; ring
      · have hxstart : (qRat (413761) 819200).encl (-1 + (2 * (1920 : ℝ) + 1) * h) := by
          convert qRat_sound (413761) (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num)
        have ⟨xkI, hke, hkc⟩ := checkRange_mem hstep hxstart grid_23_c15 hr_lt
        refine ⟨xkI, ?_, hkc⟩
        convert hke using 1; dsimp [x0]; rw [hj_eq, hc15]; push_cast; ring
    exact checkCell_sound (n := 23) (M2 := (28655 : ℝ)) (h := h) (x0 := x0)
      (by decide) (by decide) hh_pos.le (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (by convert nnRat_sound 69 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 4) using 1; try norm_num)
      (by convert nnRat_sound 11529519 (by decide : 0 < 4000000) using 1; try norm_num)
      (by convert nnRat_sound 55348776 (by decide : 0 < 4000000) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 1) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 1) using 1; try norm_num)
      (by convert nnRat_sound 0 (by decide : 0 < 1) using 1; try norm_num)
      (by convert nnRat_sound 226069 (by decide : 0 < 1000000) using 1; try norm_num)
      (by convert nnRat_sound 768733 (by decide : 0 < 1000000) using 1; try norm_num)
      (by convert qRat_sound (-22083) (by decide : 0 < 1000000) using 1; try norm_num)
      (by convert qRat_sound (77241) (by decide : 0 < 1000000) using 1; try norm_num)
      (by convert qRat_sound (12221) (by decide : 0 < 200000) using 1; try norm_num)
      (by convert qRat_sound (154482) (by decide : 0 < 1000000) using 1; try norm_num)
      (by convert qRat_sound (36663) (by decide : 0 < 200000) using 1; try norm_num)
      (by convert qRat_sound 321 (by decide : 0 < 819200) using 1; try (dsimp [h]; norm_num))
      (by convert qRat_sound (2952639855) (by decide : 0 < 1342177280000) using 1; try (dsimp [h]; norm_num))
      hxe hx0_bd.1 hx0_bd.2 hxc hxj
  · simp only [normalizedJ_eq_rad, reference_radical_rec]
    norm_num [referencePairRec]
end Sphere.Proofs.M728Work.AnchorLP
