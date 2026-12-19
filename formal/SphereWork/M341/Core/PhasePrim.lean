-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/PhasePrim.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.Interval

/-!
# M341 relative-orientation (`phase`) interval primitives

This file ports the two interval-propagation primitives of `phase` in
`cover.cpp` (`proj` and `apply`) and proves that they preserve every real
pair `(c,s)` on the unit circle satisfying the corresponding linear
constraint.  The geometric bridge (producing such `(c,s)`, signs and the
constraints from M336–M340) is stated separately.
-/

noncomputable section

set_option maxHeartbeats 1000000

namespace Sphere.Work.M341.Far.Phase

open Sphere.Work.M341.Far.Interval

/-- `D0 / 256` as in `cover.cpp`. -/
def thr256 : ℤ := D0 / 256

lemma thr256_eq : thr256 = 262144 := by decide

@[simp] lemma thr256_cast : ((thr256 : ℤ) : ℝ) = 262144 := by
  rw [thr256_eq]; norm_num

lemma thr256_pos : (0 : ℤ) < thr256 := by decide

lemma thr256_posR : (0 : ℝ) < (thr256 : ℝ) := by exact_mod_cast thr256_pos

/-- General helper: an optional cut keeps `x` in the returned interval. -/
lemma ifCut_keep {P : Prop} [Decidable P] {A B : I} {x : ℝ}
    (hA : Mem A x) (hB : P → Mem B x) :
    ∃ C, (if P then cutOpt A B else some A) = some C ∧ Mem C x := by
  by_cases h : P
  · obtain ⟨C, hC⟩ := cutOpt_isSome hA (hB h)
    exact ⟨C, by simp [h, hC], cutOpt_sound hC hA (hB h)⟩
  · exact ⟨A, by simp [h], hA⟩

/-- Square-root cut for the unit circle: if `s ≥ 0` and `c²+s²=1`, then
`s ∈ rt(1 - c²)`. -/
lemma mem_rt_one_sub_sq {cI : I} {c s : ℝ} (hc : Mem cI c) (hs0 : 0 ≤ s)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    Mem (rt (sub (point 1) (sq cI))) s := by
  have h : Mem (sub (point 1) (sq cI)) (1 - c ^ 2) := by
    have hp : Mem (point 1) (1 : ℝ) := by simpa using point_mem 1
    have := sub_mem hp (sq_mem hc)
    simpa [pow_two] using this
  have hs := rt_mem_any h
  have heq : Real.sqrt (1 - c ^ 2) = s := by
    have h1 : 1 - c ^ 2 = s ^ 2 := by linarith
    rw [h1, Real.sqrt_sq_eq_abs, abs_of_nonneg hs0]
  rwa [heq] at hs

/-- A real point on the unit circle with `c ≥ 0` also lies in `rt(1-s²)`. -/
lemma mem_rt_one_sub_sq' {sI : I} {c s : ℝ} (hs : Mem sI s) (hc0 : 0 ≤ c)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    Mem (rt (sub (point 1) (sq sI))) c := by
  have h : Mem (sub (point 1) (sq sI)) (1 - s ^ 2) := by
    have hp : Mem (point 1) (1 : ℝ) := by simpa using point_mem 1
    have := sub_mem hp (sq_mem hs)
    simpa [pow_two] using this
  have hc := rt_mem_any h
  have heq : Real.sqrt (1 - s ^ 2) = c := by
    have h1 : 1 - s ^ 2 = c ^ 2 := by linarith
    rw [h1, Real.sqrt_sq_eq_abs, abs_of_nonneg hc0]
  rwa [heq] at hc

/-- The `proj` helper of `phase` (`cover.cpp`), returning the updated
`(c,s)` intervals. -/
def projF (sgn : ℤ) (AI BI LI cI sI : I) : Option (I × I) :=
  let A := mul (point sgn) AI
  (if A.l > thr256 then cutOpt cI (div (sub LI (mul BI sI)) A) else some cI) >>= fun c1 =>
  (if A.r < -thr256 then cutOpt c1 (div (add (neg LI) (mul BI sI)) (neg A)) else some c1) >>= fun c2 =>
  (cutOpt sI (rt (sub (point 1) (sq c2)))) >>= fun s1 =>
  (if BI.l > thr256 then cutOpt s1 (div (sub LI (mul A c2)) BI) else some s1) >>= fun s2 =>
  (if BI.r < -thr256 then cutOpt s2 (div (add (neg LI) (mul A c2)) (neg BI)) else some s2) >>= fun s3 =>
  (cutOpt c2 (rt (sub (point 1) (sq s3)))) >>= fun c3 =>
  some (c3, s3)

/-- Soundness of `proj`: if `(c,s)` lies on the unit circle (both
nonnegative) and satisfies the linear constraint
`sgn * A * c + B * s ∈ LI`, then `projF` succeeds and the returned intervals
still contain `c` and `s`. -/
lemma projF_sound {sgn : ℤ} {AI BI LI cI sI : I} {A B c s : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hA : Mem AI A) (hB : Mem BI B) (hL : Mem LI ((sgn : ℝ) * A * c + B * s))
    (hc : Mem cI c) (hs : Mem sI s)
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ c' s', projF sgn AI BI LI cI sI = some (c', s') ∧ Mem c' c ∧ Mem s' s := by
  let Aint := mul (point sgn) AI
  have hsgn_ne : (sgn : ℝ) ≠ 0 := by
    rcases hsgn with h | h <;> rw [h] <;> norm_num
  have hAint : Mem Aint ((sgn : ℝ) * A) := by
    have := mul_mem (point_mem sgn) hA
    simpa [Aint] using this
  have h1 := ifCut_keep (P := Aint.l > thr256) hc (B := div (sub LI (mul BI sI)) Aint) ?_
  · obtain ⟨c1, hc1eq, hc1⟩ := h1
    have h2 := ifCut_keep (P := Aint.r < -thr256) hc1
      (B := div (add (neg LI) (mul BI sI)) (neg Aint)) ?_
    · obtain ⟨c2, hc2eq, hc2⟩ := h2
      have hs1mem : Mem (rt (sub (point 1) (sq c2))) s := mem_rt_one_sub_sq hc2 hs0 hcs
      obtain ⟨s1, hs1eq⟩ := cutOpt_isSome hs hs1mem
      have hs1 : Mem s1 s := cutOpt_sound hs1eq hs hs1mem
      have h4 := ifCut_keep (P := BI.l > thr256) hs1 (B := div (sub LI (mul Aint c2)) BI) ?_
      · obtain ⟨s2, hs2eq, hs2⟩ := h4
        have h5 := ifCut_keep (P := BI.r < -thr256) hs2
          (B := div (add (neg LI) (mul Aint c2)) (neg BI)) ?_
        · obtain ⟨s3, hs3eq, hs3⟩ := h5
          have hc3mem : Mem (rt (sub (point 1) (sq s3))) c := mem_rt_one_sub_sq' hs3 hc0 hcs
          obtain ⟨c3, hc3eq⟩ := cutOpt_isSome hc2 hc3mem
          have hc3 : Mem c3 c := cutOpt_sound hc3eq hc2 hc3mem
          refine ⟨c3, s3, ?_, hc3, hs3⟩
          simp [projF, Aint, hc1eq, hc2eq, hs1eq, hs2eq, hs3eq, hc3eq]
        · -- guard `BI.r < -thr256`
          intro hguard
          have hBint : Mem (neg BI) (-B) := neg_mem hB
          have hBlR : (0 : ℝ) < (-B) := by
            have hBneg : B < 0 := by
              have hcastZ : BI.r < -262144 := by
                have := hguard
                rw [thr256_eq] at this
                linarith
              have hcast : ((BI.r : ℤ) : ℝ) < -262144 := by exact_mod_cast hcastZ
              have hBle : D0R * B ≤ (BI.r : ℝ) := hB.2
              nlinarith [D0_posR, hcast, hBle]
            linarith
          have hposZ : 0 < (neg BI).l := by
            unfold neg
            dsimp only
            linarith [thr256_pos]
          have hsub : Mem (add (neg LI) (mul Aint c2)) (-(B * s)) := by
            have hneg : Mem (neg LI) (-((sgn : ℝ) * A * c + B * s)) := neg_mem hL
            have hmul : Mem (mul Aint c2) ((sgn : ℝ) * A * c) := by
              have := mul_mem hAint hc2
              simpa [Aint] using this
            have hsum := add_mem hneg hmul
            have heq : -((sgn : ℝ) * A * c + B * s) + (sgn : ℝ) * A * c = -(B * s) := by ring
            rwa [heq] at hsum
          have hdiv : Mem (div (add (neg LI) (mul Aint c2)) (neg BI))
              ((-(B * s)) / (-B)) :=
            div_mem hsub hBint hposZ
          have hBne : B ≠ 0 := by linarith
          have heq : (-(B * s)) / (-B) = s := by
            field_simp [hBne] <;> ring
          rwa [heq] at hdiv
      · -- guard `BI.l > thr256`
        intro hguard
        have hBlR : (0 : ℝ) < B := by
          have hcastZ : 262144 < BI.l := by
            have := hguard
            rw [thr256_eq] at this
            linarith
          have hcast : (262144 : ℝ) < (BI.l : ℝ) := by exact_mod_cast hcastZ
          have hBle : (BI.l : ℝ) ≤ D0R * B := hB.1
          nlinarith [D0_posR]
        have hposZ : 0 < BI.l := by
          linarith [thr256_pos]
        have hsub : Mem (sub LI (mul Aint c2)) (B * s) := by
          have hmul : Mem (mul Aint c2) ((sgn : ℝ) * A * c) := by
            have := mul_mem hAint hc2
            simpa [Aint] using this
          have hsum := sub_mem hL hmul
          have heq : (sgn : ℝ) * A * c + B * s - (sgn : ℝ) * A * c = B * s := by ring
          rwa [heq] at hsum
        have hdiv : Mem (div (sub LI (mul Aint c2)) BI) ((B * s) / B) :=
          div_mem hsub hB hposZ
        have hBne : B ≠ 0 := ne_of_gt hBlR
        have heq : (B * s) / B = s := by
          field_simp [hBne] <;> ring
        rwa [heq] at hdiv
    · -- guard `Aint.r < -thr256`
      intro hguard
      have hArneg : (sgn : ℝ) * A < 0 := by
        have hcastZ : Aint.r < -262144 := by
          have := hguard
          rw [thr256_eq] at this
          linarith
        have hcast : ((Aint.r : ℤ) : ℝ) < -262144 := by exact_mod_cast hcastZ
        have hAle : D0R * ((sgn : ℝ) * A) ≤ (Aint.r : ℝ) := hAint.2
        nlinarith [D0_posR, hcast]
      have hne : (sgn : ℝ) * A ≠ 0 := ne_of_lt hArneg
      have hposZ : 0 < (neg Aint).l := by
        unfold neg
        dsimp only
        linarith [thr256_pos]
      have hBint : Mem (neg Aint) (-((sgn : ℝ) * A)) := neg_mem hAint
      have hBmul : Mem (mul BI sI) (B * s) := mul_mem hB hs
      have hnegL : Mem (neg LI) (-((sgn : ℝ) * A * c + B * s)) := neg_mem hL
      have hsum : Mem (add (neg LI) (mul BI sI))
          (-((sgn : ℝ) * A * c + B * s) + B * s) := add_mem hnegL hBmul
      have hdiv : Mem (div (add (neg LI) (mul BI sI)) (neg Aint))
          ((-((sgn : ℝ) * A * c + B * s) + B * s) / (-((sgn : ℝ) * A))) :=
        div_mem hsum hBint hposZ
      have hAne : A ≠ 0 := by
        intro hA0
        apply hne
        rw [hA0]; ring
      have heq : (-((sgn : ℝ) * A * c + B * s) + B * s) / (-((sgn : ℝ) * A)) = c := by
        field_simp [hsgn_ne, hAne] <;> ring
      rwa [heq] at hdiv
  · -- guard `Aint.l > thr256`
    intro hguard
    have hApos : (0 : ℝ) < (sgn : ℝ) * A := by
      have hcastZ : 262144 < Aint.l := by
        have := hguard
        rw [thr256_eq] at this
        linarith
      have hcast : (262144 : ℝ) < (Aint.l : ℝ) := by exact_mod_cast hcastZ
      have hAle : (Aint.l : ℝ) ≤ D0R * ((sgn : ℝ) * A) := hAint.1
      nlinarith [D0_posR]
    have hne : (sgn : ℝ) * A ≠ 0 := ne_of_gt hApos
    have hposZ : 0 < Aint.l := by
      linarith [thr256_pos]
    have hBmul : Mem (mul BI sI) (B * s) := mul_mem hB hs
    have hsub : Mem (sub LI (mul BI sI)) (((sgn : ℝ) * A * c + B * s) - B * s) :=
      sub_mem hL hBmul
    have hdiv : Mem (div (sub LI (mul BI sI)) Aint)
        ((((sgn : ℝ) * A * c + B * s) - B * s) / ((sgn : ℝ) * A)) :=
      div_mem hsub hAint hposZ
    have hAne : A ≠ 0 := by
      intro hA0
      apply hne
      rw [hA0]; ring
    have heq : (((sgn : ℝ) * A * c + B * s) - B * s) / ((sgn : ℝ) * A) = c := by
      field_simp [hsgn_ne, hAne] <;> ring
    rwa [heq] at hdiv


/-! ### Auxiliary sign/monotonicity lemmas for `apply` -/

lemma ma_gt_thr_split {A : I} (h : ma A > thr256) :
    A.l > 0 ∨ A.r < -thr256 := by
  unfold ma at h
  by_cases hl : A.l > 0
  · exact Or.inl hl
  · right
    have hle : A.l ≤ 0 := by omega
    have h0 : (0 : ℤ) ≤ thr256 := le_of_lt thr256_pos
    have hmax : max A.l (-A.r) > thr256 := by
      by_contra hc
      push Not at hc
      have : max (max A.l (-A.r)) 0 ≤ thr256 := max_le hc h0
      omega
    rcases le_total A.l (-A.r) with hle2 | hle2
    · rw [max_eq_right hle2] at hmax
      omega
    · rw [max_eq_left hle2] at hmax
      omega

lemma pos_of_mem_l_pos {A : I} {x : ℝ} (hx : Mem A x) (h : 0 < A.l) : 0 < x := by
  have hcast : (0 : ℝ) < (A.l : ℝ) := by exact_mod_cast h
  have h2 : (0 : ℝ) < D0R * x := lt_of_lt_of_le hcast hx.1
  exact pos_of_mul_pos_right h2 D0_posR.le

lemma neg_of_mem_r_lt_neg_thr {A : I} {x : ℝ} (hx : Mem A x) (h : A.r < -thr256) :
    x < 0 := by
  have hcastZ : A.r < -262144 := by
    have := h; rw [thr256_eq] at this; linarith
  have hcast : (A.r : ℝ) < -262144 := by exact_mod_cast hcastZ
  have hcast0 : (A.r : ℝ) < 0 := by linarith
  have h2 : D0R * x < 0 := lt_of_le_of_lt hx.2 hcast0
  by_contra hx0
  push Not at hx0
  have : 0 ≤ D0R * x := mul_nonneg D0_posR.le hx0
  linarith

lemma mem_shrinkUpper {A B : I} {x y : ℝ} (hA : Mem A x) (hB : Mem B y) (hxy : x ≤ y) :
    Mem ⟨A.l, min A.r B.r⟩ x := by
  constructor
  · exact hA.1
  · have h1 : D0R * x ≤ D0R * y := mul_le_mul_of_nonneg_left hxy D0_posR.le
    have h2 : D0R * y ≤ (B.r : ℝ) := hB.2
    have h3 : D0R * x ≤ (min A.r B.r : ℤ) := by
      rw [Int.cast_min]
      exact le_min hA.2 (le_trans h1 h2)
    exact h3

lemma mem_shrinkLower {A B : I} {x y : ℝ} (hA : Mem A x) (hB : Mem B y) (hyx : y ≤ x) :
    Mem ⟨max A.l B.l, A.r⟩ x := by
  constructor
  · have h1 : D0R * y ≤ D0R * x := mul_le_mul_of_nonneg_left hyx D0_posR.le
    have h2 : (B.l : ℝ) ≤ D0R * y := hB.1
    have h3 : (max A.l B.l : ℤ) ≤ D0R * x := by
      rw [Int.cast_max]
      exact max_le hA.1 (le_trans h2 h1)
    exact h3
  · exact hA.2

/-- The `apply` helper of `phase` (`cover.cpp`): given the signed linear
inequality `A*c + B*s ≤ u`, it narrows `(C,S)` and returns the new pair. -/
def applyF (sgn k : ℤ) (AI BI UI CI SI : I) : Option (I × I) :=
  let A := mul (point (sgn * k)) AI
  let B := mul (point k) BI
  if (add (mul A CI) (mul B SI)).l > UI.r then none
  else
    let st1 : Option (I × I) :=
      if ma A > thr256 then
        let v := sub UI (mul B SI)
        let C' : I :=
          if A.l > 0 then ⟨CI.l, min CI.r (div v A).r⟩
          else ⟨max CI.l (div (neg v) (neg A)).l, CI.r⟩
        if C'.r < C'.l then none
        else
          match cutOpt SI (rt (sub (point 1) (sq C'))) with
          | none => none
          | some S1 => some (C', S1)
      else some (CI, SI)
    match st1 with
    | none => none
    | some (C1, S1) =>
      if ma B > thr256 then
        let v := sub UI (mul A C1)
        let S' : I :=
          if B.l > 0 then ⟨S1.l, min S1.r (div v B).r⟩
          else ⟨max S1.l (div (neg v) (neg B)).l, S1.r⟩
        if S'.r < S'.l then none
        else
          match cutOpt C1 (rt (sub (point 1) (sq S'))) with
          | none => none
          | some C2 => some (C2, S')
      else some (C1, S1)


/-- The first guarded block of `apply` preserves a feasible `(c,s)`. -/
lemma apply_block1_sound {As Bs UI CI SI : I} {A B U c s : ℝ}
    (hAs : Mem As A) (hBs : Mem Bs B) (hU : Mem UI U)
    (hC : Mem CI c) (hS : Mem SI s) (hs0 : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1)
    (hineq : A * c + B * s ≤ U) :
    ∃ C1 S1,
      (if ma As > thr256 then
         let v := sub UI (mul Bs SI)
         let C' : I :=
           if As.l > 0 then ⟨CI.l, min CI.r (div v As).r⟩
           else ⟨max CI.l (div (neg v) (neg As)).l, CI.r⟩
         if C'.r < C'.l then none
         else
           match cutOpt SI (rt (sub (point 1) (sq C'))) with
           | none => none
           | some S1 => some (C', S1)
       else some (CI, SI)) = some (C1, S1) ∧
      Mem C1 c ∧ Mem S1 s := by
  by_cases hma : ma As > thr256
  · rw [if_pos hma]
    dsimp only
    have hsplit := ma_gt_thr_split hma
    let v := sub UI (mul Bs SI)
    have hv : Mem v (U - B * s) := by
      have := sub_mem hU (mul_mem hBs hS)
      simpa [v] using this
    set C' : I := (if As.l > 0 then ⟨CI.l, min CI.r (div v As).r⟩
      else ⟨max CI.l (div (neg v) (neg As)).l, CI.r⟩) with hC'def
    have hC'mem : Mem C' c := by
      rw [hC'def]
      by_cases hpos : As.l > 0
      · simp only [if_pos hpos]
        have hAspos : 0 < A := pos_of_mem_l_pos hAs hpos
        have hdiv : Mem (div v As) ((U - B * s) / A) := div_mem hv hAs hpos
        have hcle : c ≤ (U - B * s) / A := by
          rw [le_div_iff₀ hAspos]
          nlinarith
        exact mem_shrinkUpper hC hdiv hcle
      · simp only [if_neg hpos]
        have hneg : As.r < -thr256 := by
          rcases hsplit with h | h
          · exact absurd h hpos
          · exact h
        have hAsneg : A < 0 := neg_of_mem_r_lt_neg_thr hAs hneg
        have hposZ : 0 < (neg As).l := by
          unfold neg
          dsimp only
          linarith [thr256_pos]
        have hvneg : Mem (neg v) (-(U - B * s)) := neg_mem hv
        have hAsnegM : Mem (neg As) (-A) := neg_mem hAs
        have hdiv : Mem (div (neg v) (neg As)) ((-(U - B * s)) / (-A)) :=
          div_mem hvneg hAsnegM hposZ
        have heq : (-(U - B * s)) / (-A) = (U - B * s) / A := by
          field_simp [ne_of_lt hAsneg] <;> ring
        rw [heq] at hdiv
        have hcle : (U - B * s) / A ≤ c := by
          have hAne : A ≠ 0 := ne_of_lt hAsneg
          have hrew : (U - B * s) / A = (-(U - B * s)) / (-A) := by
            field_simp [hAne]
          rw [hrew, div_le_iff₀ (neg_pos.mpr hAsneg)]
          nlinarith
        exact mem_shrinkLower hC hdiv hcle
    have hnotlt : ¬ C'.r < C'.l := by
      intro hlt
      have h1 : (C'.r : ℝ) < (C'.l : ℝ) := by exact_mod_cast hlt
      linarith [hC'mem.1, hC'mem.2]
    rw [if_neg hnotlt]
    have hs1mem : Mem (rt (sub (point 1) (sq C'))) s := mem_rt_one_sub_sq hC'mem hs0 hcs
    obtain ⟨S1, hS1⟩ := cutOpt_isSome hS hs1mem
    refine ⟨C', S1, ?_, hC'mem, cutOpt_sound hS1 hS hs1mem⟩
    simp [hS1]
  · rw [if_neg hma]
    exact ⟨CI, SI, rfl, hC, hS⟩

/-- The second guarded block of `apply` preserves a feasible `(c,s)`. -/
lemma apply_block2_sound {As1 Bs UI C1 S1 : I} {A B U c s : ℝ}
    (hA : Mem As1 A) (hB : Mem Bs B) (hU : Mem UI U)
    (hC : Mem C1 c) (hS : Mem S1 s) (hc0 : 0 ≤ c) (hcs : c ^ 2 + s ^ 2 = 1)
    (hineq : A * c + B * s ≤ U) :
    ∃ C2 S2,
      (if ma Bs > thr256 then
         let v := sub UI (mul As1 C1)
         let S' : I :=
           if Bs.l > 0 then ⟨S1.l, min S1.r (div v Bs).r⟩
           else ⟨max S1.l (div (neg v) (neg Bs)).l, S1.r⟩
         if S'.r < S'.l then none
         else
           match cutOpt C1 (rt (sub (point 1) (sq S'))) with
           | none => none
           | some C2 => some (C2, S')
       else some (C1, S1)) = some (C2, S2) ∧
      Mem C2 c ∧ Mem S2 s := by
  by_cases hmb : ma Bs > thr256
  · rw [if_pos hmb]
    dsimp only
    have hsplit := ma_gt_thr_split hmb
    let v := sub UI (mul As1 C1)
    have hv : Mem v (U - A * c) := by
      have := sub_mem hU (mul_mem hA hC)
      simpa [v] using this
    set S' : I := (if Bs.l > 0 then ⟨S1.l, min S1.r (div v Bs).r⟩
      else ⟨max S1.l (div (neg v) (neg Bs)).l, S1.r⟩) with hS'def
    have hS'mem : Mem S' s := by
      rw [hS'def]
      by_cases hpos : Bs.l > 0
      · simp only [if_pos hpos]
        have hBpos : 0 < B := pos_of_mem_l_pos hB hpos
        have hdiv : Mem (div v Bs) ((U - A * c) / B) := div_mem hv hB hpos
        have hcle : s ≤ (U - A * c) / B := by
          rw [le_div_iff₀ hBpos]
          nlinarith
        exact mem_shrinkUpper hS hdiv hcle
      · simp only [if_neg hpos]
        have hneg : Bs.r < -thr256 := by
          rcases hsplit with h | h
          · exact absurd h hpos
          · exact h
        have hBneg : B < 0 := neg_of_mem_r_lt_neg_thr hB hneg
        have hposZ : 0 < (neg Bs).l := by
          unfold neg
          dsimp only
          linarith [thr256_pos]
        have hvneg : Mem (neg v) (-(U - A * c)) := neg_mem hv
        have hBnegM : Mem (neg Bs) (-B) := neg_mem hB
        have hdiv : Mem (div (neg v) (neg Bs)) ((-(U - A * c)) / (-B)) :=
          div_mem hvneg hBnegM hposZ
        have heq : (-(U - A * c)) / (-B) = (U - A * c) / B := by
          field_simp [ne_of_lt hBneg] <;> ring
        rw [heq] at hdiv
        have hcle : (U - A * c) / B ≤ s := by
          have hBne : B ≠ 0 := ne_of_lt hBneg
          have hrew : (U - A * c) / B = (-(U - A * c)) / (-B) := by
            field_simp [hBne]
          rw [hrew, div_le_iff₀ (neg_pos.mpr hBneg)]
          nlinarith
        exact mem_shrinkLower hS hdiv hcle
    have hnotlt : ¬ S'.r < S'.l := by
      intro hlt
      have h1 : (S'.r : ℝ) < (S'.l : ℝ) := by exact_mod_cast hlt
      linarith [hS'mem.1, hS'mem.2]
    rw [if_neg hnotlt]
    have hc2mem : Mem (rt (sub (point 1) (sq S'))) c := mem_rt_one_sub_sq' hS'mem hc0 hcs
    obtain ⟨C2, hC2⟩ := cutOpt_isSome hC hc2mem
    refine ⟨C2, S', ?_, cutOpt_sound hC2 hC hc2mem, hS'mem⟩
    simp [hC2]
  · rw [if_neg hmb]
    exact ⟨C1, S1, rfl, hC, hS⟩

/-- Soundness of `applyF`. -/
lemma applyF_sound {sgn k : ℤ} {AI BI UI CI SI : I} {A B U c s : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) (hk : k = 1 ∨ k = -1)
    (hA : Mem AI A) (hB : Mem BI B) (hU : Mem UI U)
    (hC : Mem CI c) (hS : Mem SI s)
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1)
    (hineq : (((sgn * k : ℤ) : ℝ) * A) * c + ((k : ℤ) : ℝ) * B * s ≤ U) :
    ∃ C' S', applyF sgn k AI BI UI CI SI = some (C', S') ∧ Mem C' c ∧ Mem S' s := by
  let As := mul (point (sgn * k)) AI
  let Bs := mul (point k) BI
  have hAs : Mem As (((sgn * k : ℤ) : ℝ) * A) := by
    have := mul_mem (point_mem (sgn * k)) hA
    simpa [As] using this
  have hBs : Mem Bs (((k : ℤ) : ℝ) * B) := by
    have := mul_mem (point_mem k) hB
    simpa [Bs] using this
  have hLHS : Mem (add (mul As CI) (mul Bs SI))
      ((((sgn * k : ℤ) : ℝ) * A) * c + (((k : ℤ) : ℝ) * B) * s) :=
    add_mem (mul_mem hAs hC) (mul_mem hBs hS)
  have hnot : ¬ (add (mul As CI) (mul Bs SI)).l > UI.r := by
    intro hgt
    have h1 : (((add (mul As CI) (mul Bs SI)).l : ℤ) : ℝ) ≤
        D0R * ((((sgn * k : ℤ) : ℝ) * A) * c + (((k : ℤ) : ℝ) * B) * s) := hLHS.1
    have h2 : D0R * ((((sgn * k : ℤ) : ℝ) * A) * c + (((k : ℤ) : ℝ) * B) * s) ≤ D0R * U :=
      mul_le_mul_of_nonneg_left hineq D0_posR.le
    have h3 : D0R * U ≤ (UI.r : ℝ) := hU.2
    have h4 : (UI.r : ℝ) < ((add (mul As CI) (mul Bs SI)).l : ℝ) := by exact_mod_cast hgt
    nlinarith [D0_posR]
  unfold applyF
  dsimp only
  rw [if_neg hnot]
  obtain ⟨C1, S1, hstep1, hC1, hS1⟩ :=
    apply_block1_sound (As := As) (Bs := Bs) (UI := UI) (CI := CI) (SI := SI)
      (A := ((sgn * k : ℤ) : ℝ) * A) (B := ((k : ℤ) : ℝ) * B) (U := U)
      hAs hBs hU hC hS hs0 hcs hineq
  -- rewrite the first block expression in terms of As, Bs
  have hstep1' : (if ma As > thr256 then
         let v := sub UI (mul Bs SI)
         let C' : I :=
           if As.l > 0 then ⟨CI.l, min CI.r (div v As).r⟩
           else ⟨max CI.l (div (neg v) (neg As)).l, CI.r⟩
         if C'.r < C'.l then none
         else
           match cutOpt SI (rt (sub (point 1) (sq C'))) with
           | none => none
           | some S1 => some (C', S1)
       else some (CI, SI)) = some (C1, S1) := hstep1
  rw [hstep1']
  dsimp only
  obtain ⟨C2, S2, hstep2, hC2, hS2⟩ :=
    apply_block2_sound (As1 := As) (Bs := Bs) (UI := UI) (C1 := C1) (S1 := S1)
      (A := ((sgn * k : ℤ) : ℝ) * A) (B := ((k : ℤ) : ℝ) * B) (U := U)
      hAs hBs hU hC1 hS1 hc0 hcs hineq
  rw [hstep2]
  exact ⟨C2, S2, rfl, hC2, hS2⟩

end Sphere.Work.M341.Far.Phase
