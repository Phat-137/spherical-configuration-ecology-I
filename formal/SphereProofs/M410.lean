import SphereTasks.Part1B
import SphereTasks.Part3
import SphereTasks.Part4
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Order

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Classical
namespace Sphere.Proofs
open Sphere.Tasks

private lemma inner_eq_sum_coord {n} (X : Points n) (i j : Fin n) :
    ⟪X i, X j⟫ = ∑ a : Fin 3, X i a * X j a := by
  simp [PiLp.inner_apply, mul_comm]

private lemma design7_inner_sum {X : Points 7} (hdes : IsDesign2 X) (i : Fin 7) :
    ∑ j : Fin 7, ⟪X i, X j⟫ = 0 := by
  have hc : (∑ j : Fin 7, X j) = 0 := hdes.1
  calc
    ∑ j : Fin 7, ⟪X i, X j⟫ = ⟪X i, ∑ j : Fin 7, X j⟫ := by
      rw [inner_sum]
    _ = 0 := by simp [hc]

private lemma design7_inner_sq_sum {X : Points 7} (hunit : UnitPoints X) (hdes : IsDesign2 X)
    (i : Fin 7) :
    ∑ j : Fin 7, (⟪X i, X j⟫)^2 = 7/3 := by
  have hmom := hdes.2
  have hcoord := inner_eq_sum_coord X i
  calc
    ∑ j : Fin 7, (⟪X i, X j⟫)^2
        = ∑ j : Fin 7, (∑ a : Fin 3, X i a * X j a)^2 := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hcoord j]
    _ = ∑ j : Fin 7, ∑ a : Fin 3, ∑ b : Fin 3,
          (X i a * X i b) * (X j a * X j b) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [sq, Finset.sum_mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          ring
    _ = ∑ a : Fin 3, ∑ b : Fin 3, (X i a * X i b) * ∑ j : Fin 7, X j a * X j b := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.mul_sum]
    _ = ∑ a : Fin 3, ∑ b : Fin 3,
          (X i a * X i b) * (if a = b then (7/3 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          rw [hmom a b]
          norm_num
    _ = 7/3 := by
          have hnorm : (∑ a : Fin 3, X i a * X i a) = 1 := by
            have h := inner_eq_sum_coord X i i
            rw [real_inner_self_eq_norm_sq, hunit i, one_pow] at h
            exact h.symm
          rw [show (∑ a : Fin 3, ∑ b : Fin 3,
              (X i a * X i b) * (if a = b then (7/3 : ℝ) else 0)) =
              ∑ a : Fin 3, (7/3) * (X i a * X i a) by
            apply Finset.sum_congr rfl
            intro a _
            simp
            ring]
          rw [← Finset.mul_sum, hnorm, mul_one]

private lemma design7_injective {X : Points 7} (hunit : UnitPoints X) (hdes : IsDesign2 X) :
    Function.Injective X := by
  intro i j hij
  by_contra hne
  let f : Fin 7 → ℝ := fun k => ⟪X i, X k⟫
  have hfsum : ∑ k : Fin 7, f k = 0 := by
    simpa [f] using design7_inner_sum hdes i
  have hfsq : ∑ k : Fin 7, (f k)^2 = 7/3 := by
    simpa [f] using design7_inner_sq_sum hunit hdes i
  have hfi : f i = 1 := by
    dsimp [f]
    rw [real_inner_self_eq_norm_sq, hunit i, one_pow]
  have hfj : f j = 1 := by
    dsimp [f]
    rw [hij, real_inner_self_eq_norm_sq, hunit j, one_pow]
  let U : Finset (Fin 7) := (Finset.univ.erase i).erase j
  have hji : j ≠ i := fun h => hne h.symm
  have hUcard : U.card = 5 := by
    simp [U, hji]
  have hsplit : ∀ g : Fin 7 → ℝ,
      ∑ k ∈ U, g k = (∑ k : Fin 7, g k) - g i - g j := by
    intro g
    have hi : i ∈ (Finset.univ : Finset (Fin 7)) := Finset.mem_univ i
    have hj : j ∈ (Finset.univ : Finset (Fin 7)).erase i :=
      Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
    have h1 : (∑ k ∈ (Finset.univ : Finset (Fin 7)).erase i, g k) + g i =
        ∑ k : Fin 7, g k := Finset.sum_erase_add _ _ hi
    have h2 : (∑ k ∈ U, g k) + g j =
        ∑ k ∈ (Finset.univ : Finset (Fin 7)).erase i, g k := by
      simpa [U] using Finset.sum_erase_add
        (s := (Finset.univ : Finset (Fin 7)).erase i) (f := g) hj
    linarith
  have hsumU : ∑ k ∈ U, f k = -2 := by
    rw [hsplit f, hfsum, hfi, hfj]
    norm_num
  have hsqU : ∑ k ∈ U, (f k)^2 = 1/3 := by
    rw [hsplit (fun k => (f k)^2), hfsq, hfi, hfj]
    norm_num
  have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq (s := U)
    (f := fun _ : Fin 7 => (1 : ℝ)) (g := f)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, hUcard, hsumU, hsqU] at hcauchy
  norm_num at hcauchy

private lemma configuration_ring7 (h : design7 ring7) : Configuration ring7 :=
  ⟨design7_injective h.1 h.2, h.1⟩

private lemma inner_mem_Icc {n : ℕ} {Z : Points n} (hZ : UnitPoints Z) (i j : Fin n) :
    ⟪Z i, Z j⟫ ∈ Set.Icc (-1 : ℝ) 1 := by
  have h : |⟪Z i, Z j⟫| ≤ 1 := by
    have h0 := abs_real_inner_le_norm (Z i) (Z j)
    simpa [hZ i, hZ j] using h0
  exact abs_le.mp h

private lemma shiftSum_zero {n : ℕ} (Z : Points n) :
    shiftSum Z 0 = ∑ i : Fin n,
      ((Finset.univ.filter (fun j : Fin n => i < j)).card : ℝ) := by
  simp [shiftSum, Energy, dot]

private lemma shiftSum_zero_eq {n : ℕ} (X Y : Points n) :
    shiftSum X 0 = shiftSum Y 0 := by
  rw [shiftSum_zero X, shiftSum_zero Y]

private lemma energy_hasSum_of_series {n : ℕ} {f : ℝ → ℝ} {c : ℕ → ℝ}
    (hseries : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      HasSum (fun j : ℕ => c j * (1 + t)^j) (f t))
    {Z : Points n} (hZ : UnitPoints Z) :
    HasSum (fun k : ℕ => c k * shiftSum Z k) (Energy (dot f) Z) := by
  have hedge (i j : Fin n) (hij : i < j) :
      HasSum (fun k : ℕ => c k * (1 + dGram Z i j)^k) (f (dGram Z i j)) := by
    exact hseries (dGram Z i j) (inner_mem_Icc hZ i j)
  have hinner (i : Fin n) :
      HasSum (fun k : ℕ => ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          c k * (1 + dGram Z i j)^k)
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), f (dGram Z i j)) := by
    apply hasSum_sum
    intro j hj
    rw [Finset.mem_filter] at hj
    exact hedge i j hj.2
  have houter := hasSum_sum (s := (Finset.univ : Finset (Fin n)))
      (f := fun i k => ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          c k * (1 + dGram Z i j)^k)
      (a := fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          f (dGram Z i j))
      (fun i _ => hinner i)
  have hRHS : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        f (dGram Z i j)) = Energy (dot f) Z := by
    simp [Energy, dot, dGram]
  rw [hRHS] at houter
  refine houter.congr_fun fun k => ?_
  simp only [shiftSum, Energy, dot, dGram, Finset.mul_sum]

private lemma energy_lt_of_winsPowers {n : ℕ} {f : ℝ → ℝ} {c : ℕ → ℝ}
    (hcpos : ∀ j, 0 < j → 0 < c j)
    (hseries : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      HasSum (fun j : ℕ => c j * (1 + t)^j) (f t))
    {X Y : Points n} (hX : UnitPoints X) (hY : UnitPoints Y)
    (hwin : winsPowers X Y) :
    Energy (dot f) Y < Energy (dot f) X := by
  have hXser := energy_hasSum_of_series hseries hX
  have hYser := energy_hasSum_of_series hseries hY
  have hDiff0 := hXser.sub hYser
  have hDiff : HasSum (fun k : ℕ => c k * (shiftSum X k - shiftSum Y k))
      (Energy (dot f) X - Energy (dot f) Y) := by
    refine hDiff0.congr_fun fun k => ?_
    ring
  have hnn : ∀ k : ℕ, 0 ≤ c k * (shiftSum X k - shiftSum Y k) := by
    intro k
    by_cases hk : k = 0
    · subst k
      rw [shiftSum_zero_eq X Y, sub_self, mul_zero]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      exact mul_nonneg (hcpos k hkpos).le (sub_nonneg.mpr (hwin.1 k))
  obtain ⟨j, hjpos, hjlt⟩ := hwin.2
  have hposTerm : 0 < c j * (shiftSum X j - shiftSum Y j) :=
    mul_pos (hcpos j hjpos) (sub_pos.mpr hjlt)
  have hle : c j * (shiftSum X j - shiftSum Y j) ≤
      Energy (dot f) X - Energy (dot f) Y := by
    have h := sum_le_hasSum (s := {j})
      (f := fun k : ℕ => c k * (shiftSum X k - shiftSum Y k))
      (a := Energy (dot f) X - Energy (dot f) Y)
      (fun k _ => hnn k) hDiff
    simpa using h
  linarith

private lemma energy_lt_of_positiveShift_winsPowers {n : ℕ} {f : ℝ → ℝ}
    (hf : positiveShift f (Set.Icc (-1 : ℝ) 1))
    {X Y : Points n} (hX : UnitPoints X) (hY : UnitPoints Y)
    (hwin : winsPowers X Y) :
    Energy (dot f) Y < Energy (dot f) X := by
  rcases hf with ⟨c, hcpos, hseries⟩
  exact energy_lt_of_winsPowers hcpos hseries hX hY hwin

private lemma compare_lt_one {n : ℕ} {X : Points n}
    (hprof : profileOK X) {i j : Fin n} (hij : i < j) :
    ⟪X i, X j⟫ < 1 := by
  have hmean : meanBelow X 1 (if n = 7 then (0.635 : ℝ) else 0.605) := by
    have h0 := hprof.1 ⟨0, by norm_num⟩
    by_cases hn7 : n = 7
    · simpa [profileOK, hn7] using h0
    · simpa [profileOK, hn7] using h0
  unfold meanBelow at hmean
  let A : Finset (Fin n × Fin n) := {(i, j)}
  have hcard : A.card = 1 := by simp [A]
  have hcond : ∀ e ∈ A, e.1 < e.2 := by
    intro e he
    simp [A] at he
    subst he
    exact hij
  have hlt := hmean A hcard hcond
  have hsum : ∑ e ∈ A, dGram X e.1 e.2 = ⟪X i, X j⟫ := by
    simp [A, dGram]
  have ht : (if n = 7 then (0.635 : ℝ) else 0.605) < 1 := by
    by_cases hn7 : n = 7 <;> simp [hn7] <;> norm_num
  rw [hsum] at hlt
  linarith

private lemma injective_of_profile {n : ℕ} {X : Points n}
    (hunit : UnitPoints X) (hprof : profileOK X) : Function.Injective X := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := compare_lt_one hprof hlt
    have hone : ⟪X i, X j⟫ = 1 := by
      rw [hij, real_inner_self_eq_norm_sq, hunit j, one_pow]
    linarith
  · have h := compare_lt_one hprof hgt
    have hone : ⟪X j, X i⟫ = 1 := by
      rw [← hij, real_inner_self_eq_norm_sq, hunit i, one_pow]
    linarith

private lemma combinedTest_zero_singleton {n : ℕ} (X Y : Points n) (k : ℕ) :
    combinedTest X (fun _ => (0 : E)) (fun _ : Fin 1 => Y) (fun _ : Fin 1 => (1 : ℝ)) k =
      (shiftSum X (k + 1) - shiftSum Y (k + 1)) / ((k : ℝ) + 1) := by
  simp [combinedTest, edgePowerD, edgeD]

private lemma positiveShift_profileOK_configuration {n : ℕ} (hn : n = 7 ∨ n = 8)
    (hM405 : M405) (hM409 : M409)
    (X : Points n) (f : ℝ → ℝ) (hf : positiveShift f (Set.Icc (-1 : ℝ) 1))
    (hunit : UnitPoints X)
    (hmin : ∀ Y : Points n, UnitPoints Y → Energy (dot f) X ≤ Energy (dot f) Y) :
    profileOK X ∧ Configuration X := by
  have hprofile : profileOK X := by
    by_contra hnot
    rcases hn with rfl | rfl
    · have hwin := hM409.1 X hunit hnot
      have hYunit : UnitPoints ring7 := hM405.1.1
      have hlt := energy_lt_of_positiveShift_winsPowers hf hunit hYunit hwin
      have hle := hmin ring7 hYunit
      linarith
    · have hwin := hM409.2 X hunit hnot
      have hYunit : UnitPoints qEight := hM405.2.1.2
      have hlt := energy_lt_of_positiveShift_winsPowers hf hunit hYunit hwin
      have hle := hmin qEight hYunit
      linarith
  exact ⟨hprofile, injective_of_profile hunit hprofile, hunit⟩

private lemma not_realizable_of_winsPowers {n : ℕ} (hM402 : M402)
    {X Y0 : Points n} (hXconf : Configuration X) (hYconf : Configuration Y0)
    (hwin : winsPowers X Y0) : ¬Realizable X := by
  intro hreal
  let Y : Fin 1 → Points n := fun _ => Y0
  let w : Fin 1 → ℝ := fun _ => (1 : ℝ)
  have hconfY : ∀ i : Fin 1, Configuration (Y i) ∧ 0 ≤ w i := by
    intro i; exact ⟨hYconf, by simp [w]⟩
  have htan : Tangent X (fun _ : Fin n => (0 : E)) := by
    intro i; simp
  have hnn : ∀ k : ℕ, 0 ≤ combinedTest X (fun _ : Fin n => (0 : E)) Y w k := by
    intro k
    have hct : combinedTest X (fun _ : Fin n => (0 : E)) Y w k =
        (shiftSum X (k + 1) - shiftSum Y0 (k + 1)) / ((k : ℝ) + 1) := by
      simp [combinedTest, edgePowerD, edgeD, Y, w]
    rw [hct]
    apply div_nonneg
    · exact sub_nonneg.mpr (hwin.1 (k + 1))
    · positivity
  have hpos : ∃ k : ℕ, 0 < combinedTest X (fun _ : Fin n => (0 : E)) Y w k := by
    obtain ⟨j, hjpos, hjlt⟩ := hwin.2
    refine ⟨j - 1, ?_⟩
    have hct : combinedTest X (fun _ : Fin n => (0 : E)) Y w (j - 1) =
        (shiftSum X ((j - 1) + 1) - shiftSum Y0 ((j - 1) + 1)) /
          ((((j - 1) : ℕ) : ℝ) + 1) := by
      simp [combinedTest, edgePowerD, edgeD, Y, w]
    have hstep : j - 1 + 1 = j := by omega
    rw [hct, hstep]
    apply div_pos
    · exact sub_pos.mpr hjlt
    · positivity
  exact (hM402 n 1 X (fun _ : Fin n => (0 : E)) Y w hXconf htan hconfY hnn hpos) hreal

private lemma realizable_profileOK {n : ℕ} (hn : n = 7 ∨ n = 8)
    (hM402 : M402) (hM405 : M405) (hM409 : M409)
    (X : Points n) (hreal : Realizable X) : profileOK X := by
  by_contra hnot
  have hXconf : Configuration X := by
    rcases hreal with ⟨V, hVadm, hXmin⟩
    exact hXmin.1
  rcases hn with rfl | rfl
  · have hunit : UnitPoints X := hXconf.2
    have hwin := hM409.1 X hunit hnot
    have hYconf : Configuration ring7 := configuration_ring7 hM405.1
    exact not_realizable_of_winsPowers hM402 hXconf hYconf hwin hreal
  · have hunit : UnitPoints X := hXconf.2
    have hwin := hM409.2 X hunit hnot
    have hYconf : Configuration qEight := hM405.2.1
    exact not_realizable_of_winsPowers hM402 hXconf hYconf hwin hreal

theorem verifiedM410 (hM401 : M401) (hM402 : M402) (hM405 : M405) (hM409 : M409) : M410 := by
  let _ : M401 := hM401
  intro n hn X
  constructor
  · intro hreal
    exact realizable_profileOK hn hM402 hM405 hM409 X hreal
  · intro f hf hunit hmin
    exact positiveShift_profileOK_configuration hn hM405 hM409 X f hf hunit hmin

end Sphere.Proofs
