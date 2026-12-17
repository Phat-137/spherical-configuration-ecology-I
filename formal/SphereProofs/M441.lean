import SphereTasks.Part4

namespace Sphere.Proofs
open Sphere.Tasks
open Sphere
open scoped RealInnerProductSpace BigOperators

private lemma inner_fin3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_sq_eq_coords (p : E) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin3]
  ring

private lemma unit_coords_sq {p : E} (hp : ‖p‖ = 1) :
    p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
  have h := norm_sq_eq_coords p
  rw [hp] at h
  norm_num at h
  exact h.symm

private lemma turn_zero_apply (p : E) : turn 0 1 1 p = p := by
  ext i
  fin_cases i <;> simp [turn, xyz]

private lemma turn_add_apply (a b : ℝ) (p : E) :
    turn a 1 1 (turn b 1 1 p) = turn (a + b) 1 1 p := by
  ext i
  fin_cases i <;> simp [turn, xyz, Real.cos_add, Real.sin_add] <;> ring

private lemma turn_neg_apply (a : ℝ) (p : E) :
    turn (-a) 1 1 (turn a 1 1 p) = p := by
  rw [turn_add_apply]
  have : -a + a = 0 := by ring
  rw [this, turn_zero_apply]

private lemma turn_injective (a : ℝ) : Function.Injective (turn a 1 1 : E → E) := by
  intro p q h
  have h' := congrArg (turn (-a) 1 1) h
  simpa [turn_neg_apply] using h'

private lemma turn_iterate_apply (a : ℝ) (m : ℕ) (p : E) :
    (turn a 1 1)^[m] p = turn ((m : ℝ) * a) 1 1 p := by
  induction m generalizing p with
  | zero =>
      simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul]
      exact (turn_zero_apply p).symm
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      rw [ih]
      rw [turn_add_apply]
      congr 1
      push_cast
      ring

private lemma turn_two_pi_apply (p : E) : turn (2 * Real.pi) 1 1 p = p := by
  ext i
  fin_cases i <;> simp [turn, xyz, Real.cos_two_pi, Real.sin_two_pi]

private lemma turn_eq_self_axis {θ : ℝ} {p : E} (h0 : 0 < θ) (h2 : θ < 2 * Real.pi)
    (h : turn θ 1 1 p = p) : p 0 = 0 ∧ p 1 = 0 := by
  have e0 : Real.cos θ * p 0 - Real.sin θ * p 1 = p 0 := by
    have := congrArg (fun q : E => q 0) h
    simpa [turn, xyz] using this
  have e1 : Real.sin θ * p 0 + Real.cos θ * p 1 = p 1 := by
    have := congrArg (fun q : E => q 1) h
    simpa [turn, xyz] using this
  have hcne : Real.cos θ ≠ 1 := by
    intro hc
    have hlt : -(2 * Real.pi) < θ := by linarith [Real.pi_pos]
    have heq := (Real.cos_eq_one_iff_of_lt_of_lt hlt h2).mp hc
    linarith
  have hc_lt : Real.cos θ < 1 := lt_of_le_of_ne (Real.cos_le_one θ) hcne
  have a0 : (Real.cos θ - 1) * p 0 = Real.sin θ * p 1 := by linarith
  have a1 : Real.sin θ * p 0 = -((Real.cos θ - 1) * p 1) := by linarith
  have hsq : ((Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2) * p 0 = 0 := by
    calc
      ((Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2) * p 0
          = (Real.cos θ - 1) * ((Real.cos θ - 1) * p 0)
              + Real.sin θ * (Real.sin θ * p 0) := by ring
      _ = (Real.cos θ - 1) * (Real.sin θ * p 1)
              + Real.sin θ * (-((Real.cos θ - 1) * p 1)) := by rw [a0, a1]
      _ = 0 := by ring
  have hcoef : 0 < (Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2 := by
    have hcpos : 0 < (Real.cos θ - 1) ^ 2 := by
      apply sq_pos_of_ne_zero
      linarith
    nlinarith [sq_nonneg (Real.sin θ)]
  have hp0 : p 0 = 0 := by
    exact (mul_eq_zero.mp hsq).resolve_left (ne_of_gt hcoef)
  have hp1 : p 1 = 0 := by
    rw [hp0] at e1
    have : (Real.cos θ - 1) * p 1 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by linarith)
  exact ⟨hp0, hp1⟩

private lemma turn_axis_fixed {p : E} (h0 : p 0 = 0) (h1 : p 1 = 0) (θ : ℝ) :
    turn θ 1 1 p = p := by
  ext i
  fin_cases i <;> simp [turn, xyz, h0, h1]

private lemma inner_turn_turn (a b : ℝ) (p : E) :
    ⟪turn a 1 1 p, turn b 1 1 p⟫ =
      (p 0 ^ 2 + p 1 ^ 2) * Real.cos (a - b) + p 2 ^ 2 := by
  rw [inner_fin3]
  simp [turn, xyz, Real.cos_sub]
  ring


private noncomputable def rot (k : ℕ) : E → E := turn (2 * Real.pi / k) 1 1

private lemma rot_iterate_apply (k m : ℕ) (p : E) :
    (rot k)^[m] p = turn ((m : ℝ) * (2 * Real.pi / k)) 1 1 p := by
  simp [rot, turn_iterate_apply]

private lemma rot_axis_fixed {k : ℕ} {p : E} (h0 : p 0 = 0) (h1 : p 1 = 0) :
    rot k p = p := by
  exact turn_axis_fixed h0 h1 _

private lemma rot_fixed_iff_axis {k : ℕ} (hk : 2 ≤ k) {p : E} :
    rot k p = p ↔ p 0 = 0 ∧ p 1 = 0 := by
  constructor
  · intro h
    have hkpos : (0 : ℝ) < k := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num) hk)
    have hθ0 : 0 < 2 * Real.pi / k := by positivity
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hθ2 : 2 * Real.pi / k < 2 * Real.pi := by
      rw [div_lt_iff₀ hkpos]
      nlinarith [Real.pi_pos, hk2]
    exact turn_eq_self_axis hθ0 hθ2 (by simpa [rot] using h)
  · rintro ⟨h0, h1⟩
    exact rot_axis_fixed h0 h1

private lemma rot_iterate_eq_self_iff_axis {k j : ℕ} (hk : 2 ≤ k) (hj0 : 0 < j)
    (hjk : j < k) {p : E} :
    (rot k)^[j] p = p ↔ p 0 = 0 ∧ p 1 = 0 := by
  constructor
  · intro h
    rw [rot_iterate_apply] at h
    have hkpos_nat : 0 < k := lt_of_lt_of_le (by norm_num) hk
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hkpos_nat
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hj0
    have hjlt : (j : ℝ) < k := by exact_mod_cast hjk
    have hθ0 : 0 < (j : ℝ) * (2 * Real.pi / k) := by positivity
    have hθ2 : (j : ℝ) * (2 * Real.pi / k) < 2 * Real.pi := by
      rw [show (j : ℝ) * (2 * Real.pi / k) = 2 * Real.pi * j / k by ring,
        div_lt_iff₀ hkpos]
      nlinarith [Real.pi_pos]
    exact turn_eq_self_axis hθ0 hθ2 h
  · rintro ⟨h0, h1⟩
    rw [rot_iterate_apply]
    exact turn_axis_fixed h0 h1 _

private lemma rot_iterate_k {k : ℕ} (hk : 0 < k) (p : E) :
    (rot k)^[k] p = p := by
  rw [rot_iterate_apply]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h : (k : ℝ) * (2 * Real.pi / k) = 2 * Real.pi := by
    field_simp
  rw [h, turn_two_pi_apply]

private lemma rot_injective (k : ℕ) : Function.Injective (rot k) := by
  exact turn_injective _

private lemma cos_two_pi_div_ge_half {k : ℕ} (hk : 6 ≤ k) :
    (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi / k) := by
  have hkpos_nat : 0 < k := lt_of_lt_of_le (by norm_num) hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hkpos_nat
  have h0 : 0 ≤ 2 * Real.pi / k := by positivity
  have hle : 2 * Real.pi / k ≤ Real.pi / 3 := by
    rw [div_le_div_iff₀ hkpos (by norm_num)]
    have hk6 : (6 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [Real.pi_pos]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) hle
  rw [Real.cos_pi_div_three] at hc
  norm_num at hc
  exact hc

private lemma inner_rot_iterates_ge_half {k : ℕ} (hk : 6 ≤ k) (p : E) (hp : ‖p‖ = 1)
    (j : ℕ) :
    (1 / 2 : ℝ) ≤ ⟪(rot k)^[j] p, (rot k)^[j + 1] p⟫ := by
  rw [rot_iterate_apply, rot_iterate_apply]
  have hinner := inner_turn_turn ((j : ℝ) * (2 * Real.pi / k))
    (((j + 1 : ℕ) : ℝ) * (2 * Real.pi / k)) p
  rw [hinner]
  have hdiff : (j : ℝ) * (2 * Real.pi / k) -
      (((j + 1 : ℕ) : ℝ) * (2 * Real.pi / k)) = -(2 * Real.pi / k) := by
    push_cast
    ring
  rw [hdiff, Real.cos_neg]
  have hcos := cos_two_pi_div_ge_half hk
  have hunit := unit_coords_sq hp
  have hge : (p 0 ^ 2 + p 1 ^ 2) * (1 / 2 : ℝ) ≤
      (p 0 ^ 2 + p 1 ^ 2) * Real.cos (2 * Real.pi / k) := by
    exact mul_le_mul_of_nonneg_left hcos (by positivity)
  nlinarith [hge, hunit, sq_nonneg (p 2)]


private lemma permOfPreserves {n : ℕ} {Y : Points n} (hY : Function.Injective Y)
    {f : E → E} (hf : Function.Injective f) (hpres : Preserves Y f) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, Y (σ i) = f (Y i) := by
  classical
  have h (i : Fin n) : ∃ j, Y j = f (Y i) := by
    have hmem : f (Y i) ∈ Set.range Y := by
      rw [← hpres]
      exact ⟨Y i, ⟨i, rfl⟩, rfl⟩
    simpa only [Set.mem_range] using hmem
  choose σ0 hσ0 using h
  have hinj : Function.Injective σ0 := by
    intro i j hij
    apply hY
    apply hf
    rw [← hσ0 i, ← hσ0 j, hij]
  have hbij : Function.Bijective σ0 := (Finite.injective_iff_bijective).mp hinj
  refine ⟨Equiv.ofBijective σ0 hbij, ?_⟩
  intro i
  exact hσ0 i

private lemma pow_apply_Y {n : ℕ} {Y : Points n} {f : E → E} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i, Y (σ i) = f (Y i)) (j : ℕ) (i : Fin n) :
    Y ((σ ^ j) i) = f^[j] (Y i) := by
  rw [Equiv.Perm.coe_pow]
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [hσ, ih]

private lemma sigma_ne_iff_offaxis {n k : ℕ} {Y : Points n} (hY : Function.Injective Y)
    (hk2 : 2 ≤ k) {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i, Y (σ i) = rot k (Y i)) (i : Fin n) :
    σ i ≠ i ↔ ¬ ((Y i) 0 = 0 ∧ (Y i) 1 = 0) := by
  constructor
  · intro hne haxis
    apply hne
    apply hY
    rw [hσ]
    exact (rot_fixed_iff_axis hk2).mpr haxis
  · intro hoff heq
    apply hoff
    apply (rot_fixed_iff_axis hk2).mp
    rw [← hσ, heq]

private lemma cycleOf_support_card_eq {n k : ℕ} {Y : Points n}
    (hY : Function.Injective Y) (hk2 : 2 ≤ k) {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i, Y (σ i) = rot k (Y i)) {i : Fin n} (hi : σ i ≠ i) :
    ((σ.cycleOf i).support).card = k := by
  classical
  have hpowY : ∀ j : ℕ, Y ((σ ^ j) i) = (rot k)^[j] (Y i) := by
    intro j
    exact pow_apply_Y hσ j i
  have hi_off : ¬ ((Y i) 0 = 0 ∧ (Y i) 1 = 0) :=
    (sigma_ne_iff_offaxis hY hk2 hσ i).mp hi
  have hfix : ∀ j : ℕ, 0 < j → j < k → (σ ^ j) i ≠ i := by
    intro j hj0 hjk h
    apply hi_off
    apply (rot_iterate_eq_self_iff_axis hk2 hj0 hjk).mp
    rw [← hpowY j, h]
  have hkfix : (σ ^ k) i = i := by
    apply hY
    rw [hpowY k]
    exact rot_iterate_k (by omega) (Y i)
  let c := σ.cycleOf i
  have hix : i ∈ c.support := by
    rw [Equiv.Perm.mem_support, Equiv.Perm.cycleOf_apply_self]
    exact hi
  have hcyc : σ.IsCycleOn ↑c.support := by
    simpa [c] using Equiv.Perm.isCycleOn_support_cycleOf σ i
  have hmpos : 0 < c.support.card := Finset.card_pos.mpr ⟨i, hix⟩
  have hmdvd : c.support.card ∣ k := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply (hcyc.pow_apply_eq_pow_apply hix (m := k) (n := 0)).mp
    simpa using hkfix
  have hle : k ≤ c.support.card := by
    by_contra hlt
    have hmk : c.support.card < k := lt_of_not_ge hlt
    have hmne : (σ ^ c.support.card) i ≠ i := hfix _ hmpos hmk
    apply hmne
    have hmod : c.support.card ≡ 0 [MOD c.support.card] :=
      Nat.modEq_zero_iff_dvd.mpr dvd_rfl
    have heq := (hcyc.pow_apply_eq_pow_apply hix (m := c.support.card) (n := 0)).mpr hmod
    simpa using heq
  have hmle : c.support.card ≤ k := Nat.le_of_dvd (by omega) hmdvd
  exact le_antisymm hmle hle

private lemma cycleType_eq_replicate {n k : ℕ} {Y : Points n}
    (hY : Function.Injective Y) (hk2 : 2 ≤ k) {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i, Y (σ i) = rot k (Y i)) :
    σ.cycleType = Multiset.replicate σ.cycleType.card k := by
  classical
  rw [Multiset.eq_replicate]
  refine ⟨by simp, ?_⟩
  intro b hb
  rw [Equiv.Perm.cycleType_def, Multiset.mem_map] at hb
  obtain ⟨c, hc, rfl⟩ := hb
  have hc' : c ∈ σ.cycleFactorsFinset := by
    simpa using hc
  obtain ⟨hc_cyc, hc_act⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc'
  obtain ⟨x, hx⟩ := Equiv.Perm.IsCycle.nonempty_support hc_cyc
  have hcx : c = σ.cycleOf x := Equiv.Perm.cycle_is_cycleOf hx hc'
  have hxσ : σ x ≠ x := by
    have hxmem := Equiv.Perm.mem_support.mp hx
    rw [← hc_act x hx]
    exact hxmem
  have hcard := cycleOf_support_card_eq hY hk2 hσ hxσ
  rw [← hcx] at hcard
  exact hcard

private lemma support_card_eq_mul {n k : ℕ} {Y : Points n}
    (hY : Function.Injective Y) (hk2 : 2 ≤ k) {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i, Y (σ i) = rot k (Y i)) :
    σ.support.card = σ.cycleType.card * k := by
  classical
  have h := Equiv.Perm.sum_cycleType σ
  rw [cycleType_eq_replicate hY hk2 hσ, Multiset.sum_replicate] at h
  rw [← h]
  simp

private lemma support_add_fixed {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.support.card + (Finset.univ.filter (fun i => σ i = i)).card = n := by
  classical
  have hsupp : σ.support = Finset.univ.filter (fun i => ¬ (σ i = i)) := by
    ext i
    simp [Equiv.Perm.mem_support]
  rw [hsupp]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i => σ i = i)
  rw [add_comm]
  simpa using h

private lemma fixed_filter_card_le_two {n k : ℕ} {Y : Points n}
    (hY : Function.Injective Y) (hunit : ∀ i, ‖Y i‖ = 1) (hk2 : 2 ≤ k)
    {σ : Equiv.Perm (Fin n)} (hσ : ∀ i, Y (σ i) = rot k (Y i)) :
    (Finset.univ.filter (fun i => σ i = i)).card ≤ 2 := by
  classical
  let F := Finset.univ.filter (fun i => σ i = i)
  let axisUnit : Finset E := {xyz 0 0 1, xyz 0 0 (-1)}
  have hsubset : F.image Y ⊆ axisUnit := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨i, hiF, rfl⟩ := hp
    have hfix : σ i = i := (Finset.mem_filter.mp hiF).2
    have hYfixed : rot k (Y i) = Y i := by
      have h := hσ i
      rw [hfix] at h
      exact h.symm
    have haxis := (rot_fixed_iff_axis hk2).mp hYfixed
    have hunit := unit_coords_sq (hunit i)
    have hz2 : (Y i 2) ^ 2 = 1 := by nlinarith [haxis.1, haxis.2, hunit]
    have hz : Y i 2 = 1 ∨ Y i 2 = -1 := sq_eq_one_iff.mp hz2
    rcases hz with hz | hz
    · have hy : Y i = xyz 0 0 1 := by
        ext j
        fin_cases j <;> simp [xyz, haxis.1, haxis.2, hz]
      simp [axisUnit, hy]
    · have hy : Y i = xyz 0 0 (-1) := by
        ext j
        fin_cases j <;> simp [xyz, haxis.1, haxis.2, hz]
      simp [axisUnit, hy]
  have himg : (F.image Y).card = F.card := Finset.card_image_of_injective F hY
  calc F.card = (F.image Y).card := himg.symm
    _ ≤ axisUnit.card := Finset.card_le_card hsubset
    _ ≤ 2 := by simpa [axisUnit] using (Finset.card_le_two (a := xyz 0 0 1) (b := xyz 0 0 (-1)))

private lemma orbit_decomp {n k : ℕ} {Y : Points n} (hY : Function.Injective Y)
    (hunit : ∀ i, ‖Y i‖ = 1) (hn : n = 7 ∨ n = 8) (hk2 : 2 ≤ k)
    (hpres : Preserves Y (rot k)) :
    ∃ a b : ℕ, 0 < a ∧ b ≤ 2 ∧ n = a * k + b := by
  classical
  obtain ⟨σ, hσ⟩ := permOfPreserves hY (rot_injective k) hpres
  let F := Finset.univ.filter (fun i => σ i = i)
  have hsum : σ.support.card + F.card = n := by
    simpa [F] using support_add_fixed σ
  have hsuppcard : σ.support.card = σ.cycleType.card * k :=
    support_card_eq_mul hY hk2 hσ
  have hb2 : F.card ≤ 2 := by
    simpa [F] using fixed_filter_card_le_two hY hunit hk2 hσ
  refine ⟨σ.cycleType.card, F.card, ?_, hb2, ?_⟩
  · by_contra h
    have ha0 : σ.cycleType.card = 0 := Nat.eq_zero_of_not_pos h
    have hs0 : σ.support.card = 0 := by rw [hsuppcard, ha0, zero_mul]
    have hle2 : n ≤ 2 := by omega
    rcases hn with rfl | rfl <;> omega
  · omega


private lemma modEq_cases {k r s : ℕ} (hk : 6 ≤ k) (hkle : k ≤ 8)
    (hr : r ≤ 6) (hs : s ≤ 6) (h : r ≡ s [MOD k]) :
    r = s ∨ (r = 0 ∧ s = k) ∨ (r = k ∧ s = 0) := by
  interval_cases k
  · simp [Nat.ModEq] at h; omega
  · simp [Nat.ModEq] at h; omega
  · simp [Nat.ModEq] at h; omega

private lemma not_modEq_succ {k j : ℕ} (hk : 6 ≤ k) (hkle : k ≤ 8) (_hj : j < 6)
    (h : j ≡ j + 1 [MOD k]) : False := by
  interval_cases k <;> simp [Nat.ModEq] at h <;> omega

private lemma not_modEq_shift {k j l : ℕ} (hk : 6 ≤ k) (hkle : k ≤ 8)
    (_hj : j < 6) (_hl : l < 6)
    (h1 : j ≡ l + 1 [MOD k]) (h2 : j + 1 ≡ l [MOD k]) : False := by
  interval_cases k <;> simp [Nat.ModEq] at h1 h2 <;> omega

private noncomputable def pairOf {n : ℕ} (a b : Fin n) : Fin n × Fin n :=
  if a < b then (a, b) else (b, a)

private lemma pairOf_lt {n : ℕ} {a b : Fin n} (h : a ≠ b) :
    (pairOf a b).1 < (pairOf a b).2 := by
  unfold pairOf
  split_ifs with hlt
  · exact hlt
  · exact (lt_or_gt_of_ne h).resolve_left hlt

private lemma pairOf_eq_or {n : ℕ} (a b : Fin n) :
    pairOf a b = (a, b) ∨ pairOf a b = (b, a) := by
  unfold pairOf
  split_ifs <;> simp

private lemma pairOf_unordered {n : ℕ} (a b : Fin n) :
    ({(pairOf a b).1, (pairOf a b).2} : Finset (Fin n)) = {a, b} := by
  unfold pairOf
  split_ifs
  · simp
  · ext x
    simp [or_comm]

private lemma pair_eq_cases {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b)
    (h : ({a, b} : Finset α) = {c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a = c ∨ a = d := by
    have hm : a ∈ ({c, d} : Finset α) := by rw [← h]; simp
    simpa using hm
  have hb : b = c ∨ b = d := by
    have hm : b ∈ ({c, d} : Finset α) := by rw [← h]; simp
    simpa using hm
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (ha.trans hb.symm) hab
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩
  · exact absurd (ha.trans hb.symm) hab

private lemma six_edges_ge_half {n k : ℕ} {Y : Points n}
    (hY : Function.Injective Y) (hunit : ∀ i, ‖Y i‖ = 1)
    (hn : n = 7 ∨ n = 8) (hk : 6 ≤ k) (hpres : Preserves Y (rot k)) :
    ∃ A : Finset (Fin n × Fin n), A.card = 6 ∧
      (∀ e ∈ A, e.1 < e.2) ∧
      (∀ e ∈ A, (1 / 2 : ℝ) ≤ ⟪Y e.1, Y e.2⟫) := by
  classical
  have hk2 : 2 ≤ k := by omega
  obtain ⟨σ, hσ⟩ := permOfPreserves hY (rot_injective k) hpres
  obtain ⟨a, b, ha, hb, hneq⟩ := orbit_decomp hY hunit hn hk2 hpres
  have hkle : k ≤ 8 := by
    have hak : k ≤ a * k := by
      have := Nat.le_mul_of_pos_left k ha
      simpa [mul_comm] using this
    have hn8 : n ≤ 8 := by rcases hn with rfl | rfl <;> omega
    omega
  have hsuppcard : σ.support.card = σ.cycleType.card * k :=
    support_card_eq_mul hY hk2 hσ
  have hsupp_nonempty : σ.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard0 : σ.support.card = 0 := by simp [hemp]
    have hsum := support_add_fixed σ
    have hFle := fixed_filter_card_le_two hY hunit hk2 hσ
    have hnle2 : n ≤ 2 := by omega
    rcases hn with rfl | rfl <;> omega
  obtain ⟨i0, hi0⟩ := hsupp_nonempty
  have hσne : σ i0 ≠ i0 := Equiv.Perm.mem_support.mp hi0
  let c := σ.cycleOf i0
  have hi0c : i0 ∈ c.support := by
    rw [Equiv.Perm.mem_support, Equiv.Perm.cycleOf_apply_self]
    exact hσne
  have hccard : c.support.card = k := by
    simpa [c] using cycleOf_support_card_eq hY hk2 hσ hσne
  have hcyc : σ.IsCycleOn ↑c.support := by
    simpa [c] using Equiv.Perm.isCycleOn_support_cycleOf σ i0
  have hpow_iff (r s : ℕ) : (σ ^ r) i0 = (σ ^ s) i0 ↔ r ≡ s [MOD k] := by
    have h := hcyc.pow_apply_eq_pow_apply hi0c (m := r) (n := s)
    simpa [hccard] using h
  let u : Fin 6 → Fin n := fun j => (σ ^ j.val) i0
  let v : Fin 6 → Fin n := fun j => (σ ^ (j.val + 1)) i0
  have huv_ne : ∀ j : Fin 6, u j ≠ v j := by
    intro j h
    exact not_modEq_succ hk hkle (by omega) ((hpow_iff j.val (j.val + 1)).mp h)
  have hpow_val_eq (r s : ℕ) (hr : r < 6) (hs : s < 6)
      (h : (σ ^ r) i0 = (σ ^ s) i0) : r = s := by
    rcases modEq_cases hk hkle (by omega) (by omega) ((hpow_iff r s).mp h) with h' | h' | h'
    · exact h'
    · omega
    · omega
  let edge : Fin 6 → Fin n × Fin n := fun j => pairOf (u j) (v j)
  have hedgeinj : Function.Injective edge := by
    intro j l hij
    have hunord : ({u j, v j} : Finset (Fin n)) = {u l, v l} := by
      calc
        {u j, v j} = {(pairOf (u j) (v j)).1, (pairOf (u j) (v j)).2} :=
          (pairOf_unordered (u j) (v j)).symm
        _ = {(pairOf (u l) (v l)).1, (pairOf (u l) (v l)).2} := by
          simpa [edge] using congrArg (fun q : Fin n × Fin n =>
            ({q.1, q.2} : Finset (Fin n))) hij
        _ = {u l, v l} := pairOf_unordered (u l) (v l)
    rcases pair_eq_cases (huv_ne j) hunord with hcase | hcase
    · have hvals : j.val = l.val := by
        apply hpow_val_eq j.val l.val (by omega) (by omega)
        exact hcase.1
      exact Fin.ext hvals
    · have hmod1 : j.val ≡ l.val + 1 [MOD k] :=
        (hpow_iff j.val (l.val + 1)).mp hcase.1
      have hmod2 : j.val + 1 ≡ l.val [MOD k] :=
        (hpow_iff (j.val + 1) l.val).mp hcase.2
      exact (not_modEq_shift hk hkle (by omega) (by omega) hmod1 hmod2).elim
  let A : Finset (Fin n × Fin n) := Finset.univ.image edge
  have hcardA : A.card = 6 := by
    rw [Finset.card_image_of_injective _ hedgeinj]
    simp
  have hltA : ∀ e ∈ A, e.1 < e.2 := by
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨j, -, rfl⟩ := he
    exact pairOf_lt (huv_ne j)
  have hinnerA : ∀ e ∈ A, (1 / 2 : ℝ) ≤ ⟪Y e.1, Y e.2⟫ := by
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨j, -, rfl⟩ := he
    have hbase : (1 / 2 : ℝ) ≤ ⟪Y (u j), Y (v j)⟫ := by
      have hyu : Y (u j) = (rot k)^[j.val] (Y i0) := pow_apply_Y hσ j.val i0
      have hyv : Y (v j) = (rot k)^[j.val + 1] (Y i0) := pow_apply_Y hσ (j.val + 1) i0
      rw [hyu, hyv]
      exact inner_rot_iterates_ge_half hk (Y i0) (hunit i0) j.val
    rcases pairOf_eq_or (u j) (v j) with hp | hp
    · simp only [edge]
      rw [hp]
      exact hbase
    · simp only [edge]
      rw [hp, real_inner_comm]
      exact hbase
  exact ⟨A, hcardA, hltA, hinnerA⟩


private lemma profileOK_no_six {n : ℕ} {X : Points n} (hprof : profileOK X)
    {A : Finset (Fin n × Fin n)} (hcard : A.card = 6)
    (hlt : ∀ e ∈ A, e.1 < e.2)
    (hge : ∀ e ∈ A, (1 / 2 : ℝ) ≤ dGram X e.1 e.2) : False := by
  have hmb : meanBelow X 6 (if n = 7 then (0.375 : ℝ) else 0.395) := by
    have hh := hprof.1 (⟨5, by norm_num⟩ : Fin 12)
    have hv : (if n = 7 then
        (![0.635, 0.570, 0.550, 0.475, 0.420, 0.375, 0.340, 0.305, 0.280, 0.280, 0.280, 0.280] : Fin 12 → ℝ)
      else ![0.605, 0.525, 0.480, 0.445, 0.415, 0.395, 0.395, 0.360, 0.360, 0.340, 0.340, 0.340]) ⟨5, by norm_num⟩
        = (if n = 7 then (0.375 : ℝ) else 0.395) := by
      split_ifs <;> simp
    rw [hv] at hh
    exact hh
  have hsumge : (6 : ℝ) * (1 / 2) ≤ ∑ e ∈ A, dGram X e.1 e.2 := by
    calc
      (6 : ℝ) * (1 / 2) = ∑ e ∈ A, (1 / 2 : ℝ) := by
        rw [Finset.sum_const, hcard]
        norm_num
      _ ≤ ∑ e ∈ A, dGram X e.1 e.2 := Finset.sum_le_sum hge
  have hstrict : ∑ e ∈ A, dGram X e.1 e.2 <
      (6 : ℝ) * (if n = 7 then (0.375 : ℝ) else 0.395) := hmb A hcard hlt
  have htle : (if n = 7 then (0.375 : ℝ) else 0.395) ≤ 0.395 := by
    split_ifs <;> norm_num
  nlinarith

theorem verifiedM441 (hM410 : M410) : M441 := by
  classical
  intro n hn X k hreal hrot
  rcases hrot with ⟨hk2, Q, hQpres⟩
  have hprof : profileOK X := (hM410 n hn X).1 hreal
  obtain ⟨V, hAdm, hMin⟩ := hreal
  have hconf : Configuration X := hMin.1
  let Y : Points n := fun i => Q (X i)
  have hYinj : Function.Injective Y := by
    intro i j h
    exact hconf.1 (Q.injective h)
  have hunit : ∀ i, ‖Y i‖ = 1 := by
    intro i
    change ‖Q (X i)‖ = 1
    rw [Q.norm_map]
    exact hconf.2 i
  have hpres : Preserves Y (rot k) := by
    simpa [Y, rot] using hQpres
  have hsix : k ≤ 5 := by
    by_contra hknot
    have hk6 : 6 ≤ k := by omega
    obtain ⟨A, hcard, hlt, hinner⟩ := six_edges_ge_half hYinj hunit hn hk6 hpres
    have hge : ∀ e ∈ A, (1 / 2 : ℝ) ≤ dGram X e.1 e.2 := by
      intro e he
      have hi := hinner e he
      have heq : dGram X e.1 e.2 = ⟪Y e.1, Y e.2⟫ := by
        rw [dGram]
        change ⟪X e.1, X e.2⟫ = ⟪Q (X e.1), Q (X e.2)⟫
        exact (Q.inner_map_map (X e.1) (X e.2)).symm
      rw [heq]
      exact hi
    exact profileOK_no_six hprof hcard hlt hge
  exact ⟨hsix, orbit_decomp hYinj hunit hn hk2 hpres⟩

end Sphere.Proofs
