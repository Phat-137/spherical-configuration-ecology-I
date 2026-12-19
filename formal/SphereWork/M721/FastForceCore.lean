import SphereWork.M721.FastForce
import SphereWork.M721.ForceRowScaling
import SphereWork.M721.TailOwners
import SphereWork.M721.OutsideFirstTransfer
import SphereWork.M721.OutsideConstantForce
import SphereWork.M721.ForceRealTerms
import SphereWork.M721.FirstDegreeReduction
import SphereWork.M721.PrescribedFirstDegree
import SphereWork.M721.RegionRoots

/-! Real-semantics soundness of `FastForce.fastRetainedPassW`.
Connects every pure-`Nat` / `mulNI` / `mulSym` / `ninv` check and per-leaf
tail cutoff directly to the existing cached real-semantics theorems
(`integerPosCert_sound`, `diagonal_ticks_nonnegative`, `outside_Q0_nonneg_*`,
`outside_Q1_strict_of_enclosed`, `lowerCompletePacket_sound`,
`finite_scaled_rows_correct`, `force_tail_of_owner_certificates`,
`divided_tail_L_from_w`, `tail_C_ratio_lower`, `actual_table_raw_force`,
`firstDegree_mirror_formula`). -/
noncomputable section
namespace Sphere.Proofs.M721Work.TickForce
open Sphere.Tasks FastOps

lemma nsubI_sound {a b : NN} {x y : ℝ} (ha : a.encloses x) (hb : b.encloses y) :
    (nsubI a b).encloses (x - y) := by
  unfold nsubI Dyadic.encloses
  push_cast
  simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
  rw [mul_sub]
  exact ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

lemma flo_sound {a : Dyadic} {x : ℝ} (ha : a.encloses x) : (flo a).encloses (Dyadic.tickValue a.lo) :=
  Dyadic.exactTick_sound a.lo

lemma fhi_sound {a : Dyadic} {x : ℝ} (ha : a.encloses x) : (fhi a).encloses (Dyadic.tickValue a.hi) :=
  Dyadic.exactTick_sound a.hi

lemma flo_le {a : Dyadic} {x : ℝ} (ha : a.encloses x) : Dyadic.tickValue a.lo ≤ x :=
  Dyadic.lower_value ha

lemma le_fhi {a : Dyadic} {x : ℝ} (ha : a.encloses x) : x ≤ Dyadic.tickValue a.hi :=
  Dyadic.upper_value ha

lemma fastPos3B_sound {a b cc w f g : I} {va vb vc vw vf vg : ℝ}
    (h : fastPos3B a b cc w f g = true)
    (ha : a.encloses va) (hb : b.encloses vb) (hc : cc.encloses vc)
    (hw : w.encloses vw) (hf : f.encloses vf) (hg : g.encloses vg)
    {x y z : ℝ} (hxyz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < quad3 va vb vc vw vf vg x y z := by
  unfold fastPos3B at h
  dsimp only at h
  split_ifs at h with h1 h2
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, imul_eq] at h1 h2
    have hpos : 0 < a.lo ∧ 0 < b.lo ∧ 0 < cc.lo := ⟨h1.1.1, h1.1.2, h1.2⟩
    have hmin : 0 < a.lo * b.lo - w.lo * w.lo ∧ 0 < a.lo * b.lo - w.hi * w.hi := h2
    simp only [Bool.and_eq_true, decide_eq_true_eq, imul_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨d000, d001⟩, d010⟩, d011⟩, d100⟩, d101⟩, d110⟩, d111⟩ := h
    have hcert : integerPosCert ⟨a, b, cc, w, f, g⟩ := by
      refine ⟨hpos.1, hpos.2.1, hpos.2.2, ?_, ?_⟩
      · intro i; fin_cases i
        · change 0 < a.lo * b.lo - w.lo ^ 2; rw [pow_two]; exact hmin.1
        · change 0 < a.lo * b.lo - w.hi ^ 2; rw [pow_two]; exact hmin.2
      · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k
        · change 0 < intDet3 a.lo b.lo cc.lo w.lo f.lo g.lo; unfold intDet3; convert d000 using 1; ring
        · change 0 < intDet3 a.lo b.lo cc.lo w.lo f.lo g.hi; unfold intDet3; convert d001 using 1; ring
        · change 0 < intDet3 a.lo b.lo cc.lo w.lo f.hi g.lo; unfold intDet3; convert d010 using 1; ring
        · change 0 < intDet3 a.lo b.lo cc.lo w.lo f.hi g.hi; unfold intDet3; convert d011 using 1; ring
        · change 0 < intDet3 a.lo b.lo cc.lo w.hi f.lo g.lo; unfold intDet3; convert d100 using 1; ring
        · change 0 < intDet3 a.lo b.lo cc.lo w.hi f.lo g.hi; unfold intDet3; convert d101 using 1; ring
        · change 0 < intDet3 a.lo b.lo cc.lo w.hi f.hi g.lo; unfold intDet3; convert d110 using 1; ring
        · change 0 < intDet3 a.lo b.lo cc.lo w.hi f.hi g.hi; unfold intDet3; convert d111 using 1; ring
    exact integerPosCert_sound hcert ha hb hc hw hf hg hxyz

lemma fastDiag3B_sound {a b cc w f g : I} {va vb vc vw vf vg : ℝ}
    (h : fastDiag3B a b cc w f g = true)
    (ha : a.encloses va) (hb : b.encloses vb) (hc : cc.encloses vc)
    (hw : w.encloses vw) (hf : f.encloses vf) (hg : g.encloses vg)
    (x y z : ℝ) : 0 ≤ quad3 va vb vc vw vf vg x y z := by
  have ht := of_decide_eq_true h
  exact diagonal_ticks_nonnegative (M := ⟨a, b, cc, w, f, g⟩)
    ht.1 ht.2.1 ht.2.2.1 ⟨ht.2.2.2.1, ht.2.2.2.2.1⟩
    ⟨ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1⟩ ⟨ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2⟩
    ha hb hc hw hf hg x y z

lemma fastTightenC_sound {src_i p_i s_i l_i : NN} {rLo : Nat} {out : I}
    {src p S L ratio : ℝ}
    (h : fastTightenC src_i p_i s_i l_i rLo = some out)
    (hsrc : src_i.encloses src) (hp : p_i.encloses p)
    (hS : s_i.encloses S) (hL : l_i.encloses L)
    (hr : (rLo : ℝ) ≤ Dyadic.scale * ratio)
    (hSL : ratio * S ≤ L) (hS0 : 0 ≤ S) :
    out.encloses (src * L - p * S) := by
  unfold fastTightenC at h; dsimp only at h
  split_ifs at h with hle
  simp only [Option.some.injEq] at h; subst h
  have hraw := nsubI_sound (nmul_sound hsrc hL) (nmul_sound hp hS)
  have htlo_le : ((mulNI s_i (nsubI (nmul src_i ⟨rLo, rLo⟩) p_i)).lo : ℝ) ≤ Dyadic.scale * (src * L - p * S) := by
    have hlo_encl : (⟨rLo, rLo⟩ : NN).encloses ((rLo : ℝ) / Dyadic.scale) := by
      unfold NN.encloses; rw [mul_div_cancel₀ _ Dyadic.scale_pos.ne']; exact ⟨le_rfl, le_rfl⟩
    have hm := mulNI_sound hS (nsubI_sound (nmul_sound hsrc hlo_encl) hp)
    have h1 := hm.1
    have hS_nn : 0 ≤ S := hS0
    have hr_le : (rLo : ℝ) / Dyadic.scale ≤ ratio := (div_le_iff₀ Dyadic.scale_pos).mpr (by linarith)
    have hsrc_nn : 0 ≤ src := by
      have := (Nat.cast_nonneg src_i.lo).trans hsrc.1; nlinarith [Dyadic.scale_pos]
    have hineq : S * (src * ((rLo : ℝ) / Dyadic.scale) - p) ≤ src * L - p * S := by
      have h1' := mul_le_mul_of_nonneg_left hr_le hsrc_nn
      have h2' := mul_le_mul_of_nonneg_left hSL hsrc_nn
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left hineq Dyadic.scale_pos.le)
  refine ⟨?_, hraw.2⟩
  rw [imax_eq]
  change ((max (nsubI (nmul src_i l_i) (nmul p_i s_i)).lo
    (mulNI s_i (nsubI (nmul src_i ⟨rLo, rLo⟩) p_i)).lo : ℤ) : ℝ) ≤ _
  rcases le_total (nsubI (nmul src_i l_i) (nmul p_i s_i)).lo
      (mulNI s_i (nsubI (nmul src_i ⟨rLo, rLo⟩) p_i)).lo with hc | hc
  · rw [max_eq_right hc]; exact htlo_le
  · rw [max_eq_left hc]; exact hraw.1

lemma fastMkSig_sound {t0lo d tjHi : Nat} {S L : NN} {t w T W : ℝ}
    (h : fastMkSig t0lo d tjHi = some (S, L))
    (hd1 : 2 ≤ d) (hd50 : d ≤ 50) (ht0pos : 0 < t0lo)
    (hT : (t0lo : ℝ) ≤ Dyadic.scale * T)
    (hTW : Dyadic.scale * (t + w) ≤ (tjHi : ℝ))
    (ht : 0 ≤ t) (hw : 0 ≤ w) :
    (∀ n, d ≤ n → S.encloses (pairS t w n / pairS T W n)) ∧
    (∀ n, d ≤ n → L.encloses (pairL t w n / pairS T W n)) := by
  unfold fastMkSig at h; dsimp only at h
  split_ifs at h with hbad
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  set sigHi := (tjHi * 1099511627776 + t0lo - 1) / t0lo
  set σ : ℝ := (sigHi : ℝ) / Dyadic.scale
  have hS40 : Dyadic.scale = (S40 : ℝ) := by norm_num [Dyadic.scale, Dyadic.S, S40]
  have ht0R : (0 : ℝ) < (t0lo : ℝ) := by exact_mod_cast ht0pos
  have hTpos : 0 < T := pos_of_mul_pos_right (ht0R.trans_le hT) Dyadic.scale_pos.le
  have hsig_lt_N : sigHi * d < (d - 1) * 1099511627776 := by
    have hb : Nat.ble ((d - 1) * 1099511627776) (sigHi * d) = false := by
      cases hc : Nat.ble ((d - 1) * 1099511627776) (sigHi * d)
      · rfl
      · exact absurd hc hbad
    by_contra hge
    have := Nat.ble_eq.mpr (Nat.le_of_not_lt hge); rw [hb] at this; exact Bool.noConfusion this
  have hstart : (((d - 1 : Nat) : ℝ) + 1) * σ ≤ ((d - 1 : Nat) : ℝ) := by
    have hR : (sigHi : ℝ) * (d : ℝ) ≤ ((d - 1 : Nat) : ℝ) * Dyadic.scale := by
      rw [hS40]; exact_mod_cast hsig_lt_N.le
    have hdm : (((d - 1 : Nat) : ℝ) + 1) = (d : ℝ) := by exact_mod_cast (by omega : d - 1 + 1 = d)
    rw [hdm]; dsimp [σ]; rw [mul_div_assoc']; exact (div_le_iff₀ Dyadic.scale_pos).mpr (by linarith)
  have hσ0 : 0 ≤ σ := div_nonneg (Nat.cast_nonneg _) Dyadic.scale_pos.le
  have hσ1 : σ ≤ 1 := by
    have hdm : (((d - 1 : Nat) : ℝ) + 1) = (d : ℝ) := by exact_mod_cast (by omega : d - 1 + 1 = d)
    have : (d : ℝ) * σ ≤ (d : ℝ) := by rw [← hdm]; linarith [hstart]
    nlinarith [show (0 : ℝ) < (d : ℝ) by exact_mod_cast (by omega : 0 < d)]
  have hbase : t + w ≤ σ * T := by
    have hq : t0lo * sigHi + (tjHi * 1099511627776 + t0lo - 1) % t0lo = tjHi * 1099511627776 + t0lo - 1 :=
      Nat.div_add_mod _ _
    have hr := Nat.mod_lt (tjHi * 1099511627776 + t0lo - 1) ht0pos
    rw [mul_comm] at hq
    have hceilN : tjHi * 1099511627776 ≤ sigHi * t0lo := by omega
    have hceilR : (tjHi : ℝ) * Dyadic.scale ≤ (sigHi : ℝ) * (t0lo : ℝ) := by
      rw [hS40]; exact_mod_cast hceilN
    have h1 : (Dyadic.scale * (t + w)) * Dyadic.scale ≤ (sigHi : ℝ) * (Dyadic.scale * T) :=
      (mul_le_mul_of_nonneg_right hTW Dyadic.scale_pos.le).trans
        (hceilR.trans (mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)))
    have h2 : Dyadic.scale * (t + w) ≤ (sigHi : ℝ) * T :=
      Dyadic.cancelRight Dyadic.scale_pos (by linarith)
    dsimp [σ]; rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ Dyadic.scale_pos).mpr (by linarith)
  have hsig_encl : (⟨0, sigHi⟩ : NN).encloses σ := by
    unfold NN.encloses; rw [mul_div_cancel₀ _ Dyadic.scale_pos.ne']
    exact ⟨by simp [σ], le_rfl⟩
  have hy := npow_sound hsig_encl (by omega : d - 1 < 256)
  have hS_encl : (⟨0, ((npow ⟨0, sigHi⟩ (d - 1)).hi * sigHi + 1099511627775) >>> 40⟩ : NN).encloses (σ ^ d) := by
    have hm := nmul_sound hy hsig_encl
    rw [show σ ^ (d - 1) * σ = σ ^ d by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]] at hm
    exact ⟨mul_nonneg Dyadic.scale_pos.le (pow_nonneg hσ0 d), hm.2⟩
  have hL_encl : (⟨0, ((npow ⟨0, sigHi⟩ (d - 1)).hi * d * 1099511627776 + t0lo - 1) / t0lo⟩ : NN).encloses
      ((((d - 1 : Nat) : ℝ) + 1) * σ ^ (d - 1) / T) := by
    have hdm : (((d - 1 : Nat) : ℝ) + 1) = (d : ℝ) := by exact_mod_cast (by omega : d - 1 + 1 = d)
    rw [hdm]
    refine ⟨by simp; exact mul_nonneg Dyadic.scale_pos.le (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hσ0 _)) hTpos.le), ?_⟩
    set A := (npow ⟨0, sigHi⟩ (d - 1)).hi * d * 1099511627776
    set Q := (A + t0lo - 1) / t0lo
    have hceilN : A ≤ Q * t0lo := by
      have hq := Nat.div_add_mod (A + t0lo - 1) t0lo
      have hr := Nat.mod_lt (A + t0lo - 1) ht0pos
      rw [mul_comm] at hq
      have h1 : A + (t0lo - 1) = A + t0lo - 1 := (Nat.add_sub_assoc ht0pos A).symm
      have h2 : (A + t0lo - 1) % t0lo + Q * t0lo ≤ (t0lo - 1) + Q * t0lo :=
        Nat.add_le_add_right (Nat.le_pred_of_lt hr) (Q * t0lo)
      have h3 : Q * t0lo + (A + t0lo - 1) % t0lo ≤ Q * t0lo + (t0lo - 1) := by
        rw [Nat.add_comm (Q * t0lo), Nat.add_comm (Q * t0lo)]; exact h2
      exact Nat.le_of_add_le_add_right (h1.trans_le (hq.symm.trans_le h3))
    have hceilR : ((npow ⟨0, sigHi⟩ (d - 1)).hi : ℝ) * (d : ℝ) * Dyadic.scale ≤ (Q : ℝ) * (t0lo : ℝ) := by
      rw [hS40]; exact_mod_cast hceilN
    have h1 : (Dyadic.scale * ((d : ℝ) * σ ^ (d - 1))) * Dyadic.scale ≤ (Q : ℝ) * (Dyadic.scale * T) := by
      have hy2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hy.2 (Nat.cast_nonneg d)) Dyadic.scale_pos.le
      calc (Dyadic.scale * ((d : ℝ) * σ ^ (d - 1))) * Dyadic.scale
          = (Dyadic.scale * σ ^ (d - 1)) * (d : ℝ) * Dyadic.scale := by ring
        _ ≤ ((npow ⟨0, sigHi⟩ (d - 1)).hi : ℝ) * (d : ℝ) * Dyadic.scale := hy2
        _ ≤ (Q : ℝ) * (t0lo : ℝ) := hceilR
        _ ≤ (Q : ℝ) * (Dyadic.scale * T) := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg Q)
    have h2 : Dyadic.scale * ((d : ℝ) * σ ^ (d - 1)) ≤ (Q : ℝ) * T :=
      Dyadic.cancelRight Dyadic.scale_pos (by linarith)
    rw [mul_div_assoc']; exact (div_le_iff₀ hTpos).mpr h2
  constructor
  · intro n hn
    have hle := pairS_tail_ratio (W := W) ht hw hTpos hσ0 hσ1 hbase hn
    have hnn : 0 ≤ pairS t w n / pairS T W n :=
      div_nonneg (pair_nonnegative w ht n).1 ((pow_pos hTpos n).trans_le (pairS_lower hTpos.le n)).le
    exact ⟨by simp; exact mul_nonneg Dyadic.scale_pos.le hnn,
      (mul_le_mul_of_nonneg_left hle Dyadic.scale_pos.le).trans hS_encl.2⟩
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
    rw [add_comm 1 m]
    have hmn : d - 1 ≤ m := by omega
    have hle := pairL_tail_ratio (W := W) ht hw hTpos hσ0 hσ1 hbase hstart hmn
    have hnn : 0 ≤ pairL t w (m + 1) / pairS T W (m + 1) :=
      div_nonneg (pair_nonnegative w ht (m + 1)).2 ((pow_pos hTpos (m + 1)).trans_le (pairS_lower hTpos.le (m + 1))).le
    exact ⟨by simp; exact mul_nonneg Dyadic.scale_pos.le hnn,
      (mul_le_mul_of_nonneg_left hle Dyadic.scale_pos.le).trans hL_encl.2⟩

structure NFContains (A : NFState) (t : Fin 11 → ℝ) (w : Fin 6 → ℝ) (n : Nat) : Prop where
  hs0 : A.s0.encloses (pairS (t 0) (w 0) n / ((7 : ℝ) / 5) ^ n)
  hl0 : A.l0.encloses (pairL (t 0) (w 0) n / ((7 : ℝ) / 5) ^ n)
  hs1 : A.s1.encloses (pairS (t 1) (w 1) n / ((7 : ℝ) / 5) ^ n)
  hl1 : A.l1.encloses (pairL (t 1) (w 1) n / ((7 : ℝ) / 5) ^ n)
  hs2 : A.s2.encloses (pairS (t 2) (w 2) n / ((7 : ℝ) / 5) ^ n)
  hl2 : A.l2.encloses (pairL (t 2) (w 2) n / ((7 : ℝ) / 5) ^ n)
  hs3 : A.s3.encloses (pairS (t 3) (w 3) n / ((7 : ℝ) / 5) ^ n)
  hl3 : A.l3.encloses (pairL (t 3) (w 3) n / ((7 : ℝ) / 5) ^ n)
  hs4 : A.s4.encloses (pairS (t 4) (w 4) n / ((7 : ℝ) / 5) ^ n)
  hl4 : A.l4.encloses (pairL (t 4) (w 4) n / ((7 : ℝ) / 5) ^ n)
  hs5 : A.s5.encloses (pairS (t 5) (w 5) n / ((7 : ℝ) / 5) ^ n)
  hl5 : A.l5.encloses (pairL (t 5) (w 5) n / ((7 : ℝ) / 5) ^ n)
  hs6 : A.s6.encloses ((t 6) ^ n / ((7 : ℝ) / 5) ^ n)
  hs7 : A.s7.encloses ((t 7) ^ n / ((7 : ℝ) / 5) ^ n)
  hs8 : A.s8.encloses ((t 8) ^ n / ((7 : ℝ) / 5) ^ n)
  hs9 : A.s9.encloses ((t 9) ^ n / ((7 : ℝ) / 5) ^ n)
  hs10 : A.s10.encloses ((t 10) ^ n / ((7 : ℝ) / 5) ^ n)

lemma nstep_sound {ti wi si li : NN} {t w : ℝ} {n : Nat}
    (ht : ti.encloses t) (hw : wi.encloses (w ^ 2))
    (hs : si.encloses (pairS t w n / ((7 : ℝ) / 5) ^ n))
    (hl : li.encloses (pairL t w n / ((7 : ℝ) / 5) ^ n)) :
    (nstep ti wi si li).1.encloses (pairS t w (n + 1) / ((7 : ℝ) / 5) ^ (n + 1)) ∧
    (nstep ti wi si li).2.encloses (pairL t w (n + 1) / ((7 : ℝ) / 5) ^ (n + 1)) := by
  have h1 := ndivG_sound (nadd_sound (nmul_sound ht hs) (nmul_sound hw hl))
  have h2 := ndivG_sound (nadd_sound hs (nmul_sound ht hl))
  have g0 : ((7 : ℝ) / 5) ≠ 0 := by norm_num
  have e1 : (t * (pairS t w n / ((7 : ℝ) / 5) ^ n) + w ^ 2 * (pairL t w n / ((7 : ℝ) / 5) ^ n)) / ((7 : ℝ) / 5) =
      pairS t w (n + 1) / ((7 : ℝ) / 5) ^ (n + 1) := by
    rw [pairS_succ, pow_succ ((7 : ℝ) / 5) n]; field_simp [g0]
  have e2 : (pairS t w n / ((7 : ℝ) / 5) ^ n + t * (pairL t w n / ((7 : ℝ) / 5) ^ n)) / ((7 : ℝ) / 5) =
      pairL t w (n + 1) / ((7 : ℝ) / 5) ^ (n + 1) := by
    rw [pairL_succ, pow_succ ((7 : ℝ) / 5) n]; field_simp [g0]
  exact ⟨e1 ▸ h1, e2 ▸ h2⟩

lemma nspec_sound {si ti : NN} {t : ℝ} {n : Nat}
    (ht : ti.encloses t) (hs : si.encloses (t ^ n / ((7 : ℝ) / 5) ^ n)) :
    (ndivG (nmul si ti)).encloses (t ^ (n + 1) / ((7 : ℝ) / 5) ^ (n + 1)) := by
  have h := ndivG_sound (nmul_sound hs ht)
  have g0 : ((7 : ℝ) / 5) ≠ 0 := by norm_num
  have e : (t ^ n / ((7 : ℝ) / 5) ^ n * t) / ((7 : ℝ) / 5) = t ^ (n + 1) / ((7 : ℝ) / 5) ^ (n + 1) := by
    rw [pow_succ, pow_succ]; field_simp [g0]
  exact e ▸ h

lemma nfInit_sound (t : Fin 11 → ℝ) (w : Fin 6 → ℝ) : NFContains nfInit t w 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [nfInit, pairS, pairL, pairState, none_sound, nzero_sound]

lemma nfStep_sound {t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 w0 w1 w2 w3 w4 w5 : NN}
    {tr : Fin 11 → ℝ} {wr : Fin 6 → ℝ} {A : NFState} {n : Nat}
    (ht0 : t0.encloses (tr 0)) (ht1 : t1.encloses (tr 1)) (ht2 : t2.encloses (tr 2))
    (ht3 : t3.encloses (tr 3)) (ht4 : t4.encloses (tr 4)) (ht5 : t5.encloses (tr 5))
    (ht6 : t6.encloses (tr 6)) (ht7 : t7.encloses (tr 7)) (ht8 : t8.encloses (tr 8))
    (ht9 : t9.encloses (tr 9)) (ht10 : t10.encloses (tr 10))
    (hw0 : w0.encloses (wr 0 ^ 2)) (hw1 : w1.encloses (wr 1 ^ 2)) (hw2 : w2.encloses (wr 2 ^ 2))
    (hw3 : w3.encloses (wr 3 ^ 2)) (hw4 : w4.encloses (wr 4 ^ 2)) (hw5 : w5.encloses (wr 5 ^ 2))
    (hA : NFContains A tr wr n) :
    NFContains (nfStep t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 w0 w1 w2 w3 w4 w5 A) tr wr (n + 1) :=
  ⟨(nstep_sound ht0 hw0 hA.hs0 hA.hl0).1, (nstep_sound ht0 hw0 hA.hs0 hA.hl0).2,
   (nstep_sound ht1 hw1 hA.hs1 hA.hl1).1, (nstep_sound ht1 hw1 hA.hs1 hA.hl1).2,
   (nstep_sound ht2 hw2 hA.hs2 hA.hl2).1, (nstep_sound ht2 hw2 hA.hs2 hA.hl2).2,
   (nstep_sound ht3 hw3 hA.hs3 hA.hl3).1, (nstep_sound ht3 hw3 hA.hs3 hA.hl3).2,
   (nstep_sound ht4 hw4 hA.hs4 hA.hl4).1, (nstep_sound ht4 hw4 hA.hs4 hA.hl4).2,
   (nstep_sound ht5 hw5 hA.hs5 hA.hl5).1, (nstep_sound ht5 hw5 hA.hs5 hA.hl5).2,
   nspec_sound ht6 hA.hs6, nspec_sound ht7 hA.hs7, nspec_sound ht8 hA.hs8,
   nspec_sound ht9 hA.hs9, nspec_sound ht10 hA.hs10⟩

lemma nfLoop_sound (m k : Nat) {t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 w0 w1 w2 w3 w4 w5 : NN}
    {tr : Fin 11 → ℝ} {wr : Fin 6 → ℝ} {chk : Nat → NFState → Bool} {A : NFState}
    (ht0 : t0.encloses (tr 0)) (ht1 : t1.encloses (tr 1)) (ht2 : t2.encloses (tr 2))
    (ht3 : t3.encloses (tr 3)) (ht4 : t4.encloses (tr 4)) (ht5 : t5.encloses (tr 5))
    (ht6 : t6.encloses (tr 6)) (ht7 : t7.encloses (tr 7)) (ht8 : t8.encloses (tr 8))
    (ht9 : t9.encloses (tr 9)) (ht10 : t10.encloses (tr 10))
    (hw0 : w0.encloses (wr 0 ^ 2)) (hw1 : w1.encloses (wr 1 ^ 2)) (hw2 : w2.encloses (wr 2 ^ 2))
    (hw3 : w3.encloses (wr 3 ^ 2)) (hw4 : w4.encloses (wr 4 ^ 2)) (hw5 : w5.encloses (wr 5 ^ 2))
    (hA : NFContains A tr wr (k - 1))
    (hloop : nfLoop k t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 w0 w1 w2 w3 w4 w5 chk A m = true)
    (hk : 1 ≤ k) :
    ∀ n, k ≤ n → n < k + m → ∃ St : NFState, NFContains St tr wr n ∧ chk n St = true := by
  induction m generalizing k A with
  | zero => intro n h1 h2; omega
  | succ m ih =>
    unfold nfLoop at hloop; dsimp only at hloop
    split_ifs at hloop with hc
    have hstep := nfStep_sound ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 hw0 hw1 hw2 hw3 hw4 hw5 hA
    rw [Nat.sub_add_cancel hk] at hstep
    intro n hkn hnm
    by_cases heq : n = k
    · subst n; exact ⟨_, hstep, hc⟩
    · exact ih (k + 1) (by simpa using hstep) hloop (by omega) n (by omega) (by omega)

lemma nat_le_of_not_ble {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  by_contra hle
  have := Nat.ble_eq.mpr (Nat.le_of_not_lt hle)
  rw [h] at this; exact Bool.noConfusion this

lemma int_pos_of_not_le {x : ℤ} (h : ¬ decide (x ≤ 0) = true) : 0 < x := by
  have : ¬ x ≤ 0 := fun hx => h (decide_eq_true hx)
  omega

lemma sym_eq_of_fsym (a : Dyadic) :
    (⟨Int.negOfNat (fsym a).hi.toNat, .ofNat (fsym a).hi.toNat⟩ : Dyadic) = fsym a := by
  unfold fsym fmag
  dsimp only
  cases m : (match a.lo, a.hi with
    | .ofNat _, .ofNat h => h
    | .negSucc l, .negSucc _ => l + 1
    | .negSucc l, .ofNat h => nmax (l + 1) h
    | .ofNat _, .negSucc _ => 0) with
  | zero => rfl
  | succ k => rfl

lemma nmul_sym_bound {x : ℝ} {sm : Nat} {a : NN}
    (ha : a.encloses x) (h0 : 0 ≤ x) :
    (⟨0, .ofNat ((a.hi * sm + 1099511627775) >>> 40)⟩ : I).encloses (x * (sm : ℝ) / Dyadic.scale) := by
  have hS : Dyadic.scale = (S40 : ℝ) := by norm_num [Dyadic.scale, Dyadic.S, S40]
  have hSpos : (0 : ℝ) < (S40 : ℝ) := by norm_num [S40]
  have hhiN : a.hi * sm ≤ ((a.hi * sm + 1099511627775) >>> 40) * S40 := by
    rw [Nat.shiftRight_eq_div_pow, ← S40_eq_pow]; unfold S40; omega
  have hhiR : (a.hi : ℝ) * (sm : ℝ) ≤ (((a.hi * sm + 1099511627775) >>> 40 : Nat) : ℝ) * (S40 : ℝ) := by
    exact_mod_cast hhiN
  constructor
  · change (0 : ℝ) ≤ Dyadic.scale * (x * (sm : ℝ) / Dyadic.scale)
    rw [mul_div_cancel₀ _ Dyadic.scale_pos.ne']
    exact mul_nonneg h0 (Nat.cast_nonneg sm)
  · change Dyadic.scale * (x * (sm : ℝ) / Dyadic.scale) ≤
      (((a.hi * sm + 1099511627775) >>> 40 : Nat) : ℝ)
    rw [mul_div_cancel₀ _ Dyadic.scale_pos.ne']
    apply Dyadic.cancelRight hSpos
    have h1 := mul_le_mul_of_nonneg_right ha.2 (Nat.cast_nonneg sm)
    calc x * (sm : ℝ) * (S40 : ℝ)
        = (Dyadic.scale * x) * (sm : ℝ) := by rw [hS]; ring
      _ ≤ (a.hi : ℝ) * (sm : ℝ) := h1
      _ ≤ (((a.hi * sm + 1099511627775) >>> 40 : Nat) : ℝ) * (S40 : ℝ) := hhiR

lemma fsym_hi_bound {a : Dyadic} {x T : ℝ} (ha : a.encloses T) (hx : |x| ≤ T) :
    Dyadic.scale * |x| ≤ ((fsym a).hi.toNat : ℝ) := by
  have hm := fmag_sound_abs ha hx
  have heq : (fsym a).hi = (fmag a).hi := rfl
  rw [heq]
  have hnn : 0 ≤ (fmag a).hi := by
    have : (0 : ℝ) ≤ ((fmag a).hi : ℝ) := (mul_nonneg Dyadic.scale_pos.le (abs_nonneg x)).trans hm.2
    exact_mod_cast this
  have hcast : ((fmag a).hi.toNat : ℝ) = ((fmag a).hi : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnn
  rw [hcast]; exact hm.2

lemma tick_encloses_lo_le {a : I} {x : ℝ} (ha : a.encloses x) :
    (flo a).encloses (Dyadic.tickValue a.lo) ∧ Dyadic.tickValue a.lo ≤ x :=
  ⟨flo_sound ha, flo_le ha⟩

lemma tick_encloses_hi_ge {a : I} {x : ℝ} (ha : a.encloses x) :
    (fhi a).encloses (Dyadic.tickValue a.hi) ∧ x ≤ Dyadic.tickValue a.hi :=
  ⟨fhi_sound ha, le_fhi ha⟩

lemma decimal_point_sound (n : ℤ) : (c n).encloses ((n : ℝ) / 1000) := decimal_sound n

lemma exact_const_sound :
    (⟨1099511627776, 1099511627776⟩ : I).encloses 1 ∧
    (⟨2199023255552, 2199023255552⟩ : I).encloses 2 ∧
    (⟨3298534883328, 3298534883328⟩ : I).encloses 3 ∧
    (⟨4398046511104, 4398046511104⟩ : I).encloses 4 ∧
    (⟨6597069766656, 6597069766656⟩ : I).encloses 6 ∧
    (⟨0, 0⟩ : I).encloses 0 ∧
    (⟨2199023255552, 2199023255552⟩ : NN).encloses 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Dyadic.encloses, NN.encloses, Dyadic.scale, Dyadic.S]

lemma fastMkMat_spec
    {twoa twob twou twov twoCx twoCy twoCxCz twoCyCz cxcy abcz acz bAB invCx invCy : NN}
    {vu1 uv1 px nx bx : I} {pdN ndN dbN j42N j42cd nb : NN} {j40 : I} {src4 NP4 : NN}
    {sxM syM szM : Nat} {S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 : NN}
    {C0 C3 C4 : I} {C1 C2 C5 : NN} {J0 J3 J4 : I} {J1 J2 J5 : NN}
    {h_ : I} {l2 l3 : NN} {hp : Bool} {finR : Option Nat} {m00 m11 m22 m01 m02 m12 : I}
    (hcall : fastMkMat twoa twob twou twov twoCx twoCy twoCxCz twoCyCz cxcy abcz acz bAB invCx invCy
      vu1 uv1 px nx bx pdN ndN dbN j42N j42cd nb j40 src4 NP4 sxM syM szM
      S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10
      C0 C3 C4 C1 C2 C5 J0 J3 J4 J1 J2 J5 h_ l2 l3 hp finR = some (m00, m11, m22, m01, m02, m12)) :
    let S67 := nadd S6 S7
    let hh := mkHH nb S67 h_ szM
    let DP := mkDP twoa twob twou invCx vu1 sxM S8 J0 J2 J5 hh
    let DN := mkDN twoa twob twov invCy uv1 syM S9 J1 J3 J5 hh
    let DB := mkDB twob twou twov acz bAB szM S6 S7 S10 J2 J3 l2 l3 hh
    let E0 := fsub (mulNI cxcy C4) (mulNI j42N J4)
    let Y_ := flo (nmul twoCy C1).toI
    let Z_ := mkZ abcz S67 finR
    let T_ := flo (nmul twoCxCz C2).toI
    let cp0 := mkCP0 hp DP DN px nx dbN DB
    let cp2 := fsub (fadd (mulNI pdN DP) (mulNI ndN DN)) (mulNI dbN DB)
    ∃ E : I,
      (finR = none → E = E0) ∧
      (∀ r4, finR = some r4 →
         let tlo := (mulNI S4 (fsub (mulNI cxcy (nsubI (nmul src4 ⟨r4, r4⟩) NP4)) j42cd.toI)).lo
         imax E0.lo tlo ≤ E0.hi ∧ E = ⟨imax E0.lo tlo, E0.hi⟩) ∧
      m00 = fsub (fadd (fadd (fadd (mulNI twoCx C0) Y_) Z_) cp0) (fmul j40 J4) ∧
      m11 = fadd (fadd (mulNI twoCyCz C3) Z_) T_ ∧
      m22 = fadd (fadd (fadd (fadd (fadd (nmul cxcy C5).toI E) Y_) Z_) T_) cp2 ∧
      m01 = fneg Z_ ∧ m02 = fsub (fneg Y_) Z_ ∧ m12 = fadd Z_ T_ := by
  unfold fastMkMat at hcall
  cases finR with
  | none =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hcall
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hcall
    exact ⟨_, fun _ => rfl, (fun _ h => by cases h), h0.symm, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
  | some r4 =>
    dsimp only at hcall
    by_cases hg : imax (fsub (mulNI cxcy C4) (mulNI j42N J4)).lo
        (mulNI S4 (fsub (mulNI cxcy (nsubI (nmul src4 ⟨r4, r4⟩) NP4)) j42cd.toI)).lo ≤
        (fsub (mulNI cxcy C4) (mulNI j42N J4)).hi
    · rw [if_pos hg] at hcall
      simp only [Option.some.injEq, Prod.mk.injEq] at hcall
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hcall
      refine ⟨_, (fun h => by cases h), (fun r' hr' => by cases hr'; exact ⟨hg, rfl⟩),
        h0.symm, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
    · rw [if_neg hg] at hcall
      dsimp only at hcall
      cases hcall

set_option maxHeartbeats 800000 in
lemma fastMkMat_sound
    {twoa twob twou twov twoCx twoCy twoCxCz twoCyCz cxcy abcz acz bAB invCx invCy : NN}
    {vu1 uv1 px nx bx : I} {pdN ndN dbN j42N j42cd nb : NN} {j40 : I} {src4 NP4 : NN}
    {sxM syM szM : Nat}
    {S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 : NN}
    {C0 C3 C4 : I} {C1 C2 C5 : NN} {J0 J3 J4 : I} {J1 J2 J5 : NN}
    {h_ : I} {l2 l3 : NN} {hp : Bool} {finR : Option Nat}
    {m00 m11 m22 m01 m02 m12 : I}
    {T : ForceTerms} {F : RealForcePacket}
    {pxR nxR bxR pdR ndR dbR c0R c3R c4R zWeight : ℝ}
    (hcall : fastMkMat twoa twob twou twov twoCx twoCy twoCxCz twoCyCz cxcy abcz acz bAB invCx invCy
      vu1 uv1 px nx bx pdN ndN dbN j42N j42cd nb j40 src4 NP4 sxM syM szM
      S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10
      C0 C3 C4 C1 C2 C5 J0 J3 J4 J1 J2 J5 h_ l2 l3 hp finR = some (m00, m11, m22, m01, m02, m12))
    (h2a : twoa.encloses (2 * T.a)) (h2b : twob.encloses (2 * T.b))
    (h2u : twou.encloses (2 * T.u)) (h2v : twov.encloses (2 * T.v))
    (h2cx : twoCx.encloses (2 * T.cx)) (h2cy : twoCy.encloses (2 * T.cy))
    (h2cxcz : twoCxCz.encloses (2 * T.cx * T.cz)) (h2cycz : twoCyCz.encloses (2 * T.cy * T.cz))
    (hcxcy : cxcy.encloses (T.cx * T.cy)) (habcz : abcz.encloses (T.a * T.b * T.cz))
    (hacz : acz.encloses (T.a * T.cz)) (hbAB : bAB.encloses (T.b * (T.A / T.B)))
    (hinvCx : invCx.encloses T.cx⁻¹) (hinvCy : invCy.encloses T.cy⁻¹)
    (hvu1 : vu1.encloses (-T.v + T.u * T.V / T.U)) (huv1 : uv1.encloses (-T.u + T.v * T.U / T.V))
    (hpx : px.encloses pxR) (hnx : nx.encloses nxR) (hbx : bx.encloses bxR)
    (hpd : pdN.encloses pdR) (hnd : ndN.encloses ndR) (hdb : dbN.encloses dbR)
    (hj42 : j42N.encloses (((T.v + T.u * T.V / T.U) / T.cx) * pdR + ((T.u + T.v * T.U / T.V) / T.cy) * ndR))
    (hnb : nb.encloses T.b)
    (hj40 : j40.encloses (((T.v + T.u * T.V / T.U) / T.cx) * pxR + ((T.u + T.v * T.U / T.V) / T.cy) * nxR))
    (hsxM : (⟨Int.negOfNat sxM, .ofNat sxM⟩ : I).encloses T.sx)
    (hsyM : (⟨Int.negOfNat syM, .ofNat syM⟩ : I).encloses T.sy)
    (hszM : (⟨Int.negOfNat szM, .ofNat szM⟩ : I).encloses T.sz)
    (hS0 : S0.encloses (F.S 0)) (hS1 : S1.encloses (F.S 1)) (hS2 : S2.encloses (F.S 2))
    (hS3 : S3.encloses (F.S 3)) (hS4 : S4.encloses (F.S 4)) (hS5 : S5.encloses (F.S 5))
    (hS6 : S6.encloses (F.S 6)) (hS7 : S7.encloses (F.S 7)) (hS8 : S8.encloses (F.S 8))
    (hS9 : S9.encloses (F.S 9)) (hS10 : S10.encloses (F.S 10))
    (hC0 : C0.encloses c0R) (hc0le : c0R ≤ F.C 0)
    (hC3 : C3.encloses c3R) (hc3le : c3R ≤ F.C 3)
    (hC4 : C4.encloses c4R) (hc4le : c4R ≤ F.C 4)
    (hC1 : C1.encloses (F.C 1)) (hC2 : C2.encloses (F.C 2)) (hC5 : C5.encloses (F.C 5))
    (hJ0 : J0.encloses (F.J 0)) (hJ3 : J3.encloses (F.J 3)) (hJ4 : J4.encloses (F.J 4))
    (hJ1 : J1.encloses (F.J 1)) (hJ2 : J2.encloses (F.J 2)) (hJ5 : J5.encloses (F.J 5))
    (hh_ : h_.encloses F.h) (hl2 : l2.encloses F.l2) (hl3 : l3.encloses F.l3)
    (hcx0 : 0 ≤ T.cx) (hcy0 : 0 ≤ T.cy) (hcz0 : 0 ≤ T.cz)
    (hhp0 : (hp = true → pxR = 0 ∧ nxR = 0 ∧ bxR = 0) ∧ (hp = false → bxR = dbR))
    (hfinZ : zWeight = match finR with | none => 0 | some _ => 1)
    (hfinE : ∀ r4, finR = some r4 →
      ∃ src4R NP4R cdR,
        src4.encloses src4R ∧ NP4.encloses NP4R ∧
        j42cd.encloses ((((T.v + T.u * T.V / T.U) / T.cx) * pdR + ((T.u + T.v * T.U / T.V) / T.cy) * ndR) * cdR) ∧
        0 ≤ F.S 4 ∧
        F.S 4 * (T.cx * T.cy * (src4R * ((r4 : ℝ) / Dyadic.scale) - NP4R) -
          (((T.v + T.u * T.V / T.U) / T.cx) * pdR + ((T.u + T.v * T.U / T.V) / T.cy) * ndR) * cdR) ≤
          c4R * (T.cx * T.cy) -
            (((T.v + T.u * T.V / T.U) / T.cx) * pdR + ((T.u + T.v * T.U / T.V) / T.cy) * ndR) * F.J 4) :
    ∃ M : Mat6, M.EnclosedBy ⟨m00, m11, m22, m01, m02, m12⟩ ∧
      ∀ X W D : ℝ,
        M.eval X W D ≤ RealForcePacket.value T F X W D
          (pxR * X ^ 2 + pdR * D ^ 2) (nxR * X ^ 2 + ndR * D ^ 2) (-bxR * X ^ 2 - dbR * D ^ 2) zWeight := by
  unfold fastMkMat at hcall
  dsimp only at hcall
  set j42R := ((T.v + T.u * T.V / T.U) / T.cx) * pdR + ((T.u + T.v * T.U / T.V) / T.cy) * ndR
  set j40R := ((T.v + T.u * T.V / T.U) / T.cx) * pxR + ((T.u + T.v * T.U / T.V) / T.cy) * nxR
  have hS67 := nadd_sound hS6 hS7
  have hhh := fadd_sound hh_ (mulSym_sound (NN.toI_encloses (nmul_sound hnb hS67)) hszM)
  have hhh_eq : F.h + T.b * (F.S 6 + F.S 7) * T.sz = F.hFull T := by
    unfold RealForcePacket.hFull; ring
  rw [hhh_eq] at hhh
  have hDP_num := fadd_sound (fadd_sound (fsub_sound (fadd_sound (NN.toI_encloses (nmul_sound h2u hS8))
    (mulNI_sound h2a hJ0)) (NN.toI_encloses (nmul_sound h2b hJ2))) (mulNI_sound hJ5 hvu1)) (mulSym_sound hhh hsxM)
  have hDP' := mulNI_sound hinvCx hDP_num
  have hDP_eq : T.cx⁻¹ * (2 * T.u * F.S 8 + 2 * T.a * F.J 0 - 2 * T.b * F.J 2 +
      F.J 5 * (-T.v + T.u * T.V / T.U) + F.hFull T * T.sx) = RealForcePacket.dP T F := by
    unfold RealForcePacket.dP; ring
  rw [hDP_eq] at hDP'
  have hDP : (mkDP twoa twob twou invCx vu1 sxM S8 J0 J2 J5 (mkHH nb (nadd S6 S7) h_ szM)).encloses
      (RealForcePacket.dP T F) := by
    unfold mkDP mkHH; exact hDP'
  have hDN_num := fsub_sound (fadd_sound (fadd_sound (fsub_sound (NN.toI_encloses (nmul_sound h2v hS9))
    (NN.toI_encloses (nmul_sound h2a hJ1))) (mulNI_sound h2b hJ3)) (mulNI_sound hJ5 huv1)) (mulSym_sound hhh hsyM)
  have hDN' := mulNI_sound hinvCy hDN_num
  have hDN_eq : T.cy⁻¹ * (2 * T.v * F.S 9 - 2 * T.a * F.J 1 + 2 * T.b * F.J 3 +
      F.J 5 * (-T.u + T.v * T.U / T.V) - F.hFull T * T.sy) = RealForcePacket.dN T F := by
    unfold RealForcePacket.dN; ring
  rw [hDN_eq] at hDN'
  have hDN : (mkDN twoa twob twov invCy uv1 syM S9 J1 J3 J5 (mkHH nb (nadd S6 S7) h_ szM)).encloses
      (RealForcePacket.dN T F) := by
    unfold mkDN mkHH; exact hDN'
  have hDB' := fadd_sound (fsub_sound (fsub_sound (fsub_sound (fsub_sound
    (NN.toI_encloses (nmul_sound h2b (nadd3_sound hS10 hl2 hl3))) (NN.toI_encloses (nmul_sound h2u hJ2)))
    (NN.toI_encloses (nmul_sound hacz hS67))) (mulNI_sound hbAB (nsubI_sound hS6 hS7)))
    (mulSym_sound hhh hszM)) (mulNI_sound h2v hJ3)
  have hDB_eq : 2 * T.b * (F.S 10 + F.l2 + F.l3) - 2 * T.u * F.J 2 - T.a * T.cz * (F.S 6 + F.S 7) -
      T.b * (T.A / T.B) * (F.S 6 - F.S 7) - F.hFull T * T.sz + 2 * T.v * F.J 3 =
      RealForcePacket.dB T F := by
    unfold RealForcePacket.dB; ring
  rw [hDB_eq] at hDB'
  have hDB : (mkDB twob twou twov acz bAB szM S6 S7 S10 J2 J3 l2 l3 (mkHH nb (nadd S6 S7) h_ szM)).encloses
      (RealForcePacket.dB T F) := by
    unfold mkDB mkHH; exact hDB'
  have hE0 := fsub_sound (mulNI_sound hcxcy hC4) (mulNI_sound hj42 hJ4)
  set eR := T.cx * T.cy * c4R - j42R * F.J 4
  set S67 := nadd S6 S7
  obtain ⟨E, hEnone, hEsome, hm00, hm11, hm22, hm01, hm02, hm12⟩ :=
    fastMkMat_spec (bx := bx) (S0 := S0) (S1 := S1) (S2 := S2) (S3 := S3) (S5 := S5) hcall
  have hE : E.encloses eR := by
    cases hfr : finR with
    | none => rw [hEnone hfr]; exact hE0
    | some r4 =>
      obtain ⟨_, hEeq⟩ := hEsome r4 hfr
      obtain ⟨src4R, NP4R, cdR, hsrc4, hNP4, hj42cd, hS4_nn, hleE⟩ := hfinE r4 hfr
      have hr4_encl : (⟨r4, r4⟩ : NN).encloses ((r4 : ℝ) / Dyadic.scale) := by
        unfold NN.encloses; rw [mul_div_cancel₀ _ Dyadic.scale_pos.ne']; exact ⟨le_rfl, le_rfl⟩
      have htlo_I := mulNI_sound hS4 (fsub_sound (mulNI_sound hcxcy (nsubI_sound (nmul_sound hsrc4 hr4_encl) hNP4)) (NN.toI_encloses hj42cd))
      have htlo_le : ((mulNI S4 (fsub (mulNI cxcy (nsubI (nmul src4 ⟨r4, r4⟩) NP4)) j42cd.toI)).lo : ℝ) ≤
          Dyadic.scale * eR := by
        refine htlo_I.1.trans (mul_le_mul_of_nonneg_left ?_ Dyadic.scale_pos.le)
        dsimp only [eR]; linarith only [hleE]
      rw [hEeq]
      refine ⟨?_, hE0.2⟩
      rw [imax_eq]
      change ((max (fsub (mulNI cxcy C4) (mulNI j42N J4)).lo
        (mulNI S4 (fsub (mulNI cxcy (nsubI (nmul src4 ⟨r4, r4⟩) NP4)) j42cd.toI)).lo : ℤ) : ℝ) ≤ Dyadic.scale * eR
      rcases le_total (fsub (mulNI cxcy C4) (mulNI j42N J4)).lo
          (mulNI S4 (fsub (mulNI cxcy (nsubI (nmul src4 ⟨r4, r4⟩) NP4)) j42cd.toI)).lo with hlt | hlt
      · rw [max_eq_right hlt]; exact htlo_le
      · rw [max_eq_left hlt]; exact hE0.1
  set Y_I := flo (nmul twoCy C1).toI
  set YR := Dyadic.tickValue (nmul twoCy C1).toI.lo
  have hY_encl : Y_I.encloses YR := flo_sound (NN.toI_encloses (nmul_sound h2cy hC1))
  have hY_le : YR ≤ 2 * T.cy * F.C 1 := flo_le (NN.toI_encloses (nmul_sound h2cy hC1))
  set Z_I : I := mkZ abcz S67 finR
  set ZR : ℝ := match finR with | none => 0 | some _ => Dyadic.tickValue (nmul abcz S67).toI.lo
  have hZ_encl : Z_I.encloses ZR := by
    dsimp only [Z_I, mkZ]
    cases finR with
    | none => simp [ZR, Dyadic.encloses]
    | some _ => exact flo_sound (NN.toI_encloses (nmul_sound habcz hS67))
  have hZ_le : ZR ≤ zWeight * (T.a * T.b * T.cz * (F.S 6 + F.S 7)) := by
    rw [hfinZ]; cases finR with
    | none => simp [ZR]
    | some _ => simpa [ZR] using flo_le (NN.toI_encloses (nmul_sound habcz hS67))
  set T_I := flo (nmul twoCxCz C2).toI
  set TR := Dyadic.tickValue (nmul twoCxCz C2).toI.lo
  have hT_encl : T_I.encloses TR := flo_sound (NN.toI_encloses (nmul_sound h2cxcz hC2))
  have hT_le : TR ≤ 2 * T.cx * T.cz * F.C 2 := flo_le (NN.toI_encloses (nmul_sound h2cxcz hC2))
  set hh_I := mkHH nb S67 h_ szM
  set DP_I := mkDP twoa twob twou invCx vu1 sxM S8 J0 J2 J5 hh_I
  set DN_I := mkDN twoa twob twov invCy uv1 syM S9 J1 J3 J5 hh_I
  set DB_I := mkDB twob twou twov acz bAB szM S6 S7 S10 J2 J3 l2 l3 hh_I
  set cp0R := RealForcePacket.dP T F * pxR + RealForcePacket.dN T F * nxR - bxR * RealForcePacket.dB T F
  have hcp0_encl : (mkCP0 hp DP_I DN_I px nx dbN DB_I).encloses cp0R := by
    dsimp only [mkCP0]
    cases hhp : hp with
    | true =>
      obtain ⟨hpx0, hnx0, hbx0⟩ := hhp0.1 hhp
      simp [cp0R, hpx0, hnx0, hbx0, Dyadic.encloses]
    | false =>
      dsimp only [cp0R]
      rw [hhp0.2 hhp]
      exact fsub_sound (fadd_sound (fmul_sound hDP hpx) (fmul_sound hDN hnx)) (mulNI_sound hdb hDB)
  set cp2R := pdR * RealForcePacket.dP T F + ndR * RealForcePacket.dN T F - dbR * RealForcePacket.dB T F
  have hcp2_encl : (fsub (fadd (mulNI pdN DP_I) (mulNI ndN DN_I)) (mulNI dbN DB_I)).encloses cp2R :=
    fsub_sound (fadd_sound (mulNI_sound hpd hDP) (mulNI_sound hnd hDN)) (mulNI_sound hdb hDB)
  have h00 : m00.encloses (2 * T.cx * c0R + YR + ZR + cp0R - j40R * F.J 4) := by
    rw [hm00]
    exact fsub_sound (fadd_sound (fadd_sound (fadd_sound (mulNI_sound h2cx hC0) hY_encl) hZ_encl) hcp0_encl) (fmul_sound hj40 hJ4)
  have h11 : m11.encloses (2 * T.cy * T.cz * c3R + ZR + TR) :=
    hm11.symm ▸ fadd_sound (fadd_sound (mulNI_sound h2cycz hC3) hZ_encl) hT_encl
  have h22 : m22.encloses (T.cx * T.cy * F.C 5 + eR + YR + ZR + TR + cp2R) :=
    hm22.symm ▸ fadd_sound (fadd_sound (fadd_sound (fadd_sound (fadd_sound (NN.toI_encloses (nmul_sound hcxcy hC5)) hE) hY_encl) hZ_encl) hT_encl) hcp2_encl
  have h01 : m01.encloses (-ZR) := hm01.symm ▸ fneg_sound hZ_encl
  have h02 : m02.encloses (-YR - ZR) := hm02.symm ▸ fsub_sound (fneg_sound hY_encl) hZ_encl
  have h12 : m12.encloses (ZR + TR) := hm12.symm ▸ fadd_sound hZ_encl hT_encl
  refine ⟨⟨2 * T.cx * c0R + YR + ZR + cp0R - j40R * F.J 4,
           2 * T.cy * T.cz * c3R + ZR + TR,
           T.cx * T.cy * F.C 5 + eR + YR + ZR + TR + cp2R,
           -ZR, -YR - ZR, ZR + TR⟩,
    ⟨h00, h11, h22, h01, h02, h12⟩, ?_⟩
  intro X W D
  have hM : (⟨2 * T.cx * c0R + YR + ZR + cp0R - j40R * F.J 4,
             2 * T.cy * T.cz * c3R + ZR + TR,
             T.cx * T.cy * F.C 5 + eR + YR + ZR + TR + cp2R,
             -ZR, -YR - ZR, ZR + TR⟩ : Mat6).eval X W D =
      2 * c0R * T.cx * X ^ 2 + YR * (X - D) ^ 2 + TR * (W + D) ^ 2 +
      2 * c3R * T.cy * T.cz * W ^ 2 + (eR + F.C 5 * T.cx * T.cy) * D ^ 2 +
      ZR * (X - W - D) ^ 2 + cp0R * X ^ 2 - j40R * F.J 4 * X ^ 2 + cp2R * D ^ 2 := by
    unfold Mat6.eval quad3; dsimp only; ring
  have hV : RealForcePacket.value T F X W D
      (pxR * X ^ 2 + pdR * D ^ 2) (nxR * X ^ 2 + ndR * D ^ 2) (-bxR * X ^ 2 - dbR * D ^ 2) zWeight =
      2 * F.C 0 * T.cx * X ^ 2 + (2 * T.cy * F.C 1) * (X - D) ^ 2 +
      (2 * T.cx * T.cz * F.C 2) * (W + D) ^ 2 + 2 * F.C 3 * T.cy * T.cz * W ^ 2 +
      ((T.cx * T.cy * F.C 4 - j42R * F.J 4) + F.C 5 * T.cx * T.cy) * D ^ 2 +
      (zWeight * (T.a * T.b * T.cz * (F.S 6 + F.S 7))) * (X - W - D) ^ 2 +
      cp0R * X ^ 2 - j40R * F.J 4 * X ^ 2 + cp2R * D ^ 2 := by
    unfold RealForcePacket.value; dsimp only [cp0R, cp2R, j40R, j42R]; ring
  rw [hM, hV]
  have d0 : 0 ≤ 2 * (F.C 0 - c0R) * T.cx * X ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hc0le)) hcx0) (sq_nonneg X)
  have d1 : 0 ≤ (2 * T.cy * F.C 1 - YR) * (X - D) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hY_le) (sq_nonneg _)
  have d2 : 0 ≤ (2 * T.cx * T.cz * F.C 2 - TR) * (W + D) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hT_le) (sq_nonneg _)
  have d3 : 0 ≤ 2 * (F.C 3 - c3R) * (T.cy * T.cz) * W ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hc3le)) (mul_nonneg hcy0 hcz0)) (sq_nonneg W)
  have d4 : 0 ≤ (T.cx * T.cy) * (F.C 4 - c4R) * D ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hcx0 hcy0) (sub_nonneg.mpr hc4le)) (sq_nonneg D)
  have d5 : 0 ≤ (zWeight * (T.a * T.b * T.cz * (F.S 6 + F.S 7)) - ZR) * (X - W - D) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hZ_le) (sq_nonneg _)
  dsimp only [eR]
  linarith only [d0, d1, d2, d3, d4, d5]

lemma pair_w_L_mul_le_S {t w : ℝ} (ht : 0 ≤ t) (hwt : |w| ≤ t) (n : ℕ) :
    |w| * pairL t w n ≤ pairS t w n := by
  have h := pair_L_upper hwt n
  rw [show pairS t |w| n = pairS t w n by unfold pairS; rw [pair_state_abs],
      show pairL t |w| n = pairL t w n by unfold pairL; rw [pair_state_abs]] at h
  exact h

lemma tail_C_ratio_from_nratio {ti : NN} {mri n q : Nat}
    {src_i p_i r c t w : ℝ}
    (ht : ti.encloses t) (ht0 : 0 < t) (hwt : |w| ≤ t)
    (hm : Dyadic.scale * |w| ≤ (mri : ℝ))
    (hr : nratioLo ti mri n = some q) (hn1 : 1 ≤ n)
    (hc : 0 ≤ c) (hsrc : src_i = r ^ 2 * c) :
    ∀ k, n ≤ k →
      (src_i * ((q : ℝ) / Dyadic.scale) - p_i) * pairS t w k ≤
        r ^ 2 * c * pairL t w k - p_i * pairS t w k := by
  intro k hk
  have hq := nratioLo_sound ht ht0 hm (abs_nonneg w) hr
  have hq_le : (q : ℝ) / Dyadic.scale ≤ (n : ℝ) / (t + ((n - 1 : Nat) : ℝ) * |w|) :=
    (div_le_iff₀ Dyadic.scale_pos).mpr (by linarith)
  have hsrc_nn : 0 ≤ src_i := by rw [hsrc]; exact mul_nonneg (sq_nonneg r) hc
  have hS_nn : 0 ≤ pairS t w k := (pair_nonnegative w ht0.le k).1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
  have hcomm : 1 + m = m + 1 := Nat.add_comm 1 m
  have hmn : n - 1 ≤ m := by omega
  have hnat : ((n - 1 : Nat) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
  have htail := tail_C_ratio_lower (r := r) (p := p_i) ht0 (abs_nonneg w) hwt hc hmn
  rw [hnat,
      show pairS t |w| (m + 1) = pairS t w (m + 1) by unfold pairS; rw [pair_state_abs],
      show pairL t |w| (m + 1) = pairL t w (m + 1) by unfold pairL; rw [pair_state_abs]] at htail
  have h1 := mul_le_mul_of_nonneg_left hq_le hsrc_nn
  rw [hsrc] at h1
  have h1' : r ^ 2 * c * ((q : ℝ) / Dyadic.scale) ≤ r ^ 2 * c * (n : ℝ) / (t + ((n - 1 : Nat) : ℝ) * |w|) := by
    simpa [mul_div_assoc'] using h1
  have h2 := mul_le_mul_of_nonneg_right (sub_le_sub_right h1' p_i) (pair_nonnegative w ht0.le (m + 1)).1
  rw [hsrc, hcomm]
  exact h2.trans htail

lemma peel_skip {P : Prop} [Decidable P] {b : Bool} (hnp : ¬ P)
    (h : (if P then true else b) = true) : b = true := by
  rw [if_neg hnp] at h; exact h

lemma peel_if_false {c b : Bool} (h : (if c then false else b) = true) :
    c = false ∧ b = true := by
  cases c with | true => exact Bool.noConfusion h | false => exact ⟨rfl, h⟩

lemma peel_if_not {c b : Bool} (h : (if !c then false else b) = true) :
    c = true ∧ b = true := by
  cases c with | false => exact Bool.noConfusion h | true => exact ⟨rfl, h⟩

lemma peel_mkMat_pos {x : Option (I × I × I × I × I × I)}
    (h : (match x with | some (m00, m11, m22, m01, m02, m12) => fastPos3B m00 m11 m22 m01 m02 m12 | none => false) = true) :
    ∃ m00 m11 m22 m01 m02 m12, x = some (m00, m11, m22, m01, m02, m12) ∧
      fastPos3B m00 m11 m22 m01 m02 m12 = true := by
  cases x with
  | none => exact Bool.noConfusion h
  | some m => obtain ⟨m00, m11, m22, m01, m02, m12⟩ := m; exact ⟨m00, m11, m22, m01, m02, m12, rfl, h⟩

lemma peel_mkMat_diag {x : Option (I × I × I × I × I × I)}
    (h : (match x with | some (m00, m11, m22, m01, m02, m12) => fastDiag3B m00 m11 m22 m01 m02 m12 | none => false) = true) :
    ∃ m00 m11 m22 m01 m02 m12, x = some (m00, m11, m22, m01, m02, m12) ∧
      fastDiag3B m00 m11 m22 m01 m02 m12 = true := by
  cases x with
  | none => exact Bool.noConfusion h
  | some m => obtain ⟨m00, m11, m22, m01, m02, m12⟩ := m; exact ⟨m00, m11, m22, m01, m02, m12, rfl, h⟩

lemma fastSignedQ0_sound
    {p0 q0 z_ w_ px nx pd nd : I} {hp : Bool}
    {pR qR rR rH rb z : ℝ}
    (hsc : fastSignedCoeffs p0 q0 z_ w_ hp = (px, nx, pd, nd))
    (hp0_e : p0.encloses pR) (hq0_e : q0.encloses qR)
    (hz_e : z_.encloses (qR - pR)) (hw_e : w_.encloses (rR + rH))
    (hz_lo : 0 < z_.lo) (hw_lo : 0 < w_.lo)
    (hzR_pos : 0 < qR - pR) (hwR_pos : 0 < rR + rH)
    (hb0 : 0 < rb) (hq0_nn : 0 ≤ qR) (hcz_pos : 0 < Real.cos z)
    (hrR : rR = rb * Real.cos z)
    (hsign : if hp then 0 < rH else rH ≤ 0) :
    let db : I := c 30
    let bx : I := if hp then ⟨0, 0⟩ else db
    let bxR : ℝ := if hp then 0 else 0.03
    let dbR : ℝ := 0.03
    ∃ pxR nxR pdR ndR : ℝ,
      bx.encloses bxR ∧ db.encloses dbR ∧
      px.encloses pxR ∧ nx.encloses nxR ∧ pd.encloses pdR ∧ nd.encloses ndR ∧
      ((hp = true → pxR = 0 ∧ nxR = 0 ∧ bxR = 0) ∧ (hp = false → bxR = dbR)) ∧
      0 ≤ nxR ∧ 0 ≤ ndR ∧
      ∀ X Y Z : ℝ, 0 ≤ 2 * ((pR * X - qR * Y - rR * Z) ^ 2 +
        rH * ((pxR * X ^ 2 + pdR * (X - Y) ^ 2) - (nxR * X ^ 2 + ndR * (X - Y) ^ 2) -
          (-bxR * X ^ 2 - dbR * (X - Y) ^ 2) * Real.cos z - pR * X ^ 2 + qR * Y ^ 2 + rR * Z ^ 2)) := by
  dsimp only
  obtain ⟨hc1, _, _, _, _, hc0, _⟩ := exact_const_sound
  have hdb_e : (c 30).encloses (0.03 : ℝ) := by convert decimal_point_sound 30 using 1; norm_num
  have heta_e : (c 365).encloses (0.365 : ℝ) := by convert decimal_point_sound 365 using 1; norm_num
  have hee_e : (c 650).encloses (0.65 : ℝ) := by convert decimal_point_sound 650 using 1; norm_num
  have h3450_e : (c 3450).encloses (3.45 : ℝ) := by convert decimal_point_sound 3450 using 1; norm_num
  have h680_e : (c 680).encloses (0.68 : ℝ) := by convert decimal_point_sound 680 using 1; norm_num
  have h70_e : (c 70).encloses (0.07 : ℝ) := by convert decimal_point_sound 70 using 1; norm_num
  have h40_e : (c 40).encloses (0.04 : ℝ) := by convert decimal_point_sound 40 using 1; norm_num
  have h5_e : (c 5).encloses (0.005 : ℝ) := by convert decimal_point_sound 5 using 1; norm_num
  unfold fastSignedCoeffs at hsc; dsimp only at hsc
  cases hhp : hp with
  | true =>
    simp only [hhp, ↓reduceIte, Prod.mk.injEq] at hsc
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hsc
    simp only [hhp, ↓reduceIte]
    have hdiv := fdiv_sound hz_lo (fmul_sound hp0_e hq0_e) hz_e
    let amR := Dyadic.tickValue (fdiv (fmul p0 q0) z_).hi + 0.07
    refine ⟨0, 0, amR + 3.45, 3.45, by simp [hc0], hdb_e, by simp [hc0], by simp [hc0],
      fadd_sound (fadd_sound (fhi_sound hdiv) h70_e) h3450_e, h3450_e,
      ⟨fun _ => ⟨rfl, rfl, trivial⟩, fun h => Bool.noConfusion h⟩, le_rfl, by norm_num, ?_⟩
    intro X Y Z
    have hcomp : pR * qR / (qR - pR) * (X - Y) ^ 2 ≤
        (0 * X ^ 2 + (amR + 3.45) * (X - Y) ^ 2) - (0 * X ^ 2 + 3.45 * (X - Y) ^ 2) -
          (-(0 : ℝ) * X ^ 2 - 0.03 * (X - Y) ^ 2) * Real.cos z := by
      have hge : pR * qR / (qR - pR) ≤ amR := by
        dsimp only [amR]
        linarith only [le_fhi hdiv, (by norm_num : (0 : ℝ) ≤ 0.07)]
      have hdz : 0 ≤ (0.03 : ℝ) * Real.cos z := mul_nonneg (by norm_num) hcz_pos.le
      nlinarith only [hge, hdz, sq_nonneg (X - Y)]
    have hQ0 := outside_Q0_nonneg_of_pos (p := pR) (q := qR) (r := rR) (X := X) (D := X - Y) (Z := Z)
      hzR_pos (by simpa [hhp] using hsign : 0 < rH).le (by rw [hrR]; exact mul_nonneg hb0.le hcz_pos.le) hcomp
    have hEq : 2 * ((pR * X - qR * (X - (X - Y)) - rR * Z) ^ 2 +
        rH * ((0 * X ^ 2 + (amR + 3.45) * (X - Y) ^ 2) - (0 * X ^ 2 + 3.45 * (X - Y) ^ 2) -
          (-(0 : ℝ) * X ^ 2 - 0.03 * (X - Y) ^ 2) * Real.cos z - pR * X ^ 2 + qR * (X - (X - Y)) ^ 2 + rR * Z ^ 2)) =
      2 * ((pR * X - qR * Y - rR * Z) ^ 2 +
        rH * ((0 * X ^ 2 + (amR + 3.45) * (X - Y) ^ 2) - (0 * X ^ 2 + 3.45 * (X - Y) ^ 2) -
          (-(0 : ℝ) * X ^ 2 - 0.03 * (X - Y) ^ 2) * Real.cos z - pR * X ^ 2 + qR * Y ^ 2 + rR * Z ^ 2)) := by ring
    rwa [hEq] at hQ0
  | false =>
    simp only [hhp, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hsc
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hsc
    let eR := -rH
    have he0 : 0 ≤ eR := neg_nonneg.mpr (by simpa [hhp] using hsign)
    have hweq : rR - eR = rR + rH := by dsimp [eR]; ring
    have hcr_e := fadd_sound hq0_e (fdiv_sound hw_lo (fmul_sound hz_e hq0_e) hw_e)
    have hkx_in := fadd_sound (fadd_sound hz_e (fdiv_sound hw_lo (fsq_sound hz_e) hw_e)) (fmul_sound hee_e hcr_e)
    have hkd_in := fadd_sound (fadd_sound hq0_e (fdiv_sound hw_lo (fsq_sound hq0_e) hw_e))
      (fdiv_sound (by decide : 0 < (c 650).lo) hcr_e hee_e)
    let kxR := Dyadic.tickValue (fadd (fadd z_ (fdiv (fsq z_) w_)) (fmul (c 650) (fadd q0 (fdiv (fmul z_ q0) w_)))).hi + 0.04
    let kdR := Dyadic.tickValue (fadd (fadd q0 (fdiv (fsq q0) w_)) (fdiv (fadd q0 (fdiv (fmul z_ q0) w_)) (c 650))).hi + 0.04
    have hkx_e := fadd_sound (fhi_sound hkx_in) h40_e
    have hkd_e := fadd_sound (fhi_sound hkd_in) h40_e
    have hkx_ge : (qR - pR) + (qR - pR) ^ 2 / (rR - eR) + 0.65 * (qR + (qR - pR) * qR / (rR - eR)) + 0.04 ≤ kxR := by
      have h1 := le_fhi hkx_in; rw [← hweq] at h1; dsimp only [kxR]; exact add_le_add h1 le_rfl
    have hkd_ge : qR + qR ^ 2 / (rR - eR) + (qR + (qR - pR) * qR / (rR - eR)) / 0.65 + 0.04 ≤ kdR := by
      have h1 := le_fhi hkd_in; rw [← hweq] at h1; dsimp only [kdR]; exact add_le_add h1 le_rfl
    have hcr_nn : 0 ≤ qR + (qR - pR) * qR / (rR - eR) :=
      add_nonneg hq0_nn (div_nonneg (mul_nonneg hzR_pos.le hq0_nn) (by rw [hweq]; exact hwR_pos.le))
    have hkx_pos : 0 ≤ kxR := by
      have hsq_nn : 0 ≤ (qR - pR) ^ 2 / (rR - eR) := div_nonneg (sq_nonneg _) (by rw [hweq]; exact hwR_pos.le)
      linarith only [hkx_ge, hzR_pos, hsq_nn, mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.65) hcr_nn, (by norm_num : (0 : ℝ) ≤ 0.04)]
    have hkd_pos : 0 ≤ kdR := by
      have hsq_nn : 0 ≤ qR ^ 2 / (rR - eR) := div_nonneg (sq_nonneg _) (by rw [hweq]; exact hwR_pos.le)
      linarith only [hkd_ge, hq0_nn, hsq_nn, div_nonneg hcr_nn (by norm_num : (0 : ℝ) ≤ 0.65), (by norm_num : (0 : ℝ) ≤ 0.04)]
    refine ⟨-(1 - 0.365) * kxR, 0.365 * kxR + 0.005, 0.68, kdR + 0.68,
      hdb_e, hdb_e,
      fmul_sound (fneg_sound (fsub_sound hc1 heta_e)) hkx_e,
      fadd_sound (fmul_sound heta_e hkx_e) h5_e,
      h680_e,
      fadd_sound hkd_e h680_e,
      ⟨fun h => Bool.noConfusion h, fun _ => rfl⟩, by linarith only [hkx_pos, (by norm_num : (0 : ℝ) ≤ 0.365), (by norm_num : (0 : ℝ) ≤ 0.005)],
      by linarith only [hkd_pos, (by norm_num : (0 : ℝ) ≤ 0.68)], ?_⟩
    intro X Y Z
    have hup := outside_negative_upper (X := X) (D := X - Y) (eta := 0.65)
      (by rw [hweq]; exact hwR_pos) hzR_pos.le hq0_nn (by norm_num)
    have hcz1 : Real.cos z ≤ 1 := Real.cos_le_one z
    have hxc : (qR - pR) + (qR - pR) ^ 2 / (rR - eR) + 0.65 * (qR + (qR - pR) * qR / (rR - eR)) ≤
        -(-(1 - 0.365) * kxR) + (0.365 * kxR + 0.005) + (-(0.03 : ℝ)) * Real.cos z := by
      have h1 : (-(0.03 : ℝ)) * 1 ≤ (-(0.03 : ℝ)) * Real.cos z := by nlinarith only [hcz1]
      linarith only [hkx_ge, h1, (by norm_num : (0.04 : ℝ) = 0.005 + 0.035), (by norm_num : (0.03 : ℝ) ≤ 0.035)]
    have hdc : qR + qR ^ 2 / (rR - eR) + (qR + (qR - pR) * qR / (rR - eR)) / 0.65 ≤
        -0.68 + (kdR + 0.68) - 0.03 * Real.cos z := by
      have h1 : (0.03 : ℝ) * Real.cos z ≤ 0.03 := by nlinarith only [hcz1]
      linarith only [hkd_ge, h1, (by norm_num : (0.03 : ℝ) ≤ 0.04)]
    have hcomp : qR * (X - (X - Y)) ^ 2 - pR * X ^ 2 + (pR * X - qR * (X - (X - Y))) ^ 2 / (rR - eR) ≤
        -((-(1 - 0.365) * kxR) * X ^ 2 + 0.68 * (X - Y) ^ 2) +
          ((0.365 * kxR + 0.005) * X ^ 2 + (kdR + 0.68) * (X - Y) ^ 2) +
          (-(0.03 : ℝ) * X ^ 2 - 0.03 * (X - Y) ^ 2) * Real.cos z := by
      have h1 := mul_le_mul_of_nonneg_right hxc (sq_nonneg X)
      have h2 := mul_le_mul_of_nonneg_right hdc (sq_nonneg (X - Y))
      ring_nf at hup h1 h2 ⊢
      linarith only [hup, h1, h2]
    have hQ0 := outside_Q0_nonneg_of_neg (p := pR) (q := qR) (r := rR) (X := X) (D := X - Y) (Z := Z)
      (by rw [hweq]; exact hwR_pos) (by rw [hrR]; exact mul_nonneg hb0.le hcz_pos.le) he0 hcomp
    have hEq : 2 * ((pR * X - qR * (X - (X - Y)) - rR * Z) ^ 2 +
        (-eR) * ((-(1 - 0.365) * kxR * X ^ 2 + 0.68 * (X - Y) ^ 2) -
          ((0.365 * kxR + 0.005) * X ^ 2 + (kdR + 0.68) * (X - Y) ^ 2) -
          (-(0.03 : ℝ) * X ^ 2 - 0.03 * (X - Y) ^ 2) * Real.cos z - pR * X ^ 2 + qR * (X - (X - Y)) ^ 2 + rR * Z ^ 2)) =
      2 * ((pR * X - qR * Y - rR * Z) ^ 2 +
        rH * ((-(1 - 0.365) * kxR * X ^ 2 + 0.68 * (X - Y) ^ 2) -
          ((0.365 * kxR + 0.005) * X ^ 2 + (kdR + 0.68) * (X - Y) ^ 2) -
          (-(0.03 : ℝ) * X ^ 2 - 0.03 * (X - Y) ^ 2) * Real.cos z - pR * X ^ 2 + qR * Y ^ 2 + rR * Z ^ 2)) := by
      dsimp only [eR]; ring
    rwa [hEq] at hQ0

lemma mk_quad_mat_eval (a d X W D : ℝ) :
    (⟨a, 0, d, 0, 0, 0⟩ : Mat6).eval X W D = a * X ^ 2 + d * D ^ 2 := by
  unfold Mat6.eval quad3; dsimp only; ring

lemma bool_ite_prod4 {α : Type} (b : Bool) (a1 a2 a3 a4 b1 b2 b3 b4 : α) :
    (if b then (a1, a2, a3, a4) else (b1, b2, b3, b4)) =
      (if b then a1 else b1, if b then a2 else b2, if b then a3 else b3, if b then a4 else b4) := by
  cases b <;> rfl

set_option maxHeartbeats 2400000 in
lemma pct_vals_of_bool {pct : Nat}
    (h : (pct == 45 || pct == 90 || pct == 165 || pct == 250) = true) :
    pct = 45 ∨ pct = 90 ∨ pct = 165 ∨ pct = 250 := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h; tauto

set_option maxHeartbeats 400000 in
lemma fastSignedQ1Ok_sound
    {a b u v H' cx cy cz sx sy sz p0 q0 r0 px nx bx pd nd db : I} {pct : Nat}
    {ra rb ru rv x y z rH pR qR rR pxR nxR bxR pdR ndR dbR : ℝ}
    (hq1_ok : fastSignedQ1Ok a b u v H' cx cy cz sx sy sz p0 q0 r0 px nx bx pd nd db pct = true)
    (hpct_vals : pct = 45 ∨ pct = 90 ∨ pct = 165 ∨ pct = 250)
    (ha : a.encloses ra) (hb : b.encloses rb) (hu : u.encloses ru) (hv : v.encloses rv)
    (hH' : H'.encloses rH)
    (hrH : rH = horizontalH ra rb ru rv x y z)
    (ha_sq : ra ^ 2 ≤ 1) (ha0 : 0 < ra) (hb_sq : rb ^ 2 < 1) (hu_sq : ru ^ 2 < 1) (hv_sq : rv ^ 2 < 1)
    (hx : |x| < Real.pi / 2) (hy : |y| < Real.pi / 2) (hz : |z| < Real.pi / 2)
    (hcx_pos : 0 < Real.cos x) (hcy_pos : 0 < Real.cos y) (hcz_pos : 0 < Real.cos z)
    (hcx_lo : 0 < cx.lo) (hcy_lo : 0 < cy.lo)
    (hcx_e : cx.encloses (Real.cos x)) (hcy_e : cy.encloses (Real.cos y)) (hcz_e : cz.encloses (Real.cos z))
    (hsx_e : sx.encloses (Real.sin x)) (hsy_e : sy.encloses (Real.sin y)) (hsz_e : sz.encloses (Real.sin z))
    (hp0_e : p0.encloses pR) (hq0_e : q0.encloses qR) (hr0_e : r0.encloses rR)
    (hpR : pR = ru * Real.cos x) (hqR : qR = rv * Real.cos y) (hrR : rR = rb * Real.cos z)
    (hpx_e : px.encloses pxR) (hnx_e : nx.encloses nxR) (hbx_e : bx.encloses bxR)
    (hpd_e : pd.encloses pdR) (hnd_e : nd.encloses ndR) (hdb_e : db.encloses dbR)
    (hne : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) :
    0 < edgePowerD (fourFixed ra rb ru rv x y z)
      (prescribedSpeed ra rb ru rv x y z
        (pxR * (Real.sin x / Real.cos x) ^ 2 + pdR * (Real.sin x / Real.cos x - Real.sin y / Real.cos y) ^ 2)
        (nxR * (Real.sin x / Real.cos x) ^ 2 + ndR * (Real.sin x / Real.cos x - Real.sin y / Real.cos y) ^ 2)
        (-bxR * (Real.sin x / Real.cos x) ^ 2 - dbR * (Real.sin x / Real.cos x - Real.sin y / Real.cos y) ^ 2)) 1 := by
  have hc1 := exact_const_sound.1
  have hc2 := exact_const_sound.2.1
  have hc3 := exact_const_sound.2.2.1
  have hc4 := exact_const_sound.2.2.2.1
  have hc6 := exact_const_sound.2.2.2.2.1
  subst hrH hpR hqR hrR
  let rH := horizontalH ra rb ru rv x y z
  let pR := ru * Real.cos x
  let qR := rv * Real.cos y
  let rR := rb * Real.cos z
  unfold fastSignedQ1Ok at hq1_ok
  let tauR : ℝ := (pct : ℝ) / 1000
  have htau_pos : 0 < tauR := by
    have : ∀ p : Nat, (p = 45 ∨ p = 90 ∨ p = 165 ∨ p = 250) → (0 : ℝ) < (p : ℝ) / 1000 := by
      intro p hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num
    exact this pct hpct_vals
  have htau_le : tauR ≤ 1 := by
    have : ∀ p : Nat, (p = 45 ∨ p = 90 ∨ p = 165 ∨ p = 250) → (p : ℝ) / 1000 ≤ 1 := by
      intro p hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num
    exact this pct hpct_vals
  have hpart_e : (c pct).encloses tauR := decimal_point_sound (pct : ℤ)
  have hpart_lo : 0 < (c pct).lo := by
    have : ∀ p : Nat, (p = 45 ∨ p = 90 ∨ p = 165 ∨ p = 250) → 0 < (c p).lo := by
      intro p hp; rcases hp with rfl | rfl | rfl | rfl <;> decide
    exact this pct hpct_vals
  have hpen_e := fdiv_sound hpart_lo (fmul_sound hc6 (fsub_sound hc1 hpart_e)) hpart_e
  let iiI := fsub ⟨1099511627776, 1099511627776⟩ (fmul ⟨2199023255552, 2199023255552⟩ (fsq u))
  let jjI := fsub ⟨1099511627776, 1099511627776⟩ (fmul ⟨2199023255552, 2199023255552⟩ (fsq v))
  let caI := fsub ⟨1099511627776, 1099511627776⟩ (fmul ⟨2199023255552, 2199023255552⟩ (fsq sx))
  let cbI := fsub ⟨1099511627776, 1099511627776⟩ (fmul ⟨2199023255552, 2199023255552⟩ (fsq sy))
  let ccI := fsub ⟨1099511627776, 1099511627776⟩ (fmul ⟨2199023255552, 2199023255552⟩ (fsq sz))
  let iiR := 1 - 2 * ru ^ 2; let jjR := 1 - 2 * rv ^ 2
  let caR := 1 - 2 * Real.sin x ^ 2; let cbR := 1 - 2 * Real.sin y ^ 2; let ccR := 1 - 2 * Real.sin z ^ 2
  have hii_e : iiI.encloses iiR := fsub_sound hc1 (fmul_sound hc2 (fsq_sound hu))
  have hjj_e : jjI.encloses jjR := fsub_sound hc1 (fmul_sound hc2 (fsq_sound hv))
  have hca_e : caI.encloses caR := fsub_sound hc1 (fmul_sound hc2 (fsq_sound hsx_e))
  have hcb_e : cbI.encloses cbR := fsub_sound hc1 (fmul_sound hc2 (fsq_sound hsy_e))
  have hcc_e : ccI.encloses ccR := fsub_sound hc1 (fmul_sound hc2 (fsq_sound hsz_e))
  let GI := fmul ⟨2199023255552, 2199023255552⟩ (fsub (fsub (fadd (fsq a) (fmul (fsq b) ccI)) (fmul iiI caI)) (fmul jjI cbI))
  let BfI := fmul ⟨2199023255552, 2199023255552⟩ (fsub (fadd (fadd (fsub (fsub (fadd (fsq u) (fsq v)) (fsq a)) (fsq b)) (fmul iiI (fsq sx))) (fmul jjI (fsq sy))) (fmul (fsq b) (fsq sz)))
  let JI := fadd (fsub (fmul (fneg iiI) (fmul cx sx)) (fmul jjI (fmul cy sy))) (fmul (fsq b) (fmul cz sz))
  let GR := 2 * (ra ^ 2 + rb ^ 2 * ccR - iiR * caR - jjR * cbR)
  let GzR := 2 * (ru ^ 2 + rv ^ 2 - ra ^ 2 - rb ^ 2 + iiR * Real.sin x ^ 2 + jjR * Real.sin y ^ 2 - rb ^ 2 * Real.sin z ^ 2)
  let JR := -iiR * (Real.cos x * Real.sin x) - jjR * (Real.cos y * Real.sin y) + rb ^ 2 * (Real.cos z * Real.sin z)
  have hG_e : GI.encloses GR := fmul_sound hc2 (fsub_sound (fsub_sound (fadd_sound (fsq_sound ha) (fmul_sound (fsq_sound hb) hcc_e)) (fmul_sound hii_e hca_e)) (fmul_sound hjj_e hcb_e))
  have hBf_e : BfI.encloses GzR := fmul_sound hc2 (fsub_sound (fadd_sound (fadd_sound (fsub_sound (fsub_sound (fadd_sound (fsq_sound hu) (fsq_sound hv)) (fsq_sound ha)) (fsq_sound hb)) (fmul_sound hii_e (fsq_sound hsx_e))) (fmul_sound hjj_e (fsq_sound hsy_e))) (fmul_sound (fsq_sound hb) (fsq_sound hsz_e)))
  have hJ_e : JI.encloses JR := fadd_sound (fsub_sound (fmul_sound (fneg_sound hii_e) (fmul_sound hcx_e hsx_e)) (fmul_sound hjj_e (fmul_sound hcy_e hsy_e))) (fmul_sound (fsq_sound hb) (fmul_sound hcz_e hsz_e))
  let LI := fadd (fdiv (fmul (fmul GI u) caI) cx) (fmul (fmul ⟨2199023255552, 2199023255552⟩ JI) (fmul (fsub (fmul ⟨4398046511104, 4398046511104⟩ u) (fdiv a cx)) sx))
  let MI := fadd (fdiv (fmul (fmul GI v) cbI) cy) (fmul (fmul ⟨2199023255552, 2199023255552⟩ JI) (fmul (fadd (fmul ⟨4398046511104, 4398046511104⟩ v) (fdiv a cy)) sy))
  let TI := fadd (fsub (fmul (fmul GI b) (fsq cz)) (fmul BfI b)) (fmul (fmul ⟨2199023255552, 2199023255552⟩ JI) (fmul (fadd (fmul (fmul ⟨2199023255552, 2199023255552⟩ b) cz) a) sz))
  let LR := GR * ru * caR / Real.cos x + 2 * JR * ((4 * ru - ra / Real.cos x) * Real.sin x)
  let MR := GR * rv * cbR / Real.cos y + 2 * JR * ((4 * rv + ra / Real.cos y) * Real.sin y)
  let TR := GR * rb * Real.cos z ^ 2 - GzR * rb + 2 * JR * ((2 * rb * Real.cos z + ra) * Real.sin z)
  have hL_e : LI.encloses LR := fadd_sound (fdiv_sound hcx_lo (fmul_sound (fmul_sound hG_e hu) hca_e) hcx_e)
    (fmul_sound (fmul_sound hc2 hJ_e) (fmul_sound (fsub_sound (fmul_sound hc4 hu) (fdiv_sound hcx_lo ha hcx_e)) hsx_e))
  have hM_e : MI.encloses MR := fadd_sound (fdiv_sound hcy_lo (fmul_sound (fmul_sound hG_e hv) hcb_e) hcy_e)
    (fmul_sound (fmul_sound hc2 hJ_e) (fmul_sound (fadd_sound (fmul_sound hc4 hv) (fdiv_sound hcy_lo ha hcy_e)) hsy_e))
  have hT_e : TI.encloses TR := fadd_sound (fsub_sound (fmul_sound (fmul_sound hG_e hb) (fsq_sound hcz_e)) (fmul_sound hBf_e hb))
    (fmul_sound (fmul_sound hc2 hJ_e) (fmul_sound (fadd_sound (fmul_sound (fmul_sound hc2 hb) hcz_e) ha) hsz_e))
  let diagI (PI NI BI : I) := fadd (fsub (fadd (fmul LI PI) (fmul MI NI)) (fmul BI TI)) (fmul (fmul ⟨2199023255552, 2199023255552⟩ H') (fadd (fsub PI NI) (fmul BI cz)))
  let diagR (P N Bv : ℝ) := LR * P + MR * N - Bv * TR + 2 * rH * (P - N + Bv * Real.cos z)
  have hdiag_e {PI NI BI : I} {P N Bv : ℝ} (hP : PI.encloses P) (hN : NI.encloses N) (hB : BI.encloses Bv) :
      (diagI PI NI BI).encloses (diagR P N Bv) :=
    fadd_sound (fsub_sound (fadd_sound (fmul_sound hL_e hP) (fmul_sound hM_e hN)) (fmul_sound hB hT_e))
      (fmul_sound (fmul_sound hc2 hH') (fadd_sound (fsub_sound hP hN) (fmul_sound hB hcz_e)))
  let X0I := fadd (fsub (fmul (fmul GI iiI) (fsq cx)) (fmul (fmul ⟨2199023255552, 2199023255552⟩ H') p0)) (diagI px nx bx)
  let Y0I := fadd (fmul (fmul GI jjI) (fsq cy)) (fmul (fmul ⟨2199023255552, 2199023255552⟩ H') q0)
  let Z0I := fadd (fmul (fneg GI) (fsq r0)) (fmul (fmul ⟨2199023255552, 2199023255552⟩ H') r0)
  let D0RawI := diagI pd nd db
  let D0I := flo D0RawI
  have hX0_e : X0I.encloses (GR * iiR * Real.cos x ^ 2 - 2 * rH * pR + diagR pxR nxR bxR) :=
    fadd_sound (fsub_sound (fmul_sound (fmul_sound hG_e hii_e) (fsq_sound hcx_e)) (fmul_sound (fmul_sound hc2 hH') hp0_e)) (hdiag_e hpx_e hnx_e hbx_e)
  have hY0_e : Y0I.encloses (GR * jjR * Real.cos y ^ 2 + 2 * rH * qR) :=
    fadd_sound (fmul_sound (fmul_sound hG_e hjj_e) (fsq_sound hcy_e)) (fmul_sound (fmul_sound hc2 hH') hq0_e)
  have hZ0_e : Z0I.encloses (-GR * rR ^ 2 + 2 * rH * rR) :=
    fadd_sound (fmul_sound (fneg_sound hG_e) (fsq_sound hr0_e)) (fmul_sound (fmul_sound hc2 hH') hr0_e)
  have hD0_e_raw : D0RawI.encloses (diagR pdR ndR dbR) := hdiag_e hpd_e hnd_e hdb_e
  let D0R := Dyadic.tickValue D0RawI.lo
  let penI := fdiv (fmul ⟨6597069766656, 6597069766656⟩ (fsub ⟨1099511627776, 1099511627776⟩ (c pct))) (c pct)
  let twI := fmul ⟨2199023255552, 2199023255552⟩ (fsub ⟨1099511627776, 1099511627776⟩ (c pct))
  let mk0I := fmid p0; let mk1I := fmid (fneg q0); let mk2I := fmid (fneg r0)
  let jm0I := fdiv (fmul (fneg iiI) (fadd (fsq cx) caI)) ⟨2199023255552, 2199023255552⟩
  let jm1I := fdiv (fmul (fneg jjI) (fadd (fsq cy) cbI)) ⟨2199023255552, 2199023255552⟩
  let jm2I := fdiv (fmul (fsq b) (fadd (fsq cz) ccI)) ⟨2199023255552, 2199023255552⟩
  let mj0I := fmid jm0I; let mj1I := fmid jm1I; let mj2I := fmid jm2I
  let jd0I := fmul iiI (fsq sx); let jd1I := fmul jjI (fsq sy); let jd2I := fmul (fneg (fsq b)) (fsq sz)
  let half3 (xi : I) := fdiv (fmul ⟨3298534883328, 3298534883328⟩ (fsq xi)) ⟨2199023255552, 2199023255552⟩
  let q00I := fsub (fsub (fadd (fmul twI (fadd (fsq mk0I) (fsq mj0I))) (fadd X0I D0I)) (fmul penI (fadd (fsq (fsub p0 mk0I)) (fsq (fsub jm0I mj0I))))) (half3 jd0I)
  let q11I := fsub (fsub (fadd (fmul twI (fadd (fsq mk1I) (fsq mj1I))) (fadd Y0I D0I)) (fmul penI (fadd (fsq (fsub (fneg q0) mk1I)) (fsq (fsub jm1I mj1I))))) (half3 jd1I)
  let q22I := fsub (fsub (fadd (fmul twI (fadd (fsq mk2I) (fsq mj2I))) Z0I) (fmul penI (fadd (fsq (fsub (fneg r0) mk2I)) (fsq (fsub jm2I mj2I))))) (half3 jd2I)
  let q01I := fsub (fmul twI (fadd (fmul mk0I mk1I) (fmul mj0I mj1I))) D0I
  let q02I := fmul twI (fadd (fmul mk0I mk2I) (fmul mj0I mj2I))
  let q12I := fmul twI (fadd (fmul mk1I mk2I) (fmul mj1I mj2I))
  dsimp only at hq1_ok
  let j1R := -iiR * (Real.cos x ^ 2 + caR) / 2
  let j2R := -jjR * (Real.cos y ^ 2 + cbR) / 2
  let j3R := rb ^ 2 * (Real.cos z ^ 2 + ccR) / 2
  let r1R := iiR * Real.sin x ^ 2
  let r2R := jjR * Real.sin y ^ 2
  let r3R := -rb ^ 2 * Real.sin z ^ 2
  have hjm0_e : jm0I.encloses j1R := fdiv_sound (by decide) (fmul_sound (fneg_sound hii_e) (fadd_sound (fsq_sound hcx_e) hca_e)) hc2
  have hjm1_e : jm1I.encloses j2R := fdiv_sound (by decide) (fmul_sound (fneg_sound hjj_e) (fadd_sound (fsq_sound hcy_e) hcb_e)) hc2
  have hjm2_e : jm2I.encloses j3R := fdiv_sound (by decide) (fmul_sound (fsq_sound hb) (fadd_sound (fsq_sound hcz_e) hcc_e)) hc2
  have hjd0_e : jd0I.encloses r1R := fmul_sound hii_e (fsq_sound hsx_e)
  have hjd1_e : jd1I.encloses r2R := fmul_sound hjj_e (fsq_sound hsy_e)
  have hjd2_e : jd2I.encloses r3R := fmul_sound (fneg_sound (fsq_sound hb)) (fsq_sound hsz_e)
  have hhalf3 {xi : I} {xr : ℝ} (hx_ : xi.encloses xr) : (half3 xi).encloses ((3 / 2 : ℝ) * xr ^ 2) := by
    have h := fdiv_sound (by decide) (fmul_sound hc3 (fsq_sound hx_)) hc2
    convert h using 1; ring
  have htw_e := fmul_sound hc2 (fsub_sound hc1 hpart_e)
  have hmk0_e := fmid_singleton p0; have hmk1_e := fmid_singleton (fneg q0); have hmk2_e := fmid_singleton (fneg r0)
  have hmj0_e := fmid_singleton jm0I; have hmj1_e := fmid_singleton jm1I; have hmj2_e := fmid_singleton jm2I
  have hQ1_strict : 0 < edgePowerD (fourFixed ra rb ru rv x y z)
      (prescribedSpeed ra rb ru rv x y z
        (pxR * (Real.sin x / Real.cos x) ^ 2 + pdR * (Real.sin x / Real.cos x - Real.sin y / Real.cos y) ^ 2)
        (nxR * (Real.sin x / Real.cos x) ^ 2 + ndR * (Real.sin x / Real.cos x - Real.sin y / Real.cos y) ^ 2)
        (-bxR * (Real.sin x / Real.cos x) ^ 2 - dbR * (Real.sin x / Real.cos x - Real.sin y / Real.cos y) ^ 2)) 1 := by
    set X := Real.sin x / Real.cos x
    set Y := Real.sin y / Real.cos y
    set Z := Real.sin z / Real.cos z
    set P := pxR * X ^ 2 + pdR * (X - Y) ^ 2
    set N := nxR * X ^ 2 + ndR * (X - Y) ^ 2
    set Bv := -bxR * X ^ 2 - dbR * (X - Y) ^ 2
    have hsxX : Real.sin x = Real.cos x * X := by dsimp [X]; rw [mul_comm, div_mul_cancel₀ _ hcx_pos.ne']
    have hsyY : Real.sin y = Real.cos y * Y := by dsimp [Y]; rw [mul_comm, div_mul_cancel₀ _ hcy_pos.ne']
    have hszZ : Real.sin z = Real.cos z * Z := by dsimp [Z]; rw [mul_comm, div_mul_cancel₀ _ hcz_pos.ne']
    have hNZ : X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0 := by
      by_contra h0; push_neg at h0
      exact hne ⟨principal_tan_zero hx h0.1, principal_tan_zero hy h0.2.1, principal_tan_zero hz h0.2.2⟩
    have hhalf := prescribed_first_degree_formula ra rb ru rv x y z P N Bv ha_sq ha0.ne' hb_sq hu_sq hv_sq hx hy hz
    have hzero := prescribed_force_zero ra rb ru rv x y z P N Bv ha0.ne' hx hy hz hb_sq hu_sq hv_sq
    dsimp only at hhalf hzero
    have hG_eq : nearMomentG ra rb ru rv (Real.sin x) (Real.sin y) (Real.sin z) = GR := by
      unfold nearMomentG; rfl
    have hQ1_eq : edgePowerD (fourFixed ra rb ru rv x y z) (prescribedSpeed ra rb ru rv x y z P N Bv) 1 / 2 =
        2 * (lin3 pR (-qR) (-rR) X Y Z) ^ 2 + 2 * (lin3 j1R j2R j3R X Y Z) ^ 2 -
        (lin3 r1R r2R r3R X Y Z) ^ 2 / 2 +
        (GR * iiR * Real.cos x ^ 2 - 2 * rH * pR + diagR pxR nxR bxR) * X ^ 2 +
        (GR * jjR * Real.cos y ^ 2 + 2 * rH * qR) * Y ^ 2 +
        (-GR * rR ^ 2 + 2 * rH * rR) * Z ^ 2 +
        diagR pdR ndR dbR * (X - Y) ^ 2 := by
      rw [hhalf, hzero]
      have hx1 : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq x]
      have hy1 : Real.cos y ^ 2 + Real.sin y ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq y]
      have hz1 : Real.cos z ^ 2 + Real.sin z ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq z]
      have hJ_lin : JR = lin3 j1R j2R j3R X Y Z - lin3 r1R r2R r3R X Y Z / 2 := by
        simp only [lin3, JR, j1R, j2R, j3R, r1R, r2R, r3R,
          show caR = Real.cos x ^ 2 - Real.sin x ^ 2 by dsimp [caR]; linarith [hx1],
          show cbR = Real.cos y ^ 2 - Real.sin y ^ 2 by dsimp [cbR]; linarith [hy1],
          show ccR = Real.cos z ^ 2 - Real.sin z ^ 2 by dsimp [ccR]; linarith [hz1], hsxX, hsyY, hszZ]
        ring
      have hJ_ang : JR + (iiR * Real.sin x ^ 2 * X + jjR * Real.sin y ^ 2 * Y - rb ^ 2 * Real.sin z ^ 2 * Z) =
          lin3 j1R j2R j3R X Y Z + lin3 r1R r2R r3R X Y Z / 2 := by
        simp only [lin3, JR, j1R, j2R, j3R, r1R, r2R, r3R,
          show caR = Real.cos x ^ 2 - Real.sin x ^ 2 by dsimp [caR]; linarith [hx1],
          show cbR = Real.cos y ^ 2 - Real.sin y ^ 2 by dsimp [cbR]; linarith [hy1],
          show ccR = Real.cos z ^ 2 - Real.sin z ^ 2 by dsimp [ccR]; linarith [hz1], hsxX, hsyY, hszZ]
        ring
      have hcross : firstCrossError ra rb ru rv x y z X Y Z P N Bv =
          (iiR * Real.sin x ^ 2 * X + jjR * Real.sin y ^ 2 * Y - rb ^ 2 * Real.sin z ^ 2 * Z) +
          ((4 * ru - ra / Real.cos x) * Real.sin x * P +
           (4 * rv + ra / Real.cos y) * Real.sin y * N +
           (2 * rb * Real.cos z + ra) * Real.sin z * Bv) := by
        unfold firstCrossError; dsimp only [iiR, jjR]; ring
      have hJJ : 2 * JR * (JR + (iiR * Real.sin x ^ 2 * X + jjR * Real.sin y ^ 2 * Y - rb ^ 2 * Real.sin z ^ 2 * Z)) =
          2 * (lin3 j1R j2R j3R X Y Z) ^ 2 - (lin3 r1R r2R r3R X Y Z) ^ 2 / 2 := by
        rw [hJ_ang, hJ_lin]; ring
      have hLHS : 4 * (rH * (P - N - Bv * Real.cos z - pR * X ^ 2 + qR * Y ^ 2 + rR * Z ^ 2) +
            (ru * Real.sin x - rv * Real.sin y - rb * Real.sin z) ^ 2) / 2 +
          GR * (iiR * Real.cos x ^ 2 * X ^ 2 + jjR * Real.cos y ^ 2 * Y ^ 2 - rR ^ 2 * Z ^ 2 +
            (ru * caR / Real.cos x) * P + (rv * cbR / Real.cos y) * N + rb * Real.cos z ^ 2 * Bv) -
          GzR * rb * Bv + 2 * JR * (JR + firstCrossError ra rb ru rv x y z X Y Z P N Bv) =
          2 * (pR * X - qR * Y - rR * Z) ^ 2 +
          (2 * (lin3 j1R j2R j3R X Y Z) ^ 2 - (lin3 r1R r2R r3R X Y Z) ^ 2 / 2) +
          (GR * iiR * Real.cos x ^ 2 - 2 * rH * pR) * X ^ 2 +
          (GR * jjR * Real.cos y ^ 2 + 2 * rH * qR) * Y ^ 2 +
          (-GR * rR ^ 2 + 2 * rH * rR) * Z ^ 2 +
          (LR * P + MR * N + Bv * TR + 2 * rH * (P - N - Bv * Real.cos z)) := by
        rw [hcross]
        have hK : ru * Real.sin x - rv * Real.sin y - rb * Real.sin z = pR * X - qR * Y - rR * Z := by
          dsimp only [pR, qR, rR]; rw [hsxX, hsyY, hszZ]; ring
        rw [hK]
        dsimp only [LR, MR, TR]
        linear_combination hJJ
      have hlin : lin3 pR (-qR) (-rR) X Y Z = pR * X - qR * Y - rR * Z := by unfold lin3; ring
      have hdiag_exp : diagR pxR nxR bxR * X ^ 2 + diagR pdR ndR dbR * (X - Y) ^ 2 =
          LR * P + MR * N + Bv * TR + 2 * rH * (P - N - Bv * Real.cos z) := by
        dsimp only [diagR, P, N, Bv]; ring
      have hEq0 : 4 * (horizontalH ra rb ru rv x y z *
            (P - N - Bv * Real.cos z - ru * Real.cos x * X ^ 2 + rv * Real.cos y * Y ^ 2 + rb * Real.cos z * Z ^ 2) +
            (ru * Real.sin x - rv * Real.sin y - rb * Real.sin z) ^ 2) / 2 +
          nearMomentG ra rb ru rv (Real.sin x) (Real.sin y) (Real.sin z) *
            ((1 - 2 * ru ^ 2) * Real.cos x ^ 2 * X ^ 2 + (1 - 2 * rv ^ 2) * Real.cos y ^ 2 * Y ^ 2 - (rb * Real.cos z) ^ 2 * Z ^ 2 +
              (ru * (1 - 2 * Real.sin x ^ 2) / Real.cos x) * P + (rv * (1 - 2 * Real.sin y ^ 2) / Real.cos y) * N + rb * Real.cos z ^ 2 * Bv) -
          2 * (ru ^ 2 + rv ^ 2 - ra ^ 2 - rb ^ 2 + (1 - 2 * ru ^ 2) * Real.sin x ^ 2 + (1 - 2 * rv ^ 2) * Real.sin y ^ 2 - rb ^ 2 * Real.sin z ^ 2) * rb * Bv +
          2 * (-(1 - 2 * ru ^ 2) * Real.cos x * Real.sin x - (1 - 2 * rv ^ 2) * Real.cos y * Real.sin y + rb ^ 2 * Real.cos z * Real.sin z) *
            ((-(1 - 2 * ru ^ 2) * Real.cos x * Real.sin x - (1 - 2 * rv ^ 2) * Real.cos y * Real.sin y + rb ^ 2 * Real.cos z * Real.sin z) +
              firstCrossError ra rb ru rv x y z X Y Z P N Bv) =
          2 * (lin3 pR (-qR) (-rR) X Y Z) ^ 2 + 2 * (lin3 j1R j2R j3R X Y Z) ^ 2 -
          (lin3 r1R r2R r3R X Y Z) ^ 2 / 2 +
          (GR * iiR * Real.cos x ^ 2 - 2 * rH * pR + diagR pxR nxR bxR) * X ^ 2 +
          (GR * jjR * Real.cos y ^ 2 + 2 * rH * qR) * Y ^ 2 +
          (-GR * rR ^ 2 + 2 * rH * rR) * Z ^ 2 +
          diagR pdR ndR dbR * (X - Y) ^ 2 := by
        have eH : horizontalH ra rb ru rv x y z = rH := rfl
        have ep : ru * Real.cos x = pR := rfl
        have eq_ : rv * Real.cos y = qR := rfl
        have er : rb * Real.cos z = rR := rfl
        have eii : 1 - 2 * ru ^ 2 = iiR := rfl
        have ejj : 1 - 2 * rv ^ 2 = jjR := rfl
        have eca : 1 - 2 * Real.sin x ^ 2 = caR := rfl
        have ecb : 1 - 2 * Real.sin y ^ 2 = cbR := rfl
        have eGz : 2 * (ru ^ 2 + rv ^ 2 - ra ^ 2 - rb ^ 2 + iiR * Real.sin x ^ 2 + jjR * Real.sin y ^ 2 - rb ^ 2 * Real.sin z ^ 2) = GzR := rfl
        have eJ : -iiR * Real.cos x * Real.sin x - jjR * Real.cos y * Real.sin y + rb ^ 2 * Real.cos z * Real.sin z = JR := by
          dsimp only [JR]; ring
        rw [hG_eq, eH, ep, eq_, er, eii, ejj, eca, ecb, eGz, eJ, hLHS, hlin, ← hdiag_exp]; ring
      exact hEq0
    have hmat_pos : 0 < (outsideLowerMat tauR
        (GR * iiR * Real.cos x ^ 2 - 2 * rH * pR + diagR pxR nxR bxR)
        (GR * jjR * Real.cos y ^ 2 + 2 * rH * qR)
        (-GR * rR ^ 2 + 2 * rH * rR)
        D0R
        pR (-qR) (-rR) j1R j2R j3R
        (((fmid p0).lo : ℝ) / Dyadic.scale) (((fmid (fneg q0)).lo : ℝ) / Dyadic.scale) (((fmid (fneg r0)).lo : ℝ) / Dyadic.scale)
        (((fmid jm0I).lo : ℝ) / Dyadic.scale) (((fmid jm1I).lo : ℝ) / Dyadic.scale) (((fmid jm2I).lo : ℝ) / Dyadic.scale)
        r1R r2R r3R).eval X Y Z := by
      have hq1_ok' : fastPos3B q00I q11I q22I q01I q02I q12I = true := hq1_ok
      have hlow := fastPos3B_sound hq1_ok'
        (fsub_sound (fsub_sound (fadd_sound (fmul_sound htw_e (fadd_sound (fsq_sound hmk0_e) (fsq_sound hmj0_e)))
            (fadd_sound hX0_e (flo_sound hD0_e_raw)))
            (fmul_sound hpen_e (fadd_sound (fsq_sound (fsub_sound hp0_e hmk0_e)) (fsq_sound (fsub_sound hjm0_e hmj0_e)))))
          (hhalf3 hjd0_e))
        (fsub_sound (fsub_sound (fadd_sound (fmul_sound htw_e (fadd_sound (fsq_sound hmk1_e) (fsq_sound hmj1_e)))
            (fadd_sound hY0_e (flo_sound hD0_e_raw)))
            (fmul_sound hpen_e (fadd_sound (fsq_sound (fsub_sound (fneg_sound hq0_e) hmk1_e)) (fsq_sound (fsub_sound hjm1_e hmj1_e)))))
          (hhalf3 hjd1_e))
        (fsub_sound (fsub_sound (fadd_sound (fmul_sound htw_e (fadd_sound (fsq_sound hmk2_e) (fsq_sound hmj2_e)))
            hZ0_e)
            (fmul_sound hpen_e (fadd_sound (fsq_sound (fsub_sound (fneg_sound hr0_e) hmk2_e)) (fsq_sound (fsub_sound hjm2_e hmj2_e)))))
          (hhalf3 hjd2_e))
        (fsub_sound (fmul_sound htw_e (fadd_sound (fmul_sound hmk0_e hmk1_e) (fmul_sound hmj0_e hmj1_e))) (flo_sound hD0_e_raw))
        (fmul_sound htw_e (fadd_sound (fmul_sound hmk0_e hmk2_e) (fmul_sound hmj0_e hmj2_e)))
        (fmul_sound htw_e (fadd_sound (fmul_sound hmk1_e hmk2_e) (fmul_sound hmj1_e hmj2_e)))
        hNZ
      convert hlow using 1
      unfold outsideLowerMat
      dsimp only
      rw [Mat6.eval_add, Mat6.eval_scale, Mat6.eval_add, Mat6.eval_outer, Mat6.eval_outer]
      simp only [Mat6.eval, quad3, lin3]; ring
    have hhalf_pos : 0 < edgePowerD (fourFixed ra rb ru rv x y z) (prescribedSpeed ra rb ru rv x y z P N Bv) 1 / 2 :=
      hmat_pos.trans_le (outside_lower_matrix_le
        pR (-qR) (-rR) j1R j2R j3R
        (((fmid p0).lo : ℝ) / Dyadic.scale) (((fmid (fneg q0)).lo : ℝ) / Dyadic.scale) (((fmid (fneg r0)).lo : ℝ) / Dyadic.scale)
        (((fmid jm0I).lo : ℝ) / Dyadic.scale) (((fmid jm1I).lo : ℝ) / Dyadic.scale) (((fmid jm2I).lo : ℝ) / Dyadic.scale)
        r1R r2R r3R X Y Z
        htau_pos htau_le (flo_le hD0_e_raw) hQ1_eq)
    linarith only [hhalf_pos]
  exact hQ1_strict


end Sphere.Proofs.M721Work.TickForce
