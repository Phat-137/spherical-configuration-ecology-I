import SphereWork.M721.NearQ1AllRoots
import SphereWork.M721.NearInputSound
import SphereWork.M721.NearRootScaling
import SphereWork.M721.NearAngularBounds
import SphereWork.M721.NearConstantForce
import SphereWork.M721.NearCrossErrorBound
import SphereWork.M721.NearRealization
import SphereWork.M721.RegionRoots
import SphereWork.M721.ForceMatrixSound
import SphereWork.M721.CompensationSound

/-! Soundness of the 20 precomputed near-region Q1 integer positivity certificates
(`NearQ1Ticks.all_near_Q1_integer_positive`), together with the exact real
compensation matrices (`P_mat, N_mat, B_mat`) shared with the higher-degree check. -/
noncomputable section
namespace Sphere.Proofs.M721Work
open Sphere.Tasks

private abbrev NI := Dyadic

private def nC (n : ℤ) : NI := tick1000 n
private def nsat (t : NI) : NI := ⟨0, t.hi⟩
private def nlo (t : NI) : NI := ⟨t.lo, t.lo⟩
private def nhi (t : NI) : NI := ⟨t.hi, t.hi⟩
private def nsq (t : NI) : NI := t.squareInterval
private def nmag (t : NI) : NI := ⟨t.magnitude, t.magnitude⟩
private def ncosBox (s : NI) : NI := (Dyadic.sub (Dyadic.point 1) (nsq s)).sqrtInterval

private def nearRowNorm (M : TickForce.Six) : NI :=
  let n := max (Dyadic.add (nmag (M 0)) (nmag (M 4))).hi
    (max (Dyadic.add (nmag (M 1)) (nmag (M 5))).hi
      (Dyadic.add (Dyadic.add (nmag (M 2)) (nmag (M 4))) (nmag (M 5))).hi)
  ⟨n, n⟩

structure NearGeomGuards (i : Fin 20) : Prop where
  cos_s : Dyadic.sqrtCheck
    (Dyadic.sub (Dyadic.point 1) (nsq (Dyadic.mul (nC 500) (nsq (nearRoot i))).symmetric))
    (ncosBox (Dyadic.mul (nC 500) (nsq (nearRoot i))).symmetric)
  b_pos : 0 < ((TickForce.nearSquareInput (nearRoot i)).sqrtInterval.sub ((nearRoot i).div (Dyadic.point 2))).lo
  cx_pos : 0 < (ncosBox (Dyadic.mul (nC 500) (nsq (nearRoot i))).symmetric).lo
  r_pos : 0 < (Dyadic.mul
    ((TickForce.nearSquareInput (nearRoot i)).sqrtInterval.sub ((nearRoot i).div (Dyadic.point 2)))
    (ncosBox (Dyadic.mul (nC 500) (nsq (nearRoot i))).symmetric)).lo
  qr_pos : 0 < (Dyadic.add
    (Dyadic.mul ((TickForce.nearSquareInput (nearRoot i)).sqrtInterval.add ((nearRoot i).div (Dyadic.point 2)) |>.add
      (Dyadic.mul (nC 500) (nsq (nearRoot i))).symmetric)
      (ncosBox (Dyadic.mul (nC 500) (nsq (nearRoot i))).symmetric))
    (Dyadic.mul
      ((TickForce.nearSquareInput (nearRoot i)).sqrtInterval.sub ((nearRoot i).div (Dyadic.point 2)))
      (ncosBox (Dyadic.mul (nC 500) (nsq (nearRoot i))).symmetric))).lo
  den_pos :
    let dist := nearRoot i
    let d2 := nsq dist
    let δ := Dyadic.mul (nC 500) d2
    let m0 := (TickForce.nearSquareInput dist).sqrtInterval
    let a := Dyadic.add m0 (dist.div (Dyadic.point 2))
    let b := Dyadic.sub m0 (dist.div (Dyadic.point 2))
    let v := Dyadic.add a δ.symmetric
    let H := δ.symmetric
    let sx := δ.symmetric
    let cx := ncosBox sx
    let q := Dyadic.mul v cx
    let r := Dyadic.mul b cx
    let m2 := Dyadic.div (Dyadic.mul q r) (Dyadic.add q r)
    let m := Dyadic.add m2 (nC 150)
    let hk := Dyadic.add (Dyadic.div m (nsq r)) (Dyadic.div (Dyadic.point 1) (Dyadic.add q r))
    0 < (Dyadic.mul (Dyadic.point 4) (Dyadic.add (nC 500) (Dyadic.mul H hk))).lo
  h_pos :
    let dist := nearRoot i
    let d2 := nsq dist
    let δ := Dyadic.mul (nC 500) d2
    let m0 := (TickForce.nearSquareInput dist).sqrtInterval
    let a := Dyadic.add m0 (dist.div (Dyadic.point 2))
    let b := Dyadic.sub m0 (dist.div (Dyadic.point 2))
    let v := Dyadic.add a δ.symmetric
    let u := Dyadic.add b δ.symmetric
    let sx := δ.symmetric
    let cx := ncosBox sx
    let p := Dyadic.mul u cx
    let q := Dyadic.mul v cx
    let r := Dyadic.mul b cx
    let ii := Dyadic.sub (Dyadic.point 1) (Dyadic.mul (Dyadic.point 2) (nsq u))
    let jj := Dyadic.sub (Dyadic.point 1) (Dyadic.mul (Dyadic.point 2) (nsq v))
    0 < (Dyadic.sub (Dyadic.add (Dyadic.mul ii (nsq cx)) (Dyadic.mul jj (nsq cx)))
      (Dyadic.mul r (Dyadic.sub p q))).lo
  g_pos :
    let dist := nearRoot i
    let d2 := nsq dist
    let δ := Dyadic.mul (nC 500) d2
    let m0 := (TickForce.nearSquareInput dist).sqrtInterval
    let a := Dyadic.add m0 (dist.div (Dyadic.point 2))
    let b := Dyadic.sub m0 (dist.div (Dyadic.point 2))
    let v := Dyadic.add a δ.symmetric
    let u := Dyadic.add b δ.symmetric
    let sx := δ.symmetric
    let ii := Dyadic.sub (Dyadic.point 1) (Dyadic.mul (Dyadic.point 2) (nsq u))
    let jj := Dyadic.sub (Dyadic.point 1) (Dyadic.mul (Dyadic.point 2) (nsq v))
    let ca := Dyadic.sub (Dyadic.point 1) (Dyadic.mul (Dyadic.point 2) (nsq sx))
    let G := nhi (Dyadic.mul (Dyadic.point 2) (Dyadic.sub (Dyadic.sub
      (Dyadic.add (nsq a) (Dyadic.mul (nsq b) ca)) (Dyadic.mul ii ca)) (Dyadic.mul jj ca)))
    0 < G.lo
  gmin_pos :
    let d2 := nsq (nearRoot i)
    let coef := nC 501
    let gm_hi := Dyadic.mul (nsq coef) (nhi d2)
    0 < gm_hi.lo
  r2_pos :
    let dist := nearRoot i
    let d2 := nsq dist
    let δ := Dyadic.mul (nC 500) d2
    let m0 := (TickForce.nearSquareInput dist).sqrtInterval
    let b := Dyadic.sub m0 (dist.div (Dyadic.point 2))
    let cx := ncosBox δ.symmetric
    0 < (nsq (Dyadic.mul b cx)).lo
  gmin_lo_pos :
    let d2 := nsq (nearRoot i)
    let coef := nC 501
    let GminI := Dyadic.div (Dyadic.mul (Dyadic.point 2) (Dyadic.sub (nC 600)
      (Dyadic.mul (Dyadic.mul (Dyadic.point 5) (nsq coef)) (nhi d2))))
      (Dyadic.mul (nsq coef) (nhi d2))
    0 < GminI.lo

set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in
private lemma near_geom_guards_all (i : Fin 20) : NearGeomGuards i := by
  have h : ∀ j : Fin 20, NearGeomGuards j := by
    intro j
    fin_cases j <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  exact h i

private lemma nC_sound (n : ℤ) : (nC n).encloses ((n : ℝ) / 1000) := by
  exact Dyadic.div_sound (by decide) (Dyadic.exact_sound n) (Dyadic.exact_sound 1000)

private lemma nmag_exact (A : NI) :
    (nmag A).encloses (Dyadic.tickValue A.magnitude) :=
  Dyadic.exactTick_sound A.magnitude

private lemma nmag_le {A : NI} {x : ℝ} (h : A.encloses x) :
    |x| ≤ Dyadic.tickValue A.magnitude := by
  have h1 : |Dyadic.scale * x| ≤ (A.magnitude : ℝ) := by
    apply abs_le.mpr
    have hl : -(A.magnitude : ℝ) ≤ (A.lo : ℝ) := by
      have : -A.magnitude ≤ A.lo := by unfold Dyadic.magnitude; omega
      exact_mod_cast this
    have hr : (A.hi : ℝ) ≤ (A.magnitude : ℝ) := by
      have : A.hi ≤ A.magnitude := by unfold Dyadic.magnitude; omega
      exact_mod_cast this
    exact ⟨hl.trans h.1, h.2.trans hr⟩
  rw [abs_mul, abs_of_pos Dyadic.scale_pos] at h1
  unfold Dyadic.tickValue
  exact (le_div_iff₀ Dyadic.scale_pos).mpr (by linarith)

private lemma nearRowNorm_bound {M : TickForce.Six} {A : Mat6}
    (hM : A.EnclosedBy (TickForce.asMat M)) (h3 : A.xw = 0) (X W D : ℝ) :
    |A.eval X W D| ≤ Dyadic.tickValue (nearRowNorm M).hi * (X ^ 2 + W ^ 2 + D ^ 2) := by
  have hadd {I J : NI} {r s : ℝ} (hI : I.encloses r) (hJ : J.encloses s) :
      |r| + |s| ≤ Dyadic.tickValue (Dyadic.add (nmag I) (nmag J)).hi :=
    (add_le_add (nmag_le hI) (nmag_le hJ)).trans
      (Dyadic.upper_value (Dyadic.add_sound (nmag_exact I) (nmag_exact J)))
  have hle_tick {u v : ℤ} (h : u ≤ v) : Dyadic.tickValue u ≤ Dyadic.tickValue v := by
    unfold Dyadic.tickValue
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) Dyadic.scale_pos.le
  have h1 : |A.xx| + |A.xw| + |A.xd| ≤ Dyadic.tickValue (nearRowNorm M).hi := by
    rw [h3, abs_zero, add_zero]
    exact (hadd hM.1 hM.2.2.2.2.1).trans (hle_tick (le_max_left _ _))
  have h2 : |A.ww| + |A.xw| + |A.wd| ≤ Dyadic.tickValue (nearRowNorm M).hi := by
    rw [h3, abs_zero, add_zero]
    exact (hadd hM.2.1 hM.2.2.2.2.2).trans (hle_tick ((le_max_left _ _).trans (le_max_right _ _)))
  have h3' : |A.dd| + |A.xd| + |A.wd| ≤ Dyadic.tickValue (nearRowNorm M).hi := by
    have hh := (add_le_add (add_le_add (nmag_le hM.2.2.1) (nmag_le hM.2.2.2.2.1)) (nmag_le hM.2.2.2.2.2)).trans
      (Dyadic.upper_value (Dyadic.add_sound (Dyadic.add_sound (nmag_exact (M 2)) (nmag_exact (M 4))) (nmag_exact (M 5))))
    exact hh.trans (hle_tick ((le_max_right _ _).trans (le_max_right _ _)))
  exact quad3_abs_row_bound h1 h2 h3' X W D

private lemma nearRowNorm_bound_N {M : TickForce.Six} {A : Mat6}
    (hM : A.EnclosedBy (TickForce.asMat M)) (h3 : A.xw = 0) (_h4 : A.xd = 0) (X W D : ℝ) :
    |A.eval X W D| ≤ Dyadic.tickValue (nearRowNorm M).hi * (X ^ 2 + W ^ 2 + D ^ 2) :=
  nearRowNorm_bound hM h3 X W D

private lemma nsat_sound {A : NI} {x y : ℝ} (h : A.encloses x) (hy0 : 0 ≤ y) (hyx : y ≤ x) :
    (nsat A).encloses y :=
  ⟨by simpa [nsat] using mul_nonneg Dyadic.scale_pos.le hy0,
   (mul_le_mul_of_nonneg_left hyx Dyadic.scale_pos.le).trans h.2⟩

private lemma outer_tick_sound (v : Fin 3 → NI) (a b c : ℝ)
    (h0 : (v 0).encloses a) (h1 : (v 1).encloses b) (h2 : (v 2).encloses c) :
    let out : TickForce.Six := ![nsq (v 0), nsq (v 1), nsq (v 2), Dyadic.mul (v 0) (v 1),
      Dyadic.mul (v 0) (v 2), Dyadic.mul (v 1) (v 2)]
    (Mat6.outer a b c).EnclosedBy (TickForce.asMat out) :=
  ⟨Dyadic.squareInterval_sound h0, Dyadic.squareInterval_sound h1, Dyadic.squareInterval_sound h2,
   Dyadic.mul_sound h0 h1, Dyadic.mul_sound h0 h2, Dyadic.mul_sound h1 h2⟩

private lemma cross_tick_sound (u v : Fin 3 → NI) (a b c d e f : ℝ)
    (h0 : (u 0).encloses a) (h1 : (u 1).encloses b) (h2 : (u 2).encloses c)
    (g0 : (v 0).encloses d) (g1 : (v 1).encloses e) (g2 : (v 2).encloses f) :
    let cr : TickForce.Six := ![
      Dyadic.mul (Dyadic.mul (Dyadic.point 2) (u 0)) (v 0),
      Dyadic.mul (Dyadic.mul (Dyadic.point 2) (u 1)) (v 1),
      Dyadic.mul (Dyadic.mul (Dyadic.point 2) (u 2)) (v 2),
      Dyadic.add (Dyadic.mul (u 0) (v 1)) (Dyadic.mul (u 1) (v 0)),
      Dyadic.add (Dyadic.mul (u 0) (v 2)) (Dyadic.mul (u 2) (v 0)),
      Dyadic.add (Dyadic.mul (u 1) (v 2)) (Dyadic.mul (u 2) (v 1))]
    (Mat6.cross a b c d e f).EnclosedBy (TickForce.asMat cr) := by
  have c2 : (Dyadic.point 2).encloses (2 : ℝ) := by simpa using Dyadic.exact_sound 2
  exact ⟨Dyadic.mul_sound (Dyadic.mul_sound c2 h0) g0,
    Dyadic.mul_sound (Dyadic.mul_sound c2 h1) g1,
    Dyadic.mul_sound (Dyadic.mul_sound c2 h2) g2,
    Dyadic.add_sound (Dyadic.mul_sound h0 g1) (Dyadic.mul_sound h1 g0),
    Dyadic.add_sound (Dyadic.mul_sound h0 g2) (Dyadic.mul_sound h2 g0),
    Dyadic.add_sound (Dyadic.mul_sound h1 g2) (Dyadic.mul_sound h2 g1)⟩

private lemma foldl6_sound (M : TickForce.Six) (T : Fin 6 → TickForce.Six) (B : TickForce.Six)
    (m : Fin 6 → ℝ) (t : Fin 6 → Fin 6 → ℝ) (b : Fin 6 → ℝ)
    (hm : ∀ j, (M j).encloses (m j))
    (ht : ∀ j n, (T j n).encloses (t j n))
    (hb : ∀ n, (B n).encloses (b n)) (n : Fin 6) :
    (([0, 1, 2, 3, 4, 5] : List (Fin 6)).foldl
      (fun A j => Dyadic.add A (Dyadic.mul (M j) (T j n))) (B n)).encloses
      (b n + m 0 * t 0 n + m 1 * t 1 n + m 2 * t 2 n + m 3 * t 3 n + m 4 * t 4 n + m 5 * t 5 n) := by
  dsimp only [List.foldl]
  exact Dyadic.add_sound (Dyadic.add_sound (Dyadic.add_sound (Dyadic.add_sound
    (Dyadic.add_sound (Dyadic.add_sound (hb n) (Dyadic.mul_sound (hm 0) (ht 0 n)))
      (Dyadic.mul_sound (hm 1) (ht 1 n)))
    (Dyadic.mul_sound (hm 2) (ht 2 n)))
    (Dyadic.mul_sound (hm 3) (ht 3 n)))
    (Dyadic.mul_sound (hm 4) (ht 4 n)))
    (Dyadic.mul_sound (hm 5) (ht 5 n))

/-- Common real compensation matrices for a point in `fourSmall`, enclosed by the
interval witnesses in both `NearQ1Ticks.firstForceMatrix` and `TickForce.nearCompensation`. -/
structure NearCompData (i : Fin 20) (ra rb ru rv x y z : ℝ) where
  phiR : ℝ
  phi_nn : 0 ≤ phiR
  phi_ge :
    let p := ru * Real.cos x; let q := rv * Real.cos y; let r := rb * Real.cos z
    let k := (q + r - p) / r; let l := (q + r) / r
    let m := q * r / (q + r) + 15 / 100
    let A1 := 2 * m * k / r - 2 * p / (q + r)
    let A2 := -m * l / r
    let A3 := m / r ^ 2 + 1 / (q + r)
    let H := horizontalH ra rb ru rv x y z
    0 < (1 : ℝ) / 2 + H * A3 ∧ (A1 ^ 2 + A2 ^ 2) / (4 * ((1 : ℝ) / 2 + H * A3)) ≤ phiR
  r_pos : 0 < rb * Real.cos z
  qr_pos : 0 < rv * Real.cos y + rb * Real.cos z
  Pmat : Mat6
  Nmat : Mat6
  Bmat : Mat6
  Pdef :
    let p := ru * Real.cos x; let q := rv * Real.cos y; let r := rb * Real.cos z
    let k := (q + r - p) / r; let l := (q + r) / r
    let m1 := p * (1 - p / (q + r)); let m := q * r / (q + r) + 15 / 100
    let hp := max (horizontalH ra rb ru rv x y z) 0 * phiR
    Pmat = ⟨m1 - m * k ^ 2 + 35 / 1000 + hp, 35 / 1000, 23 / 100 + hp, 0, m * k * l / 2, 0⟩
  Ndef :
    let q := rv * Real.cos y; let r := rb * Real.cos z
    let l := (q + r) / r; let m := q * r / (q + r) + 15 / 100
    let hn := max (-horizontalH ra rb ru rv x y z) 0 * phiR
    Nmat = ⟨35 / 1000 + hn + Real.cos z / 100, -115 / 1000 + Real.cos z / 100,
      23 / 100 + hn + Real.cos z / 100, 0, 0, -m * l / 2⟩
  Bdef : Bmat = ⟨-(1 : ℝ) / 100, -(1 : ℝ) / 100, -(1 : ℝ) / 100, 0, 0, 0⟩
  phi_enc :
    let dist := nearRoot i
    let d2 := nsq dist
    let δ := Dyadic.mul (nC 500) d2
    let m0 := (TickForce.nearSquareInput dist).sqrtInterval
    let a := Dyadic.add m0 (dist.div (Dyadic.point 2))
    let b := Dyadic.sub m0 (dist.div (Dyadic.point 2))
    let v := Dyadic.add a δ.symmetric
    let u := Dyadic.add b δ.symmetric
    let H := δ.symmetric
    let sx := δ.symmetric
    let cx := ncosBox sx
    let p := Dyadic.mul u cx
    let q := Dyadic.mul v cx
    let r := Dyadic.mul b cx
    let k := Dyadic.div (Dyadic.sub (Dyadic.add q r) p) r
    let l := Dyadic.div (Dyadic.add q r) r
    let m2 := Dyadic.div (Dyadic.mul q r) (Dyadic.add q r)
    let m := Dyadic.add m2 (nC 150)
    let hx := Dyadic.sub (Dyadic.div (Dyadic.mul (Dyadic.mul (Dyadic.point 2) m) k) r)
      (Dyadic.div (Dyadic.mul (Dyadic.point 2) p) (Dyadic.add q r))
    let hd := Dyadic.div (Dyadic.mul (Dyadic.neg m) l) r
    let hk := Dyadic.add (Dyadic.div m (nsq r)) (Dyadic.div (Dyadic.point 1) (Dyadic.add q r))
    (nhi (Dyadic.div (Dyadic.add (nsq hx) (nsq hd))
      (Dyadic.mul (Dyadic.point 4) (Dyadic.add (nC 500) (Dyadic.mul H hk))))).encloses phiR

lemma near_comp_exists {i : Fin 20} {ra rb ru rv x y z : ℝ}
    (hreg : fourCriticalRegion ra rb ru rv x y z)
    (hN : fourSmall ra rb ru rv x y z)
    (hD : (nearRoot i).encloses (radialGap ra rb))
    (hD0 : (band1000 (-900) 900).encloses (radialD0 ra rb)) :
    ∃ D : NearCompData i ra rb ru rv x y z, True := by
  have hg := near_geom_guards_all i
  have hIn := TickForce.near_input_sound hreg.1 hN hD hD0
  have hcx_pos := principal_cos_pos hreg.2.2.2.2.2.2.2.1
  have hcy_pos := principal_cos_pos hreg.2.2.2.2.2.2.2.2.1
  have hcz_pos := principal_cos_pos hreg.2.2.2.2.2.2.2.2.2.1
  let dist := nearRoot i
  let d2 := nsq dist
  let δ := Dyadic.mul (nC 500) d2
  let sx := δ.symmetric
  let cx := ncosBox sx
  have hcx_e : cx.encloses (Real.cos x) := by
    rw [cosine_as_sqrt hcx_pos.le]
    exact Dyadic.sqrtInterval_sound hg.cos_s
      (Dyadic.sub_sound (Dyadic.exact_sound 1) (Dyadic.squareInterval_sound hIn.hx))
      (by nlinarith only [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)])
  have hcy_e : cx.encloses (Real.cos y) := by
    rw [cosine_as_sqrt hcy_pos.le]
    exact Dyadic.sqrtInterval_sound hg.cos_s
      (Dyadic.sub_sound (Dyadic.exact_sound 1) (Dyadic.squareInterval_sound hIn.hy))
      (by nlinarith only [Real.sin_sq_add_cos_sq y, sq_nonneg (Real.cos y)])
  have hcz_e : cx.encloses (Real.cos z) := by
    rw [cosine_as_sqrt hcz_pos.le]
    exact Dyadic.sqrtInterval_sound hg.cos_s
      (Dyadic.sub_sound (Dyadic.exact_sound 1) (Dyadic.squareInterval_sound hIn.hz))
      (by nlinarith only [Real.sin_sq_add_cos_sq z, sq_nonneg (Real.cos z)])
  let pI := Dyadic.mul ((TickForce.nearSquareInput dist).sqrtInterval.sub (dist.div (Dyadic.point 2)) |>.add sx) cx
  let qI := Dyadic.mul ((TickForce.nearSquareInput dist).sqrtInterval.add (dist.div (Dyadic.point 2)) |>.add sx) cx
  let rI := Dyadic.mul ((TickForce.nearSquareInput dist).sqrtInterval.sub (dist.div (Dyadic.point 2))) cx
  have hp_e : pI.encloses (ru * Real.cos x) := Dyadic.mul_sound hIn.hu hcx_e
  have hq_e : qI.encloses (rv * Real.cos y) := Dyadic.mul_sound hIn.hv hcy_e
  have hr_e : rI.encloses (rb * Real.cos z) := Dyadic.mul_sound hIn.hb hcz_e
  have hr_pos : 0 < rb * Real.cos z := Dyadic.positive_lower hr_e hg.r_pos
  have hqr_pos : 0 < rv * Real.cos y + rb * Real.cos z :=
    Dyadic.positive_lower (Dyadic.add_sound hq_e hr_e) hg.qr_pos
  have hc500 : (nC 500).encloses ((1 : ℝ) / 2) := by convert nC_sound 500 using 1; norm_num
  have hc150 : (nC 150).encloses ((15 : ℝ) / 100) := by convert nC_sound 150 using 1; norm_num
  have hc1 : (Dyadic.point 1).encloses (1 : ℝ) := by simpa using Dyadic.exact_sound 1
  have hc2 : (Dyadic.point 2).encloses (2 : ℝ) := by simpa using Dyadic.exact_sound 2
  have hc4 : (Dyadic.point 4).encloses (4 : ℝ) := by simpa using Dyadic.exact_sound 4
  let kI := Dyadic.div (Dyadic.sub (Dyadic.add qI rI) pI) rI
  let lI := Dyadic.div (Dyadic.add qI rI) rI
  let m2I := Dyadic.div (Dyadic.mul qI rI) (Dyadic.add qI rI)
  let mI := Dyadic.add m2I (nC 150)
  let hxI := Dyadic.sub (Dyadic.div (Dyadic.mul (Dyadic.mul (Dyadic.point 2) mI) kI) rI)
    (Dyadic.div (Dyadic.mul (Dyadic.point 2) pI) (Dyadic.add qI rI))
  let hdI := Dyadic.div (Dyadic.mul (Dyadic.neg mI) lI) rI
  let hkI := Dyadic.add (Dyadic.div mI (nsq rI)) (Dyadic.div (Dyadic.point 1) (Dyadic.add qI rI))
  let denI := Dyadic.mul (Dyadic.point 4) (Dyadic.add (nC 500) (Dyadic.mul sx hkI))
  let phiI := Dyadic.div (Dyadic.add (nsq hxI) (nsq hdI)) denI
  have hr2_pos : 0 < (nsq rI).lo := hg.r2_pos
  let p := ru * Real.cos x; let q := rv * Real.cos y; let r := rb * Real.cos z
  let k := (q + r - p) / r; let l := (q + r) / r
  let m1 := p * (1 - p / (q + r)); let m := q * r / (q + r) + 15 / 100
  let A1 := 2 * m * k / r - 2 * p / (q + r); let A2 := -m * l / r
  let A3 := m / r ^ 2 + 1 / (q + r); let H := horizontalH ra rb ru rv x y z
  have hk_e : kI.encloses k := Dyadic.div_sound hg.r_pos (Dyadic.sub_sound (Dyadic.add_sound hq_e hr_e) hp_e) hr_e
  have hl_e : lI.encloses l := Dyadic.div_sound hg.r_pos (Dyadic.add_sound hq_e hr_e) hr_e
  have hm_e : mI.encloses m := Dyadic.add_sound (Dyadic.div_sound hg.qr_pos (Dyadic.mul_sound hq_e hr_e) (Dyadic.add_sound hq_e hr_e)) hc150
  have hx_e : hxI.encloses A1 := Dyadic.sub_sound
    (Dyadic.div_sound hg.r_pos (Dyadic.mul_sound (Dyadic.mul_sound hc2 hm_e) hk_e) hr_e)
    (Dyadic.div_sound hg.qr_pos (Dyadic.mul_sound hc2 hp_e) (Dyadic.add_sound hq_e hr_e))
  have hd_e : hdI.encloses A2 := Dyadic.div_sound hg.r_pos (Dyadic.mul_sound (Dyadic.neg_sound hm_e) hl_e) hr_e
  have hk3_e : hkI.encloses A3 := Dyadic.add_sound (Dyadic.div_sound hr2_pos hm_e (Dyadic.squareInterval_sound hr_e))
    (Dyadic.div_sound hg.qr_pos hc1 (Dyadic.add_sound hq_e hr_e))
  have hden_e : denI.encloses (4 * ((1 : ℝ) / 2 + H * A3)) :=
    Dyadic.mul_sound hc4 (Dyadic.add_sound hc500 (Dyadic.mul_sound hIn.hH hk3_e))
  have hD_pos : 0 < (1 : ℝ) / 2 + H * A3 := by
    have := Dyadic.positive_lower hden_e hg.den_pos; linarith
  have hphi_e : phiI.encloses ((A1 ^ 2 + A2 ^ 2) / (4 * ((1 : ℝ) / 2 + H * A3))) :=
    Dyadic.div_sound hg.den_pos (Dyadic.add_sound (Dyadic.squareInterval_sound hx_e) (Dyadic.squareInterval_sound hd_e)) hden_e
  let phiR := Dyadic.tickValue phiI.hi
  have hphi_ge : (A1 ^ 2 + A2 ^ 2) / (4 * ((1 : ℝ) / 2 + H * A3)) ≤ phiR := Dyadic.upper_value hphi_e
  have hphi_nn : 0 ≤ phiR := (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith)).trans hphi_ge
  let hp := max H 0 * phiR
  let hn := max (-H) 0 * phiR
  exact ⟨⟨phiR, hphi_nn, ⟨hD_pos, hphi_ge⟩, hr_pos, hqr_pos,
    ⟨m1 - m * k ^ 2 + 35 / 1000 + hp, 35 / 1000, 23 / 100 + hp, 0, m * k * l / 2, 0⟩,
    ⟨35 / 1000 + hn + Real.cos z / 100, -115 / 1000 + Real.cos z / 100,
      23 / 100 + hn + Real.cos z / 100, 0, 0, -m * l / 2⟩,
    ⟨-(1 : ℝ) / 100, -(1 : ℝ) / 100, -(1 : ℝ) / 100, 0, 0, 0⟩,
    rfl, rfl, rfl, Dyadic.exactTick_sound _⟩, trivial⟩

private lemma zero_of_sin_zero_lt_half_pi {t : ℝ} (ht : |t| < Real.pi / 2) (hs : Real.sin t = 0) :
    t = 0 := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
  subst hk
  have hpi := Real.pi_pos
  have hk0 : k = 0 := by
    have hab : |(k : ℝ)| < 1 / 2 := by
      have h1 : |(k : ℝ)| * Real.pi < (1 / 2) * Real.pi := by
        rw [abs_mul, abs_of_pos hpi] at ht
        linarith only [ht]
      nlinarith only [h1, hpi]
    have h2 := abs_lt.mp hab
    have hlo : (-1 : ℤ) < 2 * k := by
      have : ((-1 : ℤ) : ℝ) < ((2 * k : ℤ) : ℝ) := by push_cast; linarith only [h2.1]
      exact_mod_cast this
    have hhi : 2 * k < 1 := by
      have : ((2 * k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith only [h2.2]
      exact_mod_cast this
    omega
  simp [hk0]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem near_Q1_positive {i : Fin 20} {ra rb ru rv x y z : ℝ}
    (hreg : fourCriticalRegion ra rb ru rv x y z)
    (hN : fourSmall ra rb ru rv x y z)
    (hD : (nearRoot i).encloses (radialGap ra rb))
    (hD0 : (band1000 (-900) 900).encloses (radialD0 ra rb))
    (D : NearCompData i ra rb ru rv x y z)
    (hne : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) :
    let X := Real.sin x / Real.cos x; let Y := Real.sin y / Real.cos y; let Z := Real.sin z / Real.cos z
    let P := D.Pmat.eval X (Y - Z) (X - Y)
    let N := D.Nmat.eval X (Y - Z) (X - Y)
    let Bv := D.Bmat.eval X (Y - Z) (X - Y)
    0 < edgePowerD (fourFixed ra rb ru rv x y z) (prescribedSpeed ra rb ru rv x y z P N Bv) 1 := by
  dsimp only
  have hg := near_geom_guards_all i
  have hIn := TickForce.near_input_sound hreg.1 hN hD hD0
  obtain ⟨hb0, hba, ha1, hu0, hu1, hv0, hv1, hx, hy, hz, _⟩ := hreg
  have ha0 : 0 < ra := hb0.trans hba
  have ha_sq : ra ^ 2 ≤ 1 := by nlinarith only [ha0, ha1]
  have hb_sq : rb ^ 2 < 1 := by nlinarith only [hb0, hba, ha1]
  have hu_sq : ru ^ 2 < 1 := by nlinarith only [hu0, hu1]
  have hv_sq : rv ^ 2 < 1 := by nlinarith only [hv0, hv1]
  have hcx_pos := principal_cos_pos hx
  have hcy_pos := principal_cos_pos hy
  have hcz_pos := principal_cos_pos hz
  set d := radialGap ra rb
  have hd_pos : 0 < d := hN.1
  have hd_le : d ≤ (1 : ℝ) / 10 := by simpa [d, radialGap, show (0.10 : ℝ) = 1 / 10 by norm_num] using hN.2.1
  have hd2_le : d ^ 2 ≤ (1 : ℝ) / 100 := by
    have := (sq_le_sq₀ hd_pos.le (by norm_num)).mpr hd_le; norm_num at this; exact this
  have hsum_sq : ra ^ 2 + rb ^ 2 ≤ (2 : ℝ) / 3 + (9 : ℝ) / 10 * d ^ 2 := by
    have := (abs_le.mp hN.2.2.1).2; norm_num [d, radialGap] at this ⊢; linarith
  have hb_sq_half : rb ^ 2 ≤ 1 / 2 := by nlinarith only [hba, hb0, hsum_sq, hd2_le]
  have hab_le : ra + rb ≤ (117 : ℝ) / 100 := by
    have hsq : (ra + rb) ^ 2 ≤ 2 * (ra ^ 2 + rb ^ 2) := by nlinarith only [sq_nonneg (ra - rb)]
    have hle2 : (ra + rb) ^ 2 ≤ ((117 : ℝ) / 100) ^ 2 := by nlinarith only [hsq, hsum_sq, hd2_le]
    nlinarith only [hle2, ha0, hb0]
  have hsx_bnd : |Real.sin x| ≤ (1 : ℝ) / 2 * d ^ 2 := by
    simpa [d, radialGap, show (0.5 : ℝ) = 1 / 2 by norm_num] using hN.2.2.2.2 (Real.sin x) (by simp)
  have hsy_bnd : |Real.sin y| ≤ (1 : ℝ) / 2 * d ^ 2 := by
    simpa [d, radialGap, show (0.5 : ℝ) = 1 / 2 by norm_num] using hN.2.2.2.2 (Real.sin y) (by simp)
  have hsz_bnd : |Real.sin z| ≤ (1 : ℝ) / 2 * d ^ 2 := by
    simpa [d, radialGap, show (0.5 : ℝ) = 1 / 2 by norm_num] using hN.2.2.2.2 (Real.sin z) (by simp)
  have hu_bnd : |ru - rb| ≤ (1 : ℝ) / 2 * d ^ 2 := by
    simpa [d, radialGap, show (0.5 : ℝ) = 1 / 2 by norm_num] using hN.2.2.2.2 (ru - rb) (by simp)
  have hv_bnd : |rv - ra| ≤ (1 : ℝ) / 2 * d ^ 2 := by
    simpa [d, radialGap, show (0.5 : ℝ) = 1 / 2 by norm_num] using hN.2.2.2.2 (rv - ra) (by simp)
  set X := Real.sin x / Real.cos x
  set Y := Real.sin y / Real.cos y
  set Z := Real.sin z / Real.cos z
  set W := Y - Z
  set D_ := X - Y
  set P := D.Pmat.eval X W D_
  set N := D.Nmat.eval X W D_
  set Bv := D.Bmat.eval X W D_
  set gamma := (501 : ℝ) / 1000 * d ^ 2
  have hX_bnd : |X| ≤ gamma := near_tangent_bound hd_pos.le hd_le hx hsx_bnd
  have hY_bnd : |Y| ≤ gamma := near_tangent_bound hd_pos.le hd_le hy hsy_bnd
  have hZ_bnd : |Z| ≤ gamma := near_tangent_bound hd_pos.le hd_le hz hsz_bnd
  have hsx_g : |Real.sin x| ≤ gamma := hsx_bnd.trans (by dsimp only [gamma]; nlinarith only [sq_nonneg d])
  have hsy_g : |Real.sin y| ≤ gamma := hsy_bnd.trans (by dsimp only [gamma]; nlinarith only [sq_nonneg d])
  have hsz_g : |Real.sin z| ≤ gamma := hsz_bnd.trans (by dsimp only [gamma]; nlinarith only [sq_nonneg d])
  have hsx2_g : Real.sin x ^ 2 ≤ gamma ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hsx_g
  have hsy2_g : Real.sin y ^ 2 ≤ gamma ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hsy_g
  have hsz2_g : Real.sin z ^ 2 ≤ gamma ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hsz_g
  have hdef : (3 : ℝ) / 5 * d ^ 2 ≤ ra ^ 2 + rb ^ 2 + 2 * ru ^ 2 + 2 * rv ^ 2 - 2 := by
    simpa [d, radialGap, show (0.6 : ℝ) = 3 / 5 by norm_num] using hN.2.2.2.1
  set G := nearMomentG ra rb ru rv (Real.sin x) (Real.sin y) (Real.sin z)
  have hG_lo : 2 * ((3 : ℝ) / 5 * d ^ 2 - 5 * gamma ^ 2) ≤ G :=
    nearMomentG_lower hb_sq_half hu_sq.le hv_sq.le hsx2_g hsy2_g hsz2_g hdef
  obtain ⟨hGmin_pos, hG_scale, hG_pos⟩ := near_root_force_scaling hd_pos hD hG_lo
  set Gz := 2 * (ru ^ 2 + rv ^ 2 - ra ^ 2 - rb ^ 2 +
    (1 - 2 * ru ^ 2) * Real.sin x ^ 2 + (1 - 2 * rv ^ 2) * Real.sin y ^ 2 - rb ^ 2 * Real.sin z ^ 2)
  have hGz_lo : -(3 * G) ≤ Gz :=
    near_vertical_term_dominated (sq_nonneg rb) hb_sq_half
      (abs_le.mpr ⟨by nlinarith only [hu_sq], by nlinarith only [sq_nonneg ru]⟩)
      (abs_le.mpr ⟨by nlinarith only [hv_sq], by nlinarith only [sq_nonneg rv]⟩)
      hsx2_g hsy2_g hsz2_g hd_pos.le hd_le
      (near_shifted_square_sum_abs ha0.le hb0.le hu0.le hv0.le hd_pos.le hd_le hab_le hu_bnd hv_bnd)
      hG_lo rfl
  -- Interval enclosures matching NearQ1Ticks.firstForceMatrix (nearRoot i)
  let dist := nearRoot i
  let d2 := nsq dist
  let δ := Dyadic.mul (nC 500) d2
  let m0 := (TickForce.nearSquareInput dist).sqrtInterval
  let aI := Dyadic.add m0 (dist.div (Dyadic.point 2))
  let bI := Dyadic.sub m0 (dist.div (Dyadic.point 2))
  let uI := Dyadic.add bI δ.symmetric
  let vI := Dyadic.add aI δ.symmetric
  let HI := δ.symmetric
  let sxI := δ.symmetric
  let cxI := ncosBox sxI
  have hcx_e : cxI.encloses (Real.cos x) := by
    rw [cosine_as_sqrt hcx_pos.le]
    exact Dyadic.sqrtInterval_sound hg.cos_s (Dyadic.sub_sound (Dyadic.exact_sound 1) (Dyadic.squareInterval_sound hIn.hx))
      (by nlinarith only [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)])
  have hcy_e : cxI.encloses (Real.cos y) := by
    rw [cosine_as_sqrt hcy_pos.le]
    exact Dyadic.sqrtInterval_sound hg.cos_s (Dyadic.sub_sound (Dyadic.exact_sound 1) (Dyadic.squareInterval_sound hIn.hy))
      (by nlinarith only [Real.sin_sq_add_cos_sq y, sq_nonneg (Real.cos y)])
  have hcz_e : cxI.encloses (Real.cos z) := by
    rw [cosine_as_sqrt hcz_pos.le]
    exact Dyadic.sqrtInterval_sound hg.cos_s (Dyadic.sub_sound (Dyadic.exact_sound 1) (Dyadic.squareInterval_sound hIn.hz))
      (by nlinarith only [Real.sin_sq_add_cos_sq z, sq_nonneg (Real.cos z)])
  let pI := Dyadic.mul uI cxI; let qI := Dyadic.mul vI cxI; let rI := Dyadic.mul bI cxI
  have hp_e : pI.encloses (ru * Real.cos x) := Dyadic.mul_sound hIn.hu hcx_e
  have hq_e : qI.encloses (rv * Real.cos y) := Dyadic.mul_sound hIn.hv hcy_e
  have hr_e : rI.encloses (rb * Real.cos z) := Dyadic.mul_sound hIn.hb hcz_e
  let p := ru * Real.cos x; let q := rv * Real.cos y; let r := rb * Real.cos z
  let k := (q + r - p) / r; let l := (q + r) / r
  let m1 := p * (1 - p / (q + r)); let m2 := q * r / (q + r); let m := m2 + 15 / 100
  let H := horizontalH ra rb ru rv x y z
  let ii := 1 - 2 * ru ^ 2; let jj := 1 - 2 * rv ^ 2
  let Ir := ii * Real.cos x ^ 2; let Jr := jj * Real.cos y ^ 2
  have hc1 : (Dyadic.point 1).encloses (1 : ℝ) := by simpa using Dyadic.exact_sound 1
  have hc2 : (Dyadic.point 2).encloses (2 : ℝ) := by simpa using Dyadic.exact_sound 2
  have hc3 : (Dyadic.point 3).encloses (3 : ℝ) := by simpa using Dyadic.exact_sound 3
  have hc4 : (Dyadic.point 4).encloses (4 : ℝ) := by simpa using Dyadic.exact_sound 4
  have hc10 : (nC 10).encloses ((1 : ℝ) / 100) := by convert nC_sound 10 using 1; norm_num
  have hc35 : (nC 35).encloses ((35 : ℝ) / 1000) := by simpa using nC_sound 35
  have hc115 : (nC 115).encloses ((115 : ℝ) / 1000) := by simpa using nC_sound 115
  have hc150 : (nC 150).encloses ((15 : ℝ) / 100) := by convert nC_sound 150 using 1; norm_num
  have hc230 : (nC 230).encloses ((23 : ℝ) / 100) := by convert nC_sound 230 using 1; norm_num
  have hc501 : (nC 501).encloses ((501 : ℝ) / 1000) := by simpa using nC_sound 501
  have hc600 : (nC 600).encloses ((3 : ℝ) / 5) := by convert nC_sound 600 using 1; norm_num
  have hk_e := Dyadic.div_sound hg.r_pos (Dyadic.sub_sound (Dyadic.add_sound hq_e hr_e) hp_e) hr_e
  have hl_e := Dyadic.div_sound hg.r_pos (Dyadic.add_sound hq_e hr_e) hr_e
  have hm1_e := Dyadic.mul_sound hp_e (Dyadic.sub_sound hc1 (Dyadic.div_sound hg.qr_pos hp_e (Dyadic.add_sound hq_e hr_e)))
  have hm_e := Dyadic.add_sound (Dyadic.div_sound hg.qr_pos (Dyadic.mul_sound hq_e hr_e) (Dyadic.add_sound hq_e hr_e)) hc150
  let kI := Dyadic.div (Dyadic.sub (Dyadic.add qI rI) pI) rI
  let lI := Dyadic.div (Dyadic.add qI rI) rI
  let m1I := Dyadic.mul pI (Dyadic.sub (Dyadic.point 1) (Dyadic.div pI (Dyadic.add qI rI)))
  let mI := Dyadic.add (Dyadic.div (Dyadic.mul qI rI) (Dyadic.add qI rI)) (nC 150)
  let phiI_hi := nhi (Dyadic.div (Dyadic.add
    (nsq (Dyadic.sub (Dyadic.div (Dyadic.mul (Dyadic.mul (Dyadic.point 2) mI) kI) rI)
      (Dyadic.div (Dyadic.mul (Dyadic.point 2) pI) (Dyadic.add qI rI))))
    (nsq (Dyadic.div (Dyadic.mul (Dyadic.neg mI) lI) rI)))
    (Dyadic.mul (Dyadic.point 4) (Dyadic.add (nC 500) (Dyadic.mul HI
      (Dyadic.add (Dyadic.div mI (nsq rI)) (Dyadic.div (Dyadic.point 1) (Dyadic.add qI rI)))))))
  have hphi_enc : phiI_hi.encloses D.phiR := D.phi_enc
  let hpI := Dyadic.mul (nsat (nhi (nmag HI))) phiI_hi
  have hmagH : (nhi (nmag HI)).encloses (Dyadic.tickValue (nmag HI).hi) := Dyadic.exactTick_sound _
  have hHle : |H| ≤ Dyadic.tickValue (nmag HI).hi := nmag_le hIn.hH
  have hpos_hp : (nsat (nhi (nmag HI))).encloses (max H 0) :=
    nsat_sound hmagH (le_max_right _ _) (max_le ((le_abs_self H).trans hHle) ((abs_nonneg H).trans hHle))
  have hneg_hp : (nsat (nhi (nmag HI))).encloses (max (-H) 0) :=
    nsat_sound hmagH (le_max_right _ _) (max_le ((neg_le_abs H).trans hHle) ((abs_nonneg H).trans hHle))
  have hP0_hp := Dyadic.mul_sound hpos_hp hphi_enc
  have hN0_hn := Dyadic.mul_sound hneg_hp hphi_enc
  let PI : TickForce.Six := ![
    Dyadic.add (Dyadic.add (Dyadic.sub m1I (Dyadic.mul mI (nsq kI))) (nC 35)) hpI,
    nC 35, Dyadic.add (nC 230) hpI, Dyadic.point 0,
    (Dyadic.mul (Dyadic.mul mI kI) lI).div (Dyadic.point 2), Dyadic.point 0]
  let N0I : TickForce.Six := ![
    Dyadic.add (nC 35) hpI, Dyadic.neg (nC 115), Dyadic.add (nC 230) hpI,
    Dyadic.point 0, Dyadic.point 0, (Dyadic.mul (Dyadic.neg mI) lI).div (Dyadic.point 2)]
  let NI_ : TickForce.Six := fun j => if j.val < 3 then Dyadic.add (N0I j) (Dyadic.mul (nC 10) cxI) else N0I j
  let BI : TickForce.Six := fun j => if j.val < 3 then Dyadic.neg (nC 10) else Dyadic.point 0
  have hPm : D.Pmat.EnclosedBy (TickForce.asMat PI) := by
    rw [D.Pdef]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (PI 0).encloses _
      exact Dyadic.add_sound (Dyadic.add_sound (Dyadic.sub_sound hm1_e (Dyadic.mul_sound hm_e (Dyadic.squareInterval_sound hk_e))) hc35) hP0_hp
    · change (PI 1).encloses _; exact hc35
    · change (PI 2).encloses _; exact Dyadic.add_sound hc230 hP0_hp
    · change (PI 3).encloses _; simpa [PI] using Dyadic.exact_sound 0
    · change (PI 4).encloses _
      simpa only [PI, Matrix.cons_val, Int.cast_ofNat] using Dyadic.div_sound (by decide) (Dyadic.mul_sound (Dyadic.mul_sound hm_e hk_e) hl_e) hc2
    · change (PI 5).encloses _; simpa [PI] using Dyadic.exact_sound 0
  have hNm : D.Nmat.EnclosedBy (TickForce.asMat NI_) := by
    rw [D.Ndef]
    have hdbcz := Dyadic.mul_sound hc10 hcz_e
    have h1' := Dyadic.add_sound (Dyadic.add_sound hc35 hN0_hn) hdbcz
    have h2' := Dyadic.add_sound (Dyadic.neg_sound hc115) hdbcz
    have h3' := Dyadic.add_sound (Dyadic.add_sound hc230 hN0_hn) hdbcz
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (Dyadic.add (Dyadic.add (nC 35) hpI) (Dyadic.mul (nC 10) cxI)).encloses _
      convert h1' using 1; dsimp [H]; ring
    · change (Dyadic.add (Dyadic.neg (nC 115)) (Dyadic.mul (nC 10) cxI)).encloses _
      convert h2' using 1; ring
    · change (Dyadic.add (Dyadic.add (nC 230) hpI) (Dyadic.mul (nC 10) cxI)).encloses _
      convert h3' using 1; dsimp [H]; ring
    · change (N0I 3).encloses 0; simpa [N0I] using Dyadic.exact_sound 0
    · change (N0I 4).encloses 0; simpa [N0I] using Dyadic.exact_sound 0
    · change (N0I 5).encloses _
      simpa only [N0I, Matrix.cons_val, Int.cast_ofNat] using Dyadic.div_sound (by decide) (Dyadic.mul_sound (Dyadic.neg_sound hm_e) hl_e) hc2
  have hBm : D.Bmat.EnclosedBy (TickForce.asMat BI) := by
    rw [D.Bdef]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (Dyadic.neg (nC 10)).encloses _; simpa [neg_div] using Dyadic.neg_sound hc10
    · change (Dyadic.neg (nC 10)).encloses _; simpa [neg_div] using Dyadic.neg_sound hc10
    · change (Dyadic.neg (nC 10)).encloses _; simpa [neg_div] using Dyadic.neg_sound hc10
    · change (Dyadic.point 0).encloses 0; simpa using Dyadic.exact_sound 0
    · change (Dyadic.point 0).encloses 0; simpa using Dyadic.exact_sound 0
    · change (Dyadic.point 0).encloses 0; simpa using Dyadic.exact_sound 0
  have hP_bd : |P| ≤ Dyadic.tickValue (nearRowNorm PI).hi * (X ^ 2 + W ^ 2 + D_ ^ 2) :=
    nearRowNorm_bound hPm (by rw [D.Pdef]) X W D_
  have hN_bd : |N| ≤ Dyadic.tickValue (nearRowNorm NI_).hi * (X ^ 2 + W ^ 2 + D_ ^ 2) :=
    nearRowNorm_bound_N hNm (by rw [D.Ndef]) (by rw [D.Ndef]) X W D_
  have hpStar_nn : 0 ≤ Dyadic.tickValue (nearRowNorm PI).hi := by
    have : 0 ≤ |P| := abs_nonneg _
    have hnn := hP_bd
    have hR : 0 ≤ X ^ 2 + W ^ 2 + D_ ^ 2 := by positivity
    by_contra hlt
    push_neg at hlt
    have hRpos : 0 < X ^ 2 + W ^ 2 + D_ ^ 2 := by
      by_contra hRnz
      have h0 : X = 0 ∧ Y = 0 ∧ Z = 0 := by
        have h1 : X ^ 2 + W ^ 2 + D_ ^ 2 = 0 := le_antisymm (le_of_not_gt hRnz) hR
        have hx0 : X = 0 := by nlinarith only [h1, sq_nonneg X, sq_nonneg W, sq_nonneg D_]
        have hd0 : D_ = 0 := by nlinarith only [h1, sq_nonneg X, sq_nonneg W, sq_nonneg D_]
        have hw0 : W = 0 := by nlinarith only [h1, sq_nonneg X, sq_nonneg W, sq_nonneg D_]
        exact ⟨hx0, by dsimp [D_] at hd0; linarith, by dsimp [W, D_] at hw0 hd0; linarith⟩
      have hx' : Real.sin x = 0 := by
        have := h0.1; dsimp [X] at this; exact (div_eq_zero_iff.mp this).resolve_right hcx_pos.ne'
      have hy' : Real.sin y = 0 := by
        have := h0.2.1; dsimp [Y] at this; exact (div_eq_zero_iff.mp this).resolve_right hcy_pos.ne'
      have hz' : Real.sin z = 0 := by
        have := h0.2.2; dsimp [Z] at this; exact (div_eq_zero_iff.mp this).resolve_right hcz_pos.ne'
      exact hne ⟨zero_of_sin_zero_lt_half_pi hx hx', zero_of_sin_zero_lt_half_pi hy hy',
        zero_of_sin_zero_lt_half_pi hz hz'⟩
    nlinarith only [this, hnn, hlt, hRpos]
  have hnStar_nn : 0 ≤ Dyadic.tickValue (nearRowNorm NI_).hi := by
    have : 0 ≤ |N| := abs_nonneg _
    have hnn := hN_bd
    have hR : 0 ≤ X ^ 2 + W ^ 2 + D_ ^ 2 := by positivity
    by_contra hlt
    push Not at hlt
    have hRpos : 0 < X ^ 2 + W ^ 2 + D_ ^ 2 := by
      by_contra hRnz
      have h0 : X = 0 ∧ Y = 0 ∧ Z = 0 := by
        have h1 : X ^ 2 + W ^ 2 + D_ ^ 2 = 0 := le_antisymm (le_of_not_gt hRnz) hR
        have hx0 : X = 0 := by nlinarith only [h1, sq_nonneg X, sq_nonneg W, sq_nonneg D_]
        have hd0 : D_ = 0 := by nlinarith only [h1, sq_nonneg X, sq_nonneg W, sq_nonneg D_]
        have hw0 : W = 0 := by nlinarith only [h1, sq_nonneg X, sq_nonneg W, sq_nonneg D_]
        exact ⟨hx0, by dsimp [D_] at hd0; linarith, by dsimp [W, D_] at hw0 hd0; linarith⟩
      exact hne ⟨zero_of_sin_zero_lt_half_pi hx ((div_eq_zero_iff.mp h0.1).resolve_right hcx_pos.ne'),
        zero_of_sin_zero_lt_half_pi hy ((div_eq_zero_iff.mp h0.2.1).resolve_right hcy_pos.ne'),
        zero_of_sin_zero_lt_half_pi hz ((div_eq_zero_iff.mp h0.2.2).resolve_right hcz_pos.ne')⟩
    nlinarith only [this, hnn, hlt, hRpos]
  have hBv_eq : Bv = -((X ^ 2 + W ^ 2 + D_ ^ 2) / 100) := by
    change D.Bmat.eval X W D_ = _
    rw [D.Bdef]; unfold Mat6.eval quad3; dsimp only; ring
  have hBv_eq' : Bv = -(X ^ 2 + (Y - Z) ^ 2 + (X - Y) ^ 2) / 100 := by
    rw [hBv_eq]; dsimp [W, D_]; ring
  have hE_bd := bounded_first_cross_error ha0.le hb0.le hu0.le hv0.le hx hy hz
    (by positivity) hX_bnd hY_bnd hZ_bnd hsx_g hsy_g hsz_g hpStar_nn hnStar_nn hP_bd hN_bd hBv_eq'
  have hnz_XWD : X ≠ 0 ∨ W ≠ 0 ∨ D_ ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hne ⟨zero_of_sin_zero_lt_half_pi hx ((div_eq_zero_iff.mp h0.1).resolve_right hcx_pos.ne'),
      zero_of_sin_zero_lt_half_pi hy ((div_eq_zero_iff.mp (by dsimp [D_] at h0; linarith : Y = 0)).resolve_right hcy_pos.ne'),
      zero_of_sin_zero_lt_half_pi hz ((div_eq_zero_iff.mp (by dsimp [W, D_] at h0; linarith : Z = 0)).resolve_right hcz_pos.ne')⟩
  have hK_eq : p * X - q * (X - D_) - r * (X - D_ - W) = p * X - q * Y - r * Z := by
    dsimp [W, D_]; ring
  have hQ0_ge : (p * X - q * (X - D_) - r * (X - D_ - W)) ^ 2 ≤
      edgePowerD (fourFixed ra rb ru rv x y z) (prescribedSpeed ra rb ru rv x y z P N Bv) 0 / 2 := by
    have hz0 := prescribed_force_zero ra rb ru rv x y z P N Bv ha0.ne' hx hy hz hb_sq hu_sq hv_sq
    dsimp only at hz0
    have hex := near_compensation_exact (p := p) (q := q) (r := r) (X := X) (W := W) (D := D_)
      (H := H) (φ := D.phiR) (db := Bv) (cz := Real.cos z) D.r_pos.ne' D.qr_pos.ne'
    dsimp only at hex
    have hP_eval : P = (p * (1 - p / (q + r)) - (q * r / (q + r) + 15 / 100) * ((q + r - p) / r) ^ 2) * X ^ 2 +
        (q * r / (q + r) + 15 / 100) * ((q + r - p) / r) * ((q + r) / r) * X * D_ +
        ((35 : ℝ) / 1000 * (X ^ 2 + W ^ 2) + (23 : ℝ) / 100 * D_ ^ 2) +
        max H 0 * D.phiR * (X ^ 2 + D_ ^ 2) := by
      change D.Pmat.eval X W D_ = _
      rw [D.Pdef]; unfold Mat6.eval quad3; dsimp only; ring
    have hN_eval : N = -(15 : ℝ) / 100 * W ^ 2 - (q * r / (q + r) + 15 / 100) * ((q + r) / r) * W * D_ +
        ((35 : ℝ) / 1000 * (X ^ 2 + W ^ 2) + (23 : ℝ) / 100 * D_ ^ 2) +
        max (-H) 0 * D.phiR * (X ^ 2 + D_ ^ 2) - Bv * Real.cos z := by
      change D.Nmat.eval X W D_ = _
      rw [D.Ndef, hBv_eq]; unfold Mat6.eval quad3; dsimp only; ring
    have hdH_eq : P - N - Bv * Real.cos z - ru * Real.cos x * X ^ 2 + rv * Real.cos y * Y ^ 2 + rb * Real.cos z * Z ^ 2 =
        (p * X - q * (X - D_) - r * (X - D_ - W)) *
          ((2 * m * k / r - 2 * p / (q + r)) * X + (-m * l / r) * D_ +
            (m / r ^ 2 + 1 / (q + r)) * (p * X - q * (X - D_) - r * (X - D_ - W))) +
          H * D.phiR * (X ^ 2 + D_ ^ 2) := by
      rw [hP_eval, hN_eval, show Y = X - D_ by dsimp [D_]; ring, show Z = X - W - D_ by dsimp [W, D_]; ring]
      rw [show X - D_ - W = X - W - D_ by ring]
      dsimp only [p, q, r, k, l, m] at hex ⊢
      linarith only [hex]
    have hK_eq2 : ru * Real.sin x - rv * Real.sin y - rb * Real.sin z = p * X - q * (X - D_) - r * (X - D_ - W) := by
      have hx' : Real.sin x = Real.cos x * X := by dsimp [X]; rw [mul_comm, div_mul_cancel₀ _ hcx_pos.ne']
      have hy' : Real.sin y = Real.cos y * Y := by dsimp [Y]; rw [mul_comm, div_mul_cancel₀ _ hcy_pos.ne']
      have hz' : Real.sin z = Real.cos z * Z := by dsimp [Z]; rw [mul_comm, div_mul_cancel₀ _ hcz_pos.ne']
      rw [hx', hy', hz']; dsimp [p, q, r, W, D_]; ring
    have hQ0_eq : edgePowerD (fourFixed ra rb ru rv x y z) (prescribedSpeed ra rb ru rv x y z P N Bv) 0 / 2 =
        2 * (H * (P - N - Bv * Real.cos z - ru * Real.cos x * X ^ 2 + rv * Real.cos y * Y ^ 2 + rb * Real.cos z * Z ^ 2) +
          (p * X - q * (X - D_) - r * (X - D_ - W)) ^ 2) := by
      rw [hz0, ← hK_eq2]; dsimp [H, horizontalH]; ring
    exact near_constant_force_ge_sq D.phi_ge.1 D.phi_ge.2 hdH_eq hQ0_eq
  have hQ1_eq := prescribed_first_degree_formula ra rb ru rv x y z P N Bv ha_sq ha0.ne' hb_sq hu_sq hv_sq hx hy hz
  dsimp only at hQ1_eq
  have hL_match : -(1 - 2 * ru ^ 2) * Real.cos x * Real.sin x - (1 - 2 * rv ^ 2) * Real.cos y * Real.sin y +
      rb ^ 2 * Real.cos z * Real.sin z = -Ir * X - Jr * (X - D_) + r ^ 2 * (X - D_ - W) := by
    have hx' : Real.sin x = Real.cos x * X := by dsimp [X]; rw [mul_comm, div_mul_cancel₀ _ hcx_pos.ne']
    have hy' : Real.sin y = Real.cos y * Y := by dsimp [Y]; rw [mul_comm, div_mul_cancel₀ _ hcy_pos.ne']
    have hz' : Real.sin z = Real.cos z * Z := by dsimp [Z]; rw [mul_comm, div_mul_cancel₀ _ hcz_pos.ne']
    rw [hx', hy', hz']; dsimp [Ir, Jr, r, W, D_]; ring
  have hM_match : (1 - 2 * ru ^ 2) * Real.cos x ^ 2 * X ^ 2 + (1 - 2 * rv ^ 2) * Real.cos y ^ 2 * Y ^ 2 -
      (rb * Real.cos z) ^ 2 * Z ^ 2 + (ru * (1 - 2 * Real.sin x ^ 2) / Real.cos x) * P +
      (rv * (1 - 2 * Real.sin y ^ 2) / Real.cos y) * N + rb * Real.cos z ^ 2 * Bv =
      Ir * X ^ 2 + Jr * (X - D_) ^ 2 - r ^ 2 * (X - W - D_) ^ 2 +
        (ru * (1 - 2 * Real.sin x ^ 2) / Real.cos x) * D.Pmat.eval X W D_ +
        (rv * (1 - 2 * Real.sin y ^ 2) / Real.cos y) * D.Nmat.eval X W D_ +
        (rb * Real.cos z ^ 2) * D.Bmat.eval X W D_ := by
    dsimp [Ir, Jr, r, P, N, Bv, W, D_]; ring
  -- Now prove the matrix enclosure into NearQ1Ticks.firstForceMatrix (nearRoot i)
  let iiI := Dyadic.sub (Dyadic.point 1) (Dyadic.mul (Dyadic.point 2) (nsq uI))
  let jjI := Dyadic.sub (Dyadic.point 1) (Dyadic.mul (Dyadic.point 2) (nsq vI))
  let caI := Dyadic.sub (Dyadic.point 1) (Dyadic.mul (Dyadic.point 2) (nsq sxI))
  have hii_e : iiI.encloses ii := Dyadic.sub_sound hc1 (Dyadic.mul_sound hc2 (Dyadic.squareInterval_sound hIn.hu))
  have hjj_e : jjI.encloses jj := Dyadic.sub_sound hc1 (Dyadic.mul_sound hc2 (Dyadic.squareInterval_sound hIn.hv))
  have hca_e : caI.encloses (1 - 2 * Real.sin x ^ 2) := Dyadic.sub_sound hc1 (Dyadic.mul_sound hc2 (Dyadic.squareInterval_sound hIn.hx))
  have hcb_e : caI.encloses (1 - 2 * Real.sin y ^ 2) := Dyadic.sub_sound hc1 (Dyadic.mul_sound hc2 (Dyadic.squareInterval_sound hIn.hy))
  have hcc_e : caI.encloses (1 - 2 * Real.sin z ^ 2) := Dyadic.sub_sound hc1 (Dyadic.mul_sound hc2 (Dyadic.squareInterval_sound hIn.hz))
  let Graw := Dyadic.mul (Dyadic.point 2) (Dyadic.sub (Dyadic.sub
    (Dyadic.add (nsq aI) (Dyadic.mul (nsq bI) caI)) (Dyadic.mul iiI caI)) (Dyadic.mul jjI caI))
  have hGraw_e : Graw.encloses G := by
    have hEqG : G = 2 * (ra ^ 2 + rb ^ 2 * (1 - 2 * Real.sin z ^ 2) - ii * (1 - 2 * Real.sin x ^ 2) - jj * (1 - 2 * Real.sin y ^ 2)) := rfl
    rw [hEqG]
    exact Dyadic.mul_sound hc2 (Dyadic.sub_sound (Dyadic.sub_sound
      (Dyadic.add_sound (Dyadic.squareInterval_sound hIn.ha) (Dyadic.mul_sound (Dyadic.squareInterval_sound hIn.hb) hcc_e))
      (Dyadic.mul_sound hii_e hca_e)) (Dyadic.mul_sound hjj_e hcb_e))
  let Gstar := Dyadic.tickValue Graw.hi
  have hG_le_star : G ≤ Gstar := Dyadic.upper_value hGraw_e
  have hGstar_e : (nhi Graw).encloses Gstar := Dyadic.exactTick_sound _
  have hIr_e : (Dyadic.mul iiI (nsq cxI)).encloses Ir := Dyadic.mul_sound hii_e (Dyadic.squareInterval_sound hcx_e)
  have hJr_e : (Dyadic.mul jjI (nsq cxI)).encloses Jr := Dyadic.mul_sound hjj_e (Dyadic.squareInterval_sound hcy_e)
  have hY0_le : Dyadic.tickValue (Dyadic.mul jjI (nsq cxI)).lo ≤ Jr := Dyadic.lower_value hJr_e
  have hZ0_le : Dyadic.tickValue (Dyadic.neg (nsq rI)).lo ≤ -r ^ 2 :=
    Dyadic.lower_value (Dyadic.neg_sound (Dyadic.squareInterval_sound hr_e))
  have hY0_e : (nlo (Dyadic.mul jjI (nsq cxI))).encloses (Dyadic.tickValue (Dyadic.mul jjI (nsq cxI)).lo) := Dyadic.exactTick_sound _
  have hZ0_e : (nlo (Dyadic.neg (nsq rI))).encloses (Dyadic.tickValue (Dyadic.neg (nsq rI)).lo) := Dyadic.exactTick_sound _
  let hI := Dyadic.sub (Dyadic.add (Dyadic.mul iiI (nsq cxI)) (Dyadic.mul jjI (nsq cxI))) (Dyadic.mul rI (Dyadic.sub pI qI))
  have hh_e : hI.encloses (Ir + Jr - r * (p - q)) :=
    Dyadic.sub_sound (Dyadic.add_sound hIr_e hJr_e) (Dyadic.mul_sound hr_e (Dyadic.sub_sound hp_e hq_e))
  have hh_ne : Ir + Jr - r * (p - q) ≠ 0 := (Dyadic.positive_lower hh_e hg.h_pos).ne'
  let errI := Dyadic.add (Dyadic.add (Dyadic.add (Dyadic.mul (Dyadic.point 2) (nmag iiI)) (Dyadic.mul (Dyadic.point 3) (nmag jjI)))
    (Dyadic.mul (Dyadic.point 4) (nsq bI))) (Dyadic.mul (Dyadic.point 3)
      (Dyadic.add (Dyadic.add
        (Dyadic.mul (Dyadic.add (Dyadic.mul (Dyadic.point 4) uI) (Dyadic.div aI cxI)) (nearRowNorm PI))
        (Dyadic.mul (Dyadic.add (Dyadic.mul (Dyadic.point 4) vI) (Dyadic.div aI cxI)) (nearRowNorm NI_)))
        (Dyadic.mul (Dyadic.add (Dyadic.mul (Dyadic.point 2) bI) aI) (nC 10))))
  set C_err := 2 * Dyadic.tickValue iiI.magnitude + 3 * Dyadic.tickValue jjI.magnitude + 4 * rb ^ 2 +
    3 * ((4 * ru + ra / Real.cos x) * Dyadic.tickValue (nearRowNorm PI).hi +
      (4 * rv + ra / Real.cos y) * Dyadic.tickValue (nearRowNorm NI_).hi + (2 * rb + ra) / 100)
  have hE_bd' : (firstCrossError ra rb ru rv x y z X Y Z P N Bv) ^ 2 ≤
      C_err ^ 2 * gamma ^ 4 * (X ^ 2 + W ^ 2 + D_ ^ 2) := by
    have hC_le : 2 * |ii| + 3 * |jj| + 4 * rb ^ 2 +
        3 * ((4 * ru + ra / Real.cos x) * Dyadic.tickValue (nearRowNorm PI).hi +
          (4 * rv + ra / Real.cos y) * Dyadic.tickValue (nearRowNorm NI_).hi + (2 * rb + ra) / 100) ≤ C_err := by
      have hi_le := nmag_le hii_e
      have hj_le := nmag_le hjj_e
      dsimp [C_err]; linarith only [hi_le, hj_le]
    have hC_nn : 0 ≤ 2 * |ii| + 3 * |jj| + 4 * rb ^ 2 +
        3 * ((4 * ru + ra / Real.cos x) * Dyadic.tickValue (nearRowNorm PI).hi +
          (4 * rv + ra / Real.cos y) * Dyadic.tickValue (nearRowNorm NI_).hi + (2 * rb + ra) / 100) := by
      have : 0 ≤ ra / Real.cos x := div_nonneg ha0.le hcx_pos.le
      have : 0 ≤ ra / Real.cos y := div_nonneg ha0.le hcy_pos.le
      positivity
    exact hE_bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC_nn hC_le 2) (by positivity)) (by positivity))
  have herr_e : errI.encloses C_err := by
    have h4u := Dyadic.add_sound (Dyadic.mul_sound hc4 hIn.hu) (Dyadic.div_sound hg.cx_pos hIn.ha hcx_e)
    have h4v := Dyadic.add_sound (Dyadic.mul_sound hc4 hIn.hv) (Dyadic.div_sound hg.cx_pos hIn.ha hcy_e)
    have h2b := Dyadic.mul_sound (Dyadic.add_sound (Dyadic.mul_sound hc2 hIn.hb) hIn.ha) hc10
    have h1 := Dyadic.add_sound (Dyadic.mul_sound hc2 (nmag_exact iiI)) (Dyadic.mul_sound hc3 (nmag_exact jjI))
    have h2 := Dyadic.mul_sound hc4 (Dyadic.squareInterval_sound hIn.hb)
    have h3 := Dyadic.mul_sound hc3 (Dyadic.add_sound (Dyadic.add_sound
      (Dyadic.mul_sound h4u (Dyadic.exactTick_sound (nearRowNorm PI).hi))
      (Dyadic.mul_sound h4v (Dyadic.exactTick_sound (nearRowNorm NI_).hi))) h2b)
    have hsum := Dyadic.add_sound (Dyadic.add_sound h1 h2) h3
    have hEqC : C_err =
        2 * Dyadic.tickValue iiI.magnitude + 3 * Dyadic.tickValue jjI.magnitude + 4 * rb ^ 2 +
        3 * ((4 * ru + ra / Real.cos x) * Dyadic.tickValue (nearRowNorm PI).hi +
          (4 * rv + ra / Real.cos y) * Dyadic.tickValue (nearRowNorm NI_).hi + (2 * rb + ra) * ((1 : ℝ) / 100)) := by
      dsimp only [C_err]; ring
    rw [hEqC]
    exact hsum
  let coefI := nC 501
  let gmI := Dyadic.mul coefI d2
  let GminI := Dyadic.div (Dyadic.mul (Dyadic.point 2) (Dyadic.sub (nC 600) (Dyadic.mul (Dyadic.mul (Dyadic.point 5) (nsq coefI)) (nhi d2))))
    (Dyadic.mul (nsq coefI) (nhi d2))
  have hGmin_e : GminI.encloses (nearRatioFloor (rootUpperSquare i)) := by
    have hdu : (nhi d2).encloses (rootUpperSquare i) := Dyadic.exactTick_sound _
    have hc5 : (Dyadic.point 5).encloses (5 : ℝ) := by simpa using Dyadic.exact_sound 5
    have hsqc := Dyadic.squareInterval_sound hc501
    exact Dyadic.div_sound hg.gmin_pos
      (Dyadic.mul_sound hc2 (Dyadic.sub_sound hc600 (Dyadic.mul_sound (Dyadic.mul_sound hc5 hsqc) hdu)))
      (Dyadic.mul_sound hsqc hdu)
  have hgm_e : gmI.encloses gamma := Dyadic.mul_sound hc501 (Dyadic.squareInterval_sound hD)
  set pen := (3 * rb) / 100 + C_err ^ 2 * gamma ^ 2 / nearRatioFloor (rootUpperSquare i)
  -- Rebased matrix enclosure
  let hR := Ir + Jr - r * (p - q)
  let Xr := -r / hR; let Xl := -1 / hR; let Xd := (Jr + r * q) / hR
  let A_mat := nearPhysicalLowerMat D.Pmat D.Nmat D.Bmat Ir
    (Dyadic.tickValue (Dyadic.mul jjI (nsq cxI)).lo) (Dyadic.tickValue (Dyadic.neg (nsq rI)).lo)
    (ru * (1 - 2 * Real.sin x ^ 2) / Real.cos x) (rv * (1 - 2 * Real.sin y ^ 2) / Real.cos y)
    (rb * Real.cos z ^ 2) pen
  let F_mat := A_mat.nearKJMatrix Xr Xl Xd (k * Xr + 1 / r) (k * Xl) (k * Xd - l) Gstar
  have hXr_e := Dyadic.div_sound hg.h_pos (Dyadic.neg_sound hr_e) hh_e
  have hXl_e := Dyadic.div_sound hg.h_pos (Dyadic.neg_sound hc1) hh_e
  have hXd_e := Dyadic.div_sound hg.h_pos (Dyadic.add_sound hJr_e (Dyadic.mul_sound hr_e hq_e)) hh_e
  have hWr_e := Dyadic.add_sound (Dyadic.mul_sound hk_e hXr_e) (Dyadic.div_sound hg.r_pos hc1 hr_e)
  have hWl_e := Dyadic.mul_sound hk_e hXl_e
  have hWd_e := Dyadic.sub_sound (Dyadic.mul_sound hk_e hXd_e) hl_e
  have hpf_e := Dyadic.div_sound hg.cx_pos (Dyadic.mul_sound hIn.hu hca_e) hcx_e
  have hnf_e := Dyadic.div_sound hg.cx_pos (Dyadic.mul_sound hIn.hv hcb_e) hcy_e
  have hbf_e := Dyadic.mul_sound hIn.hb (Dyadic.squareInterval_sound hcz_e)
  have hF_enc : F_mat.EnclosedBy (NearQ1Ticks.firstForceMatrix (nearRoot i)) := by
    let Y0R := Dyadic.tickValue (Dyadic.mul jjI (nsq cxI)).lo
    let Z0R := Dyadic.tickValue (Dyadic.neg (nsq rI)).lo
    let pfR := ru * (1 - 2 * Real.sin x ^ 2) / Real.cos x
    let nfR := rv * (1 - 2 * Real.sin y ^ 2) / Real.cos y
    let bfR := rb * Real.cos z ^ 2
    let pen1I := Dyadic.div (Dyadic.mul (nsq errI) (nsq gmI)) GminI
    let pen2I := Dyadic.mul (Dyadic.mul (Dyadic.point 3) (nC 10)) bI
    have hpen1_e : pen1I.encloses (C_err ^ 2 * gamma ^ 2 / nearRatioFloor (rootUpperSquare i)) :=
      Dyadic.div_sound hg.gmin_lo_pos
        (Dyadic.mul_sound (Dyadic.squareInterval_sound herr_e) (Dyadic.squareInterval_sound hgm_e)) hGmin_e
    have hpen2_e : pen2I.encloses ((3 * rb) / 100) := by
      have h2 := Dyadic.mul_sound (Dyadic.mul_sound hc3 hc10) hIn.hb
      convert h2 using 1; ring
    let rawI : TickForce.Six := ![
      Dyadic.add (Dyadic.add (Dyadic.mul iiI (nsq cxI)) (nlo (Dyadic.mul jjI (nsq cxI)))) (nlo (Dyadic.neg (nsq rI))),
      nlo (Dyadic.neg (nsq rI)),
      Dyadic.add (nlo (Dyadic.mul jjI (nsq cxI))) (nlo (Dyadic.neg (nsq rI))),
      Dyadic.neg (nlo (Dyadic.neg (nsq rI))),
      Dyadic.sub (Dyadic.neg (nlo (Dyadic.mul jjI (nsq cxI)))) (nlo (Dyadic.neg (nsq rI))),
      nlo (Dyadic.neg (nsq rI))]
    let M0I : TickForce.Six := fun t =>
      Dyadic.add (rawI t) (Dyadic.add (Dyadic.add (Dyadic.mul (Dyadic.div (Dyadic.mul uI caI) cxI) (PI t))
        (Dyadic.mul (Dyadic.div (Dyadic.mul vI caI) cxI) (NI_ t)))
        (Dyadic.mul (Dyadic.mul bI (nsq cxI)) (BI t)))
    let MI : TickForce.Six := fun t =>
      if t.val < 3 then Dyadic.sub (Dyadic.sub (M0I t) pen1I) pen2I else M0I t
    have hM_sub : ∀ t : Fin 6, (MI t).encloses (TickForce.coeff A_mat t) := by
      have hPm' : ∀ t : Fin 6, (PI t).encloses (TickForce.coeff D.Pmat t) := by
        intro t; fin_cases t
        · exact hPm.1
        · exact hPm.2.1
        · exact hPm.2.2.1
        · exact hPm.2.2.2.1
        · exact hPm.2.2.2.2.1
        · exact hPm.2.2.2.2.2
      have hNm' : ∀ t : Fin 6, (NI_ t).encloses (TickForce.coeff D.Nmat t) := by
        intro t; fin_cases t
        · exact hNm.1
        · exact hNm.2.1
        · exact hNm.2.2.1
        · exact hNm.2.2.2.1
        · exact hNm.2.2.2.2.1
        · exact hNm.2.2.2.2.2
      have hBm' : ∀ t : Fin 6, (BI t).encloses (TickForce.coeff D.Bmat t) := by
        intro t; fin_cases t
        · exact hBm.1
        · exact hBm.2.1
        · exact hBm.2.2.1
        · exact hBm.2.2.2.1
        · exact hBm.2.2.2.2.1
        · exact hBm.2.2.2.2.2
      have hraw_t : ∀ t : Fin 6, (rawI t).encloses
          (TickForce.coeff (⟨Ir + Y0R + Z0R, Z0R, Y0R + Z0R, -Z0R, -Y0R - Z0R, Z0R⟩ : Mat6) t) := by
        intro t; fin_cases t
        · exact Dyadic.add_sound (Dyadic.add_sound hIr_e hY0_e) hZ0_e
        · exact hZ0_e
        · exact Dyadic.add_sound hY0_e hZ0_e
        · exact Dyadic.neg_sound hZ0_e
        · exact Dyadic.sub_sound (Dyadic.neg_sound hY0_e) hZ0_e
        · exact hZ0_e
      have hm0 (k : Fin 6) := Dyadic.add_sound (hraw_t k) (Dyadic.add_sound
        (Dyadic.add_sound (Dyadic.mul_sound hpf_e (hPm' k)) (Dyadic.mul_sound hnf_e (hNm' k)))
        (Dyadic.mul_sound hbf_e (hBm' k)))
      intro t
      fin_cases t
      · have hsub := Dyadic.sub_sound (Dyadic.sub_sound (hm0 0) hpen1_e) hpen2_e
        change (Dyadic.sub (Dyadic.sub (M0I 0) pen1I) pen2I).encloses A_mat.xx
        rw [show A_mat.xx =
          (Ir + Y0R + Z0R) + (pfR * D.Pmat.xx + nfR * D.Nmat.xx + bfR * D.Bmat.xx) -
            C_err ^ 2 * gamma ^ 2 / nearRatioFloor (rootUpperSquare i) - 3 * rb / 100 by
          dsimp only [A_mat, nearPhysicalLowerMat, Mat6.add, Mat6.scale, pfR, nfR, bfR, pen]; ring]
        exact hsub
      · have hsub := Dyadic.sub_sound (Dyadic.sub_sound (hm0 1) hpen1_e) hpen2_e
        change (Dyadic.sub (Dyadic.sub (M0I 1) pen1I) pen2I).encloses A_mat.ww
        rw [show A_mat.ww =
          Z0R + (pfR * D.Pmat.ww + nfR * D.Nmat.ww + bfR * D.Bmat.ww) -
            C_err ^ 2 * gamma ^ 2 / nearRatioFloor (rootUpperSquare i) - 3 * rb / 100 by
          dsimp only [A_mat, nearPhysicalLowerMat, Mat6.add, Mat6.scale, pfR, nfR, bfR, pen]; ring]
        exact hsub
      · have hsub := Dyadic.sub_sound (Dyadic.sub_sound (hm0 2) hpen1_e) hpen2_e
        change (Dyadic.sub (Dyadic.sub (M0I 2) pen1I) pen2I).encloses A_mat.dd
        rw [show A_mat.dd =
          (Y0R + Z0R) + (pfR * D.Pmat.dd + nfR * D.Nmat.dd + bfR * D.Bmat.dd) -
            C_err ^ 2 * gamma ^ 2 / nearRatioFloor (rootUpperSquare i) - 3 * rb / 100 by
          dsimp only [A_mat, nearPhysicalLowerMat, Mat6.add, Mat6.scale, pfR, nfR, bfR, pen]; ring]
        exact hsub
      · change (M0I 3).encloses A_mat.xw
        rw [show A_mat.xw = -Z0R + (pfR * D.Pmat.xw + nfR * D.Nmat.xw + bfR * D.Bmat.xw) by
          dsimp only [A_mat, nearPhysicalLowerMat, Mat6.add, Mat6.scale, pfR, nfR, bfR]; ring]
        exact hm0 3
      · change (M0I 4).encloses A_mat.xd
        rw [show A_mat.xd = (-Y0R - Z0R) + (pfR * D.Pmat.xd + nfR * D.Nmat.xd + bfR * D.Bmat.xd) by
          dsimp only [A_mat, nearPhysicalLowerMat, Mat6.add, Mat6.scale, pfR, nfR, bfR]; ring]
        exact hm0 4
      · change (M0I 5).encloses A_mat.wd
        rw [show A_mat.wd = Z0R + (pfR * D.Pmat.wd + nfR * D.Nmat.wd + bfR * D.Bmat.wd) by
          dsimp only [A_mat, nearPhysicalLowerMat, Mat6.add, Mat6.scale, pfR, nfR, bfR]; ring]
        exact hm0 5
    let Xv : Fin 3 → NI := ![Dyadic.div (Dyadic.neg rI) hI, Dyadic.div (Dyadic.neg (Dyadic.point 1)) hI,
      Dyadic.div (Dyadic.add (Dyadic.mul jjI (nsq cxI)) (Dyadic.mul rI qI)) hI]
    let Wv : Fin 3 → NI := ![Dyadic.add (Dyadic.mul kI (Xv 0)) (Dyadic.div (Dyadic.point 1) rI),
      Dyadic.mul kI (Xv 1), Dyadic.sub (Dyadic.mul kI (Xv 2)) lI]
    let Dv : Fin 3 → NI := ![Dyadic.point 0, Dyadic.point 0, Dyadic.point 1]
    let Wr := k * Xr + 1 / r; let Wl := k * Xl; let Wd := k * Xd - l
    have hXv : ∀ j : Fin 3, (Xv j).encloses (![Xr, Xl, Xd] j) := by
      intro j; fin_cases j
      · exact hXr_e
      · exact hXl_e
      · exact hXd_e
    have hWv : ∀ j : Fin 3, (Wv j).encloses (![Wr, Wl, Wd] j) := by
      intro j; fin_cases j
      · exact hWr_e
      · exact hWl_e
      · exact hWd_e
    have hDv : ∀ j : Fin 3, (Dv j).encloses (![(0 : ℝ), 0, 1] j) := by
      intro j; fin_cases j
      · change (Dyadic.point 0).encloses 0; simpa using Dyadic.exact_sound 0
      · change (Dyadic.point 0).encloses 0; simpa using Dyadic.exact_sound 0
      · change (Dyadic.point 1).encloses 1; simpa using Dyadic.exact_sound 1
    let outerT (v : Fin 3 → NI) : TickForce.Six :=
      ![nsq (v 0), nsq (v 1), nsq (v 2), Dyadic.mul (v 0) (v 1), Dyadic.mul (v 0) (v 2), Dyadic.mul (v 1) (v 2)]
    let crossT (u v : Fin 3 → NI) : TickForce.Six := ![
      Dyadic.mul (Dyadic.mul (Dyadic.point 2) (u 0)) (v 0),
      Dyadic.mul (Dyadic.mul (Dyadic.point 2) (u 1)) (v 1),
      Dyadic.mul (Dyadic.mul (Dyadic.point 2) (u 2)) (v 2),
      Dyadic.add (Dyadic.mul (u 0) (v 1)) (Dyadic.mul (u 1) (v 0)),
      Dyadic.add (Dyadic.mul (u 0) (v 2)) (Dyadic.mul (u 2) (v 0)),
      Dyadic.add (Dyadic.mul (u 1) (v 2)) (Dyadic.mul (u 2) (v 1))]
    let TI : Fin 6 → TickForce.Six := ![outerT Xv, outerT Wv, outerT Dv, crossT Xv Wv, crossT Xv Dv, crossT Wv Dv]
    let tR : Fin 6 → Fin 6 → ℝ := fun j n => TickForce.coeff
      (![Mat6.outer Xr Xl Xd, Mat6.outer Wr Wl Wd, Mat6.outer 0 0 1,
        Mat6.cross Xr Xl Xd Wr Wl Wd, Mat6.cross Xr Xl Xd 0 0 1, Mat6.cross Wr Wl Wd 0 0 1] j) n
    have hT_enc : ∀ j n : Fin 6, (TI j n).encloses (tR j n) := by
      intro j n
      have hoX := outer_tick_sound Xv Xr Xl Xd (hXv 0) (hXv 1) (hXv 2)
      have hoW := outer_tick_sound Wv Wr Wl Wd (hWv 0) (hWv 1) (hWv 2)
      have hoD := outer_tick_sound Dv 0 0 1 (hDv 0) (hDv 1) (hDv 2)
      have hcXW := cross_tick_sound Xv Wv Xr Xl Xd Wr Wl Wd (hXv 0) (hXv 1) (hXv 2) (hWv 0) (hWv 1) (hWv 2)
      have hcXD := cross_tick_sound Xv Dv Xr Xl Xd 0 0 1 (hXv 0) (hXv 1) (hXv 2) (hDv 0) (hDv 1) (hDv 2)
      have hcWD := cross_tick_sound Wv Dv Wr Wl Wd 0 0 1 (hWv 0) (hWv 1) (hWv 2) (hDv 0) (hDv 1) (hDv 2)
      fin_cases j <;> fin_cases n
      · exact hoX.1
      · exact hoX.2.1
      · exact hoX.2.2.1
      · exact hoX.2.2.2.1
      · exact hoX.2.2.2.2.1
      · exact hoX.2.2.2.2.2
      · exact hoW.1
      · exact hoW.2.1
      · exact hoW.2.2.1
      · exact hoW.2.2.2.1
      · exact hoW.2.2.2.2.1
      · exact hoW.2.2.2.2.2
      · exact hoD.1
      · exact hoD.2.1
      · exact hoD.2.2.1
      · exact hoD.2.2.2.1
      · exact hoD.2.2.2.2.1
      · exact hoD.2.2.2.2.2
      · exact hcXW.1
      · exact hcXW.2.1
      · exact hcXW.2.2.1
      · exact hcXW.2.2.2.1
      · exact hcXW.2.2.2.2.1
      · exact hcXW.2.2.2.2.2
      · exact hcXD.1
      · exact hcXD.2.1
      · exact hcXD.2.2.1
      · exact hcXD.2.2.2.1
      · exact hcXD.2.2.2.2.1
      · exact hcXD.2.2.2.2.2
      · exact hcWD.1
      · exact hcWD.2.1
      · exact hcWD.2.2.1
      · exact hcWD.2.2.2.1
      · exact hcWD.2.2.2.2.1
      · exact hcWD.2.2.2.2.2
    let BI_base : TickForce.Six := fun n => if n.val < 2 then Dyadic.div (Dyadic.point 1) (nhi Graw) else Dyadic.point 0
    have hinvG : (Dyadic.div (Dyadic.point 1) (nhi Graw)).encloses Gstar⁻¹ := by
      simpa [one_div] using Dyadic.div_sound hg.g_pos hc1 hGstar_e
    have hB_enc : ∀ n : Fin 6, (BI_base n).encloses (![Gstar⁻¹, Gstar⁻¹, 0, 0, 0, 0] n) := by
      intro n; fin_cases n
      · exact hinvG
      · exact hinvG
      · change (Dyadic.point 0).encloses 0; simpa using Dyadic.exact_sound 0
      · change (Dyadic.point 0).encloses 0; simpa using Dyadic.exact_sound 0
      · change (Dyadic.point 0).encloses 0; simpa using Dyadic.exact_sound 0
      · change (Dyadic.point 0).encloses 0; simpa using Dyadic.exact_sound 0
    have hfold (n : Fin 6) : (([0, 1, 2, 3, 4, 5] : List (Fin 6)).foldl
        (fun A j => Dyadic.add A (Dyadic.mul (MI j) (TI j n))) (BI_base n)).encloses (TickForce.coeff F_mat n) := by
      have hf := foldl6_sound MI TI BI_base (TickForce.coeff A_mat) tR ![Gstar⁻¹, Gstar⁻¹, 0, 0, 0, 0]
        hM_sub hT_enc hB_enc n
      convert hf using 1
      fin_cases n <;> simp [F_mat, Mat6.nearKJMatrix, Mat6.rebaseTwo, Mat6.add, Mat6.scale, Mat6.outer, Mat6.cross,
        TickForce.coeff, tR] <;> ring
    -- Note: NearQ1Ticks.firstForceMatrix writes M t - (sq err * sq gm / Gmin) - 3*db*b (left-associated!),
    -- which matches Dyadic.sub (Dyadic.sub M0 ...) ...; handle both via one tiny sub-sub vs sub-add lemma!
    have hfold_eq : ∀ n : Fin 6,
        (([0, 1, 2, 3, 4, 5] : List (Fin 6)).foldl
          (fun A j => Dyadic.add A (Dyadic.mul (MI j) (TI j n))) (BI_base n)).encloses (TickForce.coeff F_mat n) := hfold
    have hfirst_eq : NearQ1Ticks.firstForceMatrix (nearRoot i) =
        ⟨([0, 1, 2, 3, 4, 5] : List (Fin 6)).foldl (fun A j => Dyadic.add A (Dyadic.mul (MI j) (TI j 0))) (BI_base 0),
         ([0, 1, 2, 3, 4, 5] : List (Fin 6)).foldl (fun A j => Dyadic.add A (Dyadic.mul (MI j) (TI j 1))) (BI_base 1),
         ([0, 1, 2, 3, 4, 5] : List (Fin 6)).foldl (fun A j => Dyadic.add A (Dyadic.mul (MI j) (TI j 2))) (BI_base 2),
         ([0, 1, 2, 3, 4, 5] : List (Fin 6)).foldl (fun A j => Dyadic.add A (Dyadic.mul (MI j) (TI j 3))) (BI_base 3),
         ([0, 1, 2, 3, 4, 5] : List (Fin 6)).foldl (fun A j => Dyadic.add A (Dyadic.mul (MI j) (TI j 4))) (BI_base 4),
         ([0, 1, 2, 3, 4, 5] : List (Fin 6)).foldl (fun A j => Dyadic.add A (Dyadic.mul (MI j) (TI j 5))) (BI_base 5)⟩ := rfl
    rw [hfirst_eq]
    exact ⟨hfold_eq 0, hfold_eq 1, hfold_eq 2, hfold_eq 3, hfold_eq 4, hfold_eq 5⟩
  have hQ1_eq' : edgePowerD (fourFixed ra rb ru rv x y z) (prescribedSpeed ra rb ru rv x y z P N Bv) 1 / 2 =
      edgePowerD (fourFixed ra rb ru rv x y z) (prescribedSpeed ra rb ru rv x y z P N Bv) 0 / 2 +
      G * ((1 - 2 * ru ^ 2) * Real.cos x ^ 2 * X ^ 2 + (1 - 2 * rv ^ 2) * Real.cos y ^ 2 * Y ^ 2 -
        (rb * Real.cos z) ^ 2 * Z ^ 2 + (ru * (1 - 2 * Real.sin x ^ 2) / Real.cos x) * P +
        (rv * (1 - 2 * Real.sin y ^ 2) / Real.cos y) * N + rb * Real.cos z ^ 2 * Bv) -
      Gz * rb * Bv +
      2 * (-Ir * X - Jr * (X - D_) + r ^ 2 * (X - D_ - W)) *
        ((-Ir * X - Jr * (X - D_) + r ^ 2 * (X - D_ - W)) + firstCrossError ra rb ru rv x y z X Y Z P N Bv) := by
    rw [← hL_match]
    exact hQ1_eq
  have hQ1_pos_half := near_Q1_of_enclosed_rebased (NearQ1Ticks.firstForceMatrix (nearRoot i))
    (NearQ1Ticks.all_near_Q1_integer_positive i) D.Pmat D.Nmat D.Bmat
    D.r_pos.ne' hh_ne hY0_le hZ0_le hG_pos hG_le_star hGmin_pos hG_scale hb0.le hGz_lo
    hE_bd' hBv_eq hM_match hnz_XWD hF_enc hQ0_ge hQ1_eq'
  linarith only [hQ1_pos_half]

end Sphere.Proofs.M721Work
