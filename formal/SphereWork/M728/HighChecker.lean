import SphereWork.M728.Trig256
import SphereWork.M728.HighCentered
import SphereWork.M728.HighSideJet
import SphereWork.M728.ReplayTree

namespace Sphere.Proofs.M728Work

open Sphere.Work.M728 DInterval
open scoped BigOperators

def highCap : DInterval := ofRat 23 50
def highCapExt : DInterval := ⟨-grid, highCap.hi⟩

def highWeightI (i : Fin 4) : DInterval :=
  match i.val with
  | 0 => intervalOne
  | 1 => ofRat 1 2
  | _ => ofRat 2 1

theorem highWeightI_sound (i : Fin 4) : Contains (highWeightI i) (highWeight i) := by
  fin_cases i
  · exact contains_one
  · exact contains_ofRat 1 2 (by decide)
  · simpa [highWeightI, highWeight] using contains_ofRat 2 1 (by decide)
  · simpa [highWeightI, highWeight] using contains_ofRat 2 1 (by decide)

def normEdgeI (T : DInterval) : DInterval :=
  nonnegI (mul (ofRat 3 4) (add intervalOne (clip T unitI)))

theorem normEdgeI_sound {T : DInterval} {t : ℝ} (ht : Contains T t) (hb : -1 ≤ t ∧ t ≤ 1) :
    Contains (normEdgeI T) (normalizedEdge t) := by
  apply contains_nonnegI
  · exact contains_mul (contains_ofRat 3 4 (by decide))
      (contains_add contains_one (contains_clip ht (contains_unitI hb)))
  · unfold normalizedEdge; linarith [hb.1]

def highPowI (n : ℕ) (T : DInterval) : DInterval := powI (normEdgeI T) n

theorem highPowI_sound (n : ℕ) {T : DInterval} {t : ℝ} (ht : Contains T t) (hb : -1 ≤ t ∧ t ≤ 1) :
    Contains (highPowI n T) (normalizedEdge t ^ n) :=
  contains_powI (normEdgeI_sound ht hb) n

def highSlopeI (n : ℕ) (T : DInterval) : DInterval :=
  timesInt (mul (powI (normEdgeI T) (n - 1)) (ofRat 3 4)) (n : Int)

theorem highSlopeI_sound (n : ℕ) {T : DInterval} {t : ℝ} (ht : Contains T t) (hb : -1 ≤ t ∧ t ≤ 1) :
    Contains (highSlopeI n T) (highSlope n t) := by
  have h := contains_timesInt (contains_mul (contains_powI (normEdgeI_sound ht hb) (n - 1))
    (contains_ofRat 3 4 (by decide))) (n : Int)
  have he : normalizedEdge t ^ (n - 1) * ((3 : ℝ) / 4) * ((n : Int) : ℝ) = highSlope n t := by
    unfold highSlope; push_cast; ring
  simpa only [highSlopeI, Int.cast_ofNat, he] using h

def highGeo4I (B : AngularBox) : Fin 4 → DInterval :=
  let u := cos256 (B 0)
  let v := cos256 (B 1)
  let z := sin256 (B 0)
  let w := sin256 (B 1)
  let cx := cos256 (B 2)
  let cy := cos256 (B 3)
  ![cos256 (timesInt (B 0) 2), cos256 (timesInt (B 1) 2), mul u cx,
    add (mul (mul u v) cy) (mul z w)]

def boxInUnit (x : AngularPoint) : Prop :=
  ∀ j : Fin 4, 0 ≤ x j ∧ x j ≤ 1

theorem highGeo4I_sound {B : AngularBox} {x : AngularPoint}
    (hx : inBox B x) (hu0 : boxInUnit x) (ha : x 0 ≤ 1/2) (hb : x 1 ≤ 1/2) (i : Fin 4) :
    Contains (highGeo4I B i) (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3) i) := by
  have hc0 := cos256_sound (hx 0) (hu0 0).1 (hu0 0).2
  have hc1 := cos256_sound (hx 1) (hu0 1).1 (hu0 1).2
  have hs0 := sin256_sound (hx 0) (hu0 0).1 (hu0 0).2
  have hs1 := sin256_sound (hx 1) (hu0 1).1 (hu0 1).2
  have hc2 := cos256_sound (hx 2) (hu0 2).1 (hu0 2).2
  have hc3 := cos256_sound (hx 3) (hu0 3).1 (hu0 3).2
  fin_cases i
  · have h2 : Contains (timesInt (B 0) 2) (2 * x 0) := by
      simpa [mul_comm] using contains_timesInt (hx 0) 2
    have h := cos256_sound h2 (by linarith [(hu0 0).1]) (by linarith)
    simpa [highGeo4I, highSideTerms, angularCos, mul_left_comm, mul_comm] using h
  · have h2 : Contains (timesInt (B 1) 2) (2 * x 1) := by
      simpa [mul_comm] using contains_timesInt (hx 1) 2
    have h := cos256_sound h2 (by linarith [(hu0 1).1]) (by linarith)
    simpa [highGeo4I, highSideTerms, angularCos, mul_left_comm, mul_comm] using h
  · simpa [highGeo4I, highSideTerms, angularCos] using contains_mul hc0 hc2
  · simpa [highGeo4I, highSideTerms, sideT3, angularCos, angularSin] using
      contains_add (contains_mul (contains_mul hc0 hc1) hc3) (contains_mul hs0 hs1)

def highGeo4GradI (p : AngularBox) : Fin 4 → Fin 4 → DInterval :=
  let u := cos256 (p 0)
  let v := cos256 (p 1)
  let z := sin256 (p 0)
  let w := sin256 (p 1)
  let cx := cos256 (p 2)
  let cy := cos256 (p 3)
  let sx := sin256 (p 2)
  let sy := sin256 (p 3)
  ![![neg (timesInt (sin256 (timesInt (p 0) 2)) 2), intervalZero, intervalZero, intervalZero],
    ![intervalZero, neg (timesInt (sin256 (timesInt (p 1) 2)) 2), intervalZero, intervalZero],
    ![mul (neg z) cx, intervalZero, mul (neg u) sx, intervalZero],
    ![add (mul (mul (neg z) v) cy) (mul u w), add (mul (mul (neg u) w) cy) (mul z v),
      intervalZero, mul (mul (neg u) v) sy]]

noncomputable def highRawG (a b x y : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![-(2 * Real.sin (2 * a)), 0, 0, 0],
    ![0, -(2 * Real.sin (2 * b)), 0, 0],
    ![-(Real.sin a) * Real.cos x, 0, -(Real.cos a) * Real.sin x, 0],
    ![sideT3a a b y, sideT3b a b y, 0, sideT3y a b y]]

theorem highGeo4GradI_sound {p : AngularBox} {c : AngularPoint}
    (hc : inBox p c) (hu0 : boxInUnit c) (ha : c 0 ≤ 1/2) (hb : c 1 ≤ 1/2) (i j : Fin 4) :
    Contains (highGeo4GradI p i j) (highRawG (Real.pi * c 0) (Real.pi * c 1) (Real.pi * c 2) (Real.pi * c 3) i j) := by
  have hc0 := cos256_sound (hc 0) (hu0 0).1 (hu0 0).2
  have hc1 := cos256_sound (hc 1) (hu0 1).1 (hu0 1).2
  have hs0 := sin256_sound (hc 0) (hu0 0).1 (hu0 0).2
  have hs1 := sin256_sound (hc 1) (hu0 1).1 (hu0 1).2
  have hc2 := cos256_sound (hc 2) (hu0 2).1 (hu0 2).2
  have hc3 := cos256_sound (hc 3) (hu0 3).1 (hu0 3).2
  have hs2 := sin256_sound (hc 2) (hu0 2).1 (hu0 2).2
  have hs3 := sin256_sound (hc 3) (hu0 3).1 (hu0 3).2
  fin_cases i <;> fin_cases j
  all_goals try exact contains_zero
  · have h2 : Contains (timesInt (p 0) 2) (2 * c 0) := by
      simpa [mul_comm] using contains_timesInt (hc 0) 2
    have h := contains_neg (contains_timesInt (sin256_sound h2 (by linarith [(hu0 0).1]) (by linarith)) 2)
    simpa [highGeo4GradI, highRawG, angularSin, mul_comm, mul_left_comm] using h
  · have h2 : Contains (timesInt (p 1) 2) (2 * c 1) := by
      simpa [mul_comm] using contains_timesInt (hc 1) 2
    have h := contains_neg (contains_timesInt (sin256_sound h2 (by linarith [(hu0 1).1]) (by linarith)) 2)
    simpa [highGeo4GradI, highRawG, angularSin, mul_comm, mul_left_comm] using h
  · simpa [highGeo4GradI, highRawG, angularSin, angularCos] using contains_mul (contains_neg hs0) hc2
  · simpa [highGeo4GradI, highRawG, angularSin, angularCos] using contains_mul (contains_neg hc0) hs2
  · simpa [highGeo4GradI, highRawG, sideT3a, angularSin, angularCos] using
      contains_add (contains_mul (contains_mul (contains_neg hs0) hc1) hc3) (contains_mul hc0 hs1)
  · simpa [highGeo4GradI, highRawG, sideT3b, angularSin, angularCos] using
      contains_add (contains_mul (contains_mul (contains_neg hc0) hs1) hc3) (contains_mul hs0 hc1)
  · simpa [highGeo4GradI, highRawG, sideT3y, angularSin, angularCos] using
      contains_mul (contains_mul (contains_neg hc0) hc1) hs3

def highDomain4 (x : AngularPoint) : Prop :=
  ∀ i : Fin 4,
    -1 ≤ highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3) i ∧
    highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3) i ≤ 23/50

theorem highSideTerms_abs_le_one (a b x y : ℝ) (i : Fin 4) :
    -1 ≤ highSideTerms a b x y i ∧ highSideTerms a b x y i ≤ 1 := by
  fin_cases i
  · exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  · exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  · have h : |Real.cos a * Real.cos x| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (Real.abs_cos_le_one _)
    exact abs_le.mp h
  · have h1 := sq_nonneg (|Real.cos a| - |Real.cos b|)
    have h2 := sq_nonneg (|Real.sin a| - |Real.sin b|)
    have h3 : |Real.sin a|^2 + |Real.cos a|^2 = 1 := by simp [sq_abs, Real.sin_sq_add_cos_sq]
    have h4 : |Real.sin b|^2 + |Real.cos b|^2 = 1 := by simp [sq_abs, Real.sin_sq_add_cos_sq]
    have h5 : |Real.cos a * Real.cos b * Real.cos y + Real.sin a * Real.sin b| ≤ 1 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      have := mul_le_of_le_one_right (mul_nonneg (abs_nonneg (Real.cos a)) (abs_nonneg (Real.cos b))) (Real.abs_cos_le_one y)
      nlinarith
    exact abs_le.mp h5

def highCutCheck (B : AngularBox) : Bool :=
  let e := highGeo4I B
  decide (highCap.hi < (e 0).lo) || decide (highCap.hi < (e 1).lo) ||
  decide (highCap.hi < (e 2).lo) || decide (highCap.hi < (e 3).lo)

def highDirectCheck (n : ℕ) (lamI target : DInterval) (B : AngularBox) : Bool :=
  let e := highGeo4I B
  let p0 := mul lamI (sub (add (B 2) (B 3)) intervalOne)
  if target.hi < p0.lo then true
  else
  let p1 := add p0 (highPowI n (clip (e 0) highCapExt))
  if target.hi < p1.lo then true
  else
  let p2 := add p1 (mul (ofRat 1 2) (highPowI n (clip (e 1) highCapExt)))
  if target.hi < p2.lo then true
  else
  let p3 := add p2 (mul (ofRat 2 1) (highPowI n (clip (e 2) highCapExt)))
  if target.hi < p3.lo then true
  else
  let p4 := add p3 (mul (ofRat 2 1) (highPowI n (clip (e 3) highCapExt)))
  decide (target.hi < p4.lo)

def highMidI (B : AngularBox) (j : Fin 4) : Int := ((B j).lo + (B j).hi) / 2

def highMidBox (B : AngularBox) : AngularBox :=
  fun j => singleton (highMidI B j)

def highCenterInterval (n : ℕ) (lamI : DInterval) (B : AngularBox) : DInterval :=
  let pB := highMidBox B
  let h : Fin 4 → DInterval := fun j => absI (sub (B j) (pB j))
  let c := highGeo4I pB
  let cg := highGeo4GradI pB
  let d : Fin 4 → DInterval :=
    ![timesInt (h 0) 2, timesInt (h 1) 2, add (h 0) (h 2), add (add (h 0) (h 1)) (h 3)]
  let ms : Fin 4 → DInterval :=
    ![highSlopeI n (c 0), mul (ofRat 1 2) (highSlopeI n (c 1)),
      mul (ofRat 2 1) (highSlopeI n (c 2)), mul (ofRat 2 1) (highSlopeI n (c 3))]
  let f0 := mul lamI (sub (add (pB 2) (pB 3)) intervalOne)
  let f1 := add f0 (highPowI n (c 0))
  let f2 := add f1 (mul (ofRat 1 2) (highPowI n (c 1)))
  let f3 := add f2 (mul (ofRat 2 1) (highPowI n (c 2)))
  let f4 := add f3 (mul (ofRat 2 1) (highPowI n (c 3)))
  let rTerm (i : Fin 4) := divInt (mul (absI (ms i)) (squareI (mul piBounds (d i)))) 2
  let fR := sub (sub (sub (sub f4 (rTerm 0)) (rTerm 1)) (rTerm 2)) (rTerm 3)
  let gTerm (j : Fin 4) :=
    let s := add (add (mul (ms 0) (cg 0 j)) (mul (ms 1) (cg 1 j)))
                 (add (mul (ms 2) (cg 2 j)) (mul (ms 3) (cg 3 j)))
    let adj := if j.val < 2 then mul s piBounds else add (mul s piBounds) lamI
    mul (absI adj) (h j)
  sub (sub (sub (sub fR (gTerm 0)) (gTerm 1)) (gTerm 2)) (gTerm 3)

def highCenterCheck (n : ℕ) (lamI target : DInterval) (node : ReplayState) : Bool :=
  if node.2 < 10 then false
  else
  let c := highGeo4I (highMidBox node.1)
  if (c 0).lo < -grid || highCap.hi < (c 0).hi ||
     (c 1).lo < -grid || highCap.hi < (c 1).hi ||
     (c 2).lo < -grid || highCap.hi < (c 2).hi ||
     (c 3).lo < -grid || highCap.hi < (c 3).hi then false
  else
    decide (target.hi < (highCenterInterval n lamI node.1).lo)

def highLeafCheck (n : ℕ) (lamI target : DInterval) (node : ReplayState) : Bool :=
  highCutCheck node.1 || highDirectCheck n lamI target node.1 || highCenterCheck n lamI target node

private theorem high_pow_nonneg (n : ℕ) (t : ℝ) (ht : -1 ≤ t) : 0 ≤ normalizedEdge t ^ n := by
  apply pow_nonneg; unfold normalizedEdge; linarith

private theorem high_direct_sound (n : ℕ) {lamI target : DInterval} {lam d : ℝ}
    (hlam : Contains lamI lam) (hd : Contains target d)
    {B : AngularBox} {x : AngularPoint} (hx : inBox B x)
    (hu0 : boxInUnit x) (ha : x 0 ≤ 1/2) (hb : x 1 ≤ 1/2)
    (hdom : highDomain4 x) (hchk : highDirectCheck n lamI target B = true) :
    d < sideHighPower n (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) +
      lam * (x 2 + x 3 - 1) := by
  set v := highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)
  have he (i : Fin 4) : Contains (clip (highGeo4I B i) highCapExt) (v i) := by
    apply contains_clip (highGeo4I_sound hx hu0 ha hb i)
    have h1 := (contains_unitI ⟨(hdom i).1, (hdom i).2.trans (by norm_num)⟩).1
    have h2 := (mul_le_mul_of_nonneg_left (hdom i).2 cast_grid_pos.le).trans
      (contains_ofRat 23 50 (by decide)).2
    exact ⟨h1, h2⟩
  have hp0 := contains_mul hlam (contains_sub (contains_add (hx 2) (hx 3)) contains_one)
  have ht0 : Contains (highPowI n (clip (highGeo4I B 0) highCapExt)) (normalizedEdge (v 0) ^ n) :=
    highPowI_sound n (he 0) ⟨(hdom 0).1, (hdom 0).2.trans (by norm_num)⟩
  have ht1 : Contains (mul (ofRat 1 2) (highPowI n (clip (highGeo4I B 1) highCapExt)))
      ((normalizedEdge (v 1) ^ n) / 2) := by
    simpa [div_eq_inv_mul] using contains_mul (contains_ofRat 1 2 (by decide))
      (highPowI_sound n (he 1) ⟨(hdom 1).1, (hdom 1).2.trans (by norm_num)⟩)
  have ht2 : Contains (mul (ofRat 2 1) (highPowI n (clip (highGeo4I B 2) highCapExt)))
      (2 * normalizedEdge (v 2) ^ n) := by
    simpa using contains_mul (contains_ofRat 2 1 (by decide))
      (highPowI_sound n (he 2) ⟨(hdom 2).1, (hdom 2).2.trans (by norm_num)⟩)
  have ht3 : Contains (mul (ofRat 2 1) (highPowI n (clip (highGeo4I B 3) highCapExt)))
      (2 * normalizedEdge (v 3) ^ n) := by
    simpa using contains_mul (contains_ofRat 2 1 (by decide))
      (highPowI_sound n (he 3) ⟨(hdom 3).1, (hdom 3).2.trans (by norm_num)⟩)
  have nn0 := high_pow_nonneg n (v 0) (hdom 0).1
  have nn1 := high_pow_nonneg n (v 1) (hdom 1).1
  have nn2 := high_pow_nonneg n (v 2) (hdom 2).1
  have nn3 := high_pow_nonneg n (v 3) (hdom 3).1
  unfold highDirectCheck at hchk
  dsimp only at hchk
  unfold sideHighPower
  split_ifs at hchk with c0 c1 c2 c3
  · exact (lt_of_separated hd hp0 c0).trans_le (by linarith)
  · exact (lt_of_separated hd (contains_add hp0 ht0) c1).trans_le (by linarith)
  · exact (lt_of_separated hd (contains_add (contains_add hp0 ht0) ht1) c2).trans_le (by linarith)
  · exact (lt_of_separated hd (contains_add (contains_add (contains_add hp0 ht0) ht1) ht2) c3).trans_le (by linarith)
  · have := lt_of_separated hd (contains_add (contains_add (contains_add (contains_add hp0 ht0) ht1) ht2) ht3)
      (of_decide_eq_true hchk)
    linarith

theorem highLeafCheck_sound (n : ℕ) (hn : 0 < n) {lamI target : DInterval} {lam d : ℝ}
    (hlam : Contains lamI lam) (hd : Contains target d)
    (node : ReplayState) (hlo0 : 0 ≤ (node.1 0).lo) (hhi0 : (node.1 0).hi ≤ grid / 2)
    (hlo1 : 0 ≤ (node.1 1).lo) (hhi1 : (node.1 1).hi ≤ grid / 2)
    (hlo2 : 0 ≤ (node.1 2).lo) (hhi2 : (node.1 2).hi ≤ grid)
    (hlo3 : 0 ≤ (node.1 3).lo) (hhi3 : (node.1 3).hi ≤ grid)
    (hchk : highLeafCheck n lamI target node = true)
    (x : AngularPoint) (hx : inBox node.1 x) (hdom : highDomain4 x) :
    d < sideHighPower n (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) +
      lam * (x 2 + x 3 - 1) := by
  have hgridR : (grid : ℝ) = 1099511627776 := by norm_num [grid]
  have ha0 : 0 ≤ x 0 := by
    have := (by exact_mod_cast hlo0 : (0 : ℝ) ≤ ((node.1 0).lo : ℝ)).trans (hx 0).1
    nlinarith [cast_grid_pos]
  have ha1 : x 0 ≤ 1/2 := by
    have := (hx 0).2.trans (by exact_mod_cast hhi0 : ((node.1 0).hi : ℝ) ≤ ((grid / 2 : Int) : ℝ))
    have : ((grid / 2 : Int) : ℝ) = (grid : ℝ) / 2 := by norm_num [grid]
    nlinarith [cast_grid_pos]
  have hb0 : 0 ≤ x 1 := by
    have := (by exact_mod_cast hlo1 : (0 : ℝ) ≤ ((node.1 1).lo : ℝ)).trans (hx 1).1
    nlinarith [cast_grid_pos]
  have hb1 : x 1 ≤ 1/2 := by
    have := (hx 1).2.trans (by exact_mod_cast hhi1 : ((node.1 1).hi : ℝ) ≤ ((grid / 2 : Int) : ℝ))
    have : ((grid / 2 : Int) : ℝ) = (grid : ℝ) / 2 := by norm_num [grid]
    nlinarith [cast_grid_pos]
  have hx20 : 0 ≤ x 2 := by
    have := (by exact_mod_cast hlo2 : (0 : ℝ) ≤ ((node.1 2).lo : ℝ)).trans (hx 2).1
    nlinarith [cast_grid_pos]
  have hx21 : x 2 ≤ 1 := by
    have := (hx 2).2.trans (by exact_mod_cast hhi2 : ((node.1 2).hi : ℝ) ≤ (grid : ℝ))
    nlinarith [cast_grid_pos]
  have hx30 : 0 ≤ x 3 := by
    have := (by exact_mod_cast hlo3 : (0 : ℝ) ≤ ((node.1 3).lo : ℝ)).trans (hx 3).1
    nlinarith [cast_grid_pos]
  have hx31 : x 3 ≤ 1 := by
    have := (hx 3).2.trans (by exact_mod_cast hhi3 : ((node.1 3).hi : ℝ) ≤ (grid : ℝ))
    nlinarith [cast_grid_pos]
  have hu0 : boxInUnit x := by
    intro j; fin_cases j
    · exact ⟨ha0, by change x 0 ≤ 1; linarith⟩
    · exact ⟨hb0, by change x 1 ≤ 1; linarith⟩
    · exact ⟨hx20, hx21⟩
    · exact ⟨hx30, hx31⟩
  simp only [highLeafCheck, Bool.or_eq_true] at hchk
  rcases hchk with (hcut | hdir) | hcent
  · unfold highCutCheck at hcut
    simp only [Bool.or_eq_true] at hcut
    have hcap := contains_ofRat 23 50 (by decide)
    rcases hcut with ((c0 | c1) | c2) | c3
    · exact absurd (lt_of_separated hcap (highGeo4I_sound hx hu0 ha1 hb1 0) (of_decide_eq_true c0)) (not_lt_of_ge (hdom 0).2)
    · exact absurd (lt_of_separated hcap (highGeo4I_sound hx hu0 ha1 hb1 1) (of_decide_eq_true c1)) (not_lt_of_ge (hdom 1).2)
    · exact absurd (lt_of_separated hcap (highGeo4I_sound hx hu0 ha1 hb1 2) (of_decide_eq_true c2)) (not_lt_of_ge (hdom 2).2)
    · exact absurd (lt_of_separated hcap (highGeo4I_sound hx hu0 ha1 hb1 3) (of_decide_eq_true c3)) (not_lt_of_ge (hdom 3).2)
  · exact high_direct_sound n hlam hd hx hu0 ha1 hb1 hdom hdir
  · unfold highCenterCheck at hcent
    dsimp only at hcent
    split_ifs at hcent with hdep hcapc
    let B := node.1
    let pI : Fin 4 → Int := highMidI B
    let pB : AngularBox := highMidBox B
    let pPt : AngularPoint := fun j => (pI j : ℝ) / (grid : ℝ)
    let hI : Fin 4 → DInterval := fun j => absI (sub (B j) (pB j))
    let hR : Fin 4 → ℝ := fun j => ((hI j).hi : ℝ) / (grid : ℝ)
    let δ : Fin 4 → ℝ := fun j => x j - pPt j
    have hp_in : inBox pB pPt := fun j => contains_singleton (pI j)
    have hp_range (j : Fin 4) : 0 ≤ pPt j ∧ pPt j ≤ (if j.val < 2 then (1/2 : ℝ) else 1) := by
      have hle : (B j).lo ≤ (B j).hi := by exact_mod_cast ((hx j).1.trans (hx j).2)
      have hm1 : (B j).lo ≤ pI j := by change _ ≤ ((B j).lo + (B j).hi)/2; omega
      have hm2 : pI j ≤ (B j).hi := by change ((B j).lo + (B j).hi)/2 ≤ _; omega
      have hbL : 0 ≤ (B j).lo := by fin_cases j <;> assumption
      have hbH : (B j).hi ≤ if j.val < 2 then grid / 2 else grid := by fin_cases j <;> assumption
      have hp0' : (0 : ℝ) ≤ (pI j : ℝ) := by exact_mod_cast (hbL.trans hm1)
      have hpH' : (pI j : ℝ) ≤ ((if j.val < 2 then grid / 2 else grid : Int) : ℝ) := by exact_mod_cast (hm2.trans hbH)
      refine ⟨div_nonneg hp0' cast_grid_pos.le, ?_⟩
      rw [div_le_iff₀ cast_grid_pos]
      split_ifs at hpH' ⊢
      · have hg2 : (grid / 2 : Int) = 549755813888 := by norm_num [grid]
        rw [hg2] at hpH'; rw [hgridR]; norm_num at hpH' ⊢; linarith
      · rw [hgridR] at hpH' ⊢; linarith
    have hpu0 : boxInUnit pPt := fun j => ⟨(hp_range j).1, (hp_range j).2.trans (by split_ifs <;> norm_num)⟩
    have hpa : pPt 0 ≤ 1/2 := by simpa using (hp_range 0).2
    have hpb : pPt 1 ≤ 1/2 := by simpa using (hp_range 1).2
    have hδ (j : Fin 4) : |δ j| ≤ hR j := by
      have hc := contains_absI (contains_sub (hx j) (hp_in j))
      have : (grid : ℝ) * |δ j| ≤ ((hI j).hi : ℝ) := hc.2
      exact (le_div_iff₀ cast_grid_pos).mpr (by rwa [mul_comm])
    let cV := highSideTerms (Real.pi * pPt 0) (Real.pi * pPt 1) (Real.pi * pPt 2) (Real.pi * pPt 3)
    let vV := highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)
    let G : Fin 4 → Fin 4 → ℝ := fun i j =>
      Real.pi * highRawG (Real.pi * pPt 0) (Real.pi * pPt 1) (Real.pi * pPt 2) (Real.pi * pPt 3) i j
    let dR : Fin 4 → ℝ := ![2 * hR 0, 2 * hR 1, hR 0 + hR 2, hR 0 + hR 1 + hR 3]
    let R : Fin 4 → ℝ := fun i => (Real.pi * dR i)^2 / 2
    have hR_bound (i : Fin 4) : |vV i - cV i - ∑ j : Fin 4, G i j * δ j| ≤ R i := by
      have hlin := highSide_linear (Real.pi * pPt 0) (Real.pi * pPt 1) (Real.pi * pPt 2) (Real.pi * pPt 3)
        (Real.pi * δ 0) (Real.pi * δ 1) (Real.pi * δ 2) (Real.pi * δ 3) i
      have hv_eq : highSideTerms (Real.pi * pPt 0 + Real.pi * δ 0) (Real.pi * pPt 1 + Real.pi * δ 1)
          (Real.pi * pPt 2 + Real.pi * δ 2) (Real.pi * pPt 3 + Real.pi * δ 3) i = vV i := by
        have h0 : Real.pi * pPt 0 + Real.pi * δ 0 = Real.pi * x 0 := by unfold δ; ring
        have h1 : Real.pi * pPt 1 + Real.pi * δ 1 = Real.pi * x 1 := by unfold δ; ring
        have h2 : Real.pi * pPt 2 + Real.pi * δ 2 = Real.pi * x 2 := by unfold δ; ring
        have h3 : Real.pi * pPt 3 + Real.pi * δ 3 = Real.pi * x 3 := by unfold δ; ring
        rw [h0, h1, h2, h3]
      have hg_eq : highSideLinear (Real.pi * pPt 0) (Real.pi * pPt 1) (Real.pi * pPt 2) (Real.pi * pPt 3)
          (Real.pi * δ 0) (Real.pi * δ 1) (Real.pi * δ 2) (Real.pi * δ 3) i = ∑ j : Fin 4, G i j * δ j := by
        fin_cases i <;> simp [highSideLinear, G, highRawG, Fin.sum_univ_four] <;> ring
      rw [hv_eq, hg_eq] at hlin
      refine hlin.trans ?_
      have hr_le : highSideRadius (Real.pi * δ 0) (Real.pi * δ 1) (Real.pi * δ 2) (Real.pi * δ 3) i ≤
          Real.pi * dR i := by
        have hpi := Real.pi_pos.le
        have h0 : |Real.pi * δ 0| ≤ Real.pi * hR 0 := by
          rw [abs_mul, abs_of_pos Real.pi_pos]; exact mul_le_mul_of_nonneg_left (hδ 0) hpi
        have h1 : |Real.pi * δ 1| ≤ Real.pi * hR 1 := by
          rw [abs_mul, abs_of_pos Real.pi_pos]; exact mul_le_mul_of_nonneg_left (hδ 1) hpi
        have h2 : |Real.pi * δ 2| ≤ Real.pi * hR 2 := by
          rw [abs_mul, abs_of_pos Real.pi_pos]; exact mul_le_mul_of_nonneg_left (hδ 2) hpi
        have h3 : |Real.pi * δ 3| ≤ Real.pi * hR 3 := by
          rw [abs_mul, abs_of_pos Real.pi_pos]; exact mul_le_mul_of_nonneg_left (hδ 3) hpi
        fin_cases i
        · change 2 * |Real.pi * δ 0| ≤ Real.pi * (2 * hR 0); linarith
        · change 2 * |Real.pi * δ 1| ≤ Real.pi * (2 * hR 1); linarith
        · change |Real.pi * δ 0| + |Real.pi * δ 2| ≤ Real.pi * (hR 0 + hR 2); linarith
        · change |Real.pi * δ 0| + |Real.pi * δ 1| + |Real.pi * δ 3| ≤ Real.pi * (hR 0 + hR 1 + hR 3); linarith
      have hr_nn : 0 ≤ highSideRadius (Real.pi * δ 0) (Real.pi * δ 1) (Real.pi * δ 2) (Real.pi * δ 3) i := by
        fin_cases i <;> simp [highSideRadius] <;> positivity
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hr_nn hr_le 2) (by norm_num)
    have hlow := centered_side_lower n hn lam (pPt 2) (pPt 3) vV cV δ hR R G
      (fun i => (hdom i).1)
      (fun i => (highSideTerms_abs_le_one _ _ _ _ i).1)
      hδ hR_bound
    have hx_eq : pPt 2 + pPt 3 - 1 + δ 2 + δ 3 = x 2 + x 3 - 1 := by unfold δ; ring
    rw [hx_eq] at hlow
    have h_hi (j : Fin 4) : Contains (hI j) (hR j) := by
      have hge : (hI j).lo ≤ (hI j).hi := by
        have := contains_absI (contains_sub (hx j) (hp_in j))
        exact_mod_cast (this.1.trans this.2)
      change ((hI j).lo : ℝ) ≤ (grid : ℝ) * (((hI j).hi : ℝ) / (grid : ℝ)) ∧
        (grid : ℝ) * (((hI j).hi : ℝ) / (grid : ℝ)) ≤ ((hI j).hi : ℝ)
      rw [mul_div_cancel₀ _ cast_grid_pos.ne']
      exact ⟨by exact_mod_cast hge, le_rfl⟩
    have hcI (i : Fin 4) := highGeo4I_sound hp_in hpu0 hpa hpb i
    have hcgI (i j : Fin 4) := highGeo4GradI_sound hp_in hpu0 hpa hpb i j
    let dI : Fin 4 → DInterval := ![timesInt (hI 0) 2, timesInt (hI 1) 2,
        add (hI 0) (hI 2), add (add (hI 0) (hI 1)) (hI 3)]
    have hdI (i : Fin 4) : Contains (dI i) (dR i) := by
      fin_cases i
      · change Contains (timesInt (hI 0) 2) (2 * hR 0)
        simpa only [Int.cast_ofNat, mul_comm] using contains_timesInt (h_hi 0) 2
      · change Contains (timesInt (hI 1) 2) (2 * hR 1)
        simpa only [Int.cast_ofNat, mul_comm] using contains_timesInt (h_hi 1) 2
      · exact contains_add (h_hi 0) (h_hi 2)
      · exact contains_add (contains_add (h_hi 0) (h_hi 1)) (h_hi 3)
    let msI : Fin 4 → DInterval := ![highSlopeI n (highGeo4I pB 0),
        mul (ofRat 1 2) (highSlopeI n (highGeo4I pB 1)),
        mul (ofRat 2 1) (highSlopeI n (highGeo4I pB 2)),
        mul (ofRat 2 1) (highSlopeI n (highGeo4I pB 3))]
    have hmsI (i : Fin 4) : Contains (msI i) (highWeight i * highSlope n (cV i)) := by
      have hs := fun k => highSlopeI_sound n (hcI k) (highSideTerms_abs_le_one _ _ _ _ k)
      fin_cases i
      · change Contains (highSlopeI n (highGeo4I pB 0)) (1 * highSlope n (cV 0))
        rw [one_mul]; exact hs 0
      · change Contains (mul (ofRat 1 2) (highSlopeI n (highGeo4I pB 1))) ((1 / 2 : ℝ) * highSlope n (cV 1))
        simpa only [Int.cast_one, Int.cast_ofNat] using contains_mul (contains_ofRat 1 2 (by decide)) (hs 1)
      · change Contains (mul (ofRat 2 1) (highSlopeI n (highGeo4I pB 2))) (2 * highSlope n (cV 2))
        simpa only [Int.cast_ofNat, Int.cast_one, div_one] using contains_mul (contains_ofRat 2 1 (by decide)) (hs 2)
      · change Contains (mul (ofRat 2 1) (highSlopeI n (highGeo4I pB 3))) (2 * highSlope n (cV 3))
        simpa only [Int.cast_ofNat, Int.cast_one, div_one] using contains_mul (contains_ofRat 2 1 (by decide)) (hs 3)
    have hf0 := contains_mul hlam (contains_sub (contains_add (hp_in 2) (hp_in 3)) contains_one)
    have hf1 := contains_add hf0 (highPowI_sound n (hcI 0) (highSideTerms_abs_le_one _ _ _ _ 0))
    have hf2 := contains_add hf1 (contains_mul (contains_ofRat 1 2 (by decide))
      (highPowI_sound n (hcI 1) (highSideTerms_abs_le_one _ _ _ _ 1)))
    have hf3 := contains_add hf2 (contains_mul (contains_ofRat 2 1 (by decide))
      (highPowI_sound n (hcI 2) (highSideTerms_abs_le_one _ _ _ _ 2)))
    have hf4 := contains_add hf3 (contains_mul (contains_ofRat 2 1 (by decide))
      (highPowI_sound n (hcI 3) (highSideTerms_abs_le_one _ _ _ _ 3)))
    have hrTermI (i : Fin 4) := contains_divInt
      (contains_mul (contains_absI (hmsI i)) (contains_squareI (contains_mul pi_bounds_sound (hdI i)))) (by decide : (0 : Int) < 2)
    have hsumR := contains_sub (contains_sub (contains_sub (contains_sub hf4 (hrTermI 0)) (hrTermI 1)) (hrTermI 2)) (hrTermI 3)
    let gTermI (j : Fin 4) : DInterval :=
      let s := add (add (mul (msI 0) (highGeo4GradI pB 0 j)) (mul (msI 1) (highGeo4GradI pB 1 j)))
                   (add (mul (msI 2) (highGeo4GradI pB 2 j)) (mul (msI 3) (highGeo4GradI pB 3 j)))
      let adj := if j.val < 2 then mul s piBounds else add (mul s piBounds) lamI
      mul (absI adj) (hI j)
    have hgTermI (j : Fin 4) : Contains (gTermI j) (|highCenterSlope n cV G lam j| * hR j) := by
      let sI := add (add (mul (msI 0) (highGeo4GradI pB 0 j)) (mul (msI 1) (highGeo4GradI pB 1 j)))
                    (add (mul (msI 2) (highGeo4GradI pB 2 j)) (mul (msI 3) (highGeo4GradI pB 3 j)))
      have hs := contains_add (contains_add (contains_mul (hmsI 0) (hcgI 0 j)) (contains_mul (hmsI 1) (hcgI 1 j)))
        (contains_add (contains_mul (hmsI 2) (hcgI 2 j)) (contains_mul (hmsI 3) (hcgI 3 j)))
      have hm := contains_mul hs pi_bounds_sound
      have hadj : Contains (if j.val < 2 then mul sI piBounds else add (mul sI piBounds) lamI)
          (highCenterSlope n cV G lam j) := by
        unfold highCenterSlope highAngleWeight
        by_cases hj : j.val < 2
        · simp only [if_pos hj, add_zero]
          have : ((highWeight 0 * highSlope n (cV 0) * highRawG (Real.pi * pPt 0) (Real.pi * pPt 1) (Real.pi * pPt 2) (Real.pi * pPt 3) 0 j +
            highWeight 1 * highSlope n (cV 1) * highRawG (Real.pi * pPt 0) (Real.pi * pPt 1) (Real.pi * pPt 2) (Real.pi * pPt 3) 1 j) +
            (highWeight 2 * highSlope n (cV 2) * highRawG (Real.pi * pPt 0) (Real.pi * pPt 1) (Real.pi * pPt 2) (Real.pi * pPt 3) 2 j +
            highWeight 3 * highSlope n (cV 3) * highRawG (Real.pi * pPt 0) (Real.pi * pPt 1) (Real.pi * pPt 2) (Real.pi * pPt 3) 3 j)) * Real.pi =
            ∑ i : Fin 4, highWeight i * highSlope n (cV i) * G i j := by
            simp only [G, Fin.sum_univ_four]; ring
          rwa [this] at hm
        · simp only [if_neg hj]
          have hadd := contains_add hm hlam
          have : ((highWeight 0 * highSlope n (cV 0) * highRawG (Real.pi * pPt 0) (Real.pi * pPt 1) (Real.pi * pPt 2) (Real.pi * pPt 3) 0 j +
            highWeight 1 * highSlope n (cV 1) * highRawG (Real.pi * pPt 0) (Real.pi * pPt 1) (Real.pi * pPt 2) (Real.pi * pPt 3) 1 j) +
            (highWeight 2 * highSlope n (cV 2) * highRawG (Real.pi * pPt 0) (Real.pi * pPt 1) (Real.pi * pPt 2) (Real.pi * pPt 3) 2 j +
            highWeight 3 * highSlope n (cV 3) * highRawG (Real.pi * pPt 0) (Real.pi * pPt 1) (Real.pi * pPt 2) (Real.pi * pPt 3) 3 j)) * Real.pi + lam =
            (∑ i : Fin 4, highWeight i * highSlope n (cV i) * G i j) + lam := by
            simp only [G, Fin.sum_univ_four]; ring
          rwa [this] at hadd
      exact contains_mul (contains_absI hadj) (h_hi j)
    have hF := contains_sub (contains_sub (contains_sub (contains_sub hsumR (hgTermI 0)) (hgTermI 1)) (hgTermI 2)) (hgTermI 3)
    have hF' : Contains (highCenterInterval n lamI B)
        ((lam * (pPt 2 + pPt 3 - 1) + normalizedEdge (cV 0) ^ n +
            (1 : ℝ) / 2 * normalizedEdge (cV 1) ^ n +
            2 * normalizedEdge (cV 2) ^ n +
            2 * normalizedEdge (cV 3) ^ n) -
            |highWeight 0 * highSlope n (cV 0)| * (Real.pi * dR 0) ^ 2 / 2 -
            |highWeight 1 * highSlope n (cV 1)| * (Real.pi * dR 1) ^ 2 / 2 -
            |highWeight 2 * highSlope n (cV 2)| * (Real.pi * dR 2) ^ 2 / 2 -
            |highWeight 3 * highSlope n (cV 3)| * (Real.pi * dR 3) ^ 2 / 2 -
            |highCenterSlope n cV G lam 0| * hR 0 -
            |highCenterSlope n cV G lam 1| * hR 1 -
            |highCenterSlope n cV G lam 2| * hR 2 -
            |highCenterSlope n cV G lam 3| * hR 3) := by
      unfold highCenterInterval
      simpa only [Int.cast_ofNat, Int.cast_one, div_one] using hF
    have hlt := lt_of_separated hd hF' (of_decide_eq_true hcent)
    have hrewrite :
        ((lam * (pPt 2 + pPt 3 - 1) + normalizedEdge (cV 0) ^ n +
            (1 : ℝ) / 2 * normalizedEdge (cV 1) ^ n +
            2 * normalizedEdge (cV 2) ^ n +
            2 * normalizedEdge (cV 3) ^ n) -
            |highWeight 0 * highSlope n (cV 0)| * (Real.pi * dR 0) ^ 2 / 2 -
            |highWeight 1 * highSlope n (cV 1)| * (Real.pi * dR 1) ^ 2 / 2 -
            |highWeight 2 * highSlope n (cV 2)| * (Real.pi * dR 2) ^ 2 / 2 -
            |highWeight 3 * highSlope n (cV 3)| * (Real.pi * dR 3) ^ 2 / 2 -
            |highCenterSlope n cV G lam 0| * hR 0 -
            |highCenterSlope n cV G lam 1| * hR 1 -
            |highCenterSlope n cV G lam 2| * hR 2 -
            |highCenterSlope n cV G lam 3| * hR 3) =
        sideHighPower n cV + lam * (pPt 2 + pPt 3 - 1) -
          (∑ i : Fin 4, |highWeight i * highSlope n (cV i)| * R i) -
          (∑ j : Fin 4, |highCenterSlope n cV G lam j| * hR j) := by
      simp only [sideHighPower, R, Fin.sum_univ_four]; ring
    linarith [hlow, hlt, hrewrite]

end Sphere.Proofs.M728Work
