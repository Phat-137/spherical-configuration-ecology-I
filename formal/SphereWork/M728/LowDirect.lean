import SphereWork.M728.LowRemainderInterval
import SphereWork.M728.LowRows
import SphereWork.M728.SideInterval

namespace Sphere.Proofs.M728Work

open DInterval

def lambdaNumerator : LowRow → Int :=
  ![13500,19440,26460,34560,43740,54000,65340,77760,91260,105840,
    121500,138240,156060,174960,194940,216000,227833,234721,240810]

def muNumerator : LowRow → Int :=
  ![411,-646,-2191,-4202,-6344,-6812,-6942,-6821,-6526,-6115,-5633,-5114,
    -4584,-4062,-3560,-3088,-2876,-2759,-2635]

def nuNumerator : LowRow → Int :=
  ![1838,2332,2881,3563,4355,4776,5266,5882,6664,7643,8836,10255,11903,
    13782,15890,18220,18690,18228,17688]

def lambdaI (i : LowRow) : DInterval := ofRat (lambdaNumerator i) 10000
def muI (i : LowRow) : DInterval := ofRat (muNumerator i) 10000
def nuI (i : LowRow) : DInterval := ofRat (nuNumerator i) 10000

theorem lambdaI_sound (i : LowRow) : Contains (lambdaI i) (lowLambda i) := by
  have h := contains_ofRat (lambdaNumerator i) 10000 (by decide)
  have e : ((lambdaNumerator i : Int) : ℝ)/10000 = lowLambda i := by
    fin_cases i <;> norm_num [lambdaNumerator,lowLambda]
  simpa only [lambdaI,Int.cast_ofNat,e] using h

theorem muI_sound (i : LowRow) : Contains (muI i) (lowMu i) := by
  have h := contains_ofRat (muNumerator i) 10000 (by decide)
  have e : ((muNumerator i : Int) : ℝ)/10000 = lowMu i := by
    fin_cases i <;> norm_num [muNumerator,lowMu]
  simpa only [muI,Int.cast_ofNat,e] using h

theorem nuI_sound (i : LowRow) : Contains (nuI i) (lowNu i) := by
  have h := contains_ofRat (nuNumerator i) 10000 (by decide)
  have e : ((nuNumerator i : Int) : ℝ)/10000 = lowNu i := by
    fin_cases i <;> norm_num [nuNumerator,lowNu]
  simpa only [nuI,Int.cast_ofNat,e] using h

def edgeCast (i : Fin 6) : Fin 9 := Fin.castLE (by decide : 6 ≤ 9) i

noncomputable def sixWeights (i : Fin 6) : ℝ :=
  if i.val=0 then 1 else if i.val=1 then 1/2 else 2

def sixWeightsI (i : Fin 6) : DInterval :=
  if i.val=0 then intervalOne else if i.val=1 then ofRat 1 2 else ofRat 2 1

theorem weights_sound (i : Fin 6) : Contains (sixWeightsI i) (sixWeights i) := by
  unfold sixWeightsI sixWeights
  split_ifs
  · exact contains_one
  · exact contains_ofRat 1 2 (by decide)
  · simpa only [Int.cast_ofNat,Int.cast_one,div_one] using contains_ofRat 2 1 (by decide)

theorem weights_nonneg (i : Fin 6) : 0 ≤ sixWeights i := by
  unfold sixWeights
  split_ifs <;> norm_num

def lowCap : DInterval := ofRat 121 200

def lowDotBox (C S : DInterval → DInterval) (B : AngularBox) (k : Fin 6) : DInterval :=
  clip (sideEval C S B (edgeCast k)) lowCapExtended
where
  lowCapExtended : DInterval := ⟨-grid,lowCap.hi⟩

theorem low_dot_box_sound (C S : DInterval → DInterval)
    (hc : ∀ {A t}, Contains A t → Contains (C A) (angularCos t))
    (hs : ∀ {A t}, Contains A t → Contains (S A) (angularSin t))
    {B : AngularBox} {x : AngularPoint} (hx : inBox B x) (k : Fin 6)
    (hm : -1 ≤ sideAux x (edgeCast k) ∧ sideAux x (edgeCast k) ≤ 121/200) :
    Contains (lowDotBox C S B k) (sideAux x (edgeCast k)) := by
  apply contains_clip (sideEval_sound C S hc hs hx _)
  have hu := contains_ofRat 121 200 (by decide)
  have ht := mul_le_mul_of_nonneg_left hm.2 cast_grid_pos.le
  have hl := (contains_unitI ⟨hm.1,hm.2.trans (by norm_num)⟩).1
  exact ⟨hl,ht.trans hu.2⟩

noncomputable def lowBase (i : LowRow) (x : AngularPoint) : ℝ :=
  lowLambda i*(x 2+x 3-1) - lowNu i*(sideAux x 0+(1/2)*sideAux x 1-1/6) +
    lowMu i*sideAux x 6+(lowMu i+lowMu i)*sideAux x 7+lowMu i*sideAux x 8

def lowBaseI (i : LowRow) (C S : DInterval → DInterval) (B : AngularBox) : DInterval :=
  let V := sideEval C S B
  let h₀ := mul (lambdaI i) (sub (add (B 2) (B 3)) intervalOne)
  let h₁ := sub h₀ (mul (nuI i) (sub (add (V 0) (mul (ofRat 1 2) (V 1))) (ofRat 1 6)))
  let h₂ := add h₁ (mul (muI i) (V 6))
  let h₃ := add h₂ (mul (add (muI i) (muI i)) (V 7))
  add h₃ (mul (muI i) (V 8))

theorem lowBase_sound (i : LowRow) (C S : DInterval → DInterval)
    (hc : ∀ {A t}, Contains A t → Contains (C A) (angularCos t))
    (hs : ∀ {A t}, Contains A t → Contains (S A) (angularSin t))
    {B : AngularBox} {x : AngularPoint} (hx : inBox B x) :
    Contains (lowBaseI i C S B) (lowBase i x) := by
  have hV := sideEval_sound C S hc hs hx
  have h₀ := contains_mul (lambdaI_sound i) (contains_sub (contains_add (hx 2) (hx 3)) contains_one)
  have h₁ := contains_sub h₀ (contains_mul (nuI_sound i)
    (contains_sub (contains_add (hV 0) (contains_mul (contains_ofRat 1 2 (by decide)) (hV 1)))
      (contains_ofRat 1 6 (by decide))))
  have h₂ := contains_add h₁ (contains_mul (muI_sound i) (hV 6))
  have h₃ := contains_add h₂ (contains_mul (contains_add (muI_sound i) (muI_sound i)) (hV 7))
  exact contains_add h₃ (contains_mul (muI_sound i) (hV 8))

noncomputable def lowTerm (i : LowRow) (x : AngularPoint) (k : Nat) : ℝ :=
  if h : k<6 then sixWeights ⟨k,h⟩ * residue i (sideAux x (edgeCast ⟨k,h⟩)) else 0

def lowTermI (i : LowRow) (C S sq : DInterval → DInterval)
    (B : AngularBox) (k : Nat) : DInterval :=
  if h : k<6 then
    mul (sixWeightsI ⟨k,h⟩) (remainderQ40 sq i (lowDotBox C S B ⟨k,h⟩))
  else intervalZero

def lowDomain (x : AngularPoint) : Prop :=
  ∀ j : Fin 6, -1 ≤ sideAux x (edgeCast j) ∧ sideAux x (edgeCast j) ≤ 121/200

theorem lowTerm_sound (i : LowRow) (C S sq : DInterval → DInterval)
    (hc : ∀ {A t}, Contains A t → Contains (C A) (angularCos t))
    (hs : ∀ {A t}, Contains A t → Contains (S A) (angularSin t))
    (hq : ∀ {A t}, Contains A t → Contains (sq A) (t^2))
    {B : AngularBox} {x : AngularPoint} (hx : inBox B x) (hd : lowDomain x) (k : Nat) :
    Contains (lowTermI i C S sq B k) (lowTerm i x k) := by
  unfold lowTermI lowTerm
  split_ifs with hk
  · have hb := low_dot_box_sound C S hc hs hx ⟨k,hk⟩ (hd ⟨k,hk⟩)
    exact contains_mul (weights_sound ⟨k,hk⟩) (remainderQ40_sound sq hq i hb
      ⟨(hd ⟨k,hk⟩).1,(hd ⟨k,hk⟩).2.trans (by norm_num)⟩)
  · exact contains_zero

theorem lowTerm_nonneg (i : LowRow) (x : AngularPoint) (k : Nat) (hd : lowDomain x) :
    0 ≤ lowTerm i x k := by
  unfold lowTerm
  split_ifs with hk
  · exact mul_nonneg (weights_nonneg ⟨k,hk⟩) (residue_nonneg i (hd ⟨k,hk⟩).1)
  · exact le_rfl

/-- Prefix accumulation starts from the actual affine moment term, matching the
    early-positive exit in the author's direct interval branch. -/
def prefixInterval (A : DInterval) (f : Nat → DInterval) : Nat → DInterval
  | 0 => A
  | k+1 => add (prefixInterval A f k) (f k)

noncomputable def prefixScalar (a : ℝ) (f : Nat → ℝ) : Nat → ℝ
  | 0 => a
  | k+1 => prefixScalar a f k + f k

theorem prefix_sound {A : DInterval} {a : ℝ} {f : Nat → ℝ} {F : Nat → DInterval}
    (ha : Contains A a) (hf : ∀ k, Contains (F k) (f k)) (k : Nat) :
    Contains (prefixInterval A F k) (prefixScalar a f k) := by
  induction k with
  | zero => exact ha
  | succ k ih => exact contains_add ih (hf k)

theorem prefix_mono {a : ℝ} {f : Nat → ℝ} (h : ∀ k, 0 ≤ f k) :
    Monotone (prefixScalar a f) := by
  apply monotone_nat_of_le_succ
  intro k
  exact le_add_of_nonneg_right (h k)

def directLowCheck (i : LowRow) (C S sq : DInterval → DInterval)
    (B : AngularBox) (target : DInterval) : Bool :=
  (List.range 7).any (fun k => decide
    (target.hi < (prefixInterval (lowBaseI i C S B) (lowTermI i C S sq B) k).lo))

theorem directLowCheck_sound (i : LowRow) (C S sq : DInterval → DInterval)
    (hc : ∀ {A t}, Contains A t → Contains (C A) (angularCos t))
    (hs : ∀ {A t}, Contains A t → Contains (S A) (angularSin t))
    (hq : ∀ {A t}, Contains A t → Contains (sq A) (t^2))
    {B : AngularBox} {x : AngularPoint} (hx : inBox B x) (hd : lowDomain x)
    {target : DInterval} {d : ℝ} (ht : Contains target d)
    (h : directLowCheck i C S sq B target = true) :
    d < prefixScalar (lowBase i x) (lowTerm i x) 6 := by
  obtain ⟨p,hp,hpass⟩ := List.any_eq_true.mp h
  have hhit := prefix_sound (lowBase_sound i C S hc hs hx)
    (fun k => lowTerm_sound i C S sq hc hs hq hx hd k) p
  have hh := lt_of_separated ht hhit (of_decide_eq_true hpass)
  exact hh.trans_le ((prefix_mono (fun k => lowTerm_nonneg i x k hd))
    (Nat.lt_succ_iff.mp (List.mem_range.mp hp)))


def lowCutCheck (C S : DInterval → DInterval) (B : AngularBox) : Bool :=
  (List.ofFn (fun j : Fin 6 => j)).any (fun j =>
    decide (lowCap.hi < (sideEval C S B (edgeCast j)).lo))

theorem lowCutCheck_impossible (C S : DInterval → DInterval)
    (hc : ∀ {A t}, Contains A t → Contains (C A) (angularCos t))
    (hs : ∀ {A t}, Contains A t → Contains (S A) (angularSin t))
    {B : AngularBox} {x : AngularPoint} (hx : inBox B x) (hd : lowDomain x)
    (h : lowCutCheck C S B = true) : False := by
  obtain ⟨j,_,hcut⟩ := List.any_eq_true.mp h
  have he := lt_of_separated (contains_ofRat 121 200 (by decide))
    (sideEval_sound C S hc hs hx (edgeCast j)) (of_decide_eq_true hcut)
  exact (not_lt_of_ge (hd j).2) he

end Sphere.Proofs.M728Work
