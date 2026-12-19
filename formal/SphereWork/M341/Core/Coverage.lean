-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/Coverage.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import SphereWork.M341.Core.Cert

/-!
# M341: box coverage and certificate soundness

Geometric interface for the far-segment M341 certificate:
* the 13 coordinates `(d, g₁, f₁, W₁, b₁, c₁, a₁, g₂, f₂, W₂, b₂, c₂, a₂)`;
* the 20 closed root boxes `[n/100,(n+1)/100]`, `n = 5..24`, with integer
  endpoints `D0*n/100` (floor) and `(D0*(n+1)+99)/100` (ceil), `D0 = 2^26`;
* real membership `CertRealInside B y` (scaled by `D0`);
* closed-box split coverage for `Cert.setCoordL/R`;
* structural soundness of a finite split-only certificate tree.
-/

namespace Sphere.Work.M341.Far.Cover

open Sphere.Work.M341.Far.Cert

/-! ## Coordinates and real membership -/

def certCoord (B : Box) : Fin 13 → I
  | 0 => B.d
  | 1 => B.x.g
  | 2 => B.x.f
  | 3 => B.x.W
  | 4 => B.x.b
  | 5 => B.x.c
  | 6 => B.x.a
  | 7 => B.y.g
  | 8 => B.y.f
  | 9 => B.y.W
  | 10 => B.y.b
  | 11 => B.y.c
  | 12 => B.y.a

/-- Real membership of a 13-vector in a computational box, with all endpoints
scaled by `D0 = 2^26`. -/
def CertRealInside (B : Box) (y : Fin 13 → ℝ) : Prop :=
  ∀ i : Fin 13, ((certCoord B i).l : ℝ) ≤ (D0 : ℝ) * y i ∧
    (D0 : ℝ) * y i ≤ ((certCoord B i).r : ℝ)

/-- The shared initial crude bounds on the twelve non-deficit coordinates. -/
def crudeI : Fin 13 → I
  | 0 => ⟨0, 0⟩
  | 1 => ⟨0, D0 / 2⟩
  | 2 => ⟨0, 3 * D0 / 4⟩
  | 3 => ⟨0, 3 * D0 / 4⟩
  | 4 => ⟨0, D0 / 4⟩
  | 5 => ⟨-3 * D0 / 8, 3 * D0 / 8⟩
  | 6 => ⟨0, 5 * D0 / 8⟩
  | 7 => ⟨0, D0 / 2⟩
  | 8 => ⟨0, 3 * D0 / 4⟩
  | 9 => ⟨0, 3 * D0 / 4⟩
  | 10 => ⟨0, D0 / 4⟩
  | 11 => ⟨-3 * D0 / 8, 3 * D0 / 8⟩
  | 12 => ⟨0, 5 * D0 / 8⟩

/-- Crude real bounds on coordinates `1..12` (coordinate `0` is covered by the
root interval). -/
def CrudeBounds (y : Fin 13 → ℝ) : Prop :=
  ∀ i : Fin 13, i ≠ 0 →
    ((crudeI i).l : ℝ) ≤ (D0 : ℝ) * y i ∧ (D0 : ℝ) * y i ≤ ((crudeI i).r : ℝ)

lemma rootBox_coord (n : Int) (i : Fin 13) :
    certCoord (rootBox n) i =
      if i = 0 then ⟨D0 * n / 100, (D0 * (n + 1) + 99) / 100⟩ else crudeI i := by
  fin_cases i <;> simp [certCoord, crudeI, rootBox, mkLay, zeroLay]

theorem realInside_rootBox_iff (n : Int) (y : Fin 13 → ℝ) :
    CertRealInside (rootBox n) y ↔
      ((D0 * n / 100 : Int) : ℝ) ≤ (D0 : ℝ) * y 0 ∧
        (D0 : ℝ) * y 0 ≤ (((D0 * (n + 1) + 99) / 100 : Int) : ℝ) ∧
        CrudeBounds y := by
  unfold CertRealInside CrudeBounds
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have := h 0
      simpa [rootBox_coord] using this.1
    · have := h 0
      simpa [rootBox_coord] using this.2
    · intro i hi
      have := h i
      simpa [rootBox_coord, hi] using this
  · rintro ⟨h0l, h0r, hc⟩ i
    by_cases hi : i = 0
    · subst hi
      simpa [rootBox_coord] using ⟨h0l, h0r⟩
    · simpa [rootBox_coord, hi] using hc i hi

/-! ## The twenty closed root intervals -/

/-- Every real `d ∈ [1/20, 1/4]` lies in one of the twenty closed fixed-point
root intervals `n = 5,...,24` of `cover.cpp` (integer floor/ceil endpoints). -/
theorem root_cover20_fixed (d : ℝ) (hlo : 1 / 20 ≤ d) (hhi : d ≤ 1 / 4) :
    ∃ n : Int, 5 ≤ n ∧ n ≤ 24 ∧
      ((D0 * n / 100 : Int) : ℝ) ≤ (D0 : ℝ) * d ∧
        (D0 : ℝ) * d ≤ (((D0 * (n + 1) + 99) / 100 : Int) : ℝ) := by
  by_cases h6 : d ≤ 6 / 100
  · refine ⟨5, by norm_num, by norm_num, ?_, ?_⟩
    · norm_num [D0]; linarith
    · norm_num [D0]; linarith
  · push Not at h6
    by_cases h7 : d ≤ 7 / 100
    · refine ⟨6, by norm_num, by norm_num, ?_, ?_⟩
      · norm_num [D0]; linarith
      · norm_num [D0]; linarith
    · push Not at h7
      by_cases h8 : d ≤ 8 / 100
      · refine ⟨7, by norm_num, by norm_num, ?_, ?_⟩
        · norm_num [D0]; linarith
        · norm_num [D0]; linarith
      · push Not at h8
        by_cases h9 : d ≤ 9 / 100
        · refine ⟨8, by norm_num, by norm_num, ?_, ?_⟩
          · norm_num [D0]; linarith
          · norm_num [D0]; linarith
        · push Not at h9
          by_cases h10 : d ≤ 10 / 100
          · refine ⟨9, by norm_num, by norm_num, ?_, ?_⟩
            · norm_num [D0]; linarith
            · norm_num [D0]; linarith
          · push Not at h10
            by_cases h11 : d ≤ 11 / 100
            · refine ⟨10, by norm_num, by norm_num, ?_, ?_⟩
              · norm_num [D0]; linarith
              · norm_num [D0]; linarith
            · push Not at h11
              by_cases h12 : d ≤ 12 / 100
              · refine ⟨11, by norm_num, by norm_num, ?_, ?_⟩
                · norm_num [D0]; linarith
                · norm_num [D0]; linarith
              · push Not at h12
                by_cases h13 : d ≤ 13 / 100
                · refine ⟨12, by norm_num, by norm_num, ?_, ?_⟩
                  · norm_num [D0]; linarith
                  · norm_num [D0]; linarith
                · push Not at h13
                  by_cases h14 : d ≤ 14 / 100
                  · refine ⟨13, by norm_num, by norm_num, ?_, ?_⟩
                    · norm_num [D0]; linarith
                    · norm_num [D0]; linarith
                  · push Not at h14
                    by_cases h15 : d ≤ 15 / 100
                    · refine ⟨14, by norm_num, by norm_num, ?_, ?_⟩
                      · norm_num [D0]; linarith
                      · norm_num [D0]; linarith
                    · push Not at h15
                      by_cases h16 : d ≤ 16 / 100
                      · refine ⟨15, by norm_num, by norm_num, ?_, ?_⟩
                        · norm_num [D0]; linarith
                        · norm_num [D0]; linarith
                      · push Not at h16
                        by_cases h17 : d ≤ 17 / 100
                        · refine ⟨16, by norm_num, by norm_num, ?_, ?_⟩
                          · norm_num [D0]; linarith
                          · norm_num [D0]; linarith
                        · push Not at h17
                          by_cases h18 : d ≤ 18 / 100
                          · refine ⟨17, by norm_num, by norm_num, ?_, ?_⟩
                            · norm_num [D0]; linarith
                            · norm_num [D0]; linarith
                          · push Not at h18
                            by_cases h19 : d ≤ 19 / 100
                            · refine ⟨18, by norm_num, by norm_num, ?_, ?_⟩
                              · norm_num [D0]; linarith
                              · norm_num [D0]; linarith
                            · push Not at h19
                              by_cases h20 : d ≤ 20 / 100
                              · refine ⟨19, by norm_num, by norm_num, ?_, ?_⟩
                                · norm_num [D0]; linarith
                                · norm_num [D0]; linarith
                              · push Not at h20
                                by_cases h21 : d ≤ 21 / 100
                                · refine ⟨20, by norm_num, by norm_num, ?_, ?_⟩
                                  · norm_num [D0]; linarith
                                  · norm_num [D0]; linarith
                                · push Not at h21
                                  by_cases h22 : d ≤ 22 / 100
                                  · refine ⟨21, by norm_num, by norm_num, ?_, ?_⟩
                                    · norm_num [D0]; linarith
                                    · norm_num [D0]; linarith
                                  · push Not at h22
                                    by_cases h23 : d ≤ 23 / 100
                                    · refine ⟨22, by norm_num, by norm_num, ?_, ?_⟩
                                      · norm_num [D0]; linarith
                                      · norm_num [D0]; linarith
                                    · push Not at h23
                                      by_cases h24 : d ≤ 24 / 100
                                      · refine ⟨23, by norm_num, by norm_num, ?_, ?_⟩
                                        · norm_num [D0]; linarith
                                        · norm_num [D0]; linarith
                                      · push Not at h24
                                        refine ⟨24, by norm_num, by norm_num, ?_, ?_⟩
                                        · norm_num [D0]; linarith
                                        · norm_num [D0]; linarith
/-- Unscaled form: the twenty closed intervals `[n/100,(n+1)/100]`,
`n = 5..24`, cover `[1/20,1/4]`. -/
theorem root_cover20 (d : ℝ) (hlo : 1 / 20 ≤ d) (hhi : d ≤ 1 / 4) :
    ∃ n : Int, 5 ≤ n ∧ n ≤ 24 ∧
      (n : ℝ) / 100 ≤ d ∧ d ≤ ((n + 1 : Int) : ℝ) / 100 := by
  by_cases h6 : d ≤ 6 / 100
  · refine ⟨5, by norm_num, by norm_num, ?_, ?_⟩
    · norm_num; linarith
    · norm_num; linarith
  · push Not at h6
    by_cases h7 : d ≤ 7 / 100
    · refine ⟨6, by norm_num, by norm_num, ?_, ?_⟩
      · norm_num; linarith
      · norm_num; linarith
    · push Not at h7
      by_cases h8 : d ≤ 8 / 100
      · refine ⟨7, by norm_num, by norm_num, ?_, ?_⟩
        · norm_num; linarith
        · norm_num; linarith
      · push Not at h8
        by_cases h9 : d ≤ 9 / 100
        · refine ⟨8, by norm_num, by norm_num, ?_, ?_⟩
          · norm_num; linarith
          · norm_num; linarith
        · push Not at h9
          by_cases h10 : d ≤ 10 / 100
          · refine ⟨9, by norm_num, by norm_num, ?_, ?_⟩
            · norm_num; linarith
            · norm_num; linarith
          · push Not at h10
            by_cases h11 : d ≤ 11 / 100
            · refine ⟨10, by norm_num, by norm_num, ?_, ?_⟩
              · norm_num; linarith
              · norm_num; linarith
            · push Not at h11
              by_cases h12 : d ≤ 12 / 100
              · refine ⟨11, by norm_num, by norm_num, ?_, ?_⟩
                · norm_num; linarith
                · norm_num; linarith
              · push Not at h12
                by_cases h13 : d ≤ 13 / 100
                · refine ⟨12, by norm_num, by norm_num, ?_, ?_⟩
                  · norm_num; linarith
                  · norm_num; linarith
                · push Not at h13
                  by_cases h14 : d ≤ 14 / 100
                  · refine ⟨13, by norm_num, by norm_num, ?_, ?_⟩
                    · norm_num; linarith
                    · norm_num; linarith
                  · push Not at h14
                    by_cases h15 : d ≤ 15 / 100
                    · refine ⟨14, by norm_num, by norm_num, ?_, ?_⟩
                      · norm_num; linarith
                      · norm_num; linarith
                    · push Not at h15
                      by_cases h16 : d ≤ 16 / 100
                      · refine ⟨15, by norm_num, by norm_num, ?_, ?_⟩
                        · norm_num; linarith
                        · norm_num; linarith
                      · push Not at h16
                        by_cases h17 : d ≤ 17 / 100
                        · refine ⟨16, by norm_num, by norm_num, ?_, ?_⟩
                          · norm_num; linarith
                          · norm_num; linarith
                        · push Not at h17
                          by_cases h18 : d ≤ 18 / 100
                          · refine ⟨17, by norm_num, by norm_num, ?_, ?_⟩
                            · norm_num; linarith
                            · norm_num; linarith
                          · push Not at h18
                            by_cases h19 : d ≤ 19 / 100
                            · refine ⟨18, by norm_num, by norm_num, ?_, ?_⟩
                              · norm_num; linarith
                              · norm_num; linarith
                            · push Not at h19
                              by_cases h20 : d ≤ 20 / 100
                              · refine ⟨19, by norm_num, by norm_num, ?_, ?_⟩
                                · norm_num; linarith
                                · norm_num; linarith
                              · push Not at h20
                                by_cases h21 : d ≤ 21 / 100
                                · refine ⟨20, by norm_num, by norm_num, ?_, ?_⟩
                                  · norm_num; linarith
                                  · norm_num; linarith
                                · push Not at h21
                                  by_cases h22 : d ≤ 22 / 100
                                  · refine ⟨21, by norm_num, by norm_num, ?_, ?_⟩
                                    · norm_num; linarith
                                    · norm_num; linarith
                                  · push Not at h22
                                    by_cases h23 : d ≤ 23 / 100
                                    · refine ⟨22, by norm_num, by norm_num, ?_, ?_⟩
                                      · norm_num; linarith
                                      · norm_num; linarith
                                    · push Not at h23
                                      by_cases h24 : d ≤ 24 / 100
                                      · refine ⟨23, by norm_num, by norm_num, ?_, ?_⟩
                                        · norm_num; linarith
                                        · norm_num; linarith
                                      · push Not at h24
                                        refine ⟨24, by norm_num, by norm_num, ?_, ?_⟩
                                        · norm_num; linarith
                                        · norm_num; linarith
/-- Any real 13-vector with deficit in `[1/20,1/4]` and crude bounds lies in
one of the twenty root boxes. -/
theorem mem_some_rootBox (y : Fin 13 → ℝ) (hd0 : 1 / 20 ≤ y 0) (hd1 : y 0 ≤ 1 / 4)
    (hcrude : CrudeBounds y) :
    ∃ n : Int, 5 ≤ n ∧ n ≤ 24 ∧ CertRealInside (rootBox n) y := by
  obtain ⟨n, h1, h2, hl, hr⟩ := root_cover20_fixed (y 0) hd0 hd1
  exact ⟨n, h1, h2, (realInside_rootBox_iff n y).mpr ⟨hl, hr, hcrude⟩⟩

/-! ## Closed split coverage for the computational box -/

/-- Index (in the 13-coordinate geometry vector) of the `k`-th split candidate
`p[]` of `cover.cpp`; candidates are the 11 entries
`d, g₁, W₁, b₁, c₁, a₁, g₂, W₂, b₂, c₂, a₂` (the two `f` coordinates are not
split). -/
def coordIdx (k : Nat) : Fin 13 :=
  match k with
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6
  | 6 => 7 | 7 => 9 | 8 => 10 | 9 => 11 | _ => 12

lemma certCoord_setCoordL (B : Box) (k : Nat) (hk : k < 11) (m : Int) (i : Fin 13) :
    certCoord (setCoordL B k m) i =
      if i = coordIdx k then ⟨(certCoord B i).1, m⟩ else certCoord B i := by
  interval_cases k <;> (fin_cases i <;> simp [certCoord, coordIdx, setCoordL])

lemma certCoord_setCoordR (B : Box) (k : Nat) (hk : k < 11) (m : Int) (i : Fin 13) :
    certCoord (setCoordR B k m) i =
      if i = coordIdx k then ⟨m, (certCoord B i).2⟩ else certCoord B i := by
  interval_cases k <;> (fin_cases i <;> simp [certCoord, coordIdx, setCoordR])

/-- A closed box is covered by its two closed children after a split in any
candidate coordinate `k < 11` at any integer cut `m` (no interior hypothesis
needed; if the cut is outside the interval one child contains the parent). -/
theorem realInside_split_cover {B : Box} {y : Fin 13 → ℝ}
    {k : Nat} (hk : k < 11) (m : Int)
    (hy : CertRealInside B y) :
    CertRealInside (setCoordL B k m) y ∨ CertRealInside (setCoordR B k m) y := by
  rcases le_total ((D0 : ℝ) * y (coordIdx k)) (m : ℝ) with h | h
  · left
    intro i
    by_cases hi : i = coordIdx k
    · have hbi := hy i
      rw [certCoord_setCoordL B k hk m i]
      simp only [if_pos hi]
      exact ⟨hbi.1, by simpa [hi] using h⟩
    · rw [certCoord_setCoordL B k hk m i]
      simp only [if_neg hi]
      exact hy i
  · right
    intro i
    by_cases hi : i = coordIdx k
    · have hbi := hy i
      rw [certCoord_setCoordR B k hk m i]
      simp only [if_pos hi]
      exact ⟨by simpa [hi] using h, hbi.2⟩
    · rw [certCoord_setCoordR B k hk m i]
      simp only [if_neg hi]
      exact hy i

/-! ## Certificate-tree soundness -/

/-- Semantic soundness of `chkOpt` on rejected boxes is the single mathematical
obligation of the checker stages. -/
def ChkSound (feasible : (Fin 13 → ℝ) → Prop) : Prop :=
  ∀ (B : Box) (t : Nat) (y : Fin 13 → ℝ),
    (chkOpt B t false).isNone = true → feasible y → CertRealInside B y → False

/-- Validity of a split-only certificate tree: every split coordinate is one
of the 11 candidate coordinates `k < 11`. -/
def CTreeValid : CTree → Prop
  | .leaf _ => True
  | .node k _ l r => k < 11 ∧ CTreeValid l ∧ CTreeValid r

/-- A split-only certificate tree valid for `chkOpt` excludes every feasible
real point of its root box, assuming `ChkSound`. -/
theorem checkTree_sound (feasible : (Fin 13 → ℝ) → Prop) (hchk : ChkSound feasible) :
    ∀ (T : CTree), CTreeValid T → ∀ (B : Box) (y : Fin 13 → ℝ),
      feasible y → CertRealInside B y → Cert.checkTree B T = true → False := by
  intro T
  induction T with
  | leaf t =>
      intro _ B y hfeas hins h
      exact hchk B t y h hfeas hins
  | node k m l r ihl ihr =>
      intro hval B y hfeas hins h
      obtain ⟨hk, hvl, hvr⟩ := hval
      simp only [Cert.checkTree, Bool.and_eq_true] at h
      obtain ⟨hl, hr⟩ := h
      rcases realInside_split_cover (B := B) (y := y) hk m hins with hL | hR
      · exact ihl hvl (setCoordL B k m) y hfeas hL hl
      · exact ihr hvr (setCoordR B k m) y hfeas hR hr

/-- The twenty-root certificate exclusion: if every one of the twenty root
boxes `n = 5..24` has a valid split-only tree whose every leaf is rejected by
`chkOpt`, then no feasible real 13-vector with deficit in `[1/20,1/4]` and
crude initial bounds exists. -/
theorem rootExclusion_of_cert (feasible : (Fin 13 → ℝ) → Prop) (hchk : ChkSound feasible)
    (certs : Fin 20 → CTree) (hvalid : ∀ i : Fin 20, CTreeValid (certs i))
    (hcert : ∀ i : Fin 20, Cert.checkTree (rootBox (5 + (i.val : Int))) (certs i) = true)
    (y : Fin 13 → ℝ) (hfeas : feasible y) (hd0 : 1 / 20 ≤ y 0) (hd1 : y 0 ≤ 1 / 4)
    (hcrude : CrudeBounds y) : False := by
  obtain ⟨n, hn5, hn24, hins⟩ := mem_some_rootBox y hd0 hd1 hcrude
  let i : Fin 20 := ⟨(n - 5).toNat, by omega⟩
  have hi : 5 + (i.val : Int) = n := by
    simp only [i]
    omega
  have hc := hcert i
  rw [hi] at hc
  exact checkTree_sound feasible hchk (certs i) (hvalid i) (rootBox n) y hfeas hins hc

end Sphere.Work.M341.Far.Cover

namespace Sphere.Work.M341.Far.Cover

open Sphere.Work.M341.Far.Cert

/-- A box whose deficit interval lies inside the far segment hull
`[5/100, 25/100]` (so the checker denominator `H = 1 - d` has a strictly
positive lower endpoint). -/
def BoxFarGood (B : Box) : Prop :=
  (D0 * 5 / 100 : Int) ≤ B.d.l ∧ B.d.r ≤ (D0 * 25 + 99) / 100

lemma boxFarGood_rootBox {n : Int} (hn5 : 5 ≤ n) (hn24 : n ≤ 24) :
    BoxFarGood (rootBox n) := by
  unfold BoxFarGood
  have hD : D0 = 67108864 := by norm_num [D0]
  simp only [rootBox, mkLay, zeroLay]
  rw [hD]
  constructor
  · rw [show (67108864 * 5 / 100 : Int) = 3355443 by norm_num]
    apply Int.le_ediv_of_mul_le (by norm_num)
    nlinarith [hn5]
  · apply (Int.ediv_le_iff_le_mul (by norm_num : (0 : Int) < 100)).2
    norm_num
    nlinarith [hn24]

lemma coordIdx_ne_zero {k : Nat} (hk : k < 11) (hk0 : k ≠ 0) : coordIdx k ≠ 0 := by
  intro h
  interval_cases k <;> simp_all [coordIdx]

lemma boxFarGood_setCoordL {B : Box} {k : Nat} {m : Int}
    (hk : k < 11)
    (hm : (certCoord B (coordIdx k)).1 ≤ m ∧ m ≤ (certCoord B (coordIdx k)).2)
    (h : BoxFarGood B) : BoxFarGood (setCoordL B k m) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hcoord := certCoord_setCoordL B 0 hk m 0
    simp [coordIdx] at hcoord
    unfold BoxFarGood at h ⊢
    change (D0 * 5 / 100 : Int) ≤ (certCoord (setCoordL B 0 m) 0).1 ∧
      (certCoord (setCoordL B 0 m) 0).2 ≤ (D0 * 25 + 99) / 100
    rw [hcoord]
    exact ⟨h.1, le_trans hm.2 h.2⟩
  · have hne : coordIdx k ≠ 0 := coordIdx_ne_zero hk hk0
    have hcoord := certCoord_setCoordL B k hk m 0
    unfold BoxFarGood at h ⊢
    change (D0 * 5 / 100 : Int) ≤ (certCoord (setCoordL B k m) 0).1 ∧
      (certCoord (setCoordL B k m) 0).2 ≤ (D0 * 25 + 99) / 100
    rw [hcoord]
    rw [if_neg (show ¬ (0 = coordIdx k) from fun hh => hne hh.symm)]
    exact h

lemma boxFarGood_setCoordR {B : Box} {k : Nat} {m : Int}
    (hk : k < 11)
    (hm : (certCoord B (coordIdx k)).1 ≤ m ∧ m ≤ (certCoord B (coordIdx k)).2)
    (h : BoxFarGood B) : BoxFarGood (setCoordR B k m) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hcoord := certCoord_setCoordR B 0 hk m 0
    simp [coordIdx] at hcoord
    unfold BoxFarGood at h ⊢
    change (D0 * 5 / 100 : Int) ≤ (certCoord (setCoordR B 0 m) 0).1 ∧
      (certCoord (setCoordR B 0 m) 0).2 ≤ (D0 * 25 + 99) / 100
    rw [hcoord]
    exact ⟨le_trans h.1 hm.1, h.2⟩
  · have hne : coordIdx k ≠ 0 := coordIdx_ne_zero hk hk0
    have hcoord := certCoord_setCoordR B k hk m 0
    unfold BoxFarGood at h ⊢
    change (D0 * 5 / 100 : Int) ≤ (certCoord (setCoordR B k m) 0).1 ∧
      (certCoord (setCoordR B k m) 0).2 ≤ (D0 * 25 + 99) / 100
    rw [hcoord]
    rw [if_neg (show ¬ (0 = coordIdx k) from fun hh => hne hh.symm)]
    exact h

/-- Interior-cut validity of a split tree relative to its entry box. -/
def CTreeValidAt (B : Box) : CTree → Prop
  | .leaf _ => True
  | .node k m l r =>
      k < 11 ∧
      (certCoord B (coordIdx k)).1 ≤ m ∧ m ≤ (certCoord B (coordIdx k)).2 ∧
      CTreeValidAt (setCoordL B k m) l ∧ CTreeValidAt (setCoordR B k m) r

lemma CTreeValidAt.valid {B : Box} {T : CTree} (h : CTreeValidAt B T) : CTreeValid T := by
  induction T generalizing B with
  | leaf _ => trivial
  | node k m l r ihl ihr =>
      obtain ⟨hk, _, _, hl, hr⟩ := h
      exact ⟨hk, ihl hl, ihr hr⟩

/-- Guarded certificate-tree soundness. -/
theorem checkTree_sound_on
    (P : Box → Prop)
    (feasible : (Fin 13 → ℝ) → Prop)
    (hchk : ∀ (B : Box) (t : Nat) (y : Fin 13 → ℝ),
      P B → (chkOpt B t false).isNone = true → feasible y → CertRealInside B y → False)
    (hPL : ∀ (B : Box) (k : Nat) (m : Int), k < 11 →
      (certCoord B (coordIdx k)).1 ≤ m → m ≤ (certCoord B (coordIdx k)).2 →
      P B → P (setCoordL B k m))
    (hPR : ∀ (B : Box) (k : Nat) (m : Int), k < 11 →
      (certCoord B (coordIdx k)).1 ≤ m → m ≤ (certCoord B (coordIdx k)).2 →
      P B → P (setCoordR B k m)) :
    ∀ (T : CTree) (B : Box) (y : Fin 13 → ℝ),
      CTreeValidAt B T → P B → feasible y → CertRealInside B y →
      Cert.checkTree B T = true → False := by
  intro T
  induction T with
  | leaf t =>
      intro B y _ hPB hfeas hins h
      exact hchk B t y hPB h hfeas hins
  | node k m l r ihl ihr =>
      intro B y hval hPB hfeas hins h
      obtain ⟨hk, hm1, hm2, hvl, hvr⟩ := hval
      simp only [Cert.checkTree, Bool.and_eq_true] at h
      obtain ⟨hl, hr⟩ := h
      rcases realInside_split_cover (B := B) (y := y) hk m hins with hL | hR
      · exact ihl (setCoordL B k m) y hvl (hPL B k m hk hm1 hm2 hPB) hfeas hL hl
      · exact ihr (setCoordR B k m) y hvr (hPR B k m hk hm1 hm2 hPB) hfeas hR hr

/-- Guarded twenty-root exclusion: each root tree is interior-valid relative to
its root box; the checker soundness is required only on `P`-boxes. -/
theorem rootExclusion_of_cert_on
    (P : Box → Prop) (feasible : (Fin 13 → ℝ) → Prop)
    (hchk : ∀ (B : Box) (t : Nat) (y : Fin 13 → ℝ),
      P B → (chkOpt B t false).isNone = true → feasible y → CertRealInside B y → False)
    (hPL : ∀ (B : Box) (k : Nat) (m : Int), k < 11 →
      (certCoord B (coordIdx k)).1 ≤ m → m ≤ (certCoord B (coordIdx k)).2 →
      P B → P (setCoordL B k m))
    (hPR : ∀ (B : Box) (k : Nat) (m : Int), k < 11 →
      (certCoord B (coordIdx k)).1 ≤ m → m ≤ (certCoord B (coordIdx k)).2 →
      P B → P (setCoordR B k m))
    (hProot : ∀ i : Fin 20, P (rootBox (5 + (i.val : Int))))
    (certs : Fin 20 → CTree)
    (hval : ∀ i : Fin 20, CTreeValidAt (rootBox (5 + (i.val : Int))) (certs i))
    (hcert : ∀ i : Fin 20, Cert.checkTree (rootBox (5 + (i.val : Int))) (certs i) = true)
    (y : Fin 13 → ℝ) (hfeas : feasible y) (hd0 : 1 / 20 ≤ y 0) (hd1 : y 0 ≤ 1 / 4)
    (hcrude : CrudeBounds y) : False := by
  obtain ⟨n, hn5, hn24, hins⟩ := mem_some_rootBox y hd0 hd1 hcrude
  let i : Fin 20 := ⟨(n - 5).toNat, by omega⟩
  have hi : 5 + (i.val : Int) = n := by
    simp only [i]
    omega
  have hc := hcert i
  rw [hi] at hc
  have hv := hval i
  rw [hi] at hv
  exact checkTree_sound_on P feasible hchk hPL hPR (certs i) (rootBox n) y hv
    (by rw [← hi]; exact hProot i) hfeas hins hc

end Sphere.Work.M341.Far.Cover

namespace Sphere.Work.M341.Far.Cover

open Sphere.Work.M341.Far.Cert

/-- Interior-cut validity of a split tree, with leaves required to use at
least one checker round (`t ≥ 1`, as produced by `cover.cpp` leaf codes). -/
def CTreeValidAtPos (B : Box) : CTree → Prop
  | .leaf t => 1 ≤ t
  | .node k m l r =>
      k < 11 ∧
      (certCoord B (coordIdx k)).1 ≤ m ∧ m ≤ (certCoord B (coordIdx k)).2 ∧
      CTreeValidAtPos (setCoordL B k m) l ∧ CTreeValidAtPos (setCoordR B k m) r

/-- Guarded certificate-tree soundness for positive rounds. -/
theorem checkTree_sound_on_pos
    (P : Box → Prop)
    (feasible : (Fin 13 → ℝ) → Prop)
    (hchk : ∀ (B : Box) (t : Nat) (y : Fin 13 → ℝ),
      1 ≤ t → P B → (chkOpt B t false).isNone = true → feasible y → CertRealInside B y → False)
    (hPL : ∀ (B : Box) (k : Nat) (m : Int), k < 11 →
      (certCoord B (coordIdx k)).1 ≤ m → m ≤ (certCoord B (coordIdx k)).2 →
      P B → P (setCoordL B k m))
    (hPR : ∀ (B : Box) (k : Nat) (m : Int), k < 11 →
      (certCoord B (coordIdx k)).1 ≤ m → m ≤ (certCoord B (coordIdx k)).2 →
      P B → P (setCoordR B k m)) :
    ∀ (T : CTree) (B : Box) (y : Fin 13 → ℝ),
      CTreeValidAtPos B T → P B → feasible y → CertRealInside B y →
      Cert.checkTree B T = true → False := by
  intro T
  induction T with
  | leaf t =>
      intro B y hval hPB hfeas hins h
      exact hchk B t y hval hPB h hfeas hins
  | node k m l r ihl ihr =>
      intro B y hval hPB hfeas hins h
      obtain ⟨hk, hm1, hm2, hvl, hvr⟩ := hval
      simp only [Cert.checkTree, Bool.and_eq_true] at h
      obtain ⟨hl, hr⟩ := h
      rcases realInside_split_cover (B := B) (y := y) hk m hins with hL | hR
      · exact ihl (setCoordL B k m) y hvl (hPL B k m hk hm1 hm2 hPB) hfeas hL hl
      · exact ihr (setCoordR B k m) y hvr (hPR B k m hk hm1 hm2 hPB) hfeas hR hr

/-- Twenty-root exclusion from positive-round interior-valid certificates. -/
theorem rootExclusion_of_cert_on_pos
    (P : Box → Prop) (feasible : (Fin 13 → ℝ) → Prop)
    (hchk : ∀ (B : Box) (t : Nat) (y : Fin 13 → ℝ),
      1 ≤ t → P B → (chkOpt B t false).isNone = true → feasible y → CertRealInside B y → False)
    (hPL : ∀ (B : Box) (k : Nat) (m : Int), k < 11 →
      (certCoord B (coordIdx k)).1 ≤ m → m ≤ (certCoord B (coordIdx k)).2 →
      P B → P (setCoordL B k m))
    (hPR : ∀ (B : Box) (k : Nat) (m : Int), k < 11 →
      (certCoord B (coordIdx k)).1 ≤ m → m ≤ (certCoord B (coordIdx k)).2 →
      P B → P (setCoordR B k m))
    (hProot : ∀ i : Fin 20, P (rootBox (5 + (i.val : Int))))
    (certs : Fin 20 → CTree)
    (hval : ∀ i : Fin 20, CTreeValidAtPos (rootBox (5 + (i.val : Int))) (certs i))
    (hcert : ∀ i : Fin 20, Cert.checkTree (rootBox (5 + (i.val : Int))) (certs i) = true)
    (y : Fin 13 → ℝ) (hfeas : feasible y) (hd0 : 1 / 20 ≤ y 0) (hd1 : y 0 ≤ 1 / 4)
    (hcrude : CrudeBounds y) : False := by
  obtain ⟨n, hn5, hn24, hins⟩ := mem_some_rootBox y hd0 hd1 hcrude
  let i : Fin 20 := ⟨(n - 5).toNat, by omega⟩
  have hi : 5 + (i.val : Int) = n := by
    simp only [i]
    omega
  have hc := hcert i
  rw [hi] at hc
  have hv := hval i
  rw [hi] at hv
  exact checkTree_sound_on_pos P feasible hchk hPL hPR (certs i) (rootBox n) y hv
    (by rw [← hi]; exact hProot i) hfeas hins hc

end Sphere.Work.M341.Far.Cover
