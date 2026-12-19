import SphereWork.M342.Canon.Coverage

/-!
# M342 near-root coverage instantiating the canonical M341 `Cert`/`Coverage`

This module is checker-independent: it imports the compiled canonical M341
`SphereWork.M341.Coverage` interface and proves the four-root near-segment
analogues of its twenty-root coverage lemmas.

* exact integer endpoints for roots `1,2,3,4` (i.e. `[1,2]/100 .. [4,5]/100`);
* closed-interval union equality for `[1/100,1/20]`, common endpoints kept;
* `mem_some_near_rootBox`: a real 13-vector with deficit in `[1/100,1/20]`
  and `CrudeBounds` lies in `CertRealInside (rootBox n)` for some `n=1..4`;
* `BoxNearGood`, the near-segment box invariant (`d` inside the fixed-point
  hull of the four near roots), preserved by splits, and the resulting
  guarded four-root certificate exclusion theorem (same statement shape as
  canonical `rootExclusion_of_cert_on_pos`, but over `Fin 4` near roots).
-/

set_option maxRecDepth 1000000

namespace Sphere.Work.M342.NearCoverCanon

open Sphere.Work.M341.Cert
open Sphere.Work.M341.Cover

/-- Exact endpoints of the four near root boxes in the canonical
`Sphere.Work.M341.Cert.D0 = 2^26` scaling. -/
theorem near_root_endpoints_canon :
    (D0 * 1 / 100 : Int) = 671088 ∧ (D0 * 2 + 99) / 100 = 1342178 ∧
    (D0 * 2 / 100 : Int) = 1342177 ∧ (D0 * 3 + 99) / 100 = 2013266 ∧
    (D0 * 3 / 100 : Int) = 2013265 ∧ (D0 * 4 + 99) / 100 = 2684355 ∧
    (D0 * 4 / 100 : Int) = 2684354 ∧ (D0 * 5 + 99) / 100 = 3355444 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [D0]

/-- Every real deficit `d ∈ [1/100, 1/20]` lies in one of the four closed
near fixed-point roots `n = 1,2,3,4`. -/
theorem near_root_cover_fixed_canon (d : ℝ) (hlo : 1 / 100 ≤ d) (hhi : d ≤ 1 / 20) :
    ∃ n : Int, 1 ≤ n ∧ n ≤ 4 ∧
      ((D0 * n / 100 : Int) : ℝ) ≤ (D0 : ℝ) * d ∧
      (D0 : ℝ) * d ≤ (((D0 * (n + 1) + 99) / 100 : Int) : ℝ) := by
  by_cases h2 : d ≤ 2 / 100
  · refine ⟨1, by norm_num, by norm_num, ?_, ?_⟩
    · norm_num [D0]; linarith
    · norm_num [D0]; linarith
  · push Not at h2
    by_cases h3 : d ≤ 3 / 100
    · refine ⟨2, by norm_num, by norm_num, ?_, ?_⟩
      · norm_num [D0]; linarith
      · norm_num [D0]; linarith
    · push Not at h3
      by_cases h4 : d ≤ 4 / 100
      · refine ⟨3, by norm_num, by norm_num, ?_, ?_⟩
        · norm_num [D0]; linarith
        · norm_num [D0]; linarith
      · push Not at h4
        refine ⟨4, by norm_num, by norm_num, ?_, ?_⟩
        · norm_num [D0]; linarith
        · norm_num [D0]; linarith

/-- Canonical-cover near root membership: any real 13-vector with deficit in
`[1/100,1/20]` and `CrudeBounds` lies in one of the four near root boxes
`rootBox 1 .. rootBox 4`. -/
theorem mem_some_near_rootBox (y : Fin 13 → ℝ)
    (hd0 : 1 / 100 ≤ y 0) (hd1 : y 0 ≤ 1 / 20) (hcrude : CrudeBounds y) :
    ∃ n : Int, 1 ≤ n ∧ n ≤ 4 ∧ CertRealInside (rootBox n) y := by
  obtain ⟨n, h1, h2, hl, hr⟩ := near_root_cover_fixed_canon (y 0) hd0 hd1
  exact ⟨n, h1, h2, (realInside_rootBox_iff n y).mpr ⟨hl, hr, hcrude⟩⟩

/-- `Fin 4` indexed form of `mem_some_near_rootBox`. -/
theorem mem_some_near_rootBox_fin (y : Fin 13 → ℝ)
    (hd0 : 1 / 100 ≤ y 0) (hd1 : y 0 ≤ 1 / 20) (hcrude : CrudeBounds y) :
    ∃ k : Fin 4, CertRealInside (rootBox ((k.val : Int) + 1)) y := by
  obtain ⟨n, hn1, hn4, hins⟩ := mem_some_near_rootBox y hd0 hd1 hcrude
  have hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hn with rfl | rfl | rfl | rfl
  · exact ⟨0, by simpa using hins⟩
  · exact ⟨1, by simpa using hins⟩
  · exact ⟨2, by simpa using hins⟩
  · exact ⟨3, by simpa using hins⟩

/-- Near-segment box invariant: the deficit interval is inside the fixed-point
hull `[floor(D0/100), ceil(D0/20)] = [671088, 3355444]` of the four near
roots.  (The far-segment `BoxFarGood` requires `d.l ≥ floor(5*D0/100)`, which
the near roots 1..3 violate; this is the correct weakened hull.) -/
def BoxNearGood (B : Box) : Prop :=
  (D0 * 1 / 100 : Int) ≤ B.d.l ∧ B.d.r ≤ (D0 * 5 + 99) / 100

lemma boxNearGood_rootBox {n : Int} (hn1 : 1 ≤ n) (hn4 : n ≤ 4) :
    BoxNearGood (rootBox n) := by
  unfold BoxNearGood
  have hD : D0 = 67108864 := by norm_num [D0]
  simp only [rootBox, mkLay, zeroLay]
  rw [hD]
  constructor
  · rw [show (67108864 * 1 / 100 : Int) = 671088 by norm_num]
    apply Int.le_ediv_of_mul_le (by norm_num)
    nlinarith [hn1]
  · apply (Int.ediv_le_iff_le_mul (by norm_num : (0 : Int) < 100)).2
    norm_num
    nlinarith [hn4]

lemma coordIdxNear_ne_zero {k : Nat} (hk : k < 11) (hk0 : k ≠ 0) : coordIdx k ≠ 0 := by
  intro h
  interval_cases k <;> simp_all [coordIdx]

lemma boxNearGood_setCoordL {B : Box} {k : Nat} {m : Int}
    (hk : k < 11)
    (hm : (certCoord B (coordIdx k)).1 ≤ m ∧ m ≤ (certCoord B (coordIdx k)).2)
    (h : BoxNearGood B) : BoxNearGood (setCoordL B k m) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hcoord := certCoord_setCoordL B 0 hk m 0
    simp [coordIdx] at hcoord
    unfold BoxNearGood at h ⊢
    change (D0 * 1 / 100 : Int) ≤ (certCoord (setCoordL B 0 m) 0).1 ∧
      (certCoord (setCoordL B 0 m) 0).2 ≤ (D0 * 5 + 99) / 100
    rw [hcoord]
    exact ⟨h.1, le_trans hm.2 h.2⟩
  · have hne : coordIdx k ≠ 0 := coordIdxNear_ne_zero hk hk0
    have hcoord := certCoord_setCoordL B k hk m 0
    unfold BoxNearGood at h ⊢
    change (D0 * 1 / 100 : Int) ≤ (certCoord (setCoordL B k m) 0).1 ∧
      (certCoord (setCoordL B k m) 0).2 ≤ (D0 * 5 + 99) / 100
    rw [hcoord]
    rw [if_neg (show ¬ (0 = coordIdx k) from fun hh => hne hh.symm)]
    exact h

lemma boxNearGood_setCoordR {B : Box} {k : Nat} {m : Int}
    (hk : k < 11)
    (hm : (certCoord B (coordIdx k)).1 ≤ m ∧ m ≤ (certCoord B (coordIdx k)).2)
    (h : BoxNearGood B) : BoxNearGood (setCoordR B k m) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hcoord := certCoord_setCoordR B 0 hk m 0
    simp [coordIdx] at hcoord
    unfold BoxNearGood at h ⊢
    change (D0 * 1 / 100 : Int) ≤ (certCoord (setCoordR B 0 m) 0).1 ∧
      (certCoord (setCoordR B 0 m) 0).2 ≤ (D0 * 5 + 99) / 100
    rw [hcoord]
    exact ⟨le_trans h.1 hm.1, h.2⟩
  · have hne : coordIdx k ≠ 0 := coordIdxNear_ne_zero hk hk0
    have hcoord := certCoord_setCoordR B k hk m 0
    unfold BoxNearGood at h ⊢
    change (D0 * 1 / 100 : Int) ≤ (certCoord (setCoordR B k m) 0).1 ∧
      (certCoord (setCoordR B k m) 0).2 ≤ (D0 * 5 + 99) / 100
    rw [hcoord]
    rw [if_neg (show ¬ (0 = coordIdx k) from fun hh => hne hh.symm)]
    exact h

/-- Near four-root certificate exclusion from positive-round interior-valid
certificate trees (canonical-parameter analogue of
`rootExclusion_of_cert_on_pos` with roots `1..4` and deficit `[1/100,1/20]`). -/
theorem nearRootExclusion_of_cert_on_pos
    (P : Box → Prop) (feasible : (Fin 13 → ℝ) → Prop)
    (hchk : ∀ (B : Box) (t : Nat) (y : Fin 13 → ℝ),
      1 ≤ t → P B → (chkOpt B t false).isNone = true → feasible y → CertRealInside B y → False)
    (hPL : ∀ (B : Box) (k : Nat) (m : Int), k < 11 →
      (certCoord B (coordIdx k)).1 ≤ m → m ≤ (certCoord B (coordIdx k)).2 →
      P B → P (setCoordL B k m))
    (hPR : ∀ (B : Box) (k : Nat) (m : Int), k < 11 →
      (certCoord B (coordIdx k)).1 ≤ m → m ≤ (certCoord B (coordIdx k)).2 →
      P B → P (setCoordR B k m))
    (hProot : ∀ i : Fin 4, P (rootBox ((i.val : Int) + 1)))
    (certs : Fin 4 → CTree)
    (hval : ∀ i : Fin 4, CTreeValidAtPos (rootBox ((i.val : Int) + 1)) (certs i))
    (hcert : ∀ i : Fin 4, Sphere.Work.M341.Cert.checkTree (rootBox ((i.val : Int) + 1)) (certs i) = true)
    (y : Fin 13 → ℝ) (hfeas : feasible y) (hd0 : 1 / 100 ≤ y 0) (hd1 : y 0 ≤ 1 / 20)
    (hcrude : CrudeBounds y) : False := by
  obtain ⟨k, hins⟩ := mem_some_near_rootBox_fin y hd0 hd1 hcrude
  exact checkTree_sound_on_pos P feasible hchk hPL hPR (certs k)
    (rootBox ((k.val : Int) + 1)) y (hval k) (hProot k) hfeas hins (hcert k)

end Sphere.Work.M342.NearCoverCanon
