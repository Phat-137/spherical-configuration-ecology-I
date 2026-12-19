import SphereWork.M728.FastOps728
import SphereWork.M728.HighChecker
import SphereWork.M728.LowDirect
import SphereWork.M728.LowSideSlots
import SphereWork.M728.LowCenteredAggregate

/-! Kernel-fast checkers for `M728` (both high-order `n ∈ {24, 40, 80}` and
low-order `n ∈ {5, 8, 12, 17}`), using pure `Fast728` ops, pre-rounded literal
constants (zero `ofRat`/`Int.ediv` in `decide +kernel`), cached midpoint trig
values, and flat binary-tree cover lemmas matching `CoverTree.inBox`. -/
namespace Sphere.Proofs.M728Work
namespace FastCheckers

open Fast728 DInterval Sphere.Work.M728
open scoped BigOperators

-- Pre-rounded Q40 literal constants (1099511627776 = 2^40)
def I0 : DInterval := ⟨0, 0⟩
def I1 : DInterval := ⟨1099511627776, 1099511627776⟩
def I2 : DInterval := ⟨2199023255552, 2199023255552⟩
def Ihalf : DInterval := ⟨549755813888, 549755813888⟩
def Iunit : DInterval := ⟨-1099511627776, 1099511627776⟩
def I3_4 : DInterval := ⟨824633720832, 824633720832⟩
def I1_6 : DInterval := ⟨183251937962, 183251937963⟩
def I3_20 : DInterval := ⟨164926744166, 164926744167⟩
def I141_160 : DInterval := ⟨968944621977, 968944621978⟩
def highCapHi : Int := 505775348777
def highCapExtI : DInterval := ⟨-1099511627776, 505775348777⟩
def lowCapHi : Int := 665204534805
def lowCapExtI : DInterval := ⟨-1099511627776, 665204534805⟩
def node7_40Hi : Int := 192414534861

private lemma cI0 : Contains I0 0 := by unfold Contains I0; norm_num [grid]
private lemma cI1 : Contains I1 1 := by unfold Contains I1; norm_num [grid]
private lemma cI2 : Contains I2 2 := by unfold Contains I2; norm_num [grid]
private lemma cIhalf : Contains Ihalf (1 / 2 : ℝ) := by unfold Contains Ihalf; norm_num [grid]
private lemma cI3_4 : Contains I3_4 (3 / 4 : ℝ) := by unfold Contains I3_4; norm_num [grid]
private lemma cI1_6 : Contains I1_6 (1 / 6 : ℝ) := by unfold Contains I1_6; norm_num [grid]
private lemma cI3_20 : Contains I3_20 (3 / 20 : ℝ) := by unfold Contains I3_20; norm_num [grid]
private lemma cI141_160 : Contains I141_160 (141 / 160 : ℝ) := by unfold Contains I141_160; norm_num [grid]
private lemma cHighCap : Contains ⟨505775348776, highCapHi⟩ (23 / 50 : ℝ) := by
  unfold Contains highCapHi; norm_num [grid]
private lemma cLowCap : Contains ⟨665204534804, lowCapHi⟩ (121 / 200 : ℝ) := by
  unfold Contains lowCapHi; norm_num [grid]
private lemma cNode7_40 : Contains ⟨192414534860, node7_40Hi⟩ (7 / 40 : ℝ) := by
  unfold Contains node7_40Hi; norm_num [grid]

private lemma cHighCapExt {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 23 / 50) : Contains highCapExtI t := by
  change ((-1099511627776 : Int) : ℝ) ≤ (grid : ℝ) * t ∧ (grid : ℝ) * t ≤ ((505775348777 : Int) : ℝ)
  have hG : (grid : ℝ) = 1099511627776 := by norm_num [grid]
  rw [hG]; push_cast; constructor <;> linarith

private lemma cLowCapExt {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 121 / 200) : Contains lowCapExtI t := by
  change ((-1099511627776 : Int) : ℝ) ≤ (grid : ℝ) * t ∧ (grid : ℝ) * t ≤ ((665204534805 : Int) : ℝ)
  have hG : (grid : ℝ) = 1099511627776 := by norm_num [grid]
  rw [hG]; push_cast; constructor <;> linarith

-- Fast helpers lifting `Fast728` eq lemmas to `Contains`
private lemma cadd {A B : DInterval} {x y : ℝ} (ha : Contains A x) (hb : Contains B y) :
    Contains (fadd A B) (x + y) := by rw [fadd_eq]; exact contains_add ha hb
private lemma cneg {A : DInterval} {x : ℝ} (ha : Contains A x) :
    Contains (fneg A) (-x) := by rw [fneg_eq]; exact contains_neg ha
private lemma csub {A B : DInterval} {x y : ℝ} (ha : Contains A x) (hb : Contains B y) :
    Contains (fsub A B) (x - y) := by rw [fsub_eq]; exact contains_sub ha hb
private lemma cclip {A B : DInterval} {x : ℝ} (ha : Contains A x) (hb : Contains B x) :
    Contains (fclip A B) x := by rw [fclip_eq]; exact contains_clip ha hb
private lemma cmul {A B : DInterval} {x y : ℝ} (ha : Contains A x) (hb : Contains B y) :
    Contains (fmul A B) (x * y) := by rw [fmul_eq]; exact contains_mul ha hb
private lemma ctimes {A : DInterval} {x : ℝ} (ha : Contains A x) (k : ℤ) :
    Contains (ftimesInt A k) (x * (k : ℝ)) := by rw [ftimesInt_eq]; exact contains_timesInt ha k

def fboxIn (B : AngularBox) (x : AngularPoint) : Prop := inBox B x

-- Box-coordinate range helpers
private lemma box_coord_unit {B : AngularBox} {x : AngularPoint}
    (hx : inBox B x) (hlo0 : 0 ≤ (B 0).lo) (hhi0 : (B 0).hi ≤ 549755813888)
    (hlo1 : 0 ≤ (B 1).lo) (hhi1 : (B 1).hi ≤ 549755813888)
    (hlo2 : 0 ≤ (B 2).lo) (hhi2 : (B 2).hi ≤ 1099511627776)
    (hlo3 : 0 ≤ (B 3).lo) (hhi3 : (B 3).hi ≤ 1099511627776) :
    boxInUnit x ∧ x 0 ≤ 1 / 2 ∧ x 1 ≤ 1 / 2 := by
  have hG : (grid : ℝ) = 1099511627776 := by norm_num [grid]
  have b0 := hx 0; have b1 := hx 1; have b2 := hx 2; have b3 := hx 3
  have l0 : (0 : ℝ) ≤ (B 0).lo := by exact_mod_cast hlo0
  have r0 : ((B 0).hi : ℝ) ≤ 549755813888 := by exact_mod_cast hhi0
  have l1 : (0 : ℝ) ≤ (B 1).lo := by exact_mod_cast hlo1
  have r1 : ((B 1).hi : ℝ) ≤ 549755813888 := by exact_mod_cast hhi1
  have l2 : (0 : ℝ) ≤ (B 2).lo := by exact_mod_cast hlo2
  have r2 : ((B 2).hi : ℝ) ≤ 1099511627776 := by exact_mod_cast hhi2
  have l3 : (0 : ℝ) ≤ (B 3).lo := by exact_mod_cast hlo3
  have r3 : ((B 3).hi : ℝ) ≤ 1099511627776 := by exact_mod_cast hhi3
  have ha0 : 0 ≤ x 0 := by nlinarith [b0.1]
  have ha1 : x 0 ≤ 1 / 2 := by nlinarith [b0.2]
  have hb0 : 0 ≤ x 1 := by nlinarith [b1.1]
  have hb1 : x 1 ≤ 1 / 2 := by nlinarith [b1.2]
  have hx0 : 0 ≤ x 2 := by nlinarith [b2.1]
  have hx1 : x 2 ≤ 1 := by nlinarith [b2.2]
  have hy0 : 0 ≤ x 3 := by nlinarith [b3.1]
  have hy1 : x 3 ≤ 1 := by nlinarith [b3.2]
  refine ⟨fun j => ?_, ha1, hb1⟩
  fin_cases j
  · exact ⟨ha0, by change x 0 ≤ 1; linarith⟩
  · exact ⟨hb0, by change x 1 ≤ 1; linarith⟩
  · exact ⟨hx0, hx1⟩
  · exact ⟨hy0, hy1⟩

def boxOkB (B : AngularBox) : Bool :=
  decide (0 ≤ (B 0).lo ∧ (B 0).hi ≤ 549755813888 ∧
          0 ≤ (B 1).lo ∧ (B 1).hi ≤ 549755813888 ∧
          0 ≤ (B 2).lo ∧ (B 2).hi ≤ 1099511627776 ∧
          0 ≤ (B 3).lo ∧ (B 3).hi ≤ 1099511627776)

private lemma boxOkB_nonempty {B : AngularBox} (hb : boxOkB B = true) {x : AngularPoint}
    (hx : inBox B x) : boxInUnit x ∧ x 0 ≤ 1 / 2 ∧ x 1 ≤ 1 / 2 := by
  have h := of_decide_eq_true hb
  exact box_coord_unit hx h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
    h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2

private lemma midPt_in_box {B : AngularBox} {x : AngularPoint} (hx : inBox B x) :
    let pI : Fin 4 → Int := fun j => ((B j).lo + (B j).hi) / 2
    inBox B (fun j => (pI j : ℝ) / (grid : ℝ)) := by
  intro pI j
  have hle : (B j).lo ≤ (B j).hi := by exact_mod_cast (hx j).1.trans (hx j).2
  have hm1 : (B j).lo ≤ pI j := by dsimp [pI]; omega
  have hm2 : pI j ≤ (B j).hi := by dsimp [pI]; omega
  unfold Contains
  rw [mul_div_cancel₀ _ cast_grid_pos.ne']
  exact ⟨by exact_mod_cast hm1, by exact_mod_cast hm2⟩

/-! ### Fast high-order checker (`n ∈ {24, 40, 80}`) -/

def fhighSlope (n : Nat) (T : DInterval) : DInterval :=
  ftimesInt (fmul (fpow (fnormEdge T) (n - 1)) I3_4) (n : Int)

def fhighGeo4 (B : AngularBox) : Fin 4 → DInterval :=
  let u := fcos256 (B 0)
  let v := fcos256 (B 1)
  let z := fsin256 (B 0)
  let w := fsin256 (B 1)
  let cx := fcos256 (B 2)
  let cy := fcos256 (B 3)
  ![fcos256 (ftimesInt (B 0) 2), fcos256 (ftimesInt (B 1) 2), fmul u cx,
    fadd (fmul (fmul u v) cy) (fmul z w)]

def fhighDirect (n : Nat) (lamI target : DInterval) (e : Fin 4 → DInterval) (B : AngularBox) : Bool :=
  let p0 := fmul lamI (fsub (fadd (B 2) (B 3)) I1)
  if target.hi < p0.lo then true
  else
  let p1 := fadd p0 (fpow (fnormEdge (fclip (e 0) highCapExtI)) n)
  if target.hi < p1.lo then true
  else
  let p2 := fadd p1 (fmul Ihalf (fpow (fnormEdge (fclip (e 1) highCapExtI)) n))
  if target.hi < p2.lo then true
  else
  let p3 := fadd p2 (fmul I2 (fpow (fnormEdge (fclip (e 2) highCapExtI)) n))
  if target.hi < p3.lo then true
  else
  let p4 := fadd p3 (fmul I2 (fpow (fnormEdge (fclip (e 3) highCapExtI)) n))
  decide (target.hi < p4.lo)

def fhighCenter (n : Nat) (lamI target : DInterval) (B : AngularBox) (dep : Nat) : Bool :=
  if dep < 10 then false
  else
  let p0 := ((B 0).lo + (B 0).hi) / 2
  let p1 := ((B 1).lo + (B 1).hi) / 2
  let p2 := ((B 2).lo + (B 2).hi) / 2
  let p3 := ((B 3).lo + (B 3).hi) / 2
  let u := fcosPt p0; let z := fsinPt p0
  let v := fcosPt p1; let w := fsinPt p1
  let cx := fcosPt p2; let sx := fsinPt p2
  let cy := fcosPt p3; let sy := fsinPt p3
  let c20 := fcosPt (2 * p0); let s20 := fsinPt (2 * p0)
  let c21 := fcosPt (2 * p1); let s21 := fsinPt (2 * p1)
  let c0 := c20; let c1 := c21
  let c2 := fmul u cx
  let c3 := fadd (fmul (fmul u v) cy) (fmul z w)
  if c0.lo < -1099511627776 || highCapHi < c0.hi ||
     c1.lo < -1099511627776 || highCapHi < c1.hi ||
     c2.lo < -1099511627776 || highCapHi < c2.hi ||
     c3.lo < -1099511627776 || highCapHi < c3.hi then false
  else
  let h0 := fabs (fsub (B 0) ⟨p0, p0⟩)
  let h1 := fabs (fsub (B 1) ⟨p1, p1⟩)
  let h2 := fabs (fsub (B 2) ⟨p2, p2⟩)
  let h3 := fabs (fsub (B 3) ⟨p3, p3⟩)
  let d0 := ftimesInt h0 2
  let d1 := ftimesInt h1 2
  let d2 := fadd h0 h2
  let d3 := fadd (fadd h0 h1) h3
  let m0 := fhighSlope n c0
  let m1 := fmul Ihalf (fhighSlope n c1)
  let m2 := fmul I2 (fhighSlope n c2)
  let m3 := fmul I2 (fhighSlope n c3)
  let f0 := fmul lamI (fsub (fadd ⟨p2, p2⟩ ⟨p3, p3⟩) I1)
  let f1 := fadd f0 (fpow (fnormEdge c0) n)
  let f2 := fadd f1 (fmul Ihalf (fpow (fnormEdge c1) n))
  let f3 := fadd f2 (fmul I2 (fpow (fnormEdge c2) n))
  let f4 := fadd f3 (fmul I2 (fpow (fnormEdge c3) n))
  let rT (m d : DInterval) := fdiv2 (fmul (fabs m) (fsq (fmul piBounds d)))
  let fR := fsub (fsub (fsub (fsub f4 (rT m0 d0)) (rT m1 d1)) (rT m2 d2)) (rT m3 d3)
  let g0 := fadd (fadd (fmul m0 (fneg (ftimesInt s20 2))) (fmul m2 (fmul (fneg z) cx)))
                 (fmul m3 (fadd (fmul (fmul (fneg z) v) cy) (fmul u w)))
  let g1 := fadd (fmul m1 (fneg (ftimesInt s21 2)))
                 (fmul m3 (fadd (fmul (fmul (fneg u) w) cy) (fmul z v)))
  let g2 := fmul m2 (fmul (fneg u) sx)
  let g3 := fmul m3 (fmul (fmul (fneg u) v) sy)
  let gt0 := fmul (fabs (fmul g0 piBounds)) h0
  let gt1 := fmul (fabs (fmul g1 piBounds)) h1
  let gt2 := fmul (fabs (fadd (fmul g2 piBounds) lamI)) h2
  let gt3 := fmul (fabs (fadd (fmul g3 piBounds) lamI)) h3
  let res := fsub (fsub (fsub (fsub fR gt0) gt1) gt2) gt3
  decide (target.hi < res.lo)

def fhighLeafCheck (n : Nat) (lamI target : DInterval) (B : AngularBox) (dep : Nat) : Bool :=
  if !boxOkB B then false
  else
  let e := fhighGeo4 B
  if decide (highCapHi < (e 0).lo) || decide (highCapHi < (e 1).lo) ||
     decide (highCapHi < (e 2).lo) || decide (highCapHi < (e 3).lo) then true
  else if fhighDirect n lamI target e B then true
  else fhighCenter n lamI target B dep

private lemma fhighGeo4_sound {B : AngularBox} {x : AngularPoint}
    (hx : inBox B x) (hu0 : boxInUnit x) (ha : x 0 ≤ 1 / 2) (hb : x 1 ≤ 1 / 2) (i : Fin 4) :
    Contains (fhighGeo4 B i) (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3) i) := by
  have hc0 := fcos256_sound (hx 0) (hu0 0).1 (hu0 0).2
  have hc1 := fcos256_sound (hx 1) (hu0 1).1 (hu0 1).2
  have hs0 := fsin256_sound (hx 0) (hu0 0).1 (hu0 0).2
  have hs1 := fsin256_sound (hx 1) (hu0 1).1 (hu0 1).2
  have hc2 := fcos256_sound (hx 2) (hu0 2).1 (hu0 2).2
  have hc3 := fcos256_sound (hx 3) (hu0 3).1 (hu0 3).2
  fin_cases i
  · have h2 : Contains (ftimesInt (B 0) 2) (2 * x 0) := by simpa [mul_comm] using ctimes (hx 0) 2
    simpa [fhighGeo4, highSideTerms, angularCos, mul_left_comm, mul_comm] using
      fcos256_sound h2 (by linarith [(hu0 0).1]) (by linarith)
  · have h2 : Contains (ftimesInt (B 1) 2) (2 * x 1) := by simpa [mul_comm] using ctimes (hx 1) 2
    simpa [fhighGeo4, highSideTerms, angularCos, mul_left_comm, mul_comm] using
      fcos256_sound h2 (by linarith [(hu0 1).1]) (by linarith)
  · simpa [fhighGeo4, highSideTerms, angularCos] using cmul hc0 hc2
  · simpa [fhighGeo4, highSideTerms, sideT3, angularCos, angularSin] using
      cadd (cmul (cmul hc0 hc1) hc3) (cmul hs0 hs1)

private lemma fhighPow_sound {n : Nat} (hn : n < 256) {T : DInterval} {t : ℝ}
    (ht : Contains T t) (hb : -1 ≤ t ∧ t ≤ 1) :
    Contains (fpow (fnormEdge T) n) (normalizedEdge t ^ n) :=
  fpow_sound (fnormEdge_sound ht hb) (by unfold normalizedEdge; linarith [hb.1]) hn

private lemma fhighSlope_sound {n : Nat} (hn : n < 256) {T : DInterval} {t : ℝ}
    (ht : Contains T t) (hb : -1 ≤ t ∧ t ≤ 1) :
    Contains (fhighSlope n T) (highSlope n t) := by
  have h := ctimes (cmul (fhighPow_sound (by omega : n - 1 < 256) ht hb) cI3_4) (n : Int)
  have he : normalizedEdge t ^ (n - 1) * (3 / 4 : ℝ) * ((n : Int) : ℝ) = highSlope n t := by
    unfold highSlope; push_cast; ring
  rwa [he] at h

theorem fhighLeafCheck_sound {n : Nat} (hn0 : 0 < n) (hn256 : n < 256)
    {lamI target : DInterval} {lam d : ℝ}
    (hlam : Contains lamI lam) (hd : Contains target d)
    {B : AngularBox} {dep : Nat} (hchk : fhighLeafCheck n lamI target B dep = true)
    {x : AngularPoint} (hx : inBox B x) (hdom : highDomain4 x) :
    d < sideHighPower n (highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)) +
      lam * (x 2 + x 3 - 1) := by
  unfold fhighLeafCheck at hchk
  dsimp only at hchk
  cases hbok : boxOkB B with
  | false => simp [hbok] at hchk
  | true =>
    simp only [hbok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    obtain ⟨hu0, ha1, hb1⟩ := boxOkB_nonempty hbok hx
    set v := highSideTerms (Real.pi * x 0) (Real.pi * x 1) (Real.pi * x 2) (Real.pi * x 3)
    have hge := fhighGeo4_sound hx hu0 ha1 hb1
    by_cases hcut : (decide (highCapHi < (fhighGeo4 B 0).lo) || decide (highCapHi < (fhighGeo4 B 1).lo) ||
        decide (highCapHi < (fhighGeo4 B 2).lo) || decide (highCapHi < (fhighGeo4 B 3).lo)) = true
    · simp only [Bool.or_eq_true] at hcut
      rcases hcut with ((c0 | c1) | c2) | c3
      · exact absurd (lt_of_separated cHighCap (hge 0) (of_decide_eq_true c0)) (not_lt_of_ge (hdom 0).2)
      · exact absurd (lt_of_separated cHighCap (hge 1) (of_decide_eq_true c1)) (not_lt_of_ge (hdom 1).2)
      · exact absurd (lt_of_separated cHighCap (hge 2) (of_decide_eq_true c2)) (not_lt_of_ge (hdom 2).2)
      · exact absurd (lt_of_separated cHighCap (hge 3) (of_decide_eq_true c3)) (not_lt_of_ge (hdom 3).2)
    · simp only [Bool.not_eq_true] at hcut
      simp only [hcut, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hdir : fhighDirect n lamI target (fhighGeo4 B) B = true
      · have he (i : Fin 4) : Contains (fclip (fhighGeo4 B i) highCapExtI) (v i) :=
          cclip (hge i) (cHighCapExt (hdom i).1 (hdom i).2)
        have hp0 := cmul hlam (csub (cadd (hx 2) (hx 3)) cI1)
        have ht0 := fhighPow_sound hn256 (he 0) ⟨(hdom 0).1, (hdom 0).2.trans (by norm_num)⟩
        have ht1 : Contains (fmul Ihalf (fpow (fnormEdge (fclip (fhighGeo4 B 1) highCapExtI)) n))
            (normalizedEdge (v 1) ^ n / 2) := by
          simpa [div_eq_inv_mul] using cmul cIhalf (fhighPow_sound hn256 (he 1) ⟨(hdom 1).1, (hdom 1).2.trans (by norm_num)⟩)
        have ht2 : Contains (fmul I2 (fpow (fnormEdge (fclip (fhighGeo4 B 2) highCapExtI)) n))
            (2 * normalizedEdge (v 2) ^ n) := cmul cI2 (fhighPow_sound hn256 (he 2) ⟨(hdom 2).1, (hdom 2).2.trans (by norm_num)⟩)
        have ht3 : Contains (fmul I2 (fpow (fnormEdge (fclip (fhighGeo4 B 3) highCapExtI)) n))
            (2 * normalizedEdge (v 3) ^ n) := cmul cI2 (fhighPow_sound hn256 (he 3) ⟨(hdom 3).1, (hdom 3).2.trans (by norm_num)⟩)
        have nn (i : Fin 4) : 0 ≤ normalizedEdge (v i) ^ n := pow_nonneg (by unfold normalizedEdge; linarith [(hdom i).1]) n
        unfold fhighDirect at hdir; dsimp only at hdir; unfold sideHighPower
        split_ifs at hdir with c0 c1 c2 c3
        · exact (lt_of_separated hd hp0 c0).trans_le (by linarith [nn 0, nn 1, nn 2, nn 3])
        · exact (lt_of_separated hd (cadd hp0 ht0) c1).trans_le (by linarith [nn 1, nn 2, nn 3])
        · exact (lt_of_separated hd (cadd (cadd hp0 ht0) ht1) c2).trans_le (by linarith [nn 2, nn 3])
        · exact (lt_of_separated hd (cadd (cadd (cadd hp0 ht0) ht1) ht2) c3).trans_le (by linarith [nn 3])
        · linarith [lt_of_separated hd (cadd (cadd (cadd (cadd hp0 ht0) ht1) ht2) ht3) (of_decide_eq_true hdir)]
      · simp only [Bool.not_eq_true] at hdir
        simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hchk
        unfold fhighCenter at hchk; dsimp only at hchk
        have hdep_ge : ¬ dep < 10 := fun h => by rw [ite_eq_left h] at hchk; exact Bool.noConfusion hchk
        rw [ite_eq_right hdep_ge] at hchk
        have hcapc : ¬ (decide ((fcosPt (2 * (((B 0).lo + (B 0).hi) / 2))).lo < -1099511627776) ||
            decide (highCapHi < (fcosPt (2 * (((B 0).lo + (B 0).hi) / 2))).hi) ||
            decide ((fcosPt (2 * (((B 1).lo + (B 1).hi) / 2))).lo < -1099511627776) ||
            decide (highCapHi < (fcosPt (2 * (((B 1).lo + (B 1).hi) / 2))).hi) ||
            decide ((fmul (fcosPt (((B 0).lo + (B 0).hi) / 2)) (fcosPt (((B 2).lo + (B 2).hi) / 2))).lo < -1099511627776) ||
            decide (highCapHi < (fmul (fcosPt (((B 0).lo + (B 0).hi) / 2)) (fcosPt (((B 2).lo + (B 2).hi) / 2))).hi) ||
            decide ((fadd (fmul (fmul (fcosPt (((B 0).lo + (B 0).hi) / 2)) (fcosPt (((B 1).lo + (B 1).hi) / 2))) (fcosPt (((B 3).lo + (B 3).hi) / 2))) (fmul (fsinPt (((B 0).lo + (B 0).hi) / 2)) (fsinPt (((B 1).lo + (B 1).hi) / 2)))).lo < -1099511627776) ||
            decide (highCapHi < (fadd (fmul (fmul (fcosPt (((B 0).lo + (B 0).hi) / 2)) (fcosPt (((B 1).lo + (B 1).hi) / 2))) (fcosPt (((B 3).lo + (B 3).hi) / 2))) (fmul (fsinPt (((B 0).lo + (B 0).hi) / 2)) (fsinPt (((B 1).lo + (B 1).hi) / 2)))).hi)) = true := by
          intro hc; rw [if_pos hc] at hchk; exact Bool.noConfusion hchk
        rw [if_neg hcapc] at hchk
        let pI : Fin 4 → Int := fun j => ((B j).lo + (B j).hi) / 2
        let pPt : AngularPoint := fun j => (pI j : ℝ) / (grid : ℝ)
        have hp_inB : inBox B pPt := midPt_in_box hx
        obtain ⟨hpu0, hpa1, hpb1⟩ := boxOkB_nonempty hbok hp_inB
        have hG : (grid : ℝ) = 1099511627776 := by norm_num [grid]
        have hp_int (j : Fin 4) : 0 ≤ pI j ∧ pI j ≤ (if j.val < 2 then 549755813888 else 1099511627776) := by
          obtain ⟨hl0, hh0, hl1, hh1, hl2, hh2, hl3, hh3⟩ := of_decide_eq_true hbok
          fin_cases j
          · have hle : (B 0).lo ≤ (B 0).hi := by exact_mod_cast (hx 0).1.trans (hx 0).2
            change 0 ≤ ((B 0).lo + (B 0).hi) / 2 ∧ ((B 0).lo + (B 0).hi) / 2 ≤ 549755813888; omega
          · have hle : (B 1).lo ≤ (B 1).hi := by exact_mod_cast (hx 1).1.trans (hx 1).2
            change 0 ≤ ((B 1).lo + (B 1).hi) / 2 ∧ ((B 1).lo + (B 1).hi) / 2 ≤ 549755813888; omega
          · have hle : (B 2).lo ≤ (B 2).hi := by exact_mod_cast (hx 2).1.trans (hx 2).2
            change 0 ≤ ((B 2).lo + (B 2).hi) / 2 ∧ ((B 2).lo + (B 2).hi) / 2 ≤ 1099511627776; omega
          · have hle : (B 3).lo ≤ (B 3).hi := by exact_mod_cast (hx 3).1.trans (hx 3).2
            change 0 ≤ ((B 3).lo + (B 3).hi) / 2 ∧ ((B 3).lo + (B 3).hi) / 2 ≤ 1099511627776; omega
        have hcp (j : Fin 4) : Contains (fcosPt (pI j)) (angularCos (pPt j)) :=
          fcosPt_sound (hp_int j).1 (by have := (hp_int j).2; unfold grid; split_ifs at this <;> omega)
        have hsp (j : Fin 4) : Contains (fsinPt (pI j)) (angularSin (pPt j)) :=
          fsinPt_sound (hp_int j).1 (by have := (hp_int j).2; unfold grid; split_ifs at this <;> omega)
        have hc20 : Contains (fcosPt (2 * pI 0)) (Real.cos (2 * (Real.pi * pPt 0))) := by
          have h := fcosPt_sound (x := 2 * pI 0) (by have := (hp_int 0).1; omega)
            (by have := (hp_int 0).2; norm_num at this; unfold grid; omega)
          have he : ((2 * pI 0 : Int) : ℝ) / (grid : ℝ) = 2 * pPt 0 := by dsimp [pPt]; push_cast; ring
          simpa only [angularCos, he, mul_left_comm, mul_comm] using h
        have hs20 : Contains (fsinPt (2 * pI 0)) (Real.sin (2 * (Real.pi * pPt 0))) := by
          have h := fsinPt_sound (x := 2 * pI 0) (by have := (hp_int 0).1; omega)
            (by have := (hp_int 0).2; norm_num at this; unfold grid; omega)
          have he : ((2 * pI 0 : Int) : ℝ) / (grid : ℝ) = 2 * pPt 0 := by dsimp [pPt]; push_cast; ring
          simpa only [angularSin, he, mul_left_comm, mul_comm] using h
        have hc21 : Contains (fcosPt (2 * pI 1)) (Real.cos (2 * (Real.pi * pPt 1))) := by
          have h := fcosPt_sound (x := 2 * pI 1) (by have := (hp_int 1).1; omega)
            (by have := (hp_int 1).2; norm_num at this; unfold grid; omega)
          have he : ((2 * pI 1 : Int) : ℝ) / (grid : ℝ) = 2 * pPt 1 := by dsimp [pPt]; push_cast; ring
          simpa only [angularCos, he, mul_left_comm, mul_comm] using h
        have hs21 : Contains (fsinPt (2 * pI 1)) (Real.sin (2 * (Real.pi * pPt 1))) := by
          have h := fsinPt_sound (x := 2 * pI 1) (by have := (hp_int 1).1; omega)
            (by have := (hp_int 1).2; norm_num at this; unfold grid; omega)
          have he : ((2 * pI 1 : Int) : ℝ) / (grid : ℝ) = 2 * pPt 1 := by dsimp [pPt]; push_cast; ring
          simpa only [angularSin, he, mul_left_comm, mul_comm] using h
        let cV := highSideTerms (Real.pi * pPt 0) (Real.pi * pPt 1) (Real.pi * pPt 2) (Real.pi * pPt 3)
        let hI : Fin 4 → DInterval := fun j => fabs (fsub (B j) ⟨pI j, pI j⟩)
        let hR : Fin 4 → ℝ := fun j => ((hI j).hi : ℝ) / (grid : ℝ)
        let δ : Fin 4 → ℝ := fun j => x j - pPt j
        have hδ (j : Fin 4) : |δ j| ≤ hR j := by
          have hc := fabs_sound (csub (hx j) (contains_singleton (pI j)))
          exact (le_div_iff₀ cast_grid_pos).mpr (by
            have h2 := hc.2; change (grid : ℝ) * |δ j| ≤ ((hI j).hi : ℝ) at h2; linarith)
        have h_hi (j : Fin 4) : Contains (hI j) (hR j) := by
          have hc := fabs_sound (csub (hx j) (contains_singleton (pI j)))
          have hle : (hI j).lo ≤ (hI j).hi := by exact_mod_cast (hc.1.trans hc.2)
          unfold Contains; rw [mul_div_cancel₀ _ cast_grid_pos.ne']
          exact ⟨by exact_mod_cast hle, le_rfl⟩
        let G : Fin 4 → Fin 4 → ℝ := fun i j =>
          Real.pi * highRawG (Real.pi * pPt 0) (Real.pi * pPt 1) (Real.pi * pPt 2) (Real.pi * pPt 3) i j
        let dR : Fin 4 → ℝ := ![2 * hR 0, 2 * hR 1, hR 0 + hR 2, hR 0 + hR 1 + hR 3]
        let R : Fin 4 → ℝ := fun i => (Real.pi * dR i) ^ 2 / 2
        have hR_bound (i : Fin 4) : |v i - cV i - ∑ j : Fin 4, G i j * δ j| ≤ R i := by
          have hlin := highSide_linear (Real.pi * pPt 0) (Real.pi * pPt 1) (Real.pi * pPt 2) (Real.pi * pPt 3)
            (Real.pi * δ 0) (Real.pi * δ 1) (Real.pi * δ 2) (Real.pi * δ 3) i
          have hv_eq : highSideTerms (Real.pi * pPt 0 + Real.pi * δ 0) (Real.pi * pPt 1 + Real.pi * δ 1)
              (Real.pi * pPt 2 + Real.pi * δ 2) (Real.pi * pPt 3 + Real.pi * δ 3) i = v i := by
            congr 1 <;> (dsimp [δ]; ring)
          have hg_eq : highSideLinear (Real.pi * pPt 0) (Real.pi * pPt 1) (Real.pi * pPt 2) (Real.pi * pPt 3)
              (Real.pi * δ 0) (Real.pi * δ 1) (Real.pi * δ 2) (Real.pi * δ 3) i = ∑ j : Fin 4, G i j * δ j := by
            fin_cases i <;> simp [highSideLinear, G, highRawG, Fin.sum_univ_four] <;> ring
          rw [hv_eq, hg_eq] at hlin
          refine hlin.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ 2) (by norm_num))
          · fin_cases i <;> simp [highSideRadius] <;> positivity
          · have hdπ (j : Fin 4) : |Real.pi * δ j| ≤ Real.pi * hR j := by
              rw [abs_mul, abs_of_pos Real.pi_pos]; exact mul_le_mul_of_nonneg_left (hδ j) Real.pi_pos.le
            fin_cases i
            · change 2 * |Real.pi * δ 0| ≤ Real.pi * (2 * hR 0); linarith [hdπ 0]
            · change 2 * |Real.pi * δ 1| ≤ Real.pi * (2 * hR 1); linarith [hdπ 1]
            · change |Real.pi * δ 0| + |Real.pi * δ 2| ≤ Real.pi * (hR 0 + hR 2); linarith [hdπ 0, hdπ 2]
            · change |Real.pi * δ 0| + |Real.pi * δ 1| + |Real.pi * δ 3| ≤ Real.pi * (hR 0 + hR 1 + hR 3)
              linarith [hdπ 0, hdπ 1, hdπ 3]
        have hlow := centered_side_lower n hn0 lam (pPt 2) (pPt 3) v cV δ hR R G
          (fun i => (hdom i).1) (fun i => (highSideTerms_abs_le_one _ _ _ _ i).1) hδ hR_bound
        rw [show pPt 2 + pPt 3 - 1 + δ 2 + δ 3 = x 2 + x 3 - 1 by dsimp [δ]; ring] at hlow
        have hc0 : Contains (fcosPt (2 * pI 0)) (cV 0) := hc20
        have hc1 : Contains (fcosPt (2 * pI 1)) (cV 1) := hc21
        have hc2 : Contains (fmul (fcosPt (pI 0)) (fcosPt (pI 2))) (cV 2) := cmul (hcp 0) (hcp 2)
        have hc3 : Contains (fadd (fmul (fmul (fcosPt (pI 0)) (fcosPt (pI 1))) (fcosPt (pI 3)))
            (fmul (fsinPt (pI 0)) (fsinPt (pI 1)))) (cV 3) :=
          cadd (cmul (cmul (hcp 0) (hcp 1)) (hcp 3)) (cmul (hsp 0) (hsp 1))
        have hm0 : Contains (fhighSlope n (fcosPt (2 * pI 0))) (highWeight 0 * highSlope n (cV 0)) := by
          simpa [highWeight] using fhighSlope_sound hn256 hc0 (highSideTerms_abs_le_one _ _ _ _ 0)
        have hm1 : Contains (fmul Ihalf (fhighSlope n (fcosPt (2 * pI 1)))) (highWeight 1 * highSlope n (cV 1)) := by
          simpa [highWeight] using cmul cIhalf (fhighSlope_sound hn256 hc1 (highSideTerms_abs_le_one _ _ _ _ 1))
        have hm2 : Contains (fmul I2 (fhighSlope n (fmul (fcosPt (pI 0)) (fcosPt (pI 2)))))
            (highWeight 2 * highSlope n (cV 2)) := by
          simpa [highWeight] using cmul cI2 (fhighSlope_sound hn256 hc2 (highSideTerms_abs_le_one _ _ _ _ 2))
        have hm3 : Contains (fmul I2 (fhighSlope n (fadd (fmul (fmul (fcosPt (pI 0)) (fcosPt (pI 1))) (fcosPt (pI 3)))
            (fmul (fsinPt (pI 0)) (fsinPt (pI 1)))))) (highWeight 3 * highSlope n (cV 3)) := by
          simpa [highWeight] using cmul cI2 (fhighSlope_sound hn256 hc3 (highSideTerms_abs_le_one _ _ _ _ 3))
        have hf0 := cmul hlam (csub (cadd (contains_singleton (pI 2)) (contains_singleton (pI 3))) cI1)
        have hf1 := cadd hf0 (fhighPow_sound hn256 hc0 (highSideTerms_abs_le_one _ _ _ _ 0))
        have hf2 := cadd hf1 (cmul cIhalf (fhighPow_sound hn256 hc1 (highSideTerms_abs_le_one _ _ _ _ 1)))
        have hf3 := cadd hf2 (cmul cI2 (fhighPow_sound hn256 hc2 (highSideTerms_abs_le_one _ _ _ _ 2)))
        have hf4 := cadd hf3 (cmul cI2 (fhighPow_sound hn256 hc3 (highSideTerms_abs_le_one _ _ _ _ 3)))
        have hd0 : Contains (ftimesInt (hI 0) 2) (dR 0) := by
          have h := ctimes (h_hi 0) 2; rw [show hR 0 * ((2 : ℤ) : ℝ) = dR 0 by simp [dR]; ring] at h; exact h
        have hd1 : Contains (ftimesInt (hI 1) 2) (dR 1) := by
          have h := ctimes (h_hi 1) 2; rw [show hR 1 * ((2 : ℤ) : ℝ) = dR 1 by simp [dR]; ring] at h; exact h
        have hd2 : Contains (fadd (hI 0) (hI 2)) (dR 2) := cadd (h_hi 0) (h_hi 2)
        have hd3 : Contains (fadd (fadd (hI 0) (hI 1)) (hI 3)) (dR 3) := cadd (cadd (h_hi 0) (h_hi 1)) (h_hi 3)
        have hr0 := fdiv2_sound (cmul (fabs_sound hm0) (fsq_sound (cmul pi_bounds_sound hd0)))
        have hr1 := fdiv2_sound (cmul (fabs_sound hm1) (fsq_sound (cmul pi_bounds_sound hd1)))
        have hr2 := fdiv2_sound (cmul (fabs_sound hm2) (fsq_sound (cmul pi_bounds_sound hd2)))
        have hr3 := fdiv2_sound (cmul (fabs_sound hm3) (fsq_sound (cmul pi_bounds_sound hd3)))
        have hfR := csub (csub (csub (csub hf4 hr0) hr1) hr2) hr3
        have hs0_2 : Contains (fneg (ftimesInt (fsinPt (2 * pI 0)) 2))
            (highRawG (Real.pi * pPt 0) (Real.pi * pPt 1) (Real.pi * pPt 2) (Real.pi * pPt 3) 0 0) := by
          simpa [highRawG, mul_comm] using cneg (ctimes hs20 2)
        have hs1_2 : Contains (fneg (ftimesInt (fsinPt (2 * pI 1)) 2))
            (highRawG (Real.pi * pPt 0) (Real.pi * pPt 1) (Real.pi * pPt 2) (Real.pi * pPt 3) 1 1) := by
          simpa [highRawG, mul_comm] using cneg (ctimes hs21 2)
        have hg0 := cmul (cadd (cadd (cmul hm0 hs0_2) (cmul hm2 (cmul (cneg (hsp 0)) (hcp 2))))
            (cmul hm3 (cadd (cmul (cmul (cneg (hsp 0)) (hcp 1)) (hcp 3)) (cmul (hcp 0) (hsp 1))))) pi_bounds_sound
        have hg1 := cmul (cadd (cmul hm1 hs1_2)
            (cmul hm3 (cadd (cmul (cmul (cneg (hcp 0)) (hsp 1)) (hcp 3)) (cmul (hsp 0) (hcp 1))))) pi_bounds_sound
        have hg2 := cadd (cmul (cmul hm2 (cmul (cneg (hcp 0)) (hsp 2))) pi_bounds_sound) hlam
        have hg3 := cadd (cmul (cmul hm3 (cmul (cmul (cneg (hcp 0)) (hcp 1)) (hsp 3))) pi_bounds_sound) hlam
        have hgt0 : Contains _ (|highCenterSlope n cV G lam 0| * hR 0) :=
          cmul (fabs_sound (by convert hg0 using 1; simp [highCenterSlope, highAngleWeight, G, highRawG, Fin.sum_univ_four, angularCos, angularSin, sideT3a]; ring)) (h_hi 0)
        have hgt1 : Contains _ (|highCenterSlope n cV G lam 1| * hR 1) :=
          cmul (fabs_sound (by convert hg1 using 1; simp [highCenterSlope, highAngleWeight, G, highRawG, Fin.sum_univ_four, angularCos, angularSin, sideT3b]; ring)) (h_hi 1)
        have hgt2 : Contains _ (|highCenterSlope n cV G lam 2| * hR 2) :=
          cmul (fabs_sound (by convert hg2 using 1; simp [highCenterSlope, highAngleWeight, G, highRawG, Fin.sum_univ_four, angularCos, angularSin]; ring)) (h_hi 2)
        have hgt3 : Contains _ (|highCenterSlope n cV G lam 3| * hR 3) :=
          cmul (fabs_sound (by convert hg3 using 1; simp [highCenterSlope, highAngleWeight, G, highRawG, Fin.sum_univ_four, angularCos, angularSin, sideT3y]; ring)) (h_hi 3)
        have hres := csub (csub (csub (csub hfR hgt0) hgt1) hgt2) hgt3
        have hlt := lt_of_separated hd hres (of_decide_eq_true hchk)
        have hrw : lam * (pPt 2 + pPt 3 - 1) + normalizedEdge (cV 0) ^ n + 1 / 2 * normalizedEdge (cV 1) ^ n +
            2 * normalizedEdge (cV 2) ^ n + 2 * normalizedEdge (cV 3) ^ n -
            |highWeight 0 * highSlope n (cV 0)| * (Real.pi * dR 0) ^ 2 / 2 -
            |highWeight 1 * highSlope n (cV 1)| * (Real.pi * dR 1) ^ 2 / 2 -
            |highWeight 2 * highSlope n (cV 2)| * (Real.pi * dR 2) ^ 2 / 2 -
            |highWeight 3 * highSlope n (cV 3)| * (Real.pi * dR 3) ^ 2 / 2 -
            |highCenterSlope n cV G lam 0| * hR 0 - |highCenterSlope n cV G lam 1| * hR 1 -
            |highCenterSlope n cV G lam 2| * hR 2 - |highCenterSlope n cV G lam 3| * hR 3 =
            sideHighPower n cV + lam * (pPt 2 + pPt 3 - 1) -
              (∑ i : Fin 4, |highWeight i * highSlope n (cV i)| * R i) -
              (∑ j : Fin 4, |highCenterSlope n cV G lam j| * hR j) := by
          simp only [sideHighPower, R, Fin.sum_univ_four]; ring
        linarith

/-! ### Fast low-order checker (`n ∈ {5, 8, 12, 17}` with bumped anchor targets) -/

structure LowParams where
  exp : Nat
  lamI : DInterval
  muI : DInterval
  nuI : DInterval
  c1I : DInterval
  c2I : DInterval
  c3I : DInterval
  qCoeffs : List DInterval
  target : DInterval

def LowParams.Sound (j : LowRow) (p : LowParams) (d : ℝ) : Prop :=
  p.exp = lowExponent j ∧
  Contains p.lamI (lowLambda j) ∧
  Contains p.muI (lowMu j) ∧
  Contains p.nuI (lowNu j) ∧
  Contains p.c1I (cubicCoeffs j 1) ∧
  Contains p.c2I (cubicCoeffs j 2) ∧
  Contains p.c3I (cubicCoeffs j 3) ∧
  p.qCoeffs.length = (quotientCoeffs j).length ∧
  List.Forall₂ Contains p.qCoeffs (quotientCoeffs j) ∧
  Contains p.target d

def fhorner (cs : List DInterval) (U : DInterval) : DInterval :=
  match cs with
  | [] => I0
  | a :: tail => fadd a (fmul U (fhorner tail U))

private lemma fhorner_sound {cs : List DInterval} {rs : List ℝ} {U : DInterval} {u : ℝ}
    (h : List.Forall₂ Contains cs rs) (hu : Contains U u) :
    Contains (fhorner cs U) (horner rs u) := by
  induction h with
  | nil => exact cI0
  | cons ha _ ih => exact cadd ha (cmul hu ih)

def fscaled (T : DInterval) : DInterval :=
  fnonneg (fmul I3_4 (fadd I1 (fclip T Iunit)))

private lemma fscaled_sound {T : DInterval} {t : ℝ} (ht : Contains T t) (hu : -1 ≤ t ∧ t ≤ 1) :
    Contains (fscaled T) (scaledDot t) := by
  rw [show fscaled T = nonnegI (mul I3_4 (add I1 (clip T Iunit))) by
    unfold fscaled; rw [fnonneg_eq, fmul_eq, fadd_eq, fclip_eq]]
  apply contains_nonnegI
  · exact contains_mul cI3_4 (contains_add cI1 (contains_clip ht (contains_unitI hu)))
  · unfold scaledDot; linarith [hu.1]

def frem (p : LowParams) (T : DInterval) : DInterval :=
  let u := fscaled T
  let a := fsub u I3_20
  let b := fsub u I141_160
  fmul (fmul (fsq a) (fsq b)) (fhorner p.qCoeffs u)

private lemma frem_sound {j : LowRow} {p : LowParams} {d : ℝ} (hp : p.Sound j d)
    {T : DInterval} {t : ℝ} (ht : Contains T t) (hu : -1 ≤ t ∧ t ≤ 1) :
    Contains (frem p T) (residue j t) := by
  have hx := fscaled_sound ht hu
  have ha := csub hx cI3_20
  have hb := csub hx cI141_160
  have hq := fhorner_sound hp.2.2.2.2.2.2.2.2.1 hx
  exact cmul (cmul (fsq_sound ha) (fsq_sound hb)) hq

def fremSlope (p : LowParams) (T : DInterval) : DInterval :=
  let u := fscaled T
  let fd := ftimesInt (fmul (fpow u (p.exp - 1)) I3_4) (p.exp : Int)
  fsub (fsub fd p.c1I) (fmul T (fadd (ftimesInt p.c2I 2) (fmul (ftimesInt p.c3I 3) T)))

private lemma fremSlope_sound {j : LowRow} {p : LowParams} {d : ℝ} (hp : p.Sound j d)
    {T : DInterval} {t : ℝ} (ht : Contains T t) (hu : -1 ≤ t ∧ t ≤ 1) :
    Contains (fremSlope p T) (remainderSlope j t) := by
  have hu_ := fscaled_sound ht hu
  have he : p.exp < 256 := by rw [hp.1]; fin_cases j <;> decide
  have hpw := fpow_sound hu_ (by unfold scaledDot; linarith [hu.1]) (by omega : p.exp - 1 < 256)
  have hfd : Contains (ftimesInt (fmul (fpow (fscaled T) (p.exp - 1)) I3_4) (p.exp : Int))
      (lowPowerSlope j t) := by
    have h := ctimes (cmul hpw cI3_4) (p.exp : Int)
    have hEq : scaledDot t ^ (p.exp - 1) * (3 / 4 : ℝ) * ((p.exp : Int) : ℝ) = lowPowerSlope j t := by
      rw [hp.1]; unfold lowPowerSlope; push_cast; ring
    rwa [hEq] at h
  have hc := cadd (ctimes hp.2.2.2.2.2.1 2) (cmul (ctimes hp.2.2.2.2.2.2.1 3) ht)
  have hsub := csub (csub hfd hp.2.2.2.2.1) (cmul ht hc)
  have hEq : lowPowerSlope j t - cubicCoeffs j 1 -
      t * (cubicCoeffs j 2 * ((2 : Int) : ℝ) + cubicCoeffs j 3 * ((3 : Int) : ℝ) * t) =
      remainderSlope j t := by
    unfold remainderSlope cubicSlope; push_cast; ring
  rwa [hEq] at hsub

def fsideEval (B : AngularBox) : Fin 9 → DInterval :=
  let u := fcos256 (B 0); let v := fcos256 (B 1)
  let w := fmul (fsin256 (B 0)) (fsin256 (B 1))
  let p := fmul (fmul u v) (fcos256 (B 3))
  let xy := fadd (B 2) (B 3)
  let cxy := fcxy256 xy
  ![fcos256 (fadd (B 0) (B 0)), fcos256 (fadd (B 1) (B 1)), fmul u (fcos256 (B 2)),
    fadd p w, fsub p w, fmul v cxy, cxy, fmul u (fcos256 (B 3)), v]

private lemma fsideEval_sound {B : AngularBox} {x : AngularPoint}
    (hx : inBox B x) (hu0 : boxInUnit x) (ha1 : x 0 ≤ 1 / 2) (hb1 : x 1 ≤ 1 / 2) (i : Fin 9) :
    Contains (fsideEval B i) (sideAux x i) := by
  have hu := fcos256_sound (hx 0) (hu0 0).1 (hu0 0).2
  have hv := fcos256_sound (hx 1) (hu0 1).1 (hu0 1).2
  have hw := cmul (fsin256_sound (hx 0) (hu0 0).1 (hu0 0).2) (fsin256_sound (hx 1) (hu0 1).1 (hu0 1).2)
  have hcx := fcos256_sound (hx 2) (hu0 2).1 (hu0 2).2
  have hcy := fcos256_sound (hx 3) (hu0 3).1 (hu0 3).2
  have hp := cmul (cmul hu hv) hcy
  have hcxy := fcxy256_sound (cadd (hx 2) (hx 3)) (by linarith [(hu0 2).1, (hu0 3).1])
    (by linarith [(hu0 2).2, (hu0 3).2])
  fin_cases i
  · exact fcos256_sound (cadd (hx 0) (hx 0)) (by linarith [(hu0 0).1]) (by linarith)
  · exact fcos256_sound (cadd (hx 1) (hx 1)) (by linarith [(hu0 1).1]) (by linarith)
  · exact cmul hu hcx
  · exact cadd hp hw
  · exact csub hp hw
  · exact cmul hv hcxy
  · exact hcxy
  · exact cmul hu hcy
  · exact hv

def flowDirect (p : LowParams) (e : Fin 9 → DInterval) (B : AngularBox) : Bool :=
  let h0 := fmul p.lamI (fsub (fadd (B 2) (B 3)) I1)
  let h1 := fsub h0 (fmul p.nuI (fsub (fadd (e 0) (fdiv2 (e 1))) I1_6))
  let h2 := fadd h1 (fmul p.muI (e 6))
  let h3 := fadd h2 (fmul (fadd p.muI p.muI) (e 7))
  let a0 := fadd h3 (fmul p.muI (e 8))
  if p.target.hi < a0.lo then true else
  let a1 := fadd a0 (frem p (fclip (e 0) lowCapExtI))
  if p.target.hi < a1.lo then true else
  let a2 := fadd a1 (fmul Ihalf (frem p (fclip (e 1) lowCapExtI)))
  if p.target.hi < a2.lo then true else
  let a3 := fadd a2 (fmul I2 (frem p (fclip (e 2) lowCapExtI)))
  if p.target.hi < a3.lo then true else
  let a4 := fadd a3 (fmul I2 (frem p (fclip (e 3) lowCapExtI)))
  if p.target.hi < a4.lo then true else
  let a5 := fadd a4 (fmul I2 (frem p (fclip (e 4) lowCapExtI)))
  if p.target.hi < a5.lo then true else
  let a6 := fadd a5 (fmul I2 (frem p (fclip (e 5) lowCapExtI)))
  decide (p.target.hi < a6.lo)

def flowCenter (p : LowParams) (e : Fin 9 → DInterval) (B : AngularBox) (dep : Nat) : Bool :=
  if dep < 10 then false
  else
  let p0 := ((B 0).lo + (B 0).hi) / 2
  let p1 := ((B 1).lo + (B 1).hi) / 2
  let p2 := ((B 2).lo + (B 2).hi) / 2
  let p3 := ((B 3).lo + (B 3).hi) / 2
  let u := fcosPt p0; let z := fsinPt p0
  let v := fcosPt p1; let w := fsinPt p1
  let cx := fcosPt p2; let sx := fsinPt p2
  let cy := fcosPt p3; let sy := fsinPt p3
  let c20 := fcosPt (2 * p0); let s20 := fsinPt (2 * p0)
  let c21 := fcosPt (2 * p1); let s21 := fsinPt (2 * p1)
  let pxy : DInterval := ⟨p2 + p3, p2 + p3⟩
  let cz := fcxy256 pxy; let sz := fsy256 pxy
  let uv := fmul u v; let zw := fmul z w; let uvy := fmul uv cy
  let c0 := c20; let c1 := c21; let c2 := fmul u cx
  let c3 := fadd uvy zw; let c4 := fsub uvy zw; let c5 := fmul v cz
  let c6 := cz; let c7 := fmul u cy; let c8 := v
  if c0.lo < -1099511627776 || lowCapHi < c0.hi ||
     c1.lo < -1099511627776 || lowCapHi < c1.hi ||
     c2.lo < -1099511627776 || lowCapHi < c2.hi ||
     c3.lo < -1099511627776 || lowCapHi < c3.hi ||
     c4.lo < -1099511627776 || lowCapHi < c4.hi ||
     c5.lo < -1099511627776 || lowCapHi < c5.hi then false
  else
  let h0 := fabs (fsub (B 0) ⟨p0, p0⟩)
  let h1 := fabs (fsub (B 1) ⟨p1, p1⟩)
  let h2 := fabs (fsub (B 2) ⟨p2, p2⟩)
  let h3 := fabs (fsub (B 3) ⟨p3, p3⟩)
  let d0 := ftimesInt h0 2; let d1 := ftimesInt h1 2; let d2 := fadd h0 h2
  let d3 := fadd (fadd h0 h1) h3; let d4 := d3; let d5 := fadd (fadd h1 h2) h3
  let d6 := fadd h2 h3; let d7 := fadd h0 h3; let d8 := h1
  let f0 := fadd (fmul p.lamI (fsub (fadd ⟨p2, p2⟩ ⟨p3, p3⟩) I1)) (fmul p.nuI I1_6)
  let stepRem (wi ci ei di : DInterval) (subNu : Bool) : DInterval × DInterval :=
    let rawV := fmul (frem p ci) wi
    let rawS := fmul (fremSlope p ci) wi
    let ce := fclip ei lowCapExtI
    let valV :=
      if node7_40Hi ≤ ce.lo then rawV
      else
        let mm := fabs (fsub ce ci)
        let lb := fadd p.c2I (fmul p.c3I (fadd (ftimesInt ci 2) ⟨ce.hi, ce.hi⟩))
        if 0 < lb.hi then fsub rawV (fmul (fmul wi (fsq mm)) ⟨lb.hi, lb.hi⟩) else rawV
    let val := if subNu then fsub valV (fmul (fmul p.nuI wi) ci) else valV
    let sl  := if subNu then fsub rawS (fmul p.nuI wi) else rawS
    (fsub val (fdiv2 (fmul (fabs sl) (fsq (fmul piBounds di)))), sl)
  let (v0, m0) := stepRem I1 c0 (e 0) d0 true
  let (v1, m1) := stepRem Ihalf c1 (e 1) d1 true
  let (v2, m2) := stepRem I2 c2 (e 2) d2 false
  let (v3, m3) := stepRem I2 c3 (e 3) d3 false
  let (v4, m4) := stepRem I2 c4 (e 4) d4 false
  let (v5, m5) := stepRem I2 c5 (e 5) d5 false
  let stepLin (wi ci di : DInterval) : DInterval :=
    fsub (fmul wi ci) (fdiv2 (fmul (fabs wi) (fsq (fmul piBounds di))))
  let m6 := p.muI; let m7 := fadd p.muI p.muI; let m8 := p.muI
  let v6 := stepLin m6 c6 d6
  let v7 := stepLin m7 c7 d7
  let v8 := stepLin m8 c8 d8
  let fR := fadd (fadd (fadd (fadd (fadd (fadd (fadd (fadd (fadd f0 v0) v1) v2) v3) v4) v5) v6) v7) v8
  let nzvc := fmul (fmul (fneg z) v) cy
  let nuwc := fmul (fmul (fneg u) w) cy
  let g30 := fadd nzvc (fmul u w); let g31 := fadd nuwc (fmul z v)
  let g40 := fsub nzvc (fmul u w); let g41 := fsub nuwc (fmul z v)
  let nuvs := fmul (fneg uv) sy
  let nvsz := fmul (fneg v) sz
  let g0 := fadd (fadd (fadd (fadd (fmul m0 (fneg (ftimesInt s20 2))) (fmul m2 (fmul (fneg z) cx)))
              (fmul m3 g30)) (fmul m4 g40)) (fmul m7 (fmul (fneg z) cy))
  let g1 := fadd (fadd (fadd (fadd (fmul m1 (fneg (ftimesInt s21 2))) (fmul m3 g31))
              (fmul m4 g41)) (fmul m5 (fmul (fneg w) cz))) (fmul m8 (fneg w))
  let g2 := fadd (fadd (fmul m2 (fmul (fneg u) sx)) (fmul m5 nvsz)) (fmul m6 (fneg sz))
  let g3 := fadd (fadd (fadd (fadd (fmul m3 nuvs) (fmul m4 nuvs)) (fmul m5 nvsz))
              (fmul m6 (fneg sz))) (fmul m7 (fmul (fneg u) sy))
  let gt0 := fmul (fabs (fmul g0 piBounds)) h0
  let gt1 := fmul (fabs (fmul g1 piBounds)) h1
  let gt2 := fmul (fabs (fadd (fmul g2 piBounds) p.lamI)) h2
  let gt3 := fmul (fabs (fadd (fmul g3 piBounds) p.lamI)) h3
  let res := fsub (fsub (fsub (fsub fR gt0) gt1) gt2) gt3
  decide (p.target.hi < res.lo)

def flowLeafCheck (p : LowParams) (B : AngularBox) (dep : Nat) : Bool :=
  if !boxOkB B then false
  else
  let e := fsideEval B
  if decide (lowCapHi < (e 0).lo) || decide (lowCapHi < (e 1).lo) ||
     decide (lowCapHi < (e 2).lo) || decide (lowCapHi < (e 3).lo) ||
     decide (lowCapHi < (e 4).lo) || decide (lowCapHi < (e 5).lo) then true
  else if flowDirect p e B then true
  else flowCenter p e B dep

private lemma sideT3_neg_linear (a b y A B Y : ℝ) :
    |(Real.cos (a + A) * Real.cos (b + B) * Real.cos (y + Y) - Real.sin (a + A) * Real.sin (b + B)) -
     (Real.cos a * Real.cos b * Real.cos y - Real.sin a * Real.sin b) -
     (A * (-(Real.sin a) * Real.cos b * Real.cos y - Real.cos a * Real.sin b) +
      B * (-(Real.cos a) * Real.sin b * Real.cos y - Real.sin a * Real.cos b) +
      Y * (-(Real.cos a) * Real.cos b * Real.sin y))| ≤ (|A| + |B| + |Y|) ^ 2 / 2 := by
  have h := sideT3_linear_error a (-b) y A (-B) Y
  have h1 : sideT3 (a + A) (-b + -B) (y + Y) =
      Real.cos (a + A) * Real.cos (b + B) * Real.cos (y + Y) - Real.sin (a + A) * Real.sin (b + B) := by
    unfold sideT3
    rw [show -b + -B = -(b + B) by ring, Real.cos_neg, Real.sin_neg]; ring
  have h2 : sideT3 a (-b) y = Real.cos a * Real.cos b * Real.cos y - Real.sin a * Real.sin b := by
    unfold sideT3; rw [Real.cos_neg, Real.sin_neg]; ring
  have h3 : A * sideT3a a (-b) y + -B * sideT3b a (-b) y + Y * sideT3y a (-b) y =
      A * (-(Real.sin a) * Real.cos b * Real.cos y - Real.cos a * Real.sin b) +
      B * (-(Real.cos a) * Real.sin b * Real.cos y - Real.sin a * Real.cos b) +
      Y * (-(Real.cos a) * Real.cos b * Real.sin y) := by
    unfold sideT3a sideT3b sideT3y; rw [Real.cos_neg, Real.sin_neg]; ring
  rw [h1, h2, h3, abs_neg] at h
  exact h

private lemma low_tangent_aux (j : LowRow) {c t : ℝ} (hc : -1 ≤ c) (ht : -1 ≤ t) :
    scaledDot c ^ lowExponent j + lowPowerSlope j c * (t - c) ≤ scaledDot t ^ lowExponent j := by
  have hn : 0 < lowExponent j := by unfold lowExponent; omega
  have h := high_tangent hn hc ht
  simpa [scaledDot, normalizedEdge, lowPowerSlope, highSlope, mul_assoc, mul_left_comm, mul_comm] using h

private lemma low_geom_sound (pPt x : AngularPoint) (hR : Fin 4 → ℝ)
    (hδ : ∀ j, |x j - pPt j| ≤ hR j) :
    let δ : Fin 4 → ℝ := fun j => x j - pPt j
    let a := Real.pi * pPt 0; let b := Real.pi * pPt 1
    let xx := Real.pi * pPt 2; let yy := Real.pi * pPt 3
    let G : Fin 9 → Fin 4 → ℝ := fun i j => Real.pi *
      (![![-(2 * Real.sin (2 * a)), 0, 0, 0],
         ![0, -(2 * Real.sin (2 * b)), 0, 0],
         ![-(Real.sin a) * Real.cos xx, 0, -(Real.cos a) * Real.sin xx, 0],
         ![sideT3a a b yy, sideT3b a b yy, 0, sideT3y a b yy],
         ![-(Real.sin a) * Real.cos b * Real.cos yy - Real.cos a * Real.sin b,
           -(Real.cos a) * Real.sin b * Real.cos yy - Real.sin a * Real.cos b, 0,
           -(Real.cos a) * Real.cos b * Real.sin yy],
         ![0, -(Real.sin b) * Real.cos (xx + yy), -(Real.cos b) * Real.sin (xx + yy), -(Real.cos b) * Real.sin (xx + yy)],
         ![0, 0, -Real.sin (xx + yy), -Real.sin (xx + yy)],
         ![-(Real.sin a) * Real.cos yy, 0, 0, -(Real.cos a) * Real.sin yy],
         ![0, -Real.sin b, 0, 0]] : Fin 9 → Fin 4 → ℝ) i j
    let dR : Fin 9 → ℝ :=
      ![2 * hR 0, 2 * hR 1, hR 0 + hR 2, hR 0 + hR 1 + hR 3, hR 0 + hR 1 + hR 3,
        hR 1 + hR 2 + hR 3, hR 2 + hR 3, hR 0 + hR 3, hR 1]
    ∀ i : Fin 9, |sideAux x i - sideAux pPt i - ∑ j : Fin 4, G i j * δ j| ≤ (Real.pi * dR i) ^ 2 / 2 := by
  intro δ a b xx yy G dR i
  have hpi := Real.pi_pos.le
  have hd (j : Fin 4) : |Real.pi * δ j| ≤ Real.pi * hR j := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; exact mul_le_mul_of_nonneg_left (hδ j) hpi
  have hadd (j : Fin 4) : Real.pi * pPt j + Real.pi * δ j = Real.pi * x j := by dsimp [δ]; ring
  have hadd2 (j : Fin 4) : 2 * (Real.pi * pPt j) + 2 * (Real.pi * δ j) = Real.pi * (x j + x j) := by dsimp [δ]; ring
  have hxy : xx + yy + (Real.pi * δ 2 + Real.pi * δ 3) = Real.pi * (x 2 + x 3) := by dsimp [xx, yy, δ]; ring
  have hlin_bound {r s : ℝ} (hr0 : 0 ≤ r) (hrs : r ≤ s) : r ^ 2 / 2 ≤ s ^ 2 / 2 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hr0 hrs 2) (by norm_num)
  fin_cases i
  · have h := cosine_linear_error (2 * a) (2 * (Real.pi * δ 0))
    rw [show 2 * a + 2 * (Real.pi * δ 0) = Real.pi * (x 0 + x 0) from hadd2 0,
        show 2 * a = Real.pi * (pPt 0 + pPt 0) by dsimp [a]; ring] at h
    refine (by convert h using 2; simp [sideAux, angularCos, G, a, Fin.sum_univ_four]; ring : _ ≤ _).trans ?_
    refine (div_le_div_of_nonneg_right (sq_le_sq.mpr ?_) (by norm_num))
    rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le (by change 0 ≤ 2 * hR 0; linarith [abs_nonneg (δ 0), hδ 0])),
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    change 2 * |Real.pi * δ 0| ≤ Real.pi * (2 * hR 0); linarith [hd 0]
  · have h := cosine_linear_error (2 * b) (2 * (Real.pi * δ 1))
    rw [show 2 * b + 2 * (Real.pi * δ 1) = Real.pi * (x 1 + x 1) from hadd2 1,
        show 2 * b = Real.pi * (pPt 1 + pPt 1) by dsimp [b]; ring] at h
    refine (by convert h using 2; simp [sideAux, angularCos, G, b, Fin.sum_univ_four]; ring : _ ≤ _).trans ?_
    refine (div_le_div_of_nonneg_right (sq_le_sq.mpr ?_) (by norm_num))
    rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le (by change 0 ≤ 2 * hR 1; linarith [abs_nonneg (δ 1), hδ 1])),
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    change 2 * |Real.pi * δ 1| ≤ Real.pi * (2 * hR 1); linarith [hd 1]
  · have h := cosine_product_linear_error a xx (Real.pi * δ 0) (Real.pi * δ 2)
    rw [hadd 0, hadd 2] at h
    refine (by convert h using 2; simp [sideAux, angularCos, G, a, xx, Fin.sum_univ_four]; ring : _ ≤ _).trans ?_
    exact hlin_bound (by positivity) (by change _ ≤ Real.pi * (hR 0 + hR 2); linarith [hd 0, hd 2])
  · have h := sideT3_linear_error a b yy (Real.pi * δ 0) (Real.pi * δ 1) (Real.pi * δ 3)
    rw [hadd 0, hadd 1, hadd 3] at h
    refine (by convert h using 2; simp [sideAux, sideT3, angularCos, angularSin, G, a, b, yy, Fin.sum_univ_four]; ring : _ ≤ _).trans ?_
    exact hlin_bound (by positivity) (by change _ ≤ Real.pi * (hR 0 + hR 1 + hR 3); linarith [hd 0, hd 1, hd 3])
  · have h := sideT3_neg_linear a b yy (Real.pi * δ 0) (Real.pi * δ 1) (Real.pi * δ 3)
    rw [hadd 0, hadd 1, hadd 3] at h
    refine (by convert h using 2; simp [sideAux, angularCos, angularSin, G, a, b, yy, Fin.sum_univ_four]; ring : _ ≤ _).trans ?_
    exact hlin_bound (by positivity) (by change _ ≤ Real.pi * (hR 0 + hR 1 + hR 3); linarith [hd 0, hd 1, hd 3])
  · have h := cosine_product_linear_error b (xx + yy) (Real.pi * δ 1) (Real.pi * δ 2 + Real.pi * δ 3)
    rw [hadd 1, hxy, show xx + yy = Real.pi * (pPt 2 + pPt 3) by dsimp [xx, yy]; ring] at h
    refine (by convert h using 2; simp [sideAux, angularCos, G, b, xx, yy, Fin.sum_univ_four]; ring : _ ≤ _).trans ?_
    exact hlin_bound (by positivity) (by
      have ht := abs_add_le (Real.pi * δ 2) (Real.pi * δ 3)
      change _ ≤ Real.pi * (hR 1 + hR 2 + hR 3); linarith [hd 1, hd 2, hd 3, ht])
  · have h := cosine_linear_error (xx + yy) (Real.pi * δ 2 + Real.pi * δ 3)
    rw [hxy, show xx + yy = Real.pi * (pPt 2 + pPt 3) by dsimp [xx, yy]; ring] at h
    refine (by convert h using 2; simp [sideAux, angularCos, G, xx, yy, Fin.sum_univ_four]; ring : _ ≤ _).trans ?_
    have ht := abs_add_le (Real.pi * δ 2) (Real.pi * δ 3)
    have h1 : |Real.pi * δ 2 + Real.pi * δ 3| ≤ Real.pi * dR 6 := by
      change _ ≤ Real.pi * (hR 2 + hR 3); linarith [hd 2, hd 3, ht]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at hsq
    exact div_le_div_of_nonneg_right hsq (by norm_num)
  · have h := cosine_product_linear_error a yy (Real.pi * δ 0) (Real.pi * δ 3)
    rw [hadd 0, hadd 3] at h
    refine (by convert h using 2; simp [sideAux, angularCos, G, a, yy, Fin.sum_univ_four]; ring : _ ≤ _).trans ?_
    exact hlin_bound (by positivity) (by change _ ≤ Real.pi * (hR 0 + hR 3); linarith [hd 0, hd 3])
  · have h := cosine_linear_error b (Real.pi * δ 1)
    rw [hadd 1] at h
    refine (by convert h using 2; simp [sideAux, angularCos, G, b, Fin.sum_univ_four]; ring : _ ≤ _).trans ?_
    have h1 : |Real.pi * δ 1| ≤ Real.pi * dR 8 := by change _ ≤ Real.pi * hR 1; exact hd 1
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at hsq
    exact div_le_div_of_nonneg_right hsq (by norm_num)

private lemma sideAux_abs_le_one (x : AngularPoint) (i : Fin 9) :
    -1 ≤ sideAux x i ∧ sideAux x i ≤ 1 := by
  have hprod (c1 c2 : ℝ) (h1 : |c1| ≤ 1) (h2 : |c2| ≤ 1) : |c1 * c2| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans h1
  fin_cases i
  · exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  · exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  · exact abs_le.mp (hprod _ _ (Real.abs_cos_le_one _) (Real.abs_cos_le_one _))
  · exact abs_le.mp (by
      change |Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) * Real.cos (Real.pi * x 3) +
        Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1)| ≤ 1
      have h1 := sq_nonneg (|Real.cos (Real.pi * x 0)| - |Real.cos (Real.pi * x 1)|)
      have h2 := sq_nonneg (|Real.sin (Real.pi * x 0)| - |Real.sin (Real.pi * x 1)|)
      have h3 : |Real.sin (Real.pi * x 0)|^2 + |Real.cos (Real.pi * x 0)|^2 = 1 := by simp [sq_abs, Real.sin_sq_add_cos_sq]
      have h4 : |Real.sin (Real.pi * x 1)|^2 + |Real.cos (Real.pi * x 1)|^2 = 1 := by simp [sq_abs, Real.sin_sq_add_cos_sq]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul]
      have hc_ := mul_le_of_le_one_right
        (mul_nonneg (abs_nonneg (Real.cos (Real.pi * x 0))) (abs_nonneg (Real.cos (Real.pi * x 1))))
        (Real.abs_cos_le_one (Real.pi * x 3))
      have hcs : |Real.cos (Real.pi * x 0)| * |Real.cos (Real.pi * x 1)| +
          |Real.sin (Real.pi * x 0)| * |Real.sin (Real.pi * x 1)| ≤ 1 := by
        nlinarith only [h1, h2, h3, h4]
      exact (add_le_add hc_ le_rfl).trans hcs)
  · exact abs_le.mp (by
      change |Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) * Real.cos (Real.pi * x 3) -
        Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1)| ≤ 1
      have h1 := sq_nonneg (|Real.cos (Real.pi * x 0)| - |Real.cos (Real.pi * x 1)|)
      have h2 := sq_nonneg (|Real.sin (Real.pi * x 0)| - |Real.sin (Real.pi * x 1)|)
      have h3 : |Real.sin (Real.pi * x 0)|^2 + |Real.cos (Real.pi * x 0)|^2 = 1 := by simp [sq_abs, Real.sin_sq_add_cos_sq]
      have h4 : |Real.sin (Real.pi * x 1)|^2 + |Real.cos (Real.pi * x 1)|^2 = 1 := by simp [sq_abs, Real.sin_sq_add_cos_sq]
      refine (abs_sub _ _).trans ?_
      simp only [abs_mul]
      have hc_ := mul_le_of_le_one_right
        (mul_nonneg (abs_nonneg (Real.cos (Real.pi * x 0))) (abs_nonneg (Real.cos (Real.pi * x 1))))
        (Real.abs_cos_le_one (Real.pi * x 3))
      have hcs : |Real.cos (Real.pi * x 0)| * |Real.cos (Real.pi * x 1)| +
          |Real.sin (Real.pi * x 0)| * |Real.sin (Real.pi * x 1)| ≤ 1 := by
        nlinarith only [h1, h2, h3, h4]
      exact (add_le_add hc_ le_rfl).trans hcs)
  · exact abs_le.mp (hprod _ _ (Real.abs_cos_le_one _) (Real.abs_cos_le_one _))
  · exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  · exact abs_le.mp (hprod _ _ (Real.abs_cos_le_one _) (Real.abs_cos_le_one _))
  · exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

set_option maxHeartbeats 1600000 in
private lemma lowCap_of_check {c0 c1 c2 c3 c4 c5 : DInterval}
    (h : ¬ (decide (c0.lo < -1099511627776) || decide (lowCapHi < c0.hi) ||
        decide (c1.lo < -1099511627776) || decide (lowCapHi < c1.hi) ||
        decide (c2.lo < -1099511627776) || decide (lowCapHi < c2.hi) ||
        decide (c3.lo < -1099511627776) || decide (lowCapHi < c3.hi) ||
        decide (c4.lo < -1099511627776) || decide (lowCapHi < c4.hi) ||
        decide (c5.lo < -1099511627776) || decide (lowCapHi < c5.hi)) = true) :
    c0.hi ≤ lowCapHi ∧ c1.hi ≤ lowCapHi ∧ c2.hi ≤ lowCapHi ∧
    c3.hi ≤ lowCapHi ∧ c4.hi ≤ lowCapHi ∧ c5.hi ≤ lowCapHi := by
  simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, not_lt] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2,
    h.1.1.1.1.2, h.1.1.2, h.2⟩

private lemma low_rhs_alg
    (lam nu p2 p3 r0 r1 r2 r3 r4 r5 c0 c1 c2 c3 c4 c5 c6 c7 c8
     s0 s1 s2 s3 s4 s5 mu l0 l1 l2 l3 l4 l5
     g0 g1 g2 g3 g4 g5 g6 g7 g8 t0 t1 t2 t3 : ℝ) :
    (lam * (p2 + p3 - 1) + nu * (1 / 6) +
      (1 * r0 - nu * 1 * c0 - l0 - |1 * s0 - nu * 1| * g0) +
      (1 / 2 * r1 - nu * (1 / 2) * c1 - l1 - |1 / 2 * s1 - nu * (1 / 2)| * g1) +
      (2 * r2 - l2 - |2 * s2| * g2) +
      (2 * r3 - l3 - |2 * s3| * g3) +
      (2 * r4 - l4 - |2 * s4| * g4) +
      (2 * r5 - l5 - |2 * s5| * g5) +
      (mu * c6 - |mu| * g6) +
      ((mu + mu) * c7 - |mu + mu| * g7) +
      (mu * c8 - |mu| * g8) -
      t0 - t1 - t2 - t3) =
    ((r0 - nu * c0) + (1 / 2 * r1 - nu / 2 * c1) + 2 * r2 + 2 * r3 + 2 * r4 + 2 * r5 +
      mu * c6 + 2 * mu * c7 + mu * c8) +
    lam * (p2 + p3 - 1) -
    (l0 + l1 + l2 + l3 + l4 + l5 + 0 + 0 + 0) -
    (|s0 - nu| * g0 + |1 / 2 * s1 - nu / 2| * g1 + |2 * s2| * g2 + |2 * s3| * g3 +
     |2 * s4| * g4 + |2 * s5| * g5 + |mu| * g6 + |2 * mu| * g7 + |mu| * g8) -
    (t0 + t1 + t2 + t3) + nu / 6 := by
  have h1 : 1 * s0 - nu * 1 = s0 - nu := by ring
  have h2 : 1 / 2 * s1 - nu * (1 / 2) = 1 / 2 * s1 - nu / 2 := by ring
  have h3 : mu + mu = 2 * mu := by ring
  rw [h1, h2, h3]; ring

private lemma low_slope_alg0 (pi s0 s2 s3 s4 mu sin2a sina cosa cosx cosy siny sinb cosb : ℝ) :
    s0 * (pi * -(2 * sin2a)) + s2 * (pi * (-sina * cosx)) +
      s3 * (pi * (-sina * cosb * cosy + cosa * sinb)) +
      s4 * (pi * (-sina * cosb * cosy - cosa * sinb)) +
      (2 * mu) * (pi * (-sina * cosy)) =
    (s0 * -(2 * sin2a) + s2 * (-sina * cosx) +
      s3 * (-sina * cosb * cosy + cosa * sinb) +
      s4 * (-sina * cosb * cosy - cosa * sinb) +
      (mu + mu) * (-sina * cosy)) * pi := by ring

private lemma low_slope_alg1 (pi s1 s3 s4 s5 mu sin2b sinb cosb sina cosa cosy cosxy : ℝ) :
    s1 * (pi * -(2 * sin2b)) +
      s3 * (pi * (-cosa * sinb * cosy + sina * cosb)) +
      s4 * (pi * (-cosa * sinb * cosy - sina * cosb)) +
      s5 * (pi * (-sinb * cosxy)) +
      mu * (pi * -sinb) =
    (s1 * -(2 * sin2b) +
      s3 * (-cosa * sinb * cosy + sina * cosb) +
      s4 * (-cosa * sinb * cosy - sina * cosb) +
      s5 * (-sinb * cosxy) +
      mu * -sinb) * pi := by ring

private lemma low_slope_alg2 (pi s2 s5 mu lam cosa sinx cosb sinxy : ℝ) :
    s2 * (pi * (-cosa * sinx)) + s5 * (pi * (-cosb * sinxy)) +
      mu * (pi * -sinxy) + lam =
    (s2 * (-cosa * sinx) + s5 * (-cosb * sinxy) +
      mu * -sinxy) * pi + lam := by ring

private lemma low_slope_alg3 (pi s3 s4 s5 mu lam cosa cosb siny sinxy : ℝ) :
    s3 * (pi * (-cosa * cosb * siny)) + s4 * (pi * (-cosa * cosb * siny)) +
      s5 * (pi * (-cosb * sinxy)) + mu * (pi * -sinxy) +
      (2 * mu) * (pi * (-cosa * siny)) + lam =
    (s3 * (-cosa * cosb * siny) + s4 * (-cosa * cosb * siny) +
      s5 * (-cosb * sinxy) + mu * -sinxy +
      (mu + mu) * (-cosa * siny)) * pi + lam := by ring

set_option maxHeartbeats 1200000 in
theorem flowLeafCheck_sound {j : LowRow} {p : LowParams} {d : ℝ} (hp : p.Sound j d)
    {B : AngularBox} {dep : Nat} (hchk : flowLeafCheck p B dep = true)
    {x : AngularPoint} (hx : inBox B x) (hdom : lowDomain x) :
    d < lowBase j x + sixResidueSum j x := by
  unfold flowLeafCheck at hchk; dsimp only at hchk
  cases hbok : boxOkB B with
  | false => simp [hbok] at hchk
  | true =>
    simp only [hbok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    obtain ⟨hu0, ha1, hb1⟩ := boxOkB_nonempty hbok hx
    set e := fsideEval B
    have he := fsideEval_sound hx hu0 ha1 hb1
    by_cases hcut : (decide (lowCapHi < (e 0).lo) || decide (lowCapHi < (e 1).lo) ||
        decide (lowCapHi < (e 2).lo) || decide (lowCapHi < (e 3).lo) ||
        decide (lowCapHi < (e 4).lo) || decide (lowCapHi < (e 5).lo)) = true
    · simp only [Bool.or_eq_true] at hcut
      rcases hcut with ((((c0 | c1) | c2) | c3) | c4) | c5
      · exact absurd (lt_of_separated cLowCap (he 0) (of_decide_eq_true c0)) (not_lt_of_ge (hdom 0).2)
      · exact absurd (lt_of_separated cLowCap (he 1) (of_decide_eq_true c1)) (not_lt_of_ge (hdom 1).2)
      · exact absurd (lt_of_separated cLowCap (he 2) (of_decide_eq_true c2)) (not_lt_of_ge (hdom 2).2)
      · exact absurd (lt_of_separated cLowCap (he 3) (of_decide_eq_true c3)) (not_lt_of_ge (hdom 3).2)
      · exact absurd (lt_of_separated cLowCap (he 4) (of_decide_eq_true c4)) (not_lt_of_ge (hdom 4).2)
      · exact absurd (lt_of_separated cLowCap (he 5) (of_decide_eq_true c5)) (not_lt_of_ge (hdom 5).2)
    · simp only [Bool.not_eq_true] at hcut
      simp only [hcut, Bool.false_eq_true, ↓reduceIte] at hchk
      have hce (k : Fin 6) : Contains (fclip (e (edgeCast k)) lowCapExtI) (sideAux x (edgeCast k)) :=
        cclip (he (edgeCast k)) (cLowCapExt (hdom k).1 (hdom k).2)
      have hrem (k : Fin 6) : Contains (frem p (fclip (e (edgeCast k)) lowCapExtI)) (slotResidue j x k) :=
        frem_sound hp (hce k) ⟨(hdom k).1, (hdom k).2.trans (by norm_num)⟩
      by_cases hdir : flowDirect p e B = true
      · have h0 := cmul hp.2.1 (csub (cadd (hx 2) (hx 3)) cI1)
        have h1 := csub h0 (cmul hp.2.2.2.1 (csub (cadd (he 0) (fdiv2_sound (he 1))) cI1_6))
        have h2 := cadd h1 (cmul hp.2.2.1 (he 6))
        have h3 := cadd h2 (cmul (cadd hp.2.2.1 hp.2.2.1) (he 7))
        have ha0 := cadd h3 (cmul hp.2.2.1 (he 8))
        have ha0' : Contains (fadd (fadd (fadd (fsub (fmul p.lamI (fsub (fadd (B 2) (B 3)) I1))
            (fmul p.nuI (fsub (fadd (e 0) (fdiv2 (e 1))) I1_6))) (fmul p.muI (e 6)))
            (fmul (fadd p.muI p.muI) (e 7))) (fmul p.muI (e 8))) (lowBase j x) := by
          convert ha0 using 1; unfold lowBase; ring
        have hr0 : Contains (frem p (fclip (e 0) lowCapExtI)) (slotResidue j x 0) := hrem 0
        have hr1 : Contains (fmul Ihalf (frem p (fclip (e 1) lowCapExtI))) (slotResidue j x 1 / 2) := by
          rw [show slotResidue j x 1 / 2 = (1 / 2 : ℝ) * slotResidue j x 1 by ring]
          exact cmul cIhalf (hrem 1)
        have hr2 : Contains (fmul I2 (frem p (fclip (e 2) lowCapExtI))) (2 * slotResidue j x 2) := cmul cI2 (hrem 2)
        have hr3 : Contains (fmul I2 (frem p (fclip (e 3) lowCapExtI))) (2 * slotResidue j x 3) := cmul cI2 (hrem 3)
        have hr4 : Contains (fmul I2 (frem p (fclip (e 4) lowCapExtI))) (2 * slotResidue j x 4) := cmul cI2 (hrem 4)
        have hr5 : Contains (fmul I2 (frem p (fclip (e 5) lowCapExtI))) (2 * slotResidue j x 5) := cmul cI2 (hrem 5)
        have nn (k : Fin 6) : 0 ≤ slotResidue j x k := residue_nonneg j (hdom k).1
        unfold flowDirect at hdir; dsimp only at hdir; unfold sixResidueSum
        split_ifs at hdir with c0 c1 c2 c3 c4 c5
        · linarith [lt_of_separated hp.2.2.2.2.2.2.2.2.2 ha0' c0, nn 0, nn 1, nn 2, nn 3, nn 4, nn 5]
        · linarith [lt_of_separated hp.2.2.2.2.2.2.2.2.2 (cadd ha0' hr0) c1, nn 1, nn 2, nn 3, nn 4, nn 5]
        · linarith [lt_of_separated hp.2.2.2.2.2.2.2.2.2 (cadd (cadd ha0' hr0) hr1) c2, nn 2, nn 3, nn 4, nn 5]
        · linarith [lt_of_separated hp.2.2.2.2.2.2.2.2.2 (cadd (cadd (cadd ha0' hr0) hr1) hr2) c3, nn 3, nn 4, nn 5]
        · linarith [lt_of_separated hp.2.2.2.2.2.2.2.2.2 (cadd (cadd (cadd (cadd ha0' hr0) hr1) hr2) hr3) c4, nn 4, nn 5]
        · linarith [lt_of_separated hp.2.2.2.2.2.2.2.2.2 (cadd (cadd (cadd (cadd (cadd ha0' hr0) hr1) hr2) hr3) hr4) c5, nn 5]
        · linarith [lt_of_separated hp.2.2.2.2.2.2.2.2.2 (cadd (cadd (cadd (cadd (cadd (cadd ha0' hr0) hr1) hr2) hr3) hr4) hr5) (of_decide_eq_true hdir)]
      · simp only [Bool.not_eq_true] at hdir
        simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hchk
        unfold flowCenter at hchk
        have hdep_ge : ¬ dep < 10 := fun h => by rw [ite_eq_left h] at hchk; exact Bool.noConfusion hchk
        rw [ite_eq_right hdep_ge] at hchk
        let pI : Fin 4 → Int := fun k => ((B k).lo + (B k).hi) / 2
        let pPt : AngularPoint := fun k => (pI k : ℝ) / (grid : ℝ)
        let u_ := fcosPt (pI 0); let z_ := fsinPt (pI 0)
        let v_ := fcosPt (pI 1); let w_ := fsinPt (pI 1)
        let cy_ := fcosPt (pI 3)
        let uv_ := fmul u_ v_; let zw_ := fmul z_ w_; let uvy_ := fmul uv_ cy_
        let c0_ := fcosPt (2 * pI 0); let c1_ := fcosPt (2 * pI 1); let c2_ := fmul u_ (fcosPt (pI 2))
        let c3_ := fadd uvy_ zw_; let c4_ := fsub uvy_ zw_
        let c5_ := fmul v_ (fcxy256 ⟨pI 2 + pI 3, pI 2 + pI 3⟩)
        have hcapc : ¬ (decide (c0_.lo < -1099511627776) || decide (lowCapHi < c0_.hi) ||
            decide (c1_.lo < -1099511627776) || decide (lowCapHi < c1_.hi) ||
            decide (c2_.lo < -1099511627776) || decide (lowCapHi < c2_.hi) ||
            decide (c3_.lo < -1099511627776) || decide (lowCapHi < c3_.hi) ||
            decide (c4_.lo < -1099511627776) || decide (lowCapHi < c4_.hi) ||
            decide (c5_.lo < -1099511627776) || decide (lowCapHi < c5_.hi)) = true := by
          intro hc; rw [if_pos hc] at hchk; exact Bool.noConfusion hchk
        rw [if_neg hcapc] at hchk
        have hp_inB : inBox B pPt := midPt_in_box hx
        obtain ⟨hpu0, _, _⟩ := boxOkB_nonempty hbok hp_inB
        have hp_int (k : Fin 4) : 0 ≤ pI k ∧ pI k ≤ (if k.val < 2 then 549755813888 else 1099511627776) := by
          obtain ⟨hl0, hh0, hl1, hh1, hl2, hh2, hl3, hh3⟩ := of_decide_eq_true hbok
          fin_cases k
          · have hle : (B 0).lo ≤ (B 0).hi := by exact_mod_cast (hx 0).1.trans (hx 0).2
            change 0 ≤ ((B 0).lo + (B 0).hi) / 2 ∧ ((B 0).lo + (B 0).hi) / 2 ≤ 549755813888; omega
          · have hle : (B 1).lo ≤ (B 1).hi := by exact_mod_cast (hx 1).1.trans (hx 1).2
            change 0 ≤ ((B 1).lo + (B 1).hi) / 2 ∧ ((B 1).lo + (B 1).hi) / 2 ≤ 549755813888; omega
          · have hle : (B 2).lo ≤ (B 2).hi := by exact_mod_cast (hx 2).1.trans (hx 2).2
            change 0 ≤ ((B 2).lo + (B 2).hi) / 2 ∧ ((B 2).lo + (B 2).hi) / 2 ≤ 1099511627776; omega
          · have hle : (B 3).lo ≤ (B 3).hi := by exact_mod_cast (hx 3).1.trans (hx 3).2
            change 0 ≤ ((B 3).lo + (B 3).hi) / 2 ∧ ((B 3).lo + (B 3).hi) / 2 ≤ 1099511627776; omega
        have hcp (k : Fin 4) : Contains (fcosPt (pI k)) (angularCos (pPt k)) :=
          fcosPt_sound (hp_int k).1 (by have := (hp_int k).2; unfold grid; split_ifs at this <;> omega)
        have hsp (k : Fin 4) : Contains (fsinPt (pI k)) (angularSin (pPt k)) :=
          fsinPt_sound (hp_int k).1 (by have := (hp_int k).2; unfold grid; split_ifs at this <;> omega)
        have hc20 : Contains (fcosPt (2 * pI 0)) (sideAux pPt 0) := by
          have h := fcosPt_sound (x := 2 * pI 0) (by have := (hp_int 0).1; omega)
            (by have := (hp_int 0).2; norm_num at this; unfold grid; omega)
          have heq : ((2 * pI 0 : Int) : ℝ) / (grid : ℝ) = pPt 0 + pPt 0 := by dsimp [pPt]; push_cast; ring
          rwa [heq] at h
        have hs20 : Contains (fsinPt (2 * pI 0)) (Real.sin (2 * (Real.pi * pPt 0))) := by
          have h := fsinPt_sound (x := 2 * pI 0) (by have := (hp_int 0).1; omega)
            (by have := (hp_int 0).2; norm_num at this; unfold grid; omega)
          have heq : angularSin (((2 * pI 0 : Int) : ℝ) / (grid : ℝ)) = Real.sin (2 * (Real.pi * pPt 0)) := by
            unfold angularSin; congr 1; dsimp [pPt]; push_cast; ring
          rwa [heq] at h
        have hc21 : Contains (fcosPt (2 * pI 1)) (sideAux pPt 1) := by
          have h := fcosPt_sound (x := 2 * pI 1) (by have := (hp_int 1).1; omega)
            (by have := (hp_int 1).2; norm_num at this; unfold grid; omega)
          have heq : ((2 * pI 1 : Int) : ℝ) / (grid : ℝ) = pPt 1 + pPt 1 := by dsimp [pPt]; push_cast; ring
          rwa [heq] at h
        have hs21 : Contains (fsinPt (2 * pI 1)) (Real.sin (2 * (Real.pi * pPt 1))) := by
          have h := fsinPt_sound (x := 2 * pI 1) (by have := (hp_int 1).1; omega)
            (by have := (hp_int 1).2; norm_num at this; unfold grid; omega)
          have heq : angularSin (((2 * pI 1 : Int) : ℝ) / (grid : ℝ)) = Real.sin (2 * (Real.pi * pPt 1)) := by
            unfold angularSin; congr 1; dsimp [pPt]; push_cast; ring
          rwa [heq] at h
        have hpxy : Contains (⟨pI 2 + pI 3, pI 2 + pI 3⟩ : DInterval) (pPt 2 + pPt 3) := by
          rw [show pPt 2 + pPt 3 = ((pI 2 + pI 3 : Int) : ℝ) / (grid : ℝ) by dsimp only [pPt]; push_cast; ring]
          exact contains_singleton (pI 2 + pI 3)
        have hcxy := fcxy256_sound hpxy (by linarith [(hpu0 2).1, (hpu0 3).1]) (by linarith [(hpu0 2).2, (hpu0 3).2])
        have hsxy := fsy256_sound hpxy (by linarith [(hpu0 2).1, (hpu0 3).1]) (by linarith [(hpu0 2).2, (hpu0 3).2])
        let hI : Fin 4 → DInterval := fun k => fabs (fsub (B k) ⟨pI k, pI k⟩)
        let hR : Fin 4 → ℝ := fun k => ((hI k).hi : ℝ) / (grid : ℝ)
        let δ : Fin 4 → ℝ := fun k => x k - pPt k
        have hδ (k : Fin 4) : |δ k| ≤ hR k := by
          have hc := fabs_sound (csub (hx k) (contains_singleton (pI k)))
          exact (le_div_iff₀ cast_grid_pos).mpr (by rw [mul_comm]; exact hc.2)
        have h_hi (k : Fin 4) : Contains (hI k) (hR k) := by
          have hc := fabs_sound (csub (hx k) (contains_singleton (pI k)))
          have hle : (hI k).lo ≤ (hI k).hi := by exact_mod_cast (hc.1.trans hc.2)
          unfold Contains; rw [mul_div_cancel₀ _ cast_grid_pos.ne']
          exact ⟨by exact_mod_cast hle, le_rfl⟩
        let a := Real.pi * pPt 0; let b := Real.pi * pPt 1
        let xx := Real.pi * pPt 2; let yy := Real.pi * pPt 3
        let G : Fin 9 → Fin 4 → ℝ := fun i k => Real.pi *
          (![![-(2 * Real.sin (2 * a)), 0, 0, 0],
             ![0, -(2 * Real.sin (2 * b)), 0, 0],
             ![-(Real.sin a) * Real.cos xx, 0, -(Real.cos a) * Real.sin xx, 0],
             ![sideT3a a b yy, sideT3b a b yy, 0, sideT3y a b yy],
             ![-(Real.sin a) * Real.cos b * Real.cos yy - Real.cos a * Real.sin b,
               -(Real.cos a) * Real.sin b * Real.cos yy - Real.sin a * Real.cos b, 0,
               -(Real.cos a) * Real.cos b * Real.sin yy],
             ![0, -(Real.sin b) * Real.cos (xx + yy), -(Real.cos b) * Real.sin (xx + yy), -(Real.cos b) * Real.sin (xx + yy)],
             ![0, 0, -Real.sin (xx + yy), -Real.sin (xx + yy)],
             ![-(Real.sin a) * Real.cos yy, 0, 0, -(Real.cos a) * Real.sin yy],
             ![0, -Real.sin b, 0, 0]] : Fin 9 → Fin 4 → ℝ) i k
        let dR : Fin 9 → ℝ :=
          ![2 * hR 0, 2 * hR 1, hR 0 + hR 2, hR 0 + hR 1 + hR 3, hR 0 + hR 1 + hR 3,
            hR 1 + hR 2 + hR 3, hR 2 + hR 3, hR 0 + hR 3, hR 1]
        let geom : Fin 9 → ℝ := fun i => (Real.pi * dR i) ^ 2 / 2
        have hgeom := low_geom_sound pPt x hR hδ
        let w : Fin 9 → ℝ := ![1, 1/2, 2, 2, 2, 2, lowMu j, 2 * lowMu j, lowMu j]
        let F : Fin 9 → ℝ → ℝ := fun i t =>
          match i.val with
          | 0 => residue j t - lowNu j * t
          | 1 => (1/2) * residue j t - (lowNu j / 2) * t
          | 2 | 3 | 4 | 5 => 2 * residue j t
          | _ => w i * t
        let m : Fin 9 → ℝ := fun i =>
          match i.val with
          | 0 => remainderSlope j (sideAux pPt 0) - lowNu j
          | 1 => (1/2) * remainderSlope j (sideAux pPt 1) - lowNu j / 2
          | 2 | 3 | 4 | 5 => 2 * remainderSlope j (sideAux pPt i)
          | _ => w i
        let stepL (k : Fin 6) (wi : DInterval) (wR : ℝ) (hwR : 0 ≤ wR) (ci : DInterval) : ℝ :=
          let ce := fclip (e (edgeCast k)) lowCapExtI
          if node7_40Hi ≤ ce.lo then 0
          else
            let lb := fadd p.c2I (fmul p.c3I (fadd (ftimesInt ci 2) ⟨ce.hi, ce.hi⟩))
            if 0 < lb.hi then wR * (((fabs (fsub ce ci)).hi : ℝ) / (grid : ℝ)) ^ 2 * ((lb.hi : ℝ) / (grid : ℝ)) else 0
        let cI_ : Fin 9 → DInterval :=
          let uv := fmul (fcosPt (pI 0)) (fcosPt (pI 1))
          let zw := fmul (fsinPt (pI 0)) (fsinPt (pI 1))
          let uvy := fmul uv (fcosPt (pI 3))
          ![fcosPt (2 * pI 0), fcosPt (2 * pI 1), fmul (fcosPt (pI 0)) (fcosPt (pI 2)),
            fadd uvy zw, fsub uvy zw, fmul (fcosPt (pI 1)) (fcxy256 ⟨pI 2 + pI 3, pI 2 + pI 3⟩),
            fcxy256 ⟨pI 2 + pI 3, pI 2 + pI 3⟩, fmul (fcosPt (pI 0)) (fcosPt (pI 3)), fcosPt (pI 1)]
        have hcI (i : Fin 9) : Contains (cI_ i) (sideAux pPt i) := by
          fin_cases i
          · exact hc20
          · exact hc21
          · exact cmul (hcp 0) (hcp 2)
          · exact cadd (cmul (cmul (hcp 0) (hcp 1)) (hcp 3)) (cmul (hsp 0) (hsp 1))
          · exact csub (cmul (cmul (hcp 0) (hcp 1)) (hcp 3)) (cmul (hsp 0) (hsp 1))
          · exact cmul (hcp 1) hcxy
          · exact hcxy
          · exact cmul (hcp 0) (hcp 3)
          · exact hcp 1
        let loss : Fin 9 → ℝ :=
          ![stepL 0 I1 1 (by norm_num) (cI_ 0),
            stepL 1 Ihalf (1/2) (by norm_num) (cI_ 1),
            stepL 2 I2 2 (by norm_num) (cI_ 2),
            stepL 3 I2 2 (by norm_num) (cI_ 3),
            stepL 4 I2 2 (by norm_num) (cI_ 4),
            stepL 5 I2 2 (by norm_num) (cI_ 5), 0, 0, 0]
        have hstep_sound (k : Fin 6) (wi : DInterval) (wR : ℝ) (hwR : 0 ≤ wR) (hwi : Contains wi wR) :
            let ci := cI_ (edgeCast k)
            let t := sideAux x (edgeCast k)
            let c := sideAux pPt (edgeCast k)
            wR * residue j c + (wR * remainderSlope j c) * (t - c) - stepL k wi wR hwR ci ≤ wR * residue j t := by
          intro ci t c
          dsimp only [stepL]
          have hc_clip : Contains (fclip (e (edgeCast k)) lowCapExtI) t := hce k
          have hp_clip : Contains (fclip (e (edgeCast k)) lowCapExtI) c := by
            apply cclip (fsideEval_sound hp_inB hpu0 (by linarith [(boxOkB_nonempty hbok hp_inB).2.1])
              (by linarith [(boxOkB_nonempty hbok hp_inB).2.2]) (edgeCast k))
            have hc_b := sideAux_abs_le_one pPt (edgeCast k)
            have hc_hi : (ci.hi : ℝ) ≤ (lowCapHi : ℝ) := by
              obtain ⟨h0, h1, h2, h3, h4, h5⟩ := lowCap_of_check hcapc
              have hle : ci.hi ≤ lowCapHi := by
                fin_cases k
                · exact h0
                · exact h1
                · exact h2
                · exact h3
                · exact h4
                · exact h5
              exact_mod_cast hle
            have hhi_int : (grid : ℝ) * c ≤ (lowCapHi : ℝ) := (hcI (edgeCast k)).2.trans hc_hi
            have hlo_int : ((-1099511627776 : Int) : ℝ) ≤ (grid : ℝ) * c := by
              have hG : (grid : ℝ) = 1099511627776 := by norm_num [grid]
              rw [hG]; push_cast; linarith only [hc_b.1]
            exact ⟨hlo_int, hhi_int⟩
          split_ifs with hnode hlbpos
          · have h7c : (7 / 40 : ℝ) ≤ c := by
              have h1 := cNode7_40.2
              have h2 : (node7_40Hi : ℝ) ≤ ((fclip (e (edgeCast k)) lowCapExtI).lo : ℝ) := by exact_mod_cast hnode
              nlinarith only [cast_grid_pos, h1, h2, hp_clip.1]
            have h7t : (7 / 40 : ℝ) ≤ t := by
              have h1 := cNode7_40.2
              have h2 : (node7_40Hi : ℝ) ≤ ((fclip (e (edgeCast k)) lowCapExtI).lo : ℝ) := by exact_mod_cast hnode
              nlinarith only [cast_grid_pos, h1, h2, hc_clip.1]
            linarith only [weighted_low_zero_loss j hwR h7c h7t]
          · set ce := fclip (e (edgeCast k)) lowCapExtI
            set u := (ce.hi : ℝ) / (grid : ℝ)
            have htu : t ≤ u := (le_div_iff₀ cast_grid_pos).mpr (by rw [mul_comm]; exact hc_clip.2)
            have hρ : |t - c| ≤ ((fabs (fsub ce ci)).hi : ℝ) / (grid : ℝ) := by
              have hdiff := fabs_sound (csub hc_clip (hcI (edgeCast k)))
              exact (le_div_iff₀ cast_grid_pos).mpr (by rw [mul_comm]; exact hdiff.2)
            have hlbI := cadd hp.2.2.2.2.2.1 (cmul hp.2.2.2.2.2.2.1 (cadd (ctimes (hcI (edgeCast k)) 2) (by
              unfold Contains; rw [mul_div_cancel₀ _ cast_grid_pos.ne']; exact ⟨le_rfl, le_rfl⟩ : Contains ⟨ce.hi, ce.hi⟩ u)))
            have hlb_le : lossBound j c u ≤
                (((fadd p.c2I (fmul p.c3I (fadd (ftimesInt ci 2) ⟨ce.hi, ce.hi⟩))).hi : ℝ) / (grid : ℝ)) := by
              apply max_le
              · exact div_nonneg (by exact_mod_cast (le_of_lt hlbpos)) cast_grid_pos.le
              · exact (le_div_iff₀ cast_grid_pos).mpr (by have := hlbI.2; push_cast at this; linarith only [this])
            have hwl := weighted_low_loss j htu hwR hρ (low_tangent_aux j (sideAux_abs_le_one pPt _).1 (hdom k).1)
            have hsq0 : 0 ≤ (((fabs (fsub ce ci)).hi : ℝ) / (grid : ℝ)) ^ 2 := sq_nonneg _
            have hmul := mul_le_mul_of_nonneg_left hlb_le (mul_nonneg hwR hsq0)
            linarith only [hwl, hmul]
          · set ce := fclip (e (edgeCast k)) lowCapExtI
            set u := (ce.hi : ℝ) / (grid : ℝ)
            have htu : t ≤ u := (le_div_iff₀ cast_grid_pos).mpr (by rw [mul_comm]; exact hc_clip.2)
            have hρ : |t - c| ≤ ((fabs (fsub ce ci)).hi : ℝ) / (grid : ℝ) := by
              have hdiff := fabs_sound (csub hc_clip (hcI (edgeCast k)))
              exact (le_div_iff₀ cast_grid_pos).mpr (by rw [mul_comm]; exact hdiff.2)
            have hlbI := cadd hp.2.2.2.2.2.1 (cmul hp.2.2.2.2.2.2.1 (cadd (ctimes (hcI (edgeCast k)) 2) (by
              unfold Contains; rw [mul_div_cancel₀ _ cast_grid_pos.ne']; exact ⟨le_rfl, le_rfl⟩ : Contains ⟨ce.hi, ce.hi⟩ u)))
            have hlb0 : (cubicCoeffs j 2 + cubicCoeffs j 3 * (2 * c + u)) ≤ 0 := by
              have h1 : (grid : ℝ) * (cubicCoeffs j 2 + cubicCoeffs j 3 * (2 * c + u)) ≤
                  ((fadd p.c2I (fmul p.c3I (fadd (ftimesInt ci 2) ⟨ce.hi, ce.hi⟩))).hi : ℝ) := by
                have := hlbI.2; push_cast at this; linarith only [this]
              have h2 : ((fadd p.c2I (fmul p.c3I (fadd (ftimesInt ci 2) ⟨ce.hi, ce.hi⟩))).hi : ℝ) ≤ 0 := by
                exact_mod_cast le_of_not_gt hlbpos
              nlinarith only [cast_grid_pos, h1, h2]
            have hloss0 : lossBound j c u = 0 := max_eq_left hlb0
            have hwl := weighted_low_loss j htu hwR hρ (low_tangent_aux j (sideAux_abs_le_one pPt _).1 (hdom k).1)
            rw [hloss0] at hwl; linarith only [hwl]
        have hval (i : Fin 9) : F i (sideAux pPt i) + m i * (sideAux x i - sideAux pPt i) - loss i ≤ F i (sideAux x i) := by
          fin_cases i
          · have h := hstep_sound 0 I1 1 (by norm_num) cI1
            change (residue j (sideAux pPt 0) - lowNu j * sideAux pPt 0) +
              (remainderSlope j (sideAux pPt 0) - lowNu j) * (sideAux x 0 - sideAux pPt 0) -
              stepL 0 I1 1 (by norm_num) (cI_ 0) ≤ residue j (sideAux x 0) - lowNu j * sideAux x 0
            change 1 * residue j (sideAux pPt 0) + (1 * remainderSlope j (sideAux pPt 0)) * (sideAux x 0 - sideAux pPt 0) -
              stepL 0 I1 1 (by norm_num) (cI_ 0) ≤ 1 * residue j (sideAux x 0) at h
            linarith only [h]
          · have h := hstep_sound 1 Ihalf (1/2) (by norm_num) cIhalf
            change ((1/2) * residue j (sideAux pPt 1) - (lowNu j / 2) * sideAux pPt 1) +
              ((1/2) * remainderSlope j (sideAux pPt 1) - lowNu j / 2) * (sideAux x 1 - sideAux pPt 1) -
              stepL 1 Ihalf (1/2) (by norm_num) (cI_ 1) ≤ (1/2) * residue j (sideAux x 1) - (lowNu j / 2) * sideAux x 1
            change (1/2) * residue j (sideAux pPt 1) + ((1/2) * remainderSlope j (sideAux pPt 1)) * (sideAux x 1 - sideAux pPt 1) -
              stepL 1 Ihalf (1/2) (by norm_num) (cI_ 1) ≤ (1/2) * residue j (sideAux x 1) at h
            linarith only [h]
          · exact hstep_sound 2 I2 2 (by norm_num) cI2
          · exact hstep_sound 3 I2 2 (by norm_num) cI2
          · exact hstep_sound 4 I2 2 (by norm_num) cI2
          · exact hstep_sound 5 I2 2 (by norm_num) cI2
          · change lowMu j * sideAux pPt 6 + lowMu j * (sideAux x 6 - sideAux pPt 6) - 0 ≤ lowMu j * sideAux x 6
            linarith only []
          · change (2 * lowMu j) * sideAux pPt 7 + (2 * lowMu j) * (sideAux x 7 - sideAux pPt 7) - 0 ≤ (2 * lowMu j) * sideAux x 7
            linarith only []
          · change lowMu j * sideAux pPt 8 + lowMu j * (sideAux x 8 - sideAux pPt 8) - 0 ≤ lowMu j * sideAux x 8
            linarith only []
        have hagg := centered_low_aggregate (lowLambda j) (pPt 2) (pPt 3) F
          (sideAux x) (sideAux pPt) m geom loss δ hR G hval hδ hgeom
        have hrhs : (∑ i, F i (sideAux x i)) + lowLambda j * (pPt 2 + pPt 3 - 1 + δ 2 + δ 3) =
            lowBase j x + sixResidueSum j x - lowNu j / 6 := by
          have hsumF : (∑ i : Fin 9, F i (sideAux x i)) =
              (residue j (sideAux x 0) - lowNu j * sideAux x 0) +
              ((1/2) * residue j (sideAux x 1) - (lowNu j / 2) * sideAux x 1) +
              2 * residue j (sideAux x 2) + 2 * residue j (sideAux x 3) +
              2 * residue j (sideAux x 4) + 2 * residue j (sideAux x 5) +
              lowMu j * sideAux x 6 + (2 * lowMu j) * sideAux x 7 + lowMu j * sideAux x 8 := by
            rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
              Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
              Fin.sum_univ_one]
            change (residue j (sideAux x 0) - lowNu j * sideAux x 0) +
              (((1/2) * residue j (sideAux x 1) - (lowNu j / 2) * sideAux x 1) +
              (2 * residue j (sideAux x 2) + (2 * residue j (sideAux x 3) +
              (2 * residue j (sideAux x 4) + (2 * residue j (sideAux x 5) +
              (lowMu j * sideAux x 6 + ((2 * lowMu j) * sideAux x 7 + lowMu j * sideAux x 8))))))) = _
            ring
          rw [hsumF]
          change _ + lowLambda j * (pPt 2 + pPt 3 - 1 + (x 2 - pPt 2) + (x 3 - pPt 3)) =
            (lowLambda j * (x 2 + x 3 - 1) - lowNu j * (sideAux x 0 + (1/2) * sideAux x 1 - 1/6) +
              lowMu j * sideAux x 6 + (lowMu j + lowMu j) * sideAux x 7 + lowMu j * sideAux x 8) +
            (residue j (sideAux x 0) + residue j (sideAux x 1) / 2 +
              2 * residue j (sideAux x 2) + 2 * residue j (sideAux x 3) +
              2 * residue j (sideAux x 4) + 2 * residue j (sideAux x 5)) - lowNu j / 6
          ring
        rw [hrhs] at hagg
        -- Interval enclosure for the computed centered lower bound `res`
        let dI_ : Fin 9 → DInterval :=
          ![ftimesInt (hI 0) 2, ftimesInt (hI 1) 2, fadd (hI 0) (hI 2),
            fadd (fadd (hI 0) (hI 1)) (hI 3), fadd (fadd (hI 0) (hI 1)) (hI 3),
            fadd (fadd (hI 1) (hI 2)) (hI 3), fadd (hI 2) (hI 3), fadd (hI 0) (hI 3), hI 1]
        have hdI (i : Fin 9) : Contains (dI_ i) (dR i) := by
          fin_cases i
          · change Contains (ftimesInt (hI 0) 2) (2 * hR 0)
            rw [show 2 * hR 0 = hR 0 * ((2 : Int) : ℝ) by push_cast; ring]; exact ctimes (h_hi 0) 2
          · change Contains (ftimesInt (hI 1) 2) (2 * hR 1)
            rw [show 2 * hR 1 = hR 1 * ((2 : Int) : ℝ) by push_cast; ring]; exact ctimes (h_hi 1) 2
          · exact cadd (h_hi 0) (h_hi 2)
          · exact cadd (cadd (h_hi 0) (h_hi 1)) (h_hi 3)
          · exact cadd (cadd (h_hi 0) (h_hi 1)) (h_hi 3)
          · exact cadd (cadd (h_hi 1) (h_hi 2)) (h_hi 3)
          · exact cadd (h_hi 2) (h_hi 3)
          · exact cadd (h_hi 0) (h_hi 3)
          · exact h_hi 1
        have hstepRemI (k : Fin 6) (wi : DInterval) (wR : ℝ) (hwR : 0 ≤ wR) (hwi : Contains wi wR) (subNu : Bool) :
            let ci := cI_ (edgeCast k); let ei := e (edgeCast k); let di := dI_ (edgeCast k)
            let rawV := fmul (frem p ci) wi
            let rawS := fmul (fremSlope p ci) wi
            let ce := fclip ei lowCapExtI
            let valV := if node7_40Hi ≤ ce.lo then rawV
              else let mm := fabs (fsub ce ci)
                   let lb := fadd p.c2I (fmul p.c3I (fadd (ftimesInt ci 2) ⟨ce.hi, ce.hi⟩))
                   if 0 < lb.hi then fsub rawV (fmul (fmul wi (fsq mm)) ⟨lb.hi, lb.hi⟩) else rawV
            let val := if subNu then fsub valV (fmul (fmul p.nuI wi) ci) else valV
            let sl := if subNu then fsub rawS (fmul p.nuI wi) else rawS
            let vReal := (if subNu then wR * residue j (sideAux pPt (edgeCast k)) - lowNu j * wR * sideAux pPt (edgeCast k)
                          else wR * residue j (sideAux pPt (edgeCast k))) - stepL k wi wR hwR ci
            let sReal := if subNu then wR * remainderSlope j (sideAux pPt (edgeCast k)) - lowNu j * wR
                         else wR * remainderSlope j (sideAux pPt (edgeCast k))
            Contains (fsub val (fdiv2 (fmul (fabs sl) (fsq (fmul piBounds di))))) (vReal - |sReal| * geom (edgeCast k)) ∧
            Contains sl sReal := by
          intro ci ei di rawV rawS ce valV val sl vReal sReal
          have hc_b := sideAux_abs_le_one pPt (edgeCast k)
          have hRV := cmul (frem_sound hp (hcI (edgeCast k)) hc_b) hwi
          have hRS := cmul (fremSlope_sound hp (hcI (edgeCast k)) hc_b) hwi
          have hvalV : Contains valV (wR * residue j (sideAux pPt (edgeCast k)) - stepL k wi wR hwR ci) := by
            dsimp only [valV, stepL]
            split_ifs with hnode hlbpos
            · rw [sub_zero, mul_comm]; exact hRV
            · have hdiff := fabs_sound (csub (hce k) (hcI (edgeCast k)))
              have hρhi : Contains (fabs (fsub ce ci)) (((fabs (fsub ce ci)).hi : ℝ) / (grid : ℝ)) := by
                have hle : (fabs (fsub ce ci)).lo ≤ (fabs (fsub ce ci)).hi := by exact_mod_cast (hdiff.1.trans hdiff.2)
                unfold Contains; rw [mul_div_cancel₀ _ cast_grid_pos.ne']; exact ⟨by exact_mod_cast hle, le_rfl⟩
              have hlbi : Contains ⟨(fadd p.c2I (fmul p.c3I (fadd (ftimesInt ci 2) ⟨ce.hi, ce.hi⟩))).hi,
                  (fadd p.c2I (fmul p.c3I (fadd (ftimesInt ci 2) ⟨ce.hi, ce.hi⟩))).hi⟩
                  (((fadd p.c2I (fmul p.c3I (fadd (ftimesInt ci 2) ⟨ce.hi, ce.hi⟩))).hi : ℝ) / (grid : ℝ)) :=
                contains_singleton _
              have hsub := csub hRV (cmul (cmul hwi (fsq_sound hρhi)) hlbi)
              have heq : residue j (sideAux pPt (edgeCast k)) * wR -
                  wR * (((fabs (fsub ce ci)).hi : ℝ) / (grid : ℝ)) ^ 2 *
                  (((fadd p.c2I (fmul p.c3I (fadd (ftimesInt ci 2) ⟨ce.hi, ce.hi⟩))).hi : ℝ) / (grid : ℝ)) =
                  wR * residue j (sideAux pPt (edgeCast k)) -
                  wR * (((fabs (fsub ce ci)).hi : ℝ) / (grid : ℝ)) ^ 2 *
                  (((fadd p.c2I (fmul p.c3I (fadd (ftimesInt ci 2) ⟨ce.hi, ce.hi⟩))).hi : ℝ) / (grid : ℝ)) := by ring
              exact heq ▸ hsub
            · rw [sub_zero, mul_comm]; exact hRV
          have hval' : Contains val vReal := by
            cases subNu
            · dsimp only [val, vReal]; rw [if_neg (by decide), if_neg (by decide)]; exact hvalV
            · dsimp only [val, vReal]; rw [if_pos rfl, if_pos rfl]
              have hsub := csub hvalV (cmul (cmul hp.2.2.2.1 hwi) (hcI (edgeCast k)))
              have heq : (wR * residue j (sideAux pPt (edgeCast k)) - stepL k wi wR hwR ci) -
                  lowNu j * wR * sideAux pPt (edgeCast k) =
                  (wR * residue j (sideAux pPt (edgeCast k)) - lowNu j * wR * sideAux pPt (edgeCast k)) -
                  stepL k wi wR hwR ci := by ring
              exact heq ▸ hsub
          have hsl' : Contains sl sReal := by
            cases subNu
            · dsimp only [sl, sReal]; rw [if_neg (by decide), if_neg (by decide), mul_comm]; exact hRS
            · dsimp only [sl, sReal]; rw [if_pos rfl, if_pos rfl]
              have hsub := csub hRS (cmul hp.2.2.2.1 hwi)
              have heq : remainderSlope j (sideAux pPt (edgeCast k)) * wR - lowNu j * wR =
                  wR * remainderSlope j (sideAux pPt (edgeCast k)) - lowNu j * wR := by ring
              exact heq ▸ hsub
          exact ⟨csub hval' (by
            have hg := fdiv2_sound (cmul (fabs_sound hsl') (fsq_sound (cmul pi_bounds_sound (hdI (edgeCast k)))))
            rwa [mul_div_assoc] at hg), hsl'⟩
        have hs0 := hstepRemI 0 I1 1 (by norm_num) cI1 true
        have hs1 := hstepRemI 1 Ihalf (1/2) (by norm_num) cIhalf true
        have hs2 := hstepRemI 2 I2 2 (by norm_num) cI2 false
        have hs3 := hstepRemI 3 I2 2 (by norm_num) cI2 false
        have hs4 := hstepRemI 4 I2 2 (by norm_num) cI2 false
        have hs5 := hstepRemI 5 I2 2 (by norm_num) cI2 false
        have hs6 := csub (cmul hp.2.2.1 (hcI 6)) (by
          have hg := fdiv2_sound (cmul (fabs_sound hp.2.2.1) (fsq_sound (cmul pi_bounds_sound (hdI 6))))
          rwa [mul_div_assoc] at hg)
        have hmu2 := cadd hp.2.2.1 hp.2.2.1
        have hs7 := csub (cmul hmu2 (hcI 7)) (by
          have hg := fdiv2_sound (cmul (fabs_sound hmu2) (fsq_sound (cmul pi_bounds_sound (hdI 7))))
          rwa [mul_div_assoc] at hg)
        have hs8 := csub (cmul hp.2.2.1 (hcI 8)) (by
          have hg := fdiv2_sound (cmul (fabs_sound hp.2.2.1) (fsq_sound (cmul pi_bounds_sound (hdI 8))))
          rwa [mul_div_assoc] at hg)
        have hf0 := cadd (cmul hp.2.1 (csub (cadd (contains_singleton (pI 2)) (contains_singleton (pI 3))) cI1)) (cmul hp.2.2.2.1 cI1_6)
        have hfR := cadd (cadd (cadd (cadd (cadd (cadd (cadd (cadd (cadd hf0 hs0.1) hs1.1) hs2.1) hs3.1) hs4.1) hs5.1) hs6) hs7) hs8
        -- Gradient terms
        have hs0_m := by
          have h := hs0.2; dsimp only [edgeCast] at h
          rw [if_pos rfl, if_pos rfl, one_mul, mul_one] at h
          rw [show remainderSlope j (sideAux pPt (Fin.castLE edgeCast._proof_1 0)) - lowNu j = m 0 from rfl] at h
          exact h
        have hs1_m := by
          have h := hs1.2; dsimp only [edgeCast] at h
          rw [if_pos rfl, if_pos rfl, show lowNu j * (1 / 2) = lowNu j / 2 by ring] at h
          rw [show (1 / 2) * remainderSlope j (sideAux pPt (Fin.castLE edgeCast._proof_1 1)) - lowNu j / 2 = m 1 from rfl] at h
          exact h
        have hs2_m := by
          have h := hs2.2; dsimp only [edgeCast] at h
          rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true] at h
          rw [show 2 * remainderSlope j (sideAux pPt (Fin.castLE edgeCast._proof_1 2)) = m 2 from rfl] at h
          exact h
        have hs3_m := by
          have h := hs3.2; dsimp only [edgeCast] at h
          rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true] at h
          rw [show 2 * remainderSlope j (sideAux pPt (Fin.castLE edgeCast._proof_1 3)) = m 3 from rfl] at h
          exact h
        have hs4_m := by
          have h := hs4.2; dsimp only [edgeCast] at h
          rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true] at h
          rw [show 2 * remainderSlope j (sideAux pPt (Fin.castLE edgeCast._proof_1 4)) = m 4 from rfl] at h
          exact h
        have hs5_m := by
          have h := hs5.2; dsimp only [edgeCast] at h
          rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true] at h
          rw [show 2 * remainderSlope j (sideAux pPt (Fin.castLE edgeCast._proof_1 5)) = m 5 from rfl] at h
          exact h
        have hs20_2 := ctimes hs20 2
        have hs20_2' : Contains (ftimesInt (fsinPt (2 * pI 0)) 2) (2 * Real.sin (2 * a)) := by
          have he : Real.sin (2 * a) * ((2 : Int) : ℝ) = 2 * Real.sin (2 * a) := by push_cast; ring
          exact he ▸ hs20_2
        have hs21_2 := ctimes hs21 2
        have hs21_2' : Contains (ftimesInt (fsinPt (2 * pI 1)) 2) (2 * Real.sin (2 * b)) := by
          have he : Real.sin (2 * b) * ((2 : Int) : ℝ) = 2 * Real.sin (2 * b) := by push_cast; ring
          exact he ▸ hs21_2
        have hcpR (k : Fin 4) : Contains (fcosPt (pI k)) (Real.cos (Real.pi * pPt k)) := hcp k
        have hspR (k : Fin 4) : Contains (fsinPt (pI k)) (Real.sin (Real.pi * pPt k)) := hsp k
        have hxy_arg : Real.pi * (pPt 2 + pPt 3) = xx + yy := by dsimp only [xx, yy]; ring
        have hcxyR : Contains (fcxy256 ⟨pI 2 + pI 3, pI 2 + pI 3⟩) (Real.cos (xx + yy)) := by
          have h := hcxy; change Contains _ (Real.cos (Real.pi * (pPt 2 + pPt 3))) at h; rwa [hxy_arg] at h
        have hsxyR : Contains (fsy256 ⟨pI 2 + pI 3, pI 2 + pI 3⟩) (Real.sin (xx + yy)) := by
          have h := hsxy; change Contains _ (Real.sin (Real.pi * (pPt 2 + pPt 3))) at h; rwa [hxy_arg] at h
        have hnzvc := cmul (cmul (cneg (hspR 0)) (hcpR 1)) (hcpR 3)
        have hnuwc := cmul (cmul (cneg (hcpR 0)) (hspR 1)) (hcpR 3)
        have hg30 := cadd hnzvc (cmul (hcpR 0) (hspR 1))
        have hg31 := cadd hnuwc (cmul (hspR 0) (hcpR 1))
        have hg40 := csub hnzvc (cmul (hcpR 0) (hspR 1))
        have hg41 := csub hnuwc (cmul (hspR 0) (hcpR 1))
        have hnuvs := cmul (cneg (cmul (hcpR 0) (hcpR 1))) (hspR 3)
        have hnvsz := cmul (cneg (hcpR 1)) hsxyR
        have hG0 := cmul (cadd (cadd (cadd (cadd (cmul hs0_m (cneg hs20_2')) (cmul hs2_m (cmul (cneg (hspR 0)) (hcpR 2))))
            (cmul hs3_m hg30)) (cmul hs4_m hg40)) (cmul hmu2 (cmul (cneg (hspR 0)) (hcpR 3)))) pi_bounds_sound
        have hG1 := cmul (cadd (cadd (cadd (cadd (cmul hs1_m (cneg hs21_2')) (cmul hs3_m hg31))
            (cmul hs4_m hg41)) (cmul hs5_m (cmul (cneg (hspR 1)) hcxyR))) (cmul hp.2.2.1 (cneg (hspR 1)))) pi_bounds_sound
        have hG2 := cadd (cmul (cadd (cadd (cmul hs2_m (cmul (cneg (hcpR 0)) (hspR 2))) (cmul hs5_m hnvsz))
            (cmul hp.2.2.1 (cneg hsxyR))) pi_bounds_sound) hp.2.1
        have hG3 := cadd (cmul (cadd (cadd (cadd (cadd (cmul hs3_m hnuvs) (cmul hs4_m hnuvs)) (cmul hs5_m hnvsz))
            (cmul hp.2.2.1 (cneg hsxyR))) (cmul hmu2 (cmul (cneg (hcpR 0)) (hspR 3)))) pi_bounds_sound) hp.2.1
        have hgt0 : Contains _ (|aggregateCenterSlope m G (lowLambda j) 0| * hR 0) :=
          cmul (fabs_sound (by
            have hEq : aggregateCenterSlope m G (lowLambda j) 0 =
                (m 0 * -(2 * Real.sin (2 * a)) + m 2 * (-Real.sin a * Real.cos xx) +
                  m 3 * (-Real.sin a * Real.cos b * Real.cos yy + Real.cos a * Real.sin b) +
                  m 4 * (-Real.sin a * Real.cos b * Real.cos yy - Real.cos a * Real.sin b) +
                  (lowMu j + lowMu j) * (-Real.sin a * Real.cos yy)) * Real.pi := by
              unfold aggregateCenterSlope
              rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
                Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
                Fin.sum_univ_one]
              simp only [G, w, sideT3a, angularCos, angularSin, a, b, xx, yy,
                Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val,
                Fin.isValue, Fin.val_zero, Fin.val_succ,
                if_pos (by decide : (0 : Nat) < 2)]
              change m 0 * (Real.pi * -(2 * Real.sin (2 * a))) +
                (m 1 * (Real.pi * 0) + (m 2 * (Real.pi * (-Real.sin a * Real.cos xx)) +
                (m 3 * (Real.pi * (-Real.sin a * Real.cos b * Real.cos yy + Real.cos a * Real.sin b)) +
                (m 4 * (Real.pi * (-Real.sin a * Real.cos b * Real.cos yy - Real.cos a * Real.sin b)) +
                (m 5 * (Real.pi * 0) + (lowMu j * (Real.pi * 0) +
                ((2 * lowMu j) * (Real.pi * (-Real.sin a * Real.cos yy)) + lowMu j * (Real.pi * 0)))))))) + 0 = _
              ring
            rw [← hEq] at hG0; exact hG0)) (h_hi 0)
        have hgt1 : Contains _ (|aggregateCenterSlope m G (lowLambda j) 1| * hR 1) :=
          cmul (fabs_sound (by
            have hEq : aggregateCenterSlope m G (lowLambda j) 1 =
                (m 1 * -(2 * Real.sin (2 * b)) +
                  m 3 * (-Real.cos a * Real.sin b * Real.cos yy + Real.sin a * Real.cos b) +
                  m 4 * (-Real.cos a * Real.sin b * Real.cos yy - Real.sin a * Real.cos b) +
                  m 5 * (-Real.sin b * Real.cos (xx + yy)) +
                  lowMu j * -Real.sin b) * Real.pi := by
              unfold aggregateCenterSlope
              rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
                Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
                Fin.sum_univ_one]
              simp only [G, w, sideT3b, angularCos, angularSin, a, b, xx, yy,
                Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val,
                Fin.isValue, Fin.val_zero, Fin.val_succ,
                if_pos (by decide : (1 : Nat) < 2)]
              change m 0 * (Real.pi * 0) +
                (m 1 * (Real.pi * -(2 * Real.sin (2 * b))) + (m 2 * (Real.pi * 0) +
                (m 3 * (Real.pi * (-Real.cos a * Real.sin b * Real.cos yy + Real.sin a * Real.cos b)) +
                (m 4 * (Real.pi * (-Real.cos a * Real.sin b * Real.cos yy - Real.sin a * Real.cos b)) +
                (m 5 * (Real.pi * (-Real.sin b * Real.cos (xx + yy))) + (lowMu j * (Real.pi * 0) +
                ((2 * lowMu j) * (Real.pi * 0) + lowMu j * (Real.pi * -Real.sin b)))))))) + 0 = _
              ring
            rw [← hEq] at hG1; exact hG1)) (h_hi 1)
        have hgt2 : Contains _ (|aggregateCenterSlope m G (lowLambda j) 2| * hR 2) :=
          cmul (fabs_sound (by
            have hEq : aggregateCenterSlope m G (lowLambda j) 2 =
                (m 2 * (-Real.cos a * Real.sin xx) +
                  m 5 * (-Real.cos b * Real.sin (xx + yy)) +
                  lowMu j * -Real.sin (xx + yy)) * Real.pi + lowLambda j := by
              unfold aggregateCenterSlope
              rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
                Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
                Fin.sum_univ_one]
              simp only [G, w, angularCos, angularSin, a, b, xx, yy,
                Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val,
                Fin.isValue, Fin.val_zero, Fin.val_succ,
                if_neg (by decide : ¬ (2 : Nat) < 2)]
              change m 0 * (Real.pi * 0) +
                (m 1 * (Real.pi * 0) + (m 2 * (Real.pi * (-Real.cos a * Real.sin xx)) +
                (m 3 * (Real.pi * 0) + (m 4 * (Real.pi * 0) +
                (m 5 * (Real.pi * (-Real.cos b * Real.sin (xx + yy))) +
                (lowMu j * (Real.pi * -Real.sin (xx + yy)) +
                ((2 * lowMu j) * (Real.pi * 0) + lowMu j * (Real.pi * 0)))))))) + lowLambda j = _
              ring
            rw [← hEq] at hG2; exact hG2)) (h_hi 2)
        have hgt3 : Contains _ (|aggregateCenterSlope m G (lowLambda j) 3| * hR 3) :=
          cmul (fabs_sound (by
            have hEq : aggregateCenterSlope m G (lowLambda j) 3 =
                (m 3 * (-(Real.cos a * Real.cos b) * Real.sin yy) +
                  m 4 * (-(Real.cos a * Real.cos b) * Real.sin yy) +
                  m 5 * (-Real.cos b * Real.sin (xx + yy)) +
                  lowMu j * -Real.sin (xx + yy) +
                  (lowMu j + lowMu j) * (-Real.cos a * Real.sin yy)) * Real.pi + lowLambda j := by
              unfold aggregateCenterSlope
              rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
                Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
                Fin.sum_univ_one]
              simp only [G, w, sideT3y, angularCos, angularSin, a, b, xx, yy,
                Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val,
                Fin.isValue, Fin.val_zero, Fin.val_succ,
                if_neg (by decide : ¬ (3 : Nat) < 2)]
              change m 0 * (Real.pi * 0) +
                (m 1 * (Real.pi * 0) + (m 2 * (Real.pi * 0) +
                (m 3 * (Real.pi * (-Real.cos a * Real.cos b * Real.sin yy)) +
                (m 4 * (Real.pi * (-Real.cos a * Real.cos b * Real.sin yy)) +
                (m 5 * (Real.pi * (-Real.cos b * Real.sin (xx + yy))) +
                (lowMu j * (Real.pi * -Real.sin (xx + yy)) +
                ((2 * lowMu j) * (Real.pi * (-Real.cos a * Real.sin yy)) + lowMu j * (Real.pi * 0)))))))) + lowLambda j = _
              ring
            rw [← hEq] at hG3; exact hG3)) (h_hi 3)
        have hres := csub (csub (csub (csub hfR hgt0) hgt1) hgt2) hgt3
        have hlt := lt_of_separated hp.2.2.2.2.2.2.2.2.2 hres (of_decide_eq_true hchk)
        have hmatch : d < (∑ i, F i (sideAux pPt i)) + lowLambda j * (pPt 2 + pPt 3 - 1) -
            (∑ i, loss i) - (∑ i, |m i| * geom i) - (∑ k, |aggregateCenterSlope m G (lowLambda j) k| * hR k) +
            lowNu j / 6 := by
          have hrw := low_rhs_alg (lowLambda j) (lowNu j) (pPt 2) (pPt 3)
            (residue j (sideAux pPt 0)) (residue j (sideAux pPt 1)) (residue j (sideAux pPt 2))
            (residue j (sideAux pPt 3)) (residue j (sideAux pPt 4)) (residue j (sideAux pPt 5))
            (sideAux pPt 0) (sideAux pPt 1) (sideAux pPt 2) (sideAux pPt 3) (sideAux pPt 4)
            (sideAux pPt 5) (sideAux pPt 6) (sideAux pPt 7) (sideAux pPt 8)
            (remainderSlope j (sideAux pPt 0)) (remainderSlope j (sideAux pPt 1))
            (remainderSlope j (sideAux pPt 2)) (remainderSlope j (sideAux pPt 3))
            (remainderSlope j (sideAux pPt 4)) (remainderSlope j (sideAux pPt 5))
            (lowMu j) (loss 0) (loss 1) (loss 2) (loss 3) (loss 4) (loss 5)
            (geom 0) (geom 1) (geom 2) (geom 3) (geom 4) (geom 5) (geom 6) (geom 7) (geom 8)
            (|aggregateCenterSlope m G (lowLambda j) 0| * hR 0)
            (|aggregateCenterSlope m G (lowLambda j) 1| * hR 1)
            (|aggregateCenterSlope m G (lowLambda j) 2| * hR 2)
            (|aggregateCenterSlope m G (lowLambda j) 3| * hR 3)
          have hlt_eq := hrw
          rw [show loss 0 = stepL 0 I1 1 (by norm_num) (cI_ 0) from rfl,
              show loss 1 = stepL 1 Ihalf (1 / 2) (by norm_num) (cI_ 1) from rfl,
              show loss 2 = stepL 2 I2 2 (by norm_num) (cI_ 2) from rfl,
              show loss 3 = stepL 3 I2 2 (by norm_num) (cI_ 3) from rfl,
              show loss 4 = stepL 4 I2 2 (by norm_num) (cI_ 4) from rfl,
              show loss 5 = stepL 5 I2 2 (by norm_num) (cI_ 5) from rfl] at hlt_eq
          rw [show (∑ i, F i (sideAux pPt i)) =
                (residue j (sideAux pPt 0) - lowNu j * sideAux pPt 0) +
                ((1 / 2) * residue j (sideAux pPt 1) - lowNu j / 2 * sideAux pPt 1) +
                2 * residue j (sideAux pPt 2) + 2 * residue j (sideAux pPt 3) +
                2 * residue j (sideAux pPt 4) + 2 * residue j (sideAux pPt 5) +
                lowMu j * sideAux pPt 6 + 2 * lowMu j * sideAux pPt 7 + lowMu j * sideAux pPt 8 by
              rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
                Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
                Fin.sum_univ_one]
              change (residue j (sideAux pPt 0) - lowNu j * sideAux pPt 0) +
                (((1 / 2) * residue j (sideAux pPt 1) - lowNu j / 2 * sideAux pPt 1) +
                (2 * residue j (sideAux pPt 2) + (2 * residue j (sideAux pPt 3) +
                (2 * residue j (sideAux pPt 4) + (2 * residue j (sideAux pPt 5) +
                (lowMu j * sideAux pPt 6 + (2 * lowMu j * sideAux pPt 7 + lowMu j * sideAux pPt 8))))))) = _
              ring]
          rw [show (∑ i, loss i) =
                stepL 0 I1 1 (by norm_num) (cI_ 0) +
                stepL 1 Ihalf (1 / 2) (by norm_num) (cI_ 1) +
                stepL 2 I2 2 (by norm_num) (cI_ 2) +
                stepL 3 I2 2 (by norm_num) (cI_ 3) +
                stepL 4 I2 2 (by norm_num) (cI_ 4) +
                stepL 5 I2 2 (by norm_num) (cI_ 5) + 0 + 0 + 0 by
              rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
                Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
                Fin.sum_univ_one]
              change stepL 0 I1 1 (by norm_num) (cI_ 0) +
                (stepL 1 Ihalf (1 / 2) (by norm_num) (cI_ 1) +
                (stepL 2 I2 2 (by norm_num) (cI_ 2) +
                (stepL 3 I2 2 (by norm_num) (cI_ 3) +
                (stepL 4 I2 2 (by norm_num) (cI_ 4) +
                (stepL 5 I2 2 (by norm_num) (cI_ 5) + (0 + (0 + 0))))))) = _
              ring]
          rw [show (∑ i, |m i| * geom i) =
                |remainderSlope j (sideAux pPt 0) - lowNu j| * geom 0 +
                |(1 / 2) * remainderSlope j (sideAux pPt 1) - lowNu j / 2| * geom 1 +
                |2 * remainderSlope j (sideAux pPt 2)| * geom 2 +
                |2 * remainderSlope j (sideAux pPt 3)| * geom 3 +
                |2 * remainderSlope j (sideAux pPt 4)| * geom 4 +
                |2 * remainderSlope j (sideAux pPt 5)| * geom 5 +
                |lowMu j| * geom 6 + |2 * lowMu j| * geom 7 + |lowMu j| * geom 8 by
              rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
                Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
                Fin.sum_univ_one]
              change |remainderSlope j (sideAux pPt 0) - lowNu j| * geom 0 +
                (|(1 / 2) * remainderSlope j (sideAux pPt 1) - lowNu j / 2| * geom 1 +
                (|2 * remainderSlope j (sideAux pPt 2)| * geom 2 +
                (|2 * remainderSlope j (sideAux pPt 3)| * geom 3 +
                (|2 * remainderSlope j (sideAux pPt 4)| * geom 4 +
                (|2 * remainderSlope j (sideAux pPt 5)| * geom 5 +
                (|lowMu j| * geom 6 + (|2 * lowMu j| * geom 7 + |lowMu j| * geom 8))))))) = _
              ring]
          rw [show (∑ k, |aggregateCenterSlope m G (lowLambda j) k| * hR k) =
                |aggregateCenterSlope m G (lowLambda j) 0| * hR 0 +
                |aggregateCenterSlope m G (lowLambda j) 1| * hR 1 +
                |aggregateCenterSlope m G (lowLambda j) 2| * hR 2 +
                |aggregateCenterSlope m G (lowLambda j) 3| * hR 3 by
              rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
              change |aggregateCenterSlope m G (lowLambda j) 0| * hR 0 +
                (|aggregateCenterSlope m G (lowLambda j) 1| * hR 1 +
                (|aggregateCenterSlope m G (lowLambda j) 2| * hR 2 +
                |aggregateCenterSlope m G (lowLambda j) 3| * hR 3)) = _
              ring]
          rw [← hlt_eq]
          simp only [if_true, if_false, Bool.false_eq_true, ↓reduceIte,
            show Fin.castLE edgeCast._proof_1 0 = 0 from rfl,
            show Fin.castLE edgeCast._proof_1 1 = 1 from rfl,
            show Fin.castLE edgeCast._proof_1 2 = 2 from rfl,
            show Fin.castLE edgeCast._proof_1 3 = 3 from rfl,
            show Fin.castLE edgeCast._proof_1 4 = 4 from rfl,
            show Fin.castLE edgeCast._proof_1 5 = 5 from rfl] at hlt
          exact hlt
        linarith only [hagg, hmatch]

/-! ### Fast flat-list leaf-box combinators (for chunked 50-leaf theorems!) -/

def checkLeafList (chk : AngularBox → Nat → Bool) (xs : List (AngularBox × Nat)) : Bool :=
  xs.all (fun p => chk p.1 p.2)

theorem cover_of_mem_list {chk : AngularBox → Nat → Bool} {P : AngularPoint → Prop}
    (hs : ∀ B dep, chk B dep = true → ∀ x, inBox B x → P x)
    {xs : List (AngularBox × Nat)} (hall : checkLeafList chk xs = true)
    {B : AngularBox} {dep : Nat} (hm : (B, dep) ∈ xs) :
    ∀ x, inBox B x → P x :=
  hs B dep (List.all_eq_true.mp hall (B, dep) hm)

end FastCheckers
end Sphere.Proofs.M728Work
