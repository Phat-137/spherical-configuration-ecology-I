-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/PhaseOuter.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
import SphereWork.M341.Core.PhasePrim

/-!
# M341 full `phase` control-flow semantics

This file ports the outer `phase` function of `cover.cpp` on top of the
verified interval primitives `projF` and `applyF`, and proves that a real
branch satisfying the geometric constraints forces `phase` to return
`true`.
-/

noncomputable section

set_option maxHeartbeats 1000000

namespace Sphere.Work.M341.Far.Phase

open Sphere.Work.M341.Far.Interval

/-- Interval data needed from one layer by `phase`. -/
structure PhaseLayI where
  U : I
  b : I
  c : I
  a : I
  R00 : I
  R01 : I
  R02 : I
  R11 : I
  R12 : I
  Aiso : I
  p0 : I
  rv0 : I
  rv1 : I
  rv2 : I
  A0 : I
  A1 : I
  A2 : I
  deriving Inhabited

/-- Real data corresponding to `PhaseLayI`. -/
structure PhaseLayR where
  U : ℝ
  b : ℝ
  c : ℝ
  a : ℝ
  R00 : ℝ
  R01 : ℝ
  R02 : ℝ
  R11 : ℝ
  R12 : ℝ
  Aiso : ℝ
  p0 : ℝ
  rv0 : ℝ
  rv1 : ℝ
  rv2 : ℝ
  A0 : ℝ
  A1 : ℝ
  A2 : ℝ

def PhaseLayMem (LI : PhaseLayI) (LR : PhaseLayR) : Prop :=
  Mem LI.U LR.U ∧ Mem LI.b LR.b ∧ Mem LI.c LR.c ∧ Mem LI.a LR.a ∧
  Mem LI.R00 LR.R00 ∧ Mem LI.R01 LR.R01 ∧ Mem LI.R02 LR.R02 ∧
  Mem LI.R11 LR.R11 ∧ Mem LI.R12 LR.R12 ∧ Mem LI.Aiso LR.Aiso ∧
  Mem LI.p0 LR.p0 ∧
  Mem LI.rv0 LR.rv0 ∧ Mem LI.rv1 LR.rv1 ∧ Mem LI.rv2 LR.rv2 ∧
  Mem LI.A0 LR.A0 ∧ Mem LI.A1 LR.A1 ∧ Mem LI.A2 LR.A2

def layA (p : PhaseLayI) : ℕ → I
  | 0 => p.A0 | 1 => p.A1 | _ => p.A2
def layRv (p : PhaseLayI) : ℕ → I
  | 0 => p.rv0 | 1 => p.rv1 | _ => p.rv2
def layAr (p : PhaseLayR) : ℕ → ℝ
  | 0 => p.A0 | 1 => p.A1 | _ => p.A2
def layRvr (p : PhaseLayR) : ℕ → ℝ
  | 0 => p.rv0 | 1 => p.rv1 | _ => p.rv2

/-- Interval basis data from `Basis`. -/
structure BasisI where
  X0 : I
  X1 : I
  X2 : I
  Y0 : I
  Y1 : I
  Y2 : I
  mx : I
  my : I
  px : I
  py : I
  deriving Inhabited

/-- Real basis data from `Basis`. -/
structure BasisR where
  X0 : ℝ
  X1 : ℝ
  X2 : ℝ
  Y0 : ℝ
  Y1 : ℝ
  Y2 : ℝ
  mx : ℝ
  my : ℝ
  px : ℝ
  py : ℝ

def BasisMem (BI : BasisI) (BR : BasisR) : Prop :=
  Mem BI.X0 BR.X0 ∧ Mem BI.X1 BR.X1 ∧ Mem BI.X2 BR.X2 ∧
  Mem BI.Y0 BR.Y0 ∧ Mem BI.Y1 BR.Y1 ∧ Mem BI.Y2 BR.Y2 ∧
  Mem BI.mx BR.mx ∧ Mem BI.my BR.my ∧ Mem BI.px BR.px ∧ Mem BI.py BR.py

def basisX (a : BasisI) : ℕ → I
  | 0 => a.X0 | 1 => a.X1 | _ => a.X2
def basisY (a : BasisI) : ℕ → I
  | 0 => a.Y0 | 1 => a.Y1 | _ => a.Y2
def basisXr (a : BasisR) : ℕ → ℝ
  | 0 => a.X0 | 1 => a.X1 | _ => a.X2
def basisYr (a : BasisR) : ℕ → ℝ
  | 0 => a.Y0 | 1 => a.Y1 | _ => a.Y2

/-- Intermediate expressions of `Basis::init` (`cover.cpp`). -/
def bX0 (L : PhaseLayI) : I := rt L.R00
def bX1 (L : PhaseLayI) : I := div L.R01 (rt L.R00)
def bX2 (L : PhaseLayI) : I := div L.R02 (rt L.R00)
def bY1 (L : PhaseLayI) : I := rt (sub L.R11 (sq (bX1 L)))
def bY2 (L : PhaseLayI) : I :=
  div (sub L.R12 (mul (bX1 L) (bX2 L))) (bY1 L)
def bmx (L : PhaseLayI) : I := div L.Aiso L.R00
def bmy (L : PhaseLayI) : I :=
  mul (point 2) (add (mul (bX1 L) (bY1 L)) (mul (bX2 L) (bY2 L)))
def bpx (L : PhaseLayI) : I := div L.p0 (rt L.R00)
def bpy (L : PhaseLayI) : I := add (mul (bY1 L) L.c) (mul (bY2 L) L.a)

/-- `Basis::init` of `cover.cpp`. -/
def basisInitF (L : PhaseLayI) : Option BasisI := do
  if (bX0 L).l < D0 / 128 then none else
  if (bY1 L).l < D0 / 128 then none else
  pure { X0 := bX0 L, X1 := bX1 L, X2 := bX2 L, Y0 := raw 0 0,
         Y1 := bY1 L, Y2 := bY2 L, mx := bmx L, my := bmy L,
         px := bpx L, py := bpy L }



/-! ### Outer `phase` control flow -/

def pair3 : List (ℕ × ℕ) := [(0,1), (1,0), (1,1)]
def pair4 : List (ℕ × ℕ) := [(0,0), (0,1), (1,0), (1,1)]
def pairSigns : List (ℤ × ℤ) := [(-1,-1), (-1,1), (1,-1), (1,1)]
def signEs : List ℤ := [1, -1]
def signSs : List ℤ := [-1, 1]
def signKs : List ℤ := [-1, 1]

def phaseAB (a b : BasisI) (e : ℤ) (i j : ℕ) : I × I :=
  let A := add (mul (basisX a i) (basisX b j))
    (mul (point e) (mul (basisY a i) (basisY b j)))
  let B := sub (mul (basisY a i) (basisX b j))
    (mul (point e) (mul (basisX a i) (basisY b j)))
  (A, B)

def phaseZ (x y : PhaseLayI) (H : I) (i j : ℕ) : I :=
  add (sub (mul (point 2) H) (mul halfI (add (layA x i) (layA y j))))
    (pt (ab (div (mul (layRv x i) (layRv y j)) H)))

def projPair (x y : PhaseLayI) (H : I) (a b : BasisI) (e sgn : ℤ)
    (ij : ℕ × ℕ) (c s : I) : Option (I × I) :=
  let i := ij.1
  let j := ij.2
  let AB := phaseAB a b e i j
  let zI := phaseZ x y H i j
  let z := zI.r
  if z < 0 then none else projF sgn AB.1 AB.2 ⟨-z, z⟩ c s

def projPass (x y : PhaseLayI) (H : I) (a b : BasisI) (e sgn : ℤ) :
    List (ℕ × ℕ) → I → I → Option (I × I)
  | [], c, s => some (c, s)
  | ij :: rest, c, s =>
    match projPair x y H a b e sgn ij c s with
    | none => none
    | some (c', s') => projPass x y H a b e sgn rest c' s'

def matrixPair (x y : PhaseLayI) (H : I) (a b : BasisI) (e : ℤ)
    (cp sp : I) (ij : ℕ × ℕ) : Bool :=
  let i := ij.1
  let j := ij.2
  let AB := phaseAB a b e i j
  let K := sub (add (mul AB.1 cp) (mul AB.2 sp))
    (div (mul (layRv x i) (layRv y j)) H)
  let bound := sub (mul (point 2) H) (mul halfI (add (layA x i) (layA y j)))
  decide ¬ (ma K > bound.r)

def matrixPass (x y : PhaseLayI) (H : I) (a b : BasisI) (e : ℤ)
    (cp sp : I) : List (ℕ × ℕ) → Bool
  | [] => true
  | ij :: rest =>
    if matrixPair x y H a b e cp sp ij then matrixPass x y H a b e cp sp rest
    else false

def cpI (sgn k : ℤ) (C : I) : I := mul (mul (point sgn) C) (point k)
def spI (k : ℤ) (S : I) : I := mul (point k) S

def rhoZero1 (a b : BasisI) (e sgn k : ℤ) (C S : I) : I :=
  let cp := cpI sgn k C
  let sp := spI k S
  add (sub a.px (mul cp b.px)) (mul (mul (point e) sp) b.py)

def rhoZero2 (a b : BasisI) (e sgn k : ℤ) (C S : I) : I :=
  let cp := cpI sgn k C
  let sp := spI k S
  sub (sub a.py (mul sp b.px)) (mul (mul (point e) cp) b.py)

def crossXX (a : BasisI) (ii jj : ℤ) : I :=
  add (add (mul (point ii) a.X0) (mul (point jj) a.X1))
    (mul (point (ii * jj)) a.X2)

def crossYY (a : BasisI) (ii jj : ℤ) : I :=
  add (mul (point jj) a.Y1) (mul (point (ii * jj)) a.Y2)

def crossZ (x : PhaseLayI) (H : I) (ii jj : ℤ) : I :=
  add (add (add H (mul (point ii) x.b)) (mul (point jj) x.c))
    (mul (point (ii * jj)) x.a)

def crossA (x y : PhaseLayI) (H : I) (a b : BasisI) (e : ℤ)
    (ii jj rr tt : ℤ) : I :=
  add (mul (crossXX a ii jj) (crossXX b rr tt))
    (mul (point e) (mul (crossYY a ii jj) (crossYY b rr tt)))

def crossB (x y : PhaseLayI) (H : I) (a b : BasisI) (e : ℤ)
    (ii jj rr tt : ℤ) : I :=
  sub (mul (crossYY a ii jj) (crossXX b rr tt))
    (mul (point e) (mul (crossXX a ii jj) (crossYY b rr tt)))

def crossU1 (x y : PhaseLayI) (H : I) (ii jj rr tt : ℤ) : I :=
  add (point 1) (div (mul (crossZ x H ii jj) (crossZ y H rr tt)) H)

def crossU2 (x y : PhaseLayI) (H : I) (ii jj rr tt : ℤ) : I :=
  sub (sub (mul (point 4) (add (crossZ x H ii jj) (crossZ y H rr tt))) (point 3))
    (div (mul (crossZ x H ii jj) (crossZ y H rr tt)) H)

def crossOne (x y : PhaseLayI) (H : I) (a b : BasisI) (e sgn k : ℤ)
    (C S : I) (task : ℤ × ℤ × ℤ × ℤ) : Option (I × I) :=
  let ii := task.1
  let jj := task.2.1
  let rr := task.2.2.1
  let tt := task.2.2.2
  match applyF sgn k (crossA x y H a b e ii jj rr tt)
      (crossB x y H a b e ii jj rr tt) (crossU1 x y H ii jj rr tt) C S with
  | none => none
  | some (C1, S1) =>
      applyF sgn k (neg (crossA x y H a b e ii jj rr tt))
        (neg (crossB x y H a b e ii jj rr tt)) (crossU2 x y H ii jj rr tt) C1 S1

def crossTasks : List (ℤ × ℤ × ℤ × ℤ) :=
  pairSigns.flatMap fun p => pairSigns.map fun q => (p.1, p.2, q.1, q.2)

def crossPass (x y : PhaseLayI) (H : I) (a b : BasisI) (e sgn k : ℤ) :
    List (ℤ × ℤ × ℤ × ℤ) → I → I → Option (I × I)
  | [], C, S => some (C, S)
  | task :: rest, C, S =>
    match crossOne x y H a b e sgn k C S task with
    | none => none
    | some (C', S') => crossPass x y H a b e sgn k rest C' S'

def phaseK (x y : PhaseLayI) (H : I) (a b : BasisI) (e sgn k : ℤ)
    (c s : I) : Bool :=
  let C := c
  let S := s
  let cp := cpI sgn k C
  let sp := spI k S
  if (rhoZero1 a b e sgn k C S).zero && (rhoZero2 a b e sgn k C S).zero then
    if matrixPass x y H a b e cp sp pair4 then
      match crossPass x y H a b e sgn k crossTasks C S with
      | some _ => true
      | none => false
    else false
  else false

def phaseKs (x y : PhaseLayI) (H : I) (a b : BasisI) (e sgn : ℤ)
    (c s : I) : List ℤ → Bool
  | [] => false
  | k :: rest =>
    if phaseK x y H a b e sgn k c s then true
    else phaseKs x y H a b e sgn c s rest

def phaseSign (x y : PhaseLayI) (H : I) (a b : BasisI) (e sgn : ℤ)
    (cmr : ℤ) : Bool :=
  let c0 := raw 0 cmr
  let s0 := rt (sub (point 1) (sq c0))
  match projF sgn (add a.mx b.mx) (sub a.my (mul (point e) b.my))
      (point 0) c0 s0 with
  | none => false
  | some (c1, s1) =>
    match projF sgn (add a.my (mul (point e) b.my)) (sub b.mx a.mx)
        (point 0) c1 s1 with
    | none => false
    | some (c2, s2) =>
      match projPass x y H a b e sgn pair3 c2 s2 with
      | none => false
      | some (c3, s3) => phaseKs x y H a b e sgn c3 s3 signKs

def phaseSigns (x y : PhaseLayI) (H : I) (a b : BasisI) (e : ℤ)
    (cmr : ℤ) : List ℤ → Bool
  | [] => false
  | sgn :: rest =>
    if phaseSign x y H a b e sgn cmr then true
    else phaseSigns x y H a b e cmr rest

def phaseEs (x y : PhaseLayI) (H : I) (a b : BasisI) (cmr : ℤ) :
    List ℤ → Bool
  | [] => false
  | e :: rest =>
    if phaseSigns x y H a b e cmr signSs then true
    else phaseEs x y H a b cmr rest

def bodyCr (x y : PhaseLayI) (H : I) : I :=
  sub (mul (point 2) H) (mul halfI (add x.U y.U))

def bodyZ (x y : PhaseLayI) (H : I) : I :=
  add (bodyCr x y H) (pt (ab (div (mul x.b y.b) H)))

def bodyCm (x y : PhaseLayI) (H : I) (a b : BasisI) : I :=
  div (bodyZ x y H) (mul a.X0 b.X0)

def phaseBody (x y : PhaseLayI) (H : I) (a b : BasisI) : Bool :=
  if (bodyCr x y H).r < 0 then false else
  if (bodyCm x y H a b).r < 0 then false else
  let cmr := min (bodyCm x y H a b).r D0
  phaseEs x y H a b cmr signEs

def phaseF (x y : PhaseLayI) (H : I) : Bool :=
  match basisInitF x, basisInitF y with
  | some a, some b => phaseBody x y H a b
  | _, _ => true



/-! ### Soundness of `basisInitF` -/

lemma isq_pos_imp_pos {n : ℤ} (h : 0 < isq n) : 0 < n := by
  by_contra hn
  push Not at hn
  apply (ne_of_gt h)
  unfold isq
  have hto : n.toNat = 0 := Int.toNat_eq_zero.mpr hn
  simp [hto]

lemma basisInitF_sound {LI : PhaseLayI} {LR : PhaseLayR} {BI : BasisI} {BR : BasisR}
    (hinit : basisInitF LI = some BI) (hL : PhaseLayMem LI LR)
    (hX0sq : BR.X0 ^ 2 = LR.R00) (hX0pos : 0 < BR.X0)
    (hY0 : BR.Y0 = 0)
    (hR01 : LR.R01 = BR.X0 * BR.X1)
    (hR02 : LR.R02 = BR.X0 * BR.X2)
    (hR11 : LR.R11 = BR.X1 ^ 2 + BR.Y1 ^ 2) (hY1nonneg : 0 ≤ BR.Y1)
    (hR12 : LR.R12 = BR.X1 * BR.X2 + BR.Y1 * BR.Y2)
    (hAiso : LR.Aiso = LR.R00 * BR.mx)
    (hmy : BR.my = 2 * (BR.X1 * BR.Y1 + BR.X2 * BR.Y2))
    (hp0 : LR.p0 = BR.X0 * BR.px)
    (hpy : BR.py = BR.Y1 * LR.c + BR.Y2 * LR.a) :
    BasisMem BI BR := by
  rcases hL with ⟨hU, hb, hc, ha, hR00, hR01m, hR02m, hR11m, hR12m, hAisom,
    hp0m, hrv0, hrv1, hrv2, hA0, hA1, hA2⟩
  unfold basisInitF at hinit
  by_cases h1 : (bX0 LI).l < D0 / 128
  · rw [if_pos h1] at hinit; simp at hinit
  rw [if_neg h1] at hinit
  by_cases h2 : (bY1 LI).l < D0 / 128
  · rw [if_pos h2] at hinit; simp at hinit
  rw [if_neg h2] at hinit
  simp at hinit
  cases hinit
  have htposZ : 0 < (bX0 LI).l := by
    have hD : (0 : ℤ) < D0 / 128 := by decide
    omega
  have hR00posZ : 0 < LI.R00.l := by
    apply isq_pos_imp_pos
    simpa [bX0, rt] using htposZ
  have hY1posZ : 0 < (bY1 LI).l := by
    have hD : (0 : ℤ) < D0 / 128 := by decide
    omega
  have hX0mem : Mem (bX0 LI) BR.X0 := by
    have h := rt_mem_any hR00
    have heq : Real.sqrt LR.R00 = BR.X0 := by
      rw [← hX0sq, Real.sqrt_sq_eq_abs, abs_of_pos hX0pos]
    simpa [bX0, heq] using h
  have hX1mem : Mem (bX1 LI) BR.X1 := by
    have h := div_mem hR01m hX0mem htposZ
    have heq : LR.R01 / BR.X0 = BR.X1 := by
      rw [hR01]; field_simp [ne_of_gt hX0pos]
    simpa [bX1, bX0, heq] using h
  have hX2mem : Mem (bX2 LI) BR.X2 := by
    have h := div_mem hR02m hX0mem htposZ
    have heq : LR.R02 / BR.X0 = BR.X2 := by
      rw [hR02]; field_simp [ne_of_gt hX0pos]
    simpa [bX2, bX0, heq] using h
  have hY0mem : Mem (raw 0 0) BR.Y0 := by
    rw [hY0]; unfold Mem raw; dsimp only
    constructor <;> norm_num
  have hY1mem : Mem (bY1 LI) BR.Y1 := by
    have hsub : Mem (sub LI.R11 (sq (bX1 LI))) (LR.R11 - BR.X1 ^ 2) := by
      have := sub_mem hR11m (sq_mem hX1mem)
      simpa [pow_two] using this
    have h := rt_mem_any hsub
    have heq : Real.sqrt (LR.R11 - BR.X1 ^ 2) = BR.Y1 := by
      have hs : LR.R11 - BR.X1 ^ 2 = BR.Y1 ^ 2 := by rw [hR11]; ring
      rw [hs, Real.sqrt_sq_eq_abs, abs_of_nonneg hY1nonneg]
    simpa [bY1, heq] using h
  have hY1posR : 0 < BR.Y1 := by
    by_contra hle
    push Not at hle
    have hmem := hY1mem
    unfold Mem at hmem
    have hcast : ((bY1 LI).l : ℝ) > 0 := by
      have := hY1posZ; exact_mod_cast this
    have := hmem.1
    nlinarith [D0_posR]
  have hY2mem : Mem (bY2 LI) BR.Y2 := by
    have hsub : Mem (sub LI.R12 (mul (bX1 LI) (bX2 LI)))
        (LR.R12 - BR.X1 * BR.X2) := by
      have := sub_mem hR12m (mul_mem hX1mem hX2mem)
      simpa using this
    have h := div_mem hsub hY1mem hY1posZ
    have heq : (LR.R12 - BR.X1 * BR.X2) / BR.Y1 = BR.Y2 := by
      rw [hR12]; field_simp [ne_of_gt hY1posR] <;> ring
    simpa [bY2, heq] using h
  have hmxmem : Mem (bmx LI) BR.mx := by
    have h := div_mem hAisom hR00 hR00posZ
    have hne : LR.R00 ≠ 0 := by
      have : (0 : ℝ) < (LI.R00.l : ℝ) := by exact_mod_cast hR00posZ
      nlinarith [hR00.1]
    have heq : LR.Aiso / LR.R00 = BR.mx := by
      rw [hAiso]; field_simp [hne]
    simpa [bmx, heq] using h
  have hmymem : Mem (bmy LI) BR.my := by
    have h := mul_mem (point_mem 2)
      (add_mem (mul_mem hX1mem hY1mem) (mul_mem hX2mem hY2mem))
    have heq : (2 : ℝ) * (BR.X1 * BR.Y1 + BR.X2 * BR.Y2) = BR.my := by
      rw [hmy]
    simpa [bmy, heq] using h
  have hpxmem : Mem (bpx LI) BR.px := by
    have h := div_mem hp0m hX0mem htposZ
    have heq : LR.p0 / BR.X0 = BR.px := by
      rw [hp0]; field_simp [ne_of_gt hX0pos]
    simpa [bpx, bX0, heq] using h
  have hpymem : Mem (bpy LI) BR.py := by
    have h := add_mem (mul_mem hY1mem hc) (mul_mem hY2mem ha)
    have heq : BR.Y1 * LR.c + BR.Y2 * LR.a = BR.py := by rw [hpy]
    simpa [bpy, heq] using h
  exact ⟨hX0mem, hX1mem, hX2mem, hY0mem, hY1mem, hY2mem,
    hmxmem, hmymem, hpxmem, hpymem⟩

end Sphere.Work.M341.Far.Phase
