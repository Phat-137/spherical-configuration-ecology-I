-- Adapted by inertia42 from rofmulc18k, #875, CC BY-NC 4.0.
-- Source at c252f461427af084ff1fab56f4d4961810c2d68f
-- formal/SphereWork/M342/Canon/CheckerEval.lean
-- Far-domain version with independent modules and declarations. See LICENSE and NOTICE.md.
/-! Fixed-point checker for closed far boxes.  All stored endpoints have
denominator 2^26.  Leaf tests start from the uncontracted split box. -/

namespace Sphere.Work.M341.Far.Cert

def D0 : Int := 67108864
abbrev Z := Int

def down (a : Z) : Z := a / D0

structure I where
  l : Z
  r : Z
  deriving DecidableEq, Repr, Inhabited

def I.cut (a b : I) : Option I :=
  let l := max a.l b.l
  let r := min a.r b.r
  if l ≤ r then some ⟨l, r⟩ else none

def I.restrictTo (a : I) (x y : Z) : Option I :=
  if x ≤ y then a.cut ⟨x, y⟩ else none

def I.wid (a : I) : Z := a.r - a.l
def I.zero (a : I) : Bool := decide (a.l ≤ 0) && decide (0 ≤ a.r)
def I.ab (a : I) : Z := max (-a.l) a.r
def I.ma (a : I) : Z := max (max a.l (-a.r)) 0

def pt (z : Z) : I := ⟨z, z⟩
/-- `I(k)` in cover.cpp: point interval at real integer `k` (scaled by D0). -/
def cI (z : Z) : I := ⟨z * D0, z * D0⟩
def ineg (a : I) : I := ⟨-a.r, -a.l⟩
def iadd (a b : I) : I := ⟨a.l + b.l, a.r + b.r⟩
def isub (a b : I) : I := ⟨a.l - b.r, a.r - b.l⟩

def imul (a b : I) : I :=
  let u := a.l * b.l
  let v := a.l * b.r
  let w := a.r * b.l
  let z := a.r * b.r
  ⟨down (min (min u v) (min w z)), - down (- (max (max u v) (max w z)))⟩

def isq (a : I) : I :=
  let lo := a.ma * a.ma
  let hi := a.ab * a.ab
  ⟨down lo, - down (- hi)⟩

/-- Exact floor square root of a nonnegative Int (matches cover.cpp's `isq`). -/
def isqrtZ (p : Z) : Z :=
  if p ≤ 0 then 0 else (Nat.sqrt p.toNat : Z)

/-- `floor(sqrt(max 0 n * D0))`, matching `Interval.isq`. -/
def isqZ (n : Z) : Z :=
  if n ≤ 0 then 0 else (Nat.sqrt (n.toNat * 67108864) : Z)

def irt (a : I) : I :=
  let b := isqZ a.r
  ⟨isqZ a.l, if b * b < a.r * D0 then b + 1 else b⟩

def idiv (a b : I) : I :=
  imul a ⟨D0 * D0 / b.r, (D0 * D0 + b.l - 1) / b.l⟩

def half : I := pt (D0 / 2)
def quarter : I := pt (D0 / 4)
def eighth : I := pt (D0 / 8)

structure Lay where
  g : I
  f : I
  b : I
  c : I
  a : I
  U : I
  V : I
  W : I
  L : I
  Aiso : I
  Qz : I
  R00 : I
  R01 : I
  R02 : I
  R11 : I
  R12 : I
  R22 : I
  q0 : I
  q1 : I
  q2 : I
  rv0 : I
  rv1 : I
  rv2 : I
  p0 : I
  p1 : I
  p2 : I
  T : I
  D : I
  P : I
  R2 : I
  A0 : I
  A1 : I
  A2 : I
  deriving Inhabited

structure Box where
  d : I
  x : Lay
  y : Lay
  deriving Inhabited

def zeroLay : Lay :=
  ⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,
   ⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,
   ⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,
   ⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩

/-- One `Lay::check` call (two passes), returns none when C++ returns false. -/
def layPass (d H l : I) (L0 : Lay) : Option Lay := do
  let L := L0
  let f ← L.f.cut (iadd d (isub L.W L.g))
  let L := { L with f := f }
  let g ← L.g.cut (iadd d (isub L.W L.f))
  let L := { L with g := g }
  let W ← L.W.cut (isub (iadd L.f L.g) d)
  let L := { L with W := W }
  let g ← L.g.restrictTo (2 * L.b.l) L.f.r
  let L := { L with g := g }
  let f ← L.f.restrictTo (max L.g.l (2 * L.c.ma))
      (imul (isub (iadd (cI 1) (iadd d d)) L.g) half).r
  let L := { L with f := f }
  let U := isub (iadd (cI 1) d) L.g
  let V := isub (iadd (cI 1) d) L.f
  let V ← V.cut (iadd (isub (cI 1) L.W) L.g)
  let L := { L with U := U, V := V }
  let W ← L.W.restrictTo (idiv (isq L.a) H).l L.V.r
  let L := { L with W := W }
  let g ← L.g.cut (iadd d (isub L.W L.f))
  let L := { L with g := g }
  let f ← L.f.cut (iadd d (isub L.W L.g))
  let L := { L with f := f }
  let a ← L.a.cut (⟨0, min (imul (isub (iadd (cI 1) d) L.W) half).r (irt (imul L.W H)).r⟩)
  let L := { L with a := a }
  let b ← L.b.cut (⟨0, (L.g.r + 1) / 2⟩)
  let L := { L with b := b }
  let c ← L.c.cut (⟨-((L.f.r + 1) / 2), (L.f.r + 1) / 2⟩)
  let L := { L with c := c }
  let Lv ← (iadd (iadd (isq L.a) (isq L.b)) (isq L.c)).cut l
  let L := { L with L := Lv }
  let a ← L.a.cut (irt (isub (isub L.L (isq L.b)) (isq L.c)))
  let L := { L with a := a }
  let b ← L.b.cut (irt (isub (isub L.L (isq L.a)) (isq L.c)))
  let L := { L with b := b }
  let tmp := irt (isub (isub L.L (isq L.a)) (isq L.b))
  let tc := if 0 ≤ L.c.l then tmp else if L.c.r ≤ 0 then ineg tmp else ⟨-tmp.r, tmp.r⟩
  let c ← L.c.cut tc
  let L := { L with c := c }
  let a2 := isq L.a
  let b2 := isq L.b
  let c2 := isq L.c
  let S := isub (imul L.U L.V) a2
  let Q := isub (imul H L.W) a2
  let N0 := iadd
    (iadd
      (imul (iadd (iadd (imul H L.U) (imul L.V L.W)) (iadd a2 a2)) b2)
      (imul (iadd (iadd (imul H L.V) (imul L.U L.W)) (iadd a2 a2)) c2))
    (imul (imul (imul (cI 6) L.a) L.b) L.c)
  let N := isub N0 (isq (isub b2 c2))
  let N ← N.cut (imul S Q)
  let bi := iadd b2 c2
  let bi ← bi.cut (isub L.L a2)
  let Q0 := isub (imul H L.W) L.L
  let M00 := iadd
    (iadd
      (imul (iadd (iadd (imul L.U (isub L.f (iadd d d))) (imul L.V L.W)) (iadd (iadd a2 a2) a2)) b2)
      (imul (iadd (iadd (imul L.V (isub L.g (iadd d d))) (imul L.U L.W)) (iadd (iadd a2 a2) a2)) c2))
    (imul (imul (imul (cI 6) L.a) L.b) L.c)
  let M0 := isub M00 (isq (isub b2 c2))
  let M0 ← M0.cut (isub N (imul S bi))
  let M0 ← M0.cut (imul Q0 S)
  let L ← if S.l > D0 / 128 then do
      let Q0 ← Q0.cut (idiv M0 S)
      let W ← L.W.cut (idiv (iadd Q0 L.L) H)
      let Lv ← L.L.cut (isub (imul H W) Q0)
      pure { L with W := W, L := Lv }
    else pure L
  let L ← if S.l > D0 / 128 then do
      let Q ← Q.cut (idiv N S)
      let Qz ← L.Qz.cut Q
      let W ← L.W.cut (idiv (iadd Q a2) H)
      let a ← L.a.cut (irt (isub (imul H W) Q))
      let L := { L with Qz := Qz, W := W, a := a }
      let g ← L.g.cut (iadd d (isub L.W L.f))
      let L := { L with g := g }
      let f ← L.f.cut (iadd d (isub L.W L.g))
      pure { L with f := f }
    else pure L
  pure L

def layCheck (d H l : I) (L0 : Lay) : Option Lay := do
  let L1 ← layPass d H l { L0 with Qz := ⟨0, D0⟩ }
  let L ← layPass d H l L1
  -- post loop
  let U := L.U; let V := L.V; let W := L.W
  let b := L.b; let c := L.c; let a := L.a
  let lh := idiv L.L H
  let s20 := idiv (isq b) H
  let R00 := isub U s20
  let R00 ← R00.cut (⟨0, 2 * D0⟩)
  let s21 := idiv (isq c) H
  let R11 := isub V s21
  let R11 ← R11.cut (⟨0, 2 * D0⟩)
  let s22 := idiv (isq a) H
  let R22 := isub W s22
  let R22 ← R22.cut (⟨0, 2 * D0⟩)
  let R01 := isub (ineg a) (idiv (imul b c) H)
  let R12 := isub (ineg b) (idiv (imul c a) H)
  let R02 := isub (ineg c) (idiv (imul a b) H)
  let p0 := isub (imul (isub U lh) b) (imul (iadd c c) a)
  let p1 := isub (imul (isub V lh) c) (imul (iadd a a) b)
  let p2 := isub (imul (isub W lh) a) (imul (iadd b b) c)
  let q0 := isub (isub (isub (cI 1) (isq (isub (cI 1) U))) L.L) (isq b)
  let q1 := isub (isub (isub (cI 1) (isq (isub (cI 1) V))) L.L) (isq c)
  let q2 := isub (isub (isub (cI 1) (isq (isub (cI 1) W))) L.L) (isq a)
  if q0.r < 0 || q1.r < 0 || q2.r < 0 then none else
  let R22 ← R22.cut (idiv L.Qz H)
  let T := isub (iadd (cI 2) d) lh
  let P := isub
    (iadd (iadd (imul (isub U lh) (isq b)) (imul (isub V lh) (isq c)))
      (imul (isub W lh) (isq a)))
    (imul (imul (imul (cI 6) a) b) c)
  let B2 := iadd (isq b) (isq c)
  let B2 ← B2.cut (isub L.L (isq a))
  let p00 := isub
    (iadd (iadd (imul (isub W lh) L.L) (imul (isub V W) B2))
      (imul (isub L.f L.g) (isq b)))
    (imul (imul (imul (cI 6) a) b) c)
  let P ← P.cut p00
  let P ← P.cut (⟨0, (iadd L.L L.L).r⟩)
  let R2 := iadd (iadd (isq p0) (isq p1)) (isq p2)
  let delta := iadd (isub L.f L.g) (idiv (isub (isq c) (isq b)) H)
  let Dv := isub
    (iadd (iadd (iadd (isq delta) (imul (cI 4) (isq R01))) (isq R22))
      (imul (cI 4) (iadd (isq R12) (isq R02))))
    (imul (imul (cI 2) (isub T R22)) R22)
  let Dv ← Dv.cut (⟨0, 4 * D0⟩)
  let Aiso := iadd (imul R00 (isub delta R22)) (imul (cI 2) (iadd (isq R01) (isq R02)))
  pure { L with
    g := L.g, f := L.f, b := b, c := c, a := a, U := U, V := V, W := W, L := L.L,
    Aiso := Aiso, Qz := L.Qz, R00 := R00, R01 := R01, R02 := R02,
    R11 := R11, R12 := R12, R22 := R22, q0 := q0, q1 := q1, q2 := q2,
    rv0 := b, rv1 := c, rv2 := a, p0 := p0, p1 := p1, p2 := p2,
    T := T, D := Dv, P := P, R2 := R2, A0 := U, A1 := V, A2 := W }


end Sphere.Work.M341.Far.Cert

namespace Sphere.Work.M341.Far.Cert

/-- `Ecost` from cover.cpp. -/
def ecost (p : Lay) (d : I) : I :=
  let ZZ := isub (idiv (iadd (cI 2) d) (cI 3)) p.W
  let r := isub p.f p.g
  iadd (imul (imul (cI 3) half) (isq ZZ)) (imul half (isq r))

/-- `block` from cover.cpp. -/
def blockCheck (x y : Lay) (H : I) : Bool :=
  let cr := isub (imul (cI 2) H) (imul half (iadd x.U y.U))
  if cr.r < 0 then false else
  let a := isub (isub (imul (cI 2) H) (cI 1))
    (imul (isub (isub (imul (isub (cI 1) H) (cI 2)) x.W) y.W) quarter)
  let up := iadd (imul (cI 4) (isq a))
    (imul quarter (iadd (isq (isub x.f x.g)) (isq (isub y.f y.g))))
  -- loop p in {x,y}
  let checkOne (p b : Lay) : Bool :=
    let l := isub (cI 1) H
    -- cover.cpp line 127: e = 2 - half*(sq(l-W)+sq(f-g)) - 3*L + sq(a) - b.q[2]
    let e := isub
      (iadd (isub (isub (cI 2) (imul half (iadd (isq (isub l p.W)) (isq (isub p.f p.g)))))
        (imul (cI 3) p.L)) (isq p.a))
      b.q2
    decide (e.l ≤ up.r)
  checkOne x y && checkOne y x

/-- `cmom` from cover.cpp: returns true when the box is not excluded. -/
def cmomCheck (v : Box) : Bool :=
  let d := v.d
  let H := isub (cI 1) d
  let s := iadd (cI 2) d
  let contrib (p : Lay) : I × I :=
    let ZZ := isub (idiv s (cI 3)) p.W
    let r := isub p.f p.g
    let E := iadd (imul (imul (cI 3) half) (isq ZZ)) (imul half (isq r))
    let C := imul (imul (imul (cI 3) quarter) ZZ) (isub (isq r) (isq ZZ))
    (E, C)
  let (Ex, Cx) := contrib v.x
  let (Ey, Cy) := contrib v.y
  let E := iadd Ex Ey
  let C := iadd Cx Cy
  let inner := iadd (cI 254)
    (imul d (iadd (ineg (cI 1347))
      (imul d (iadd (imul (cI 3400) d) (ineg (cI 3090))))))
  let G := idiv (imul (cI 8) inner) (cI 225)
  let lhs := isub (iadd G (imul (isub (idiv (cI 41) (cI 5)) (imul (cI 4) d)) E))
    (imul (cI 8) C)
  decide (0 ≤ lhs.r)

/-- Basis initialization from cover.cpp. -/
structure Basis where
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

def basisX (a : Basis) : Nat → I
  | 0 => a.X0 | 1 => a.X1 | _ => a.X2
def basisY (a : Basis) : Nat → I
  | 0 => a.Y0 | 1 => a.Y1 | _ => a.Y2

def layA (p : Lay) : Nat → I
  | 0 => p.A0 | 1 => p.A1 | _ => p.A2
def layRv (p : Lay) : Nat → I
  | 0 => p.rv0 | 1 => p.rv1 | _ => p.rv2

/-- Intermediate expressions of `Basis::init` (`cover.cpp`). -/
def bX0 (L : Lay) : I := irt L.R00
def bX1 (L : Lay) : I := idiv L.R01 (irt L.R00)
def bX2 (L : Lay) : I := idiv L.R02 (irt L.R00)
def bY1 (L : Lay) : I := irt (isub L.R11 (isq (bX1 L)))
def bY2 (L : Lay) : I :=
  idiv (isub L.R12 (imul (bX1 L) (bX2 L))) (bY1 L)
def bmx (L : Lay) : I := idiv L.Aiso L.R00
def bmy (L : Lay) : I :=
  imul (cI 2) (iadd (imul (bX1 L) (bY1 L)) (imul (bX2 L) (bY2 L)))
def bpx (L : Lay) : I := idiv L.p0 (irt L.R00)
def bpy (L : Lay) : I := iadd (imul (bY1 L) L.c) (imul (bY2 L) L.a)

/-- `Basis::init` of `cover.cpp`. -/
def basisInit (L : Lay) : Option Basis := do
  if (bX0 L).l < D0 / 128 then none else
  if (bY1 L).l < D0 / 128 then none else
  pure { X0 := bX0 L, X1 := bX1 L, X2 := bX2 L, Y0 := ⟨0, 0⟩,
         Y1 := bY1 L, Y2 := bY2 L, mx := bmx L, my := bmy L,
         px := bpx L, py := bpy L }



def projStep (sgn : Z) (AI BI LI ci si : I) : Option (I × I) :=
  let A := imul (cI sgn) AI
  (if A.l > D0 / 256 then I.cut ci (idiv (isub LI (imul BI si)) A) else some ci) >>= fun c1 =>
  (if A.r < -(D0 / 256) then I.cut c1 (idiv (iadd (ineg LI) (imul BI si)) (ineg A)) else some c1) >>= fun c2 =>
  (I.cut si (irt (isub (cI 1) (isq c2)))) >>= fun s1 =>
  (if BI.l > D0 / 256 then I.cut s1 (idiv (isub LI (imul A c2)) BI) else some s1) >>= fun s2 =>
  (if BI.r < -(D0 / 256) then I.cut s2 (idiv (iadd (ineg LI) (imul A c2)) (ineg BI)) else some s2) >>= fun s3 =>
  (I.cut c2 (irt (isub (cI 1) (isq s3)))) >>= fun c3 =>
  some (c3, s3)

def certC' (A B U CI SI : I) : I :=
  let v := isub U (imul B SI)
  if A.l > 0 then ⟨CI.l, min CI.r (idiv v A).r⟩
  else ⟨max CI.l (idiv (ineg v) (ineg A)).l, CI.r⟩

def certS' (A B U C1 S1 : I) : I :=
  let v := isub U (imul A C1)
  if B.l > 0 then ⟨S1.l, min S1.r (idiv v B).r⟩
  else ⟨max S1.l (idiv (ineg v) (ineg B)).l, S1.r⟩

def applyBlock1C (A B U CI SI : I) : Option (I × I) :=
  if A.ma > D0 / 256 then
    let C' := certC' A B U CI SI
    if C'.r < C'.l then none
    else match I.cut SI (irt (isub (cI 1) (isq C'))) with
      | none => none
      | some S1 => some (C', S1)
  else some (CI, SI)

def applyBlock2C (A B U C1 S1 : I) : Option (I × I) :=
  if B.ma > D0 / 256 then
    let S' := certS' A B U C1 S1
    if S'.r < S'.l then none
    else match I.cut C1 (irt (isub (cI 1) (isq S'))) with
      | none => none
      | some C2 => some (C2, S')
  else some (C1, S1)

def applyStep (sgn k : Z) (AI BI UI CI SI : I) : Option (I × I) :=
  let A := imul (cI (sgn * k)) AI
  let B := imul (cI k) BI
  if (iadd (imul A CI) (imul B SI)).l > UI.r then none
  else
    match applyBlock1C A B UI CI SI with
    | none => none
    | some (C1, S1) => applyBlock2C A B UI C1 S1

def pair3 : List (Nat × Nat) := [(0,1), (1,0), (1,1)]
def pair4 : List (Nat × Nat) := [(0,0), (0,1), (1,0), (1,1)]
def pairSigns : List (Z × Z) := [(-1,-1), (-1,1), (1,-1), (1,1)]
def signEs : List Z := [1, -1]
def signSs : List Z := [-1, 1]
def signKs : List Z := [-1, 1]

def phaseAB (a b : Basis) (e : Z) (i j : Nat) : I × I :=
  let A := iadd (imul (basisX a i) (basisX b j))
    (imul (cI e) (imul (basisY a i) (basisY b j)))
  let B := isub (imul (basisY a i) (basisX b j))
    (imul (cI e) (imul (basisX a i) (basisY b j)))
  (A, B)

def phaseZ (x y : Lay) (H : I) (i j : Nat) : I :=
  iadd (isub (imul (cI 2) H) (imul half (iadd (layA x i) (layA y j))))
    (pt (I.ab (idiv (imul (layRv x i) (layRv y j)) H)))

def projPair (x y : Lay) (H : I) (a b : Basis) (e sgn : Z)
    (ij : Nat × Nat) (c s : I) : Option (I × I) :=
  let i := ij.1
  let j := ij.2
  let AB := phaseAB a b e i j
  let zI := phaseZ x y H i j
  let z := zI.r
  if z < 0 then none else projStep sgn AB.1 AB.2 ⟨-z, z⟩ c s

def projPass (x y : Lay) (H : I) (a b : Basis) (e sgn : Z) :
    List (Nat × Nat) → I → I → Option (I × I)
  | [], c, s => some (c, s)
  | ij :: rest, c, s =>
    match projPair x y H a b e sgn ij c s with
    | none => none
    | some (c', s') => projPass x y H a b e sgn rest c' s'

def matrixPair (x y : Lay) (H : I) (a b : Basis) (e : Z)
    (cp sp : I) (ij : Nat × Nat) : Bool :=
  let i := ij.1
  let j := ij.2
  let AB := phaseAB a b e i j
  let K := isub (iadd (imul AB.1 cp) (imul AB.2 sp))
    (idiv (imul (layRv x i) (layRv y j)) H)
  let bound := isub (imul (cI 2) H) (imul half (iadd (layA x i) (layA y j)))
  decide ¬ (K.ma > bound.r)

def matrixPass (x y : Lay) (H : I) (a b : Basis) (e : Z)
    (cp sp : I) : List (Nat × Nat) → Bool
  | [] => true
  | ij :: rest =>
    if matrixPair x y H a b e cp sp ij then matrixPass x y H a b e cp sp rest
    else false

def cpI (sgn k : Z) (C : I) : I := imul (imul (cI sgn) C) (cI k)
def spI (k : Z) (S : I) : I := imul (cI k) S

def rhoZero1 (a b : Basis) (e sgn k : Z) (C S : I) : I :=
  let cp := cpI sgn k C
  let sp := spI k S
  iadd (isub a.px (imul cp b.px)) (imul (imul (cI e) sp) b.py)

def rhoZero2 (a b : Basis) (e sgn k : Z) (C S : I) : I :=
  let cp := cpI sgn k C
  let sp := spI k S
  isub (isub a.py (imul sp b.px)) (imul (imul (cI e) cp) b.py)

def crossXX (a : Basis) (ii jj : Z) : I :=
  iadd (iadd (imul (cI ii) a.X0) (imul (cI jj) a.X1))
    (imul (cI (ii * jj)) a.X2)

def crossYY (a : Basis) (ii jj : Z) : I :=
  iadd (imul (cI jj) a.Y1) (imul (cI (ii * jj)) a.Y2)

def crossZ (x : Lay) (H : I) (ii jj : Z) : I :=
  iadd (iadd (iadd H (imul (cI ii) x.b)) (imul (cI jj) x.c))
    (imul (cI (ii * jj)) x.a)

def crossA (x y : Lay) (H : I) (a b : Basis) (e : Z)
    (ii jj rr tt : Z) : I :=
  iadd (imul (crossXX a ii jj) (crossXX b rr tt))
    (imul (cI e) (imul (crossYY a ii jj) (crossYY b rr tt)))

def crossB (x y : Lay) (H : I) (a b : Basis) (e : Z)
    (ii jj rr tt : Z) : I :=
  isub (imul (crossYY a ii jj) (crossXX b rr tt))
    (imul (cI e) (imul (crossXX a ii jj) (crossYY b rr tt)))

def crossU1 (x y : Lay) (H : I) (ii jj rr tt : Z) : I :=
  iadd (cI 1) (idiv (imul (crossZ x H ii jj) (crossZ y H rr tt)) H)

def crossU2 (x y : Lay) (H : I) (ii jj rr tt : Z) : I :=
  isub (isub (imul (cI 4) (iadd (crossZ x H ii jj) (crossZ y H rr tt))) (cI 3))
    (idiv (imul (crossZ x H ii jj) (crossZ y H rr tt)) H)

def crossOne (x y : Lay) (H : I) (a b : Basis) (e sgn k : Z)
    (C S : I) (task : Z × Z × Z × Z) : Option (I × I) :=
  let ii := task.1
  let jj := task.2.1
  let rr := task.2.2.1
  let tt := task.2.2.2
  match applyStep sgn k (crossA x y H a b e ii jj rr tt)
      (crossB x y H a b e ii jj rr tt) (crossU1 x y H ii jj rr tt) C S with
  | none => none
  | some (C1, S1) =>
      applyStep sgn k (ineg (crossA x y H a b e ii jj rr tt))
        (ineg (crossB x y H a b e ii jj rr tt)) (crossU2 x y H ii jj rr tt) C1 S1

def crossTasks : List (Z × Z × Z × Z) :=
  pairSigns.flatMap fun p => pairSigns.map fun q => (p.1, p.2, q.1, q.2)

def crossPass (x y : Lay) (H : I) (a b : Basis) (e sgn k : Z) :
    List (Z × Z × Z × Z) → I → I → Option (I × I)
  | [], C, S => some (C, S)
  | task :: rest, C, S =>
    match crossOne x y H a b e sgn k C S task with
    | none => none
    | some (C', S') => crossPass x y H a b e sgn k rest C' S'

def phaseK (x y : Lay) (H : I) (a b : Basis) (e sgn k : Z)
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

def phaseKs (x y : Lay) (H : I) (a b : Basis) (e sgn : Z)
    (c s : I) : List Z → Bool
  | [] => false
  | k :: rest =>
    if phaseK x y H a b e sgn k c s then true
    else phaseKs x y H a b e sgn c s rest

def phaseSign (x y : Lay) (H : I) (a b : Basis) (e sgn : Z)
    (cmr : Z) : Bool :=
  let c0 := ⟨0, cmr⟩
  let s0 := irt (isub (cI 1) (isq c0))
  match projStep sgn (iadd a.mx b.mx) (isub a.my (imul (cI e) b.my))
      (cI 0) c0 s0 with
  | none => false
  | some (c1, s1) =>
    match projStep sgn (iadd a.my (imul (cI e) b.my)) (isub b.mx a.mx)
        (cI 0) c1 s1 with
    | none => false
    | some (c2, s2) =>
      match projPass x y H a b e sgn pair3 c2 s2 with
      | none => false
      | some (c3, s3) => phaseKs x y H a b e sgn c3 s3 signKs

def phaseSigns (x y : Lay) (H : I) (a b : Basis) (e : Z)
    (cmr : Z) : List Z → Bool
  | [] => false
  | sgn :: rest =>
    if phaseSign x y H a b e sgn cmr then true
    else phaseSigns x y H a b e cmr rest

def phaseEs (x y : Lay) (H : I) (a b : Basis) (cmr : Z) :
    List Z → Bool
  | [] => false
  | e :: rest =>
    if phaseSigns x y H a b e cmr signSs then true
    else phaseEs x y H a b cmr rest

def bodyCr (x y : Lay) (H : I) : I :=
  isub (imul (cI 2) H) (imul half (iadd x.U y.U))

def bodyZ (x y : Lay) (H : I) : I :=
  iadd (bodyCr x y H) (pt (I.ab (idiv (imul x.b y.b) H)))

def bodyCm (x y : Lay) (H : I) (a b : Basis) : I :=
  idiv (bodyZ x y H) (imul a.X0 b.X0)

def phaseBody (x y : Lay) (H : I) (a b : Basis) : Bool :=
  if (bodyCr x y H).r < 0 then false else
  if (bodyCm x y H a b).r < 0 then false else
  let cmr := min (bodyCm x y H a b).r D0
  phaseEs x y H a b cmr signEs

def phaseCheck (x y : Lay) (H : I) : Bool :=
  match basisInit x, basisInit y with
  | some a, some b => phaseBody x y H a b
  | _, _ => true



end Sphere.Work.M341.Far.Cert

namespace Sphere.Work.M341.Far.Cert


/-- `r = p.f - p.g`, requires 0 ≤ r ≤ D0. -/
def cutR (r : I) : Option I := r.cut ⟨0, D0⟩

/-- One layer's second-loop update in `chk` (W,g,f,b,a,c). -/
def chkSecondOne (d H dH : I) (p : Lay) (ef other : I) :
    Option Lay := do
  let r ← (isub p.f p.g).cut ⟨0, D0⟩
  let e0 := iadd other (imul (cI 8) (isub dH p.L))
  let e ← e0.cut ef
  let t := irt (idiv (imul (isub e (imul half (isq r))) (cI 2)) (cI 3))
  let W ← p.W.cut (isub (idiv (iadd (cI 2) d) (cI 3)) t)
  let r ← r.cut (irt (isub (imul (cI 2) e)
    (imul (cI 3) (isq (isub (idiv (iadd (cI 2) d) (cI 3)) W)))))
  let g ← p.g.cut (imul half (isub (iadd d W) r))
  let f ← p.f.cut (imul half (iadd (iadd d W) r))
  let delta := iadd (iadd (idiv (isq (isub (cI 1) (imul (cI 4) d))) (cI 3)) e)
    (imul (cI 4) (isub dH p.L))
  if delta.r < 0 then none else
  let b ← p.b.cut (irt (imul quarter (isub (isq g) ⟨0, delta.r⟩)))
  let a ← p.a.cut (irt (imul quarter (isub (isq (isub (iadd (cI 1) d) W)) ⟨0, delta.r⟩)))
  let c0 := irt (imul quarter (isub (isq f) ⟨0, delta.r⟩))
  let cc := if 0 ≤ p.c.l then c0 else if p.c.r ≤ 0 then ineg c0 else ⟨-c0.r, c0.r⟩
  let c ← p.c.cut cc
  pure { p with W := W, g := g, f := f, b := b, a := a, c := c }

/-- The per-layer `one` block inside `chk` (extracted from the local let). -/
def oneStep (d H T : I) (p : Lay) (ef P dd : I) : Option (I × I × Lay) := do
  let l := idiv p.L H
  let z0 := iadd
    (iadd (isub (imul (cI 2) ef) (idiv (isq T) (cI 3)))
      (imul (cI 4) p.L))
    (imul (isub (imul (cI 2) T) (imul (cI 3) l)) l)
  let dd ← dd.cut (isub z0 (idiv (imul (cI 4) P) H))
  let P ← P.cut (imul (imul (isub z0 dd) H) quarter)
  let cc := irt dd
  let R2 ← p.R2.cut (imul (imul half ⟨(isub p.T cc).l, (iadd p.T cc).r⟩) P)
  let p := { p with R2 := R2 }
  let test := isub (imul p.R2 (cI 2)) (imul p.T P)
  if (imul P cc).r < test.ma then none else
  pure (P, dd, p)

/-- `chk` from cover.cpp, returning `some` when C++ returns true and preserving
the mutated box. -/
def chkRound (d H L2 : I) (b : Box) : Option Box := do
  let x1 ← layCheck d H b.x.L b.x
  let b1 := { b with x := x1 }
  let yL ← b1.y.L.cut (isub L2 b1.x.L)
  let b2 := { b1 with y := { b1.y with L := yL } }
  let y1 ← layCheck d H b2.y.L b2.y
  let b3 := { b2 with y := y1 }
  let xL ← b3.x.L.cut (isub L2 b3.y.L)
  let b4 := { b3 with x := { b3.x with L := xL } }
  let xD ← b4.x.D.cut b4.y.D
  let b5 := { b4 with x := { b4.x with D := xD } }
  let xP ← b5.x.P.cut b5.y.P
  let b6 := { b5 with x := { b5.x with P := xP } }
  let zR2 := isub (iadd b6.x.R2 b6.y.R2) (imul (cI 2) b6.x.P)
  if !zR2.zero then none else
  let X := ecost b6.x d
  let Y := ecost b6.y d
  if X.r < Y.l then none else
  let dH := imul d H
  let gap0 := imul eighth (isub X Y)
  let gap ← gap0.cut ⟨0, D0⟩
  let xL ← b6.x.L.cut (isub dH gap)
  let yL ← b6.y.L.cut (iadd dH gap)
  let b7 := { b6 with x := { b6.x with L := xL }, y := { b6.y with L := yL } }
  let T := iadd (cI 2) d
  let P0 := b7.x.P
  let dd0 := b7.x.D
  let (P1, dd1, x1) ← oneStep d H T b7.x X P0 dd0
  let (P2, dd2, y1) ← oneStep d H T b7.y Y P1 dd1
  let b8 := { b7 with x := x1, y := y1 }
  let x2 ← chkSecondOne d H dH b8.x X Y
  let b9 := { b8 with x := x2 }
  let y2 ← chkSecondOne d H dH b9.y Y X
  pure { b9 with y := y2 }

def chkFinal (d H : I) (b : Box) : Option Box := do
  let dx := max (max b.x.a.l b.x.b.l) (max b.x.c.ma (isub (iadd b.x.a b.x.b) b.x.c).l)
  let dy := max (max b.y.a.l b.y.b.l) (max b.y.c.ma (isub (iadd b.y.a b.y.b) b.y.c).l)
  let dxI := pt dx
  let dyI := pt dy
  if (isub (iadd (iadd dxI dyI) half) (imul (cI 2) H)).l > 0 then none else
  if !cmomCheck b then none else
  if !blockCheck b.x b.y H then none else
  if !phaseCheck b.x b.y H then none else
  pure b

def chkRounds (d H L2 : I) : Nat → Box → Bool → Option Box
  | 0, b, split => if split then pure b else chkFinal d H b
  | n + 1, b, split => do
      let b1 ← chkRound d H L2 b
      chkRounds d H L2 n b1 split

def chkOpt (v : Box) (rounds : Nat) (split : Bool) : Option Box :=
  let d := v.d
  let H := isub (cI 1) d
  let L2 := imul (imul (cI 2) d) H
  let x0 := { v.x with L := ⟨0, (imul half L2).r⟩ }
  let y0 := { v.y with L := ⟨(imul half L2).l, L2.r⟩ }
  chkRounds d H L2 rounds { v with x := x0, y := y0 } split

end Sphere.Work.M341.Far.Cert


namespace Sphere.Work.M341.Far.Cert

inductive CTree where
  | leaf (t : Nat)
  | node (k : Nat) (m : Z) (left right : CTree)
  deriving Inhabited

def getCoord (b : Box) : Nat → I
  | 0 => b.d
  | 1 => b.x.g
  | 2 => b.x.W
  | 3 => b.x.b
  | 4 => b.x.c
  | 5 => b.x.a
  | 6 => b.y.g
  | 7 => b.y.W
  | 8 => b.y.b
  | 9 => b.y.c
  | _ => b.y.a

def setCoordL (b : Box) (k : Nat) (m : Z) : Box :=
  match k with
  | 0 => { b with d := { b.d with r := m } }
  | 1 => { b with x := { b.x with g := { b.x.g with r := m } } }
  | 2 => { b with x := { b.x with W := { b.x.W with r := m } } }
  | 3 => { b with x := { b.x with b := { b.x.b with r := m } } }
  | 4 => { b with x := { b.x with c := { b.x.c with r := m } } }
  | 5 => { b with x := { b.x with a := { b.x.a with r := m } } }
  | 6 => { b with y := { b.y with g := { b.y.g with r := m } } }
  | 7 => { b with y := { b.y with W := { b.y.W with r := m } } }
  | 8 => { b with y := { b.y with b := { b.y.b with r := m } } }
  | 9 => { b with y := { b.y with c := { b.y.c with r := m } } }
  | _ => { b with y := { b.y with a := { b.y.a with r := m } } }

def setCoordR (b : Box) (k : Nat) (m : Z) : Box :=
  match k with
  | 0 => { b with d := { b.d with l := m } }
  | 1 => { b with x := { b.x with g := { b.x.g with l := m } } }
  | 2 => { b with x := { b.x with W := { b.x.W with l := m } } }
  | 3 => { b with x := { b.x with b := { b.x.b with l := m } } }
  | 4 => { b with x := { b.x with c := { b.x.c with l := m } } }
  | 5 => { b with x := { b.x with a := { b.x.a with l := m } } }
  | 6 => { b with y := { b.y with g := { b.y.g with l := m } } }
  | 7 => { b with y := { b.y with W := { b.y.W with l := m } } }
  | 8 => { b with y := { b.y with b := { b.y.b with l := m } } }
  | 9 => { b with y := { b.y with c := { b.y.c with l := m } } }
  | _ => { b with y := { b.y with a := { b.y.a with l := m } } }

def checkTree (b : Box) : CTree → Bool
  | .leaf t => (chkOpt b t false).isNone
  | .node k m l r => checkTree (setCoordL b k m) l && checkTree (setCoordR b k m) r

def mkLay (W g f b c a : I) : Lay :=
  { zeroLay with W := W, g := g, f := f, b := b, c := c, a := a }

def rootBox (n : Z) : Box :=
  let d : I := ⟨D0 * n / 100, (D0 * (n + 1) + 99) / 100⟩
  let W : I := ⟨0, 3 * D0 / 4⟩
  let g : I := ⟨0, D0 / 2⟩
  let f : I := ⟨0, 3 * D0 / 4⟩
  let b : I := ⟨0, D0 / 4⟩
  let c : I := ⟨-3 * D0 / 8, 3 * D0 / 8⟩
  let a : I := ⟨0, 5 * D0 / 8⟩
  let l := mkLay W g f b c a
  { d := d, x := l, y := l }

end Sphere.Work.M341.Far.Cert
