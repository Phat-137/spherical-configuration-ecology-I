import SphereWork.M721.NearDegreeTicks

/-! Pure recursive (no `Array`, no `ForIn`) higher-degree certificate defs for
the 20 near-region roots (`n ∈ [2, 49]` and the 4 tail owners at `d = 50`).
Reuses `nearSeed`, `prepare`, `nearCompensation`, `forceTables`, `rowRatio`,
`packetMatrix`, `strictlyPos`, and `intervalPower` without modifying
`ForceDegreeTicks.lean`. -/
namespace Sphere.Proofs.M721Work.TickForce

structure PureFinState where
  pairs : Fin 6 → ForcePairTicks
  single : Fin 5 → I

def pureFinStart : PureFinState :=
  ⟨fun _ => forcePairStart, fun _ => 1⟩

def pureFinStep (B : ForceTables) (A : PureFinState) : PureFinState :=
  let g := c 1400
  ⟨fun j => forcePairStep g (B.t (liftRow j)) (B.w2 j) (A.pairs j),
   fun j => (A.single j * B.t ⟨j.val + 6, by omega⟩).div g⟩

def pureFinIter (B : ForceTables) : ℕ → PureFinState
  | 0 => pureFinStart
  | n + 1 => pureFinStep B (pureFinIter B n)

def pureFinPacket (B : ForceTables) (A : PureFinState) (n : ℕ) : Option Packet := do
  let raw (j : Fin 6) : I := sq (B.r j) * B.cv j * (A.pairs j).L - B.p j * (A.pairs j).S
  let g0 ← rowRatio B 0 n
  let C0 ← tightenLower (raw 0) ((sq (B.r 0) * B.cv 0 * g0 - B.p 0) * (A.pairs 0).S)
  let g3 ← rowRatio B 3 n
  let C3 ← tightenLower (raw 3) ((sq (B.r 3) * B.cv 3 * g3 - B.p 3) * (A.pairs 3).S)
  let g4 ← rowRatio B 4 n
  let C4 ← tightenLower (raw 4) ((sq (B.r 4) * B.cv 4 * g4 - B.p 4) * (A.pairs 4).S)
  let C : Six := ![C0, raw 1, raw 2, C3, C4, raw 5]
  let J : Six := fun j => (A.pairs j).S * B.cv j - B.p j * sq (B.sv j) * (A.pairs j).L
  let S : Fin 11 → I := fun j =>
    if h : j.val < 6 then (A.pairs ⟨j.val, h⟩).S else A.single ⟨j.val - 6, by omega⟩
  let h ← posDiv (2 * (C0 * B.o.sx + raw 1 * B.o.sy)) B.o.S.a
  return ⟨S, C, J, h, sq B.o.st * (A.pairs 2).L, sq B.o.sw * (A.pairs 3).L, some g4⟩

def pureFinLoop (B : ForceTables) (A : PureFinState) (k : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 =>
    let A' := pureFinStep B A
    let ok :=
      if 0 < k then
        match (pureFinPacket B A' (k + 1)).bind (fun p => packetMatrix B p true) with
        | none => false
        | some F => strictlyPos F
      else true
    ok && pureFinLoop B A' (k + 1) m

def pureFinPass (B : ForceTables) (limit : ℕ) : Bool :=
  pureFinLoop B pureFinStart 0 limit

def pureTailMinor6 (B : ForceTables) (f : Fin 6) (d : ℕ) : Option (I × I × I) := do
  let t := B.t (liftRow f) + mag (B.r f * B.sv f)
  let sigma ← posDiv (hi t) (lo (B.t 0))
  if (sigma * rat d).hi ≥ (rat (d - 1)).lo then none
  let y := intervalPower sigma (d - 1)
  let sx := rel (y * sigma)
  let L := rel (← posDiv (y * rat d) (lo (B.t 0)))
  if (B.p f).hi > 0 then none
  let J := B.cv f * sx - B.p f * sq (B.sv f) * L
  return (sx, L, J)

def pureTailMinorS (B : ForceTables) (q : Fin 5) (d : ℕ) : Option I := do
  let sigma ← posDiv (hi (B.t ⟨q.val + 6, by omega⟩)) (lo (B.t 0))
  if (sigma * rat d).hi ≥ (rat (d - 1)).lo then none
  return rel (intervalPower sigma (d - 1) * sigma)

def pureTailOwner0Pkt (B : ForceTables) (d : ℕ) : Option Packet := do
  let rat0 ← rowRatio B 0 d
  let ang0 ← posDiv (mag (B.sv 0)) (B.r 0)
  let h0 ← posDiv (2 * sym (B.r 0 * B.cv 0 + mag (B.p 0 * B.sv 0))) B.o.S.a
  let (s1, L1, J1) ← pureTailMinor6 B 1 d
  let h1 ← posDiv (2 * (sq (B.r 1) * B.cv 1 * L1 - B.p 1 * s1) * B.o.sy) B.o.S.a
  let (s2, L2, J2) ← pureTailMinor6 B 2 d
  let (s5, _, J5) ← pureTailMinor6 B 5 d
  let s7 ← pureTailMinorS B 1 d
  let s8 ← pureTailMinorS B 2 d
  let s9 ← pureTailMinorS B 3 d
  let s10 ← pureTailMinorS B 4 d
  let S : Fin 11 → I := ![1, s1, s2, 0, 0, s5, 0, s7, s8, s9, s10]
  let C : Six := ![lo (sq (B.r 0) * B.cv 0 * rat0 - B.p 0), 0, 0, 0, 0, 0]
  let J : Six := ![B.cv 0 - B.p 0 * rel ang0, J1, J2, 0, 0, J5]
  return ⟨S, C, J, h0 + h1, sq B.o.st * L2, 0, none⟩

def pureTailOwner1Pkt (B : ForceTables) (d : ℕ) : Option Packet := do
  let rat3 ← rowRatio B 3 d
  let ang3 ← posDiv (mag (B.sv 3)) (B.r 3)
  let S : Fin 11 → I := ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
  let C : Six := ![0, 0, 0, lo (sq (B.r 3) * B.cv 3 * rat3 - B.p 3), 0, 0]
  let J : Six := ![0, 0, 0, B.cv 3 - B.p 3 * rel ang3, 0, 0]
  return ⟨S, C, J, 0, 0, rel ang3, none⟩

def pureTailOwner2Pkt (B : ForceTables) (d : ℕ) : Option Packet := do
  let rat4 ← rowRatio B 4 d
  let ang4 ← posDiv (mag (B.sv 4)) (B.r 4)
  let S : Fin 11 → I := ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
  let C : Six := ![0, 0, 0, 0, lo (sq (B.r 4) * B.cv 4 * rat4 - B.p 4), 0]
  let J : Six := ![0, 0, 0, 0, B.cv 4 - B.p 4 * rel ang4, 0]
  return ⟨S, C, J, 0, 0, 0, none⟩

def pureTailOwner3Pkt : Packet :=
  ⟨![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], fun _ => 0, fun _ => 0, 0, 0, 0, none⟩

def pureTailPass (B : ForceTables) (d : ℕ) : Bool :=
  match (pureTailOwner0Pkt B d).bind (fun q => packetMatrix B q true),
        (pureTailOwner1Pkt B d).bind (fun q => packetMatrix B q true),
        (pureTailOwner2Pkt B d).bind (fun q => packetMatrix B q true),
        packetMatrix B pureTailOwner3Pkt true with
  | some M0, some M1, some M2, some M3 =>
    strictlyPos M0 && strictlyPos M1 && strictlyPos M2 && strictlyPos M3
  | _, _, _, _ => false

def nearHigherOk (dist : I) : Bool :=
  match nearDegrees dist with
  | none => false
  | some B => pureFinPass B 49 && pureTailPass B 50

end Sphere.Proofs.M721Work.TickForce
