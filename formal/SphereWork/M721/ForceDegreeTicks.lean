import SphereWork.M721.OutsideTicks
import SphereWork.M721.StreamingForces

/-! Shared integer replay for the finite degrees and the four dominant
tail packets. A rejected numerical guard does not establish any property
of the box; it requests a split. Analytic tail inequalities are separate
from the executable bounded arithmetic here. -/
namespace Sphere.Proofs.M721Work.TickForce

structure ForceTables where
  o : Prepared
  K : Compensation
  p : Six
  r : Six
  cv : Six
  sv : Six
  t : Fin 11 → I
  w2 : Six
  u1 : I
  v1 : I
  J4 : Six

def forceTables (o : Prepared) (K : Compensation) : Option ForceTables := do
  let s := o.S
  let p : Six := ![s.u*s.a,-s.v*s.a,-s.u*s.b,s.v*s.b,o.U*o.V-s.u*s.v,-o.U*o.V-s.u*s.v]
  let r : Six := ![o.U*s.a,o.V*s.a,o.U*s.b,o.V*s.b,s.u*o.V+s.v*o.U,s.v*o.U-s.u*o.V]
  if (p 4).lo<0 then failure
  let cv : Six := ![o.cx,o.cy,o.ct,o.cw,o.cd,o.cd]
  let sv : Six := ![o.sx,o.sy,o.st,o.sw,o.sd,o.sd]
  let t0 : Fin 11 → I := ![1+p 0*cv 0,1+p 1*cv 1,1+p 2*cv 2,1+p 3*cv 3,
    1+p 4*cv 4,1+p 5*cv 5,1-s.a*s.b*o.cz+o.A*o.B,1-s.a*s.b*o.cz-o.A*o.B,
    2*sq s.u,2*sq s.v,2*sq s.b]
  let t (i : Fin 11) : I := ⟨max (t0 i).lo 0,(t0 i).hi⟩
  let u1 ← posDiv (s.u*o.V) o.U
  let v1 ← posDiv (s.v*o.U) o.V
  let pc ← posDiv (s.v+u1) o.cx
  let nc ← posDiv (s.u+v1) o.cy
  let J4 := compSum K pc nc 0
  if (J4 2).lo<0 then failure
  return ⟨o,K,p,r,cv,sv,t,(fun m => sq (r m*sv m)),u1,v1,J4⟩

structure FiniteState where
  pairs : Array ForcePairTicks
  single : Array I

private def start : FiniteState := ⟨Array.replicate 6 forcePairStart,Array.replicate 5 1⟩

private def paired (A : FiniteState) (i : Fin 6) : ForcePairTicks :=
  A.pairs.getD i.val forcePairStart

private def Srow (A : FiniteState) (j : Fin 11) : I :=
  if h : j.val<6 then (paired A ⟨j.val,h⟩).S else A.single.getD (j.val-6) 0

def liftRow (i : Fin 6) : Fin 11 := ⟨i.val,by omega⟩

private def finiteStep (B : ForceTables) (A : FiniteState) : FiniteState := Id.run do
  let g := c 1400
  let mut P := #[]
  let mut T := #[]
  for j in ([0,1,2,3,4,5] : List (Fin 6)) do
    P := P.push (forcePairStep g (B.t (liftRow j)) (B.w2 j) (paired A j))
  for j in ([6,7,8,9,10] : List (Fin 11)) do
    T := T.push ((Srow A j*B.t j).div g)
  return ⟨P,T⟩

structure Packet where
  S : Fin 11 → I
  C : Six
  J : Six
  h : I
  l2 : I
  l3 : I
  finiteRatio : Option I

def rowRatio (B : ForceTables) (i : Fin 6) (n : ℕ) : Option I :=
  posDiv (rat n) (B.t (liftRow i)+rat (n-1)*mag (B.sv i*B.r i))

private def finitePacket (B : ForceTables) (A : FiniteState) (n : ℕ) : Option Packet := do
  let mut Cs := #[]
  for j in ([0,1,2,3,4,5] : List (Fin 6)) do
    let p := paired A j
    let raw := sq (B.r j)*B.cv j*p.L-B.p j*p.S
    if j=0 || j=3 || j=4 then
      let g ← rowRatio B j n
      Cs := Cs.push (← tightenLower raw ((sq (B.r j)*B.cv j*g-B.p j)*p.S))
    else
      Cs := Cs.push raw
  let C : Six := fun j => Cs.getD j.val 0
  let J : Six := fun j =>
    let p := paired A j
    p.S*B.cv j-B.p j*sq (B.sv j)*p.L
  let h ← posDiv (2*(C 0*B.o.sx+C 1*B.o.sy)) B.o.S.a
  return ⟨Srow A,C,J,h,sq B.o.st*(paired A 2).L,sq B.o.sw*(paired A 3).L,
    some (← rowRatio B 4 n)⟩

def packetMatrix (B : ForceTables) (P : Packet) (near : Bool) : Option Six := do
  let o := B.o
  let s := o.S
  let h := P.h+s.b*o.sz*(P.S 6+P.S 7)
  let DP ← posDiv (2*s.u*P.S 8+2*s.a*P.J 0-2*s.b*P.J 2+(-s.v+B.u1)*P.J 5+h*o.sx) o.cx
  let DN ← posDiv (2*s.v*P.S 9-2*s.a*P.J 1+2*s.b*P.J 3+(-s.u+B.v1)*P.J 5-h*o.sy) o.cy
  let AB ← posDiv o.A o.B
  let DB := 2*s.b*(P.S 10+P.l2+P.l3)+2*s.v*P.J 3-2*s.u*P.J 2-
    s.a*o.cz*(P.S 6+P.S 7)-s.b*AB*(P.S 6-P.S 7)-h*o.sz
  let d4 := B.J4 2
  let E0 := P.C 4*o.cx*o.cy-d4*P.J 4
  let E ← match P.finiteRatio with
    | none => pure E0
    | some q => tightenLower E0 (((sq (B.r 4)*o.cd*q-B.p 4)*o.cx*o.cy-d4*o.cd)*P.S 4)
  let Y := lo (2*P.C 1*o.cy)
  let Z := if P.finiteRatio.isNone && !near then (0:I) else lo (s.a*s.b*o.cz*(P.S 6+P.S 7))
  let T := lo (2*P.C 2*o.cx*o.cz)
  let X : Six := ![2*P.C 0*o.cx+Y+Z,2*P.C 3*o.cy*o.cz+Z+T,
    P.C 5*o.cx*o.cy+E+Y+Z+T,-Z,-Y-Z,Z+T]
  return fun i => X i+compSum B.K DP DN DB i-(if i=2 then 0 else B.J4 i*P.J 4)

def finitePass (B : ForceTables) (near : Bool) (limit : ℕ) : Bool := Id.run do
  let mut A := start
  for k in List.range limit do
    A := finiteStep B A
    if 0<k then
      match (finitePacket B A (k+1)).bind (fun p => packetMatrix B p near) with
      | none => return false
      | some F => if !(strictlyPos F) then return false
  return true

def intervalPower (a : I) (n : ℕ) : I :=
  (List.range n).foldl (fun b _ => b*a) 1

def tailPacket (B : ForceTables) (near : Bool) (i : Fin 11) (d : ℕ) : Option Packet := do
  let mut S : Array I := (Array.replicate 11 0).set! i.val 1
  let mut C : Array I := Array.replicate 6 0
  let mut J : Array I := Array.replicate 6 0
  let mut h : I := 0
  let mut l2 : I := 0
  let mut l3 : I := 0
  if hi6 : i.val<6 then
    let q : Fin 6 := ⟨i.val,hi6⟩
    let rr := B.r q
    let pp := B.p q
    let ss := B.sv q
    let cc := B.cv q
    let ratio ← rowRatio B q d
    let ang ← posDiv (mag ss) rr
    C := C.set! q.val (lo (sq rr*cc*ratio-pp))
    J := J.set! q.val (cc-pp*rel ang)
    if i=0 then
      h ← posDiv (2*sym (rr*cc+mag (pp*ss))) B.o.S.a
    if i=3 then
      l3 := rel ang
  if i=0 then
    for j in ([1,2,5,7,8,9,10] : List (Fin 11)) do
      if near || j≠9 then
        let t := B.t j+(if hj : j.val<6 then
          let f : Fin 6 := ⟨j.val,hj⟩
          mag (B.r f*B.sv f) else 0)
        let sigma ← posDiv (hi t) (lo (B.t 0))
        if (sigma*rat d).hi≥(rat (d-1)).lo then failure
        let y := intervalPower sigma (d-1)
        let sx := rel (y*sigma)
        S := S.set! j.val sx
        if hj : j.val<6 then
          let f : Fin 6 := ⟨j.val,hj⟩
          let L := rel (← posDiv (y*rat d) (lo (B.t 0)))
          if (B.p f).hi>0 then failure
          J := J.set! j.val (B.cv f*sx-B.p f*sq (B.sv f)*L)
          if j=1 then
            h := h+(← posDiv (2*(sq (B.r f)*B.cv f*L-B.p f*sx)*B.o.sy) B.o.S.a)
          if j=2 then
            l2 := sq B.o.st*L
  return ⟨(fun j => S.getD j.val 0),(fun j => C.getD j.val 0),
    (fun j => J.getD j.val 0),h,l2,l3,none⟩

def tailPass (B : ForceTables) (near : Bool) (d : ℕ) : Bool :=
  ([0,3,4,6] : List (Fin 11)).all (fun i =>
    match (tailPacket B near i d).bind (fun q => packetMatrix B q near) with
    | none => false
    | some M => if near then strictlyPos M else diagNonneg M)

def outsideSignedPass (B : BoxSeed) (hp : Bool) : Bool := Id.run do
  if (if hp then B.H.hi≤0 else 0<B.H.lo) then return true
  let H : I := if hp then ⟨max B.H.lo 0,B.H.hi⟩ else ⟨B.H.lo,min B.H.hi 0⟩
  let cand := do
    let O ← prepare {B with H:=H}
    let F ← outsideFirst O hp
    let T ← forceTables O F.compensation
    return (F,T)
  match cand with
  | none => return false
  | some (F,T) => return outsidePassedQ1 F && finitePass T false 49 && tailPass T false 50

def outsideLeafPass (B : CubeBox) (outer : Bool) : Bool :=
  match outsideSeed B outer with
  | none => false
  | some .excluded => true
  | some (.test P) => outsideSignedPass P true && outsideSignedPass P false

end Sphere.Proofs.M721Work.TickForce
