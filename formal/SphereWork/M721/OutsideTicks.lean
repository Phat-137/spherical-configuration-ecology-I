import SphereWork.M721.IntegerPosCert
import SphereWork.M721.RootBoxes
import SphereWork.M721.IntervalExtras

/-! Dyadic middle/outer box interpretation and their direct first-degree
forms. Invalid denominators or uncertain square roots reject a leaf.
The allocation of the two sign branches is not a floating-point test. -/
namespace Sphere.Proofs.M721Work.TickForce

abbrev I := Dyadic
abbrev Six := Fin 6 → I
abbrev Three := Fin 3 → I

scoped instance : Add I := ⟨Dyadic.add⟩
scoped instance : Sub I := ⟨Dyadic.sub⟩
scoped instance : Neg I := ⟨Dyadic.neg⟩
scoped instance : Mul I := ⟨Dyadic.mul⟩
scoped instance (n : Nat) : OfNat I n := ⟨Dyadic.point (Int.ofNat n)⟩

def sq (t : I) : I := t.squareInterval
def mag (t : I) : I := ⟨t.magnitude,t.magnitude⟩
def sym (t : I) : I := t.symmetric
def lo (t : I) : I := ⟨t.lo,t.lo⟩
def hi (t : I) : I := ⟨t.hi,t.hi⟩
def mid (t : I) : I := let s := (t.lo+t.hi).tdiv 2; ⟨s,s⟩
def rel (t : I) : I := ⟨0,t.hi⟩
def c (n : ℤ) : I := tick1000 n
def rat (n : ℕ) : I := Dyadic.point (Int.ofNat n)

def posDiv (a b : I) : Option I := if 0<b.lo then some (a.div b) else none

def root (x : I) : Option I :=
  if 0≤x.hi ∧ Dyadic.sqrtCheck x x.sqrtInterval then some x.sqrtInterval else none

def cosB (s : I) : Option I := root ((1:I)-sq s)

def tightenLower (x y : I) : Option I :=
  let v := max x.lo y.lo
  if v≤x.hi then some ⟨v,x.hi⟩ else none

def disjoint (a b : I) : Bool := decide (min a.hi b.hi < max a.lo b.lo)

def asMat (F : Six) : IntervalSymmetric3 := ⟨F 0,F 1,F 2,F 3,F 4,F 5⟩

def strictlyPos (F : Six) : Bool := decide (integerPosCert (asMat F))

def diagNonneg (F : Six) : Bool :=
  decide (0≤(F 0).lo ∧ 0≤(F 1).lo ∧ 0≤(F 2).lo ∧ F 3=0 ∧ F 4=0 ∧ F 5=0)

structure BoxSeed where
  a : I
  b : I
  u : I
  v : I
  H : I
  ax : I
  ay : I
  az : I
  ad : I
  aw : I
deriving Repr

inductive OutsideLeaf
  | excluded
  | test (S : BoxSeed)

def outsideSeed (B : CubeBox) (outer : Bool) : Option OutsideLeaf := do
  if outer then
    let h := B 0-B 3+B 2-B 1
    let dc := band1000 (-35) 35
    let hc := band1000 (-45) 45
    let rg := band1000 700 790
    if disjoint (B 0-B 3) dc || disjoint (B 1-B 2) dc || disjoint h hc ||
        disjoint (sq (B 0)+sq (B 1)) rg || disjoint (sq (B 2)+sq (B 3)) rg
    then return .excluded
    let a := B 0
    let b := B 1
    let u := B 2
    let v := B 3
    let x := c 35
    let y := c 55
    let z := c 130
    let H := h.meet hc-u*rel (1-(← cosB x))+v*rel (1-(← cosB y))+b*rel (1-(← cosB z))
    return .test ⟨a,b,u,v,H,x,y,z,c 25,c 110⟩
  else
    let d := B 0
    let d2 := sq d
    let m ← root (((1:I).div 3)+(d2*(B 1-c 500)).div 2)
    let a := m+d.div 2
    let b := m-d.div 2
    let u := b+B 2*d2
    let v := a+B 3*d2
    let d1 := B 1+B 2*(u+b)+B 3*(v+a)
    if disjoint d1 (band1000 250 750) then return .excluded
    let x := c 200*d2
    let y := c 250*d2
    let z := c 440*d2
    let H := (B 2-B 3)*d2-u*rel (1-(← cosB x))+v*rel (1-(← cosB y))+b*rel (1-(← cosB z))
    if disjoint H (sym y) then return .excluded
    return .test ⟨a,b,u,v,H.meet (sym y),x,y,z,x,z⟩

def absSquared (x : Three) : Six :=
  ![sq (x 0),sq (x 1),sq (x 2),x 0*x 1,x 0*x 2,x 1*x 2]

structure Prepared where
  S : BoxSeed
  A : I
  B : I
  U : I
  V : I
  sx : I
  sy : I
  sz : I
  sd : I
  sw : I
  st : I
  cx : I
  cy : I
  cz : I
  cd : I
  cw : I
  ct : I

def prepare (s : BoxSeed) : Option Prepared := do
  let sx := sym s.ax
  let sy := sym s.ay
  let sz := sym s.az
  let sd := sym s.ad
  let sw := sym s.aw
  let st := sym (s.ad+s.aw)
  return ⟨s,← cosB s.a,← cosB s.b,← cosB s.u,← cosB s.v,sx,sy,sz,sd,sw,st,
    ← cosB sx,← cosB sy,← cosB sz,← cosB sd,← cosB sw,← cosB st⟩

structure Compensation where
  P : Six
  N : Six
  B : Six

def compSum (K : Compensation) (p n b : I) (i : Fin 6) : I :=
  p*K.P i+n*K.N i+b*K.B i

structure OutsideFirst where
  compensation : Compensation
  base : Six
  K : Three
  Jm : Three
  Jd : Three

def outsideFirst (o : Prepared) (hp : Bool) : Option OutsideFirst := do
  let s := o.S
  let p := s.u*o.cx
  let q := s.v*o.cy
  let r := s.b*o.cz
  let z := q-p
  let w := r+s.H
  if z.lo≤0 || w.lo≤0 then failure
  let db := c 30
  let eta := c 365
  let ee := c 650
  let bx := if hp then (0:I) else db
  let (px,nx,pd,nd) ←
    if hp then do
      let am := hi (← posDiv (p*q) z)+c 70
      pure ((0:I),(0:I),am+c 3450,c 3450)
    else do
      let cr := q+(← posDiv (z*q) w)
      let kx := hi (z+(← posDiv (sq z) w)+ee*cr)+c 40
      let kd := hi (q+(← posDiv (sq q) w)+(← posDiv cr ee))+c 40
      pure (-(1-eta)*kx,eta*kx+c 5,c 680,kd+c 680)
  let i := (1:I)-2*sq s.u
  let j := (1:I)-2*sq s.v
  let ca := (1:I)-2*sq o.sx
  let cb := (1:I)-2*sq o.sy
  let cc := (1:I)-2*sq o.sz
  let G := 2*(sq s.a+sq s.b*cc-i*ca-j*cb)
  let Bf := 2*(sq s.u+sq s.v-sq s.a-sq s.b+i*sq o.sx+j*sq o.sy-sq s.b*sq o.sz)
  let J := -i*o.cx*o.sx-j*o.cy*o.sy+sq s.b*o.cz*o.sz
  let acx ← posDiv s.a o.cx
  let acy ← posDiv s.a o.cy
  let L := (← posDiv (G*s.u*ca) o.cx)+2*J*(4*s.u-acx)*o.sx
  let M := (← posDiv (G*s.v*cb) o.cy)+2*J*(4*s.v+acy)*o.sy
  let T := G*s.b*sq o.cz-Bf*s.b+2*J*(2*s.b*o.cz+s.a)*o.sz
  let diag (P N B : I) := L*P+M*N-B*T+2*s.H*(P-N+B*o.cz)
  let X := G*i*sq o.cx-2*s.H*p+diag px nx bx
  let Y := G*j*sq o.cy+2*s.H*q
  let Z := -G*sq r+2*s.H*r
  let D := lo (diag pd nd db)
  let P : Six := ![px,0,pd,0,0,0]
  let N : Six := ![nx,0,nd,0,0,0]
  let Bd : Six := ![-bx,0,-db,0,0,0]
  let JM : Three := ![(-i*(sq o.cx+ca)).div 2,(-j*(sq o.cy+cb)).div 2,
    (sq s.b*(sq o.cz+cc)).div 2]
  return ⟨⟨P,N,Bd⟩,![X+D,Y+D,Z,-D,0,0],![p,-q,-r],JM,
    ![i*sq o.sx,j*sq o.sy,-sq s.b*sq o.sz]⟩

def outsideQ1 (F : OutsideFirst) (part : I) : Option Six := do
  let q := absSquared (fun t => mid (F.K t))
  let r := absSquared (fun t => mid (F.Jm t))
  let pen ← posDiv (6*(1-part)) part
  return fun i =>
    let v := 2*(q i+r i)*(1-part)+F.base i
    if h : i.val<3 then
      let j : Fin 3 := ⟨i.val,h⟩
      v-pen*(sq (F.K j-mid (F.K j))+sq (F.Jm j-mid (F.Jm j)))-(3*sq (F.Jd j)).div 2
    else v

def outsidePassedQ1 (F : OutsideFirst) : Bool :=
  ([45,90,165,250] : List ℤ).any (fun p =>
    match outsideQ1 F (c p) with
    | some M => strictlyPos M
    | none => false)

end Sphere.Proofs.M721Work.TickForce
