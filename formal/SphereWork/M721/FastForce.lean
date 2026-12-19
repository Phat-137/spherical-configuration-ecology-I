import SphereWork.M721.FastOps
import SphereWork.M721.WitnessedExclude

/-! Kernel-fast, `Nat.sqrt`-free, `Array`-free retained-leaf force checker.
Every square root (`m, cx, cy, cz, A, B, U, V, cx..ct`) is supplied as a
witness checked by `checkRootW`/`checkCosW`. The finite degree loop (`n = 2..d-1`)
uses pure `Nat × Nat` (`NN`) arithmetic with `Nat.shiftRight` and `ndivG`, and
each sign carries its own minimal tail cutoff `d` (`d = 0` for skipped signs). -/
namespace Sphere.Proofs.M721Work.TickForce

open FastOps

structure PrepW where
  wA : I
  wB : I
  wU : I
  wV : I
  wcx : I
  wcy : I
  wcz : I
  wcd : I
  wcw : I
  wct : I

structure SignW where
  prep : PrepW
  pct : Nat
  cutoff : Nat

structure RetW where
  seed : Option MidExclWitness
  pos : Option SignW
  neg : Option SignW

structure NFState where
  s0 : NN
  l0 : NN
  s1 : NN
  l1 : NN
  s2 : NN
  l2 : NN
  s3 : NN
  l3 : NN
  s4 : NN
  l4 : NN
  s5 : NN
  l5 : NN
  s6 : NN
  s7 : NN
  s8 : NN
  s9 : NN
  s10 : NN

def nfInit : NFState :=
  ⟨none_, nzero, none_, nzero, none_, nzero, none_, nzero, none_, nzero, none_, nzero,
   none_, none_, none_, none_, none_⟩

def nstep (ti wi si li : NN) : NN × NN :=
  (ndivG (nadd (nmul ti si) (nmul wi li)), ndivG (nadd si (nmul ti li)))

def nfStep (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 w0 w1 w2 w3 w4 w5 : NN) (A : NFState) : NFState :=
  let p0 := nstep t0 w0 A.s0 A.l0
  let p1 := nstep t1 w1 A.s1 A.l1
  let p2 := nstep t2 w2 A.s2 A.l2
  let p3 := nstep t3 w3 A.s3 A.l3
  let p4 := nstep t4 w4 A.s4 A.l4
  let p5 := nstep t5 w5 A.s5 A.l5
  ⟨p0.1, p0.2, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2,
   ndivG (nmul A.s6 t6), ndivG (nmul A.s7 t7), ndivG (nmul A.s8 t8),
   ndivG (nmul A.s9 t9), ndivG (nmul A.s10 t10)⟩

def nsubI (a b : NN) : I :=
  ⟨Int.ofNat a.lo - Int.ofNat b.hi, Int.ofNat a.hi - Int.ofNat b.lo⟩

def fastPos3B (a b cc w f g : I) : Bool :=
  let al := a.lo
  let bl := b.lo
  let cl := cc.lo
  if al ≤ 0 || bl ≤ 0 || cl ≤ 0 then false
  else
    let ab := imul al bl
    if ab - imul w.lo w.lo ≤ 0 || ab - imul w.hi w.hi ≤ 0 then false
    else
      let det (wi fi gi : ℤ) : Bool :=
        decide (0 < imul (ab - imul wi wi) cl + imul (imul (2 * wi) fi) gi -
          imul al (imul gi gi) - imul bl (imul fi fi))
      det w.lo f.lo g.lo && det w.lo f.lo g.hi &&
      det w.lo f.hi g.lo && det w.lo f.hi g.hi &&
      det w.hi f.lo g.lo && det w.hi f.lo g.hi &&
      det w.hi f.hi g.lo && det w.hi f.hi g.hi

def fastDiag3B (a b cc w f g : I) : Bool :=
  decide (0 ≤ a.lo ∧ 0 ≤ b.lo ∧ 0 ≤ cc.lo ∧ w.lo = 0 ∧ w.hi = 0 ∧ f.lo = 0 ∧ f.hi = 0 ∧ g.lo = 0 ∧ g.hi = 0)

def fouterAx : I := c 35
def fouterAy : I := c 55
def fouterAz : I := c 130
def fouterAd : I := c 25
def fouterAw : I := c 110

def nfLoop (n : Nat) (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 w0 w1 w2 w3 w4 w5 : NN)
    (chk : Nat → NFState → Bool) (A : NFState) : Nat → Bool
  | 0 => true
  | m + 1 =>
    let A' := nfStep t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 w0 w1 w2 w3 w4 w5 A
    if chk n A' then nfLoop (n + 1) t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 w0 w1 w2 w3 w4 w5 chk A' m
    else false

def fastTightenC (src_i p_i s_i l_i : NN) (rLo : Nat) : Option I :=
  let raw := nsubI (nmul src_i l_i) (nmul p_i s_i)
  let tlo := (mulNI s_i (nsubI (nmul src_i ⟨rLo, rLo⟩) p_i)).lo
  let lo := imax raw.lo tlo
  if lo ≤ raw.hi then some ⟨lo, raw.hi⟩ else none

def fastMkSig (t0lo : Nat) (d : Nat) (tjHi : Nat) : Option (NN × NN) :=
  let sigHi := (tjHi * 1099511627776 + t0lo - 1) / t0lo
  if Nat.ble ((d - 1) * 1099511627776) (sigHi * d) then none
  else
    let sig : NN := ⟨0, sigHi⟩
    let y := npow sig (d - 1)
    let sHi := (y.hi * sigHi + 1099511627775) >>> 40
    let lHi := (y.hi * d * 1099511627776 + t0lo - 1) / t0lo
    some (⟨0, sHi⟩, ⟨0, lHi⟩)

/-- Pure `NN` + `mulNI` + `mulSym` + hoisted-invariant matrix assembly for `nfLoop` and tails. -/
def mkHH (nb S67 : NN) (h_ : I) (szM : Nat) : I :=
  fadd h_ (mulSym (nmul nb S67).toI szM)

def mkDP (twoa twob twou invCx : NN) (vu1 : I) (sxM : Nat)
    (S8 : NN) (J0 : I) (J2 J5 : NN) (hh : I) : I :=
  mulNI invCx (fadd (fadd (fsub (fadd (nmul twou S8).toI (mulNI twoa J0)) (nmul twob J2).toI) (mulNI J5 vu1)) (mulSym hh sxM))

def mkDN (twoa twob twov invCy : NN) (uv1 : I) (syM : Nat)
    (S9 J1 : NN) (J3 : I) (J5 : NN) (hh : I) : I :=
  mulNI invCy (fsub (fadd (fadd (fsub (nmul twov S9).toI (nmul twoa J1).toI) (mulNI twob J3)) (mulNI J5 uv1)) (mulSym hh syM))

def mkDB (twob twou twov acz bAB : NN) (szM : Nat)
    (S6 S7 S10 : NN) (J2 : NN) (J3 : I) (l2 l3 : NN) (hh : I) : I :=
  fadd (fsub (fsub (fsub (fsub (nmul twob (nadd3 S10 l2 l3)).toI (nmul twou J2).toI) (nmul acz (nadd S6 S7)).toI)
    (mulNI bAB (nsubI S6 S7))) (mulSym hh szM)) (mulNI twov J3)

def mkZ (abcz S67 : NN) (finR : Option Nat) : I :=
  match finR with | none => ⟨0, 0⟩ | some _ => flo (nmul abcz S67).toI

def mkCP0 (hp : Bool) (DP DN px nx : I) (dbN : NN) (DB : I) : I :=
  if hp then ⟨0, 0⟩ else fsub (fadd (fmul DP px) (fmul DN nx)) (mulNI dbN DB)

def fastMkMat (twoa twob twou twov twoCx twoCy twoCxCz twoCyCz cxcy abcz acz bAB invCx invCy : NN)
    (vu1 uv1 px nx bx : I) (pdN ndN dbN j42N j42cd nb : NN) (j40 : I) (src4 NP4 : NN)
    (sxM syM szM : Nat)
    (S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 : NN)
    (C0 C3 C4 : I) (C1 C2 C5 : NN) (J0 J3 J4 : I) (J1 J2 J5 : NN)
    (h_ : I) (l2 l3 : NN) (hp : Bool) (finR : Option Nat) : Option (I × I × I × I × I × I) :=
  let S67 := nadd S6 S7
  let hh := mkHH nb S67 h_ szM
  let DP := mkDP twoa twob twou invCx vu1 sxM S8 J0 J2 J5 hh
  let DN := mkDN twoa twob twov invCy uv1 syM S9 J1 J3 J5 hh
  let DB := mkDB twob twou twov acz bAB szM S6 S7 S10 J2 J3 l2 l3 hh
  let E0 := fsub (mulNI cxcy C4) (mulNI j42N J4)
  let Eopt : Option I :=
    match finR with
    | none => some E0
    | some r4 =>
      let tlo := (mulNI S4 (fsub (mulNI cxcy (nsubI (nmul src4 ⟨r4, r4⟩) NP4)) j42cd.toI)).lo
      let lo := imax E0.lo tlo
      if lo ≤ E0.hi then some ⟨lo, E0.hi⟩ else none
  match Eopt with
  | none => none
  | some E =>
    let Y_ := flo (nmul twoCy C1).toI
    let Z_ := mkZ abcz S67 finR
    let T_ := flo (nmul twoCxCz C2).toI
    let cp0 := mkCP0 hp DP DN px nx dbN DB
    let cp2 := fsub (fadd (mulNI pdN DP) (mulNI ndN DN)) (mulNI dbN DB)
    some (fsub (fadd (fadd (fadd (mulNI twoCx C0) Y_) Z_) cp0) (fmul j40 J4),
          fadd (fadd (mulNI twoCyCz C3) Z_) T_,
          fadd (fadd (fadd (fadd (fadd (nmul cxcy C5).toI E) Y_) Z_) T_) cp2,
          fneg Z_, fsub (fneg Y_) Z_, fadd Z_ T_)

def fastSignedCoeffs (p0 q0 z w : I) (hp : Bool) : I × I × I × I :=
  let oneI : I := ⟨1099511627776, 1099511627776⟩
  let zeroI : I := ⟨0, 0⟩
  let eta := c 365; let ee := c 650
  if hp then
    let am := fadd (fhi (fdiv (fmul p0 q0) z)) (c 70)
    (zeroI, zeroI, fadd am (c 3450), c 3450)
  else
    let cr := fadd q0 (fdiv (fmul z q0) w)
    let kx := fadd (fhi (fadd (fadd z (fdiv (fsq z) w)) (fmul ee cr))) (c 40)
    let kd := fadd (fhi (fadd (fadd q0 (fdiv (fsq q0) w)) (fdiv cr ee))) (c 40)
    (fmul (fneg (fsub oneI eta)) kx, fadd (fmul eta kx) (c 5), c 680, fadd kd (c 680))

def fastSignedQ1Ok (a b u v H' cx cy cz sx sy sz p0 q0 r0 px nx bx pd nd db : I) (pct : Nat) : Bool :=
  let oneI : I := ⟨1099511627776, 1099511627776⟩
  let twoI : I := ⟨2199023255552, 2199023255552⟩
  let fourI : I := ⟨4398046511104, 4398046511104⟩
  let sixI : I := ⟨6597069766656, 6597069766656⟩
  let ii := fsub oneI (fmul twoI (fsq u))
  let jj := fsub oneI (fmul twoI (fsq v))
  let ca := fsub oneI (fmul twoI (fsq sx))
  let cb := fsub oneI (fmul twoI (fsq sy))
  let cc := fsub oneI (fmul twoI (fsq sz))
  let G := fmul twoI (fsub (fsub (fadd (fsq a) (fmul (fsq b) cc)) (fmul ii ca)) (fmul jj cb))
  let Bf := fmul twoI (fsub (fadd (fadd (fsub (fsub (fadd (fsq u) (fsq v)) (fsq a)) (fsq b)) (fmul ii (fsq sx))) (fmul jj (fsq sy))) (fmul (fsq b) (fsq sz)))
  let J := fadd (fsub (fmul (fneg ii) (fmul cx sx)) (fmul jj (fmul cy sy))) (fmul (fsq b) (fmul cz sz))
  let acx := fdiv a cx; let acy := fdiv a cy
  let L := fadd (fdiv (fmul (fmul G u) ca) cx) (fmul (fmul twoI J) (fmul (fsub (fmul fourI u) acx) sx))
  let M_ := fadd (fdiv (fmul (fmul G v) cb) cy) (fmul (fmul twoI J) (fmul (fadd (fmul fourI v) acy) sy))
  let T := fadd (fsub (fmul (fmul G b) (fsq cz)) (fmul Bf b)) (fmul (fmul twoI J) (fmul (fadd (fmul (fmul twoI b) cz) a) sz))
  let diag (P N Bv : I) := fadd (fsub (fadd (fmul L P) (fmul M_ N)) (fmul Bv T)) (fmul (fmul twoI H') (fadd (fsub P N) (fmul Bv cz)))
  let X0 := fadd (fsub (fmul (fmul G ii) (fsq cx)) (fmul (fmul twoI H') p0)) (diag px nx bx)
  let Y0 := fadd (fmul (fmul G jj) (fsq cy)) (fmul (fmul twoI H') q0)
  let Z0 := fadd (fmul (fneg G) (fsq r0)) (fmul (fmul twoI H') r0)
  let D0 := flo (diag pd nd db)
  let part := c pct
  let pen := fdiv (fmul sixI (fsub oneI part)) part
  let mk0 := fmid p0; let mk1 := fmid (fneg q0); let mk2 := fmid (fneg r0)
  let jm0 := fdiv (fmul (fneg ii) (fadd (fsq cx) ca)) twoI
  let jm1 := fdiv (fmul (fneg jj) (fadd (fsq cy) cb)) twoI
  let jm2 := fdiv (fmul (fsq b) (fadd (fsq cz) cc)) twoI
  let mj0 := fmid jm0; let mj1 := fmid jm1; let mj2 := fmid jm2
  let jd0 := fmul ii (fsq sx); let jd1 := fmul jj (fsq sy); let jd2 := fmul (fneg (fsq b)) (fsq sz)
  let tw := fmul twoI (fsub oneI part)
  let half3 (x : I) := fdiv (fmul ⟨3298534883328, 3298534883328⟩ (fsq x)) twoI
  let q00 := fsub (fsub (fadd (fmul tw (fadd (fsq mk0) (fsq mj0))) (fadd X0 D0)) (fmul pen (fadd (fsq (fsub p0 mk0)) (fsq (fsub jm0 mj0))))) (half3 jd0)
  let q11 := fsub (fsub (fadd (fmul tw (fadd (fsq mk1) (fsq mj1))) (fadd Y0 D0)) (fmul pen (fadd (fsq (fsub (fneg q0) mk1)) (fsq (fsub jm1 mj1))))) (half3 jd1)
  let q22 := fsub (fsub (fadd (fmul tw (fadd (fsq mk2) (fsq mj2))) Z0) (fmul pen (fadd (fsq (fsub (fneg r0) mk2)) (fsq (fsub jm2 mj2))))) (half3 jd2)
  let q01 := fsub (fmul tw (fadd (fmul mk0 mk1) (fmul mj0 mj1))) D0
  let q02 := fmul tw (fadd (fmul mk0 mk2) (fmul mj0 mj2))
  let q12 := fmul tw (fadd (fmul mk1 mk2) (fmul mj1 mj2))
  fastPos3B q00 q11 q22 q01 q02 q12

def fastSignedCosOk (a b u v sx sy sz sd sw_ st : I) (W : PrepW) : Bool :=
  checkCosW a W.wA && checkCosW b W.wB && checkCosW u W.wU && checkCosW v W.wV &&
  checkCosW sx W.wcx && checkCosW sy W.wcy && checkCosW sz W.wcz &&
  checkCosW sd W.wcd && checkCosW sw_ W.wcw && checkCosW st W.wct

def fastSignedZwOk (z w cx cy : I) : Bool :=
  decide (0 < z.lo) && decide (0 < w.lo) && decide (0 < cx.lo) && decide (0 < cy.lo)

def fastSignedPctOk (pct : Nat) : Bool :=
  pct == 45 || pct == 90 || pct == 165 || pct == 250

def fastSignedGuard1 (a b u v A BB U V cx cy cz cd cw ct pd nd db : I) : Bool :=
  let P0 := fmul u a; let P1 := fmul (fneg v) a; let P2 := fmul (fneg u) b
  let P3 := fmul v b; let P4 := fsub (fmul U V) (fmul u v); let P5 := fsub (fmul (fneg U) V) (fmul u v)
  decide (0 < U.lo) && decide (0 < V.lo) && decide (0 < BB.lo) && decide (0 < a.lo) && decide (0 < b.lo) &&
  decide (0 ≤ u.lo) && decide (0 ≤ v.lo) && decide (0 ≤ A.lo) && decide (0 ≤ pd.lo) && decide (0 ≤ nd.lo) && decide (0 ≤ db.lo) &&
  decide (0 ≤ P0.lo) && decide (0 ≤ P3.lo) && decide (0 ≤ P4.lo) && decide (P1.hi ≤ 0) && decide (P2.hi ≤ 0) && decide (P5.hi ≤ 0) &&
  decide (0 < cx.lo) && decide (0 < cy.lo) && decide (0 < cz.lo) && decide (0 < cd.lo) && decide (0 < cw.lo) && decide (0 < ct.lo)

def fastSignedGuard2 (a b u v U V : I) : Bool :=
  let R0 := fmul U a; let R1 := fmul V a; let R2 := fmul U b
  let R3 := fmul V b; let R4 := fadd (fmul u V) (fmul v U); let R5 := fsub (fmul v U) (fmul u V)
  decide (0 < R0.lo) && decide (0 < R3.lo) && decide (0 < R4.lo) &&
  decide (0 ≤ R1.lo) && decide (0 ≤ R2.lo) && decide (0 ≤ R5.lo)

structure FastSignedCtx where
  hp : Bool
  nb : NN
  cx : I
  cd : I
  cw : I
  ncx : NN
  ncy : NN
  ncd : NN
  ncw : NN
  nct : NN
  nR0 : NN
  nR3 : NN
  nR4 : NN
  NP0 : NN
  NP1 : NN
  NP2 : NN
  NP3 : NN
  NP4 : NN
  NP5 : NN
  sxM : Nat
  syM : Nat
  szM : Nat
  sdM : Nat
  swM : Nat
  twoa : NN
  twob : NN
  twou : NN
  twov : NN
  twoCx : NN
  twoCy : NN
  twoCxCz : NN
  twoCyCz : NN
  cxcy : NN
  abcz : NN
  acz : NN
  bAB : NN
  two_invA : NN
  invCx : NN
  invCy : NN
  px : I
  nx : I
  bx : I
  pdN : NN
  ndN : NN
  dbN : NN
  vu1 : I
  uv1 : I
  j40 : I
  j42 : NN
  j42cd : NN
  t0 : NN
  t1 : NN
  t2 : NN
  t3 : NN
  t4 : NN
  t5 : NN
  t6 : NN
  t7 : NN
  t8 : NN
  t9 : NN
  t10 : NN
  nsx2 : NN
  nsy2 : NN
  nsd2 : NN
  nsw2 : NN
  nst2 : NN
  w0 : NN
  w1 : NN
  w2 : NN
  w3 : NN
  w4 : NN
  w5 : NN
  mr0 : Nat
  mr1 : Nat
  mr2 : Nat
  mr3 : Nat
  mr4 : Nat
  mr5 : Nat
  src0 : NN
  src1 : NN
  src2 : NN
  src3 : NN
  src4 : NN
  src5 : NN

def mkFastSignedCtx (a b u v A BB U V cx cy cz cd cw ct sx sy sz sd sw_ st px nx bx pd nd db : I) (hp : Bool) : FastSignedCtx :=
  let oneI : I := ⟨1099511627776, 1099511627776⟩
  let twoN : NN := ⟨2199023255552, 2199023255552⟩
  let P0 := fmul u a; let P1 := fmul (fneg v) a; let P2 := fmul (fneg u) b
  let P3 := fmul v b; let P4 := fsub (fmul U V) (fmul u v); let P5 := fsub (fmul (fneg U) V) (fmul u v)
  let R0 := fmul U a; let R1 := fmul V a; let R2 := fmul U b
  let R3 := fmul V b; let R4 := fadd (fmul u V) (fmul v U); let R5 := fsub (fmul v U) (fmul u V)
  let na := nclamp a; let nb := nclamp b; let nu := nclamp u; let nv := nclamp v
  let nA := nclamp A; let nBB := nclamp BB; let nU := nclamp U; let nV := nclamp V
  let NP0 := nclamp P0; let NP1 := nclamp (fneg P1); let NP2 := nclamp (fneg P2)
  let NP3 := nclamp P3; let NP4 := nclamp P4; let NP5 := nclamp (fneg P5)
  let nR0 := nclamp R0; let nR1 := nclamp R1; let nR2 := nclamp R2
  let nR3 := nclamp R3; let nR4 := nclamp R4; let nR5 := nclamp R5
  let ncx := nclamp cx; let ncy := nclamp cy; let ncz := nclamp cz
  let ncd := nclamp cd; let ncw := nclamp cw; let nct := nclamp ct
  let invCx := ninv ncx; let invCy := ninv ncy; let invA := ninv na
  let invB := ninv nBB; let invU := ninv nU; let invV := ninv nV
  let sxM := sx.hi.toNat; let syM := sy.hi.toNat; let szM := sz.hi.toNat
  let sdM := sd.hi.toNat; let swM := sw_.hi.toNat; let stM := st.hi.toNat
  let twoa := nmul twoN na; let twob := nmul twoN nb; let twou := nmul twoN nu; let twov := nmul twoN nv
  let twoCx := nmul twoN ncx; let twoCy := nmul twoN ncy
  let twoCxCz := nmul twoCx ncz; let twoCyCz := nmul twoCy ncz
  let cxcy := nmul ncx ncy; let abcz := nmul (nmul na nb) ncz
  let acz := nmul na ncz; let bAB := nmul nb (nmul nA invB)
  let two_invA := nmul twoN invA
  let pdN := nclamp pd; let ndN := nclamp nd; let dbN := nclamp db
  let t0 := nclamp (fadd oneI (nmul NP0 ncx).toI)
  let t1 := nclamp (fadd oneI (fneg (nmul NP1 ncy).toI))
  let t2 := nclamp (fadd oneI (fneg (nmul NP2 nct).toI))
  let t3 := nclamp (fadd oneI (nmul NP3 ncw).toI)
  let t4 := nclamp (fadd oneI (nmul NP4 ncd).toI)
  let t5 := nclamp (fadd oneI (fneg (nmul NP5 ncd).toI))
  let t6 := nclamp (fadd (fsub oneI abcz.toI) (nmul nA nBB).toI)
  let t7 := nclamp (fsub (fsub oneI abcz.toI) (nmul nA nBB).toI)
  let t8 := nmul twoN (fsqNN u)
  let t9 := nmul twoN (fsqNN v)
  let t10 := nmul twoN (fsqNN b)
  let nsx2 := fsqNN sx; let nsy2 := fsqNN sy
  let nsd2 := fsqNN sd; let nsw2 := fsqNN sw_; let nst2 := fsqNN st
  let w0 := nmul (fsqNN R0) nsx2; let w1 := nmul (fsqNN R1) nsy2; let w2 := nmul (fsqNN R2) nst2
  let w3 := nmul (fsqNN R3) nsw2; let w4 := nmul (fsqNN R4) nsd2; let w5 := nmul (fsqNN R5) nsd2
  let mr0 := (sxM * nR0.hi + 1099511627775) >>> 40
  let mr1 := (syM * nR1.hi + 1099511627775) >>> 40
  let mr2 := (stM * nR2.hi + 1099511627775) >>> 40
  let mr3 := (swM * nR3.hi + 1099511627775) >>> 40
  let mr4 := (sdM * nR4.hi + 1099511627775) >>> 40
  let mr5 := (sdM * nR5.hi + 1099511627775) >>> 40
  let src0 := nmul (nmul nR0 nR0) ncx; let src1 := nmul (nmul nR1 nR1) ncy
  let src2 := nmul (nmul nR2 nR2) nct; let src3 := nmul (nmul nR3 nR3) ncw
  let src4 := nmul (nmul nR4 nR4) ncd; let src5 := nmul (nmul nR5 nR5) ncd
  let u1 := nmul (nmul nu nV) invU; let v1 := nmul (nmul nv nU) invV
  let vu1 := fsub u1.toI nv.toI; let uv1 := fsub v1.toI nu.toI
  let pc := nmul (nadd nv u1) invCx; let nc := nmul (nadd nu v1) invCy
  let j40 := fadd (mulNI pc px) (mulNI nc nx)
  let j42 := nadd (nmul pc pdN) (nmul nc ndN)
  let j42cd := nmul j42 ncd
  ⟨hp, nb, cx, cd, cw, ncx, ncy, ncd, ncw, nct, nR0, nR3, nR4,
   NP0, NP1, NP2, NP3, NP4, NP5, sxM, syM, szM, sdM, swM,
   twoa, twob, twou, twov, twoCx, twoCy, twoCxCz, twoCyCz, cxcy, abcz, acz, bAB,
   two_invA, invCx, invCy, px, nx, bx, pdN, ndN, dbN, vu1, uv1, j40, j42, j42cd,
   t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10,
   nsx2, nsy2, nsd2, nsw2, nst2, w0, w1, w2, w3, w4, w5,
   mr0, mr1, mr2, mr3, mr4, mr5, src0, src1, src2, src3, src4, src5⟩

def fastSignedChk (C : FastSignedCtx) (n : Nat) (A' : NFState) : Bool :=
  if n == 1 then true
  else
    match nratioLo C.t0 C.mr0 n, nratioLo C.t3 C.mr3 n, nratioLo C.t4 C.mr4 n with
    | some r0', some r3', some r4' =>
      match fastTightenC C.src0 C.NP0 A'.s0 A'.l0 r0',
            fastTightenC C.src3 C.NP3 A'.s3 A'.l3 r3',
            fastTightenC C.src4 C.NP4 A'.s4 A'.l4 r4' with
      | some C0, some C3, some C4 =>
        let C1 := nadd (nmul C.src1 A'.l1) (nmul C.NP1 A'.s1)
        let C2 := nadd (nmul C.src2 A'.l2) (nmul C.NP2 A'.s2)
        let C5 := nadd (nmul C.src5 A'.l5) (nmul C.NP5 A'.s5)
        let J0 := nsubI (nmul A'.s0 C.ncx) (nmul C.NP0 (nmul C.nsx2 A'.l0))
        let J1 := nadd (nmul A'.s1 C.ncy) (nmul C.NP1 (nmul C.nsy2 A'.l1))
        let J2 := nadd (nmul A'.s2 C.nct) (nmul C.NP2 (nmul C.nst2 A'.l2))
        let J3 := nsubI (nmul A'.s3 C.ncw) (nmul C.NP3 (nmul C.nsw2 A'.l3))
        let J4 := nsubI (nmul A'.s4 C.ncd) (nmul C.NP4 (nmul C.nsd2 A'.l4))
        let J5 := nadd (nmul A'.s5 C.ncd) (nmul C.NP5 (nmul C.nsd2 A'.l5))
        let Ph := mulNI C.two_invA (fadd (mulSym C0 C.sxM) (mulSym C1.toI C.syM))
        match fastMkMat C.twoa C.twob C.twou C.twov C.twoCx C.twoCy C.twoCxCz C.twoCyCz C.cxcy C.abcz C.acz C.bAB C.invCx C.invCy
              C.vu1 C.uv1 C.px C.nx C.bx C.pdN C.ndN C.dbN C.j42 C.j42cd C.nb C.j40 C.src4 C.NP4 C.sxM C.syM C.szM
              A'.s0 A'.s1 A'.s2 A'.s3 A'.s4 A'.s5 A'.s6 A'.s7 A'.s8 A'.s9 A'.s10
              C0 C3 C4 C1 C2 C5 J0 J3 J4 J1 J2 J5 Ph (nmul C.nst2 A'.l2) (nmul C.nsw2 A'.l3) C.hp (some r4') with
        | some (m00, m11, m22, m01, m02, m12) => fastPos3B m00 m11 m22 m01 m02 m12
        | none => false
      | _, _, _ => false
    | _, _, _ => false

def fastSignedFiniteOk (C : FastSignedCtx) (d : Nat) : Bool :=
  nfLoop 1 C.t0 C.t1 C.t2 C.t3 C.t4 C.t5 C.t6 C.t7 C.t8 C.t9 C.t10
    C.w0 C.w1 C.w2 C.w3 C.w4 C.w5 (fastSignedChk C) nfInit (d - 1)

def fastTailOwner0Ok (C : FastSignedCtx) (r0' : Nat) (S1 L1 S2 L2 S5 L5 S7 S8 S10 : NN) : Bool :=
  let zeroI : I := ⟨0, 0⟩
  let ang0 := ndivN ⟨0, C.sxM⟩ C.nR0
  let C0 := flo (nsubI (nmul C.src0 ⟨r0', r0'⟩) C.NP0)
  let J0 := fsub C.cx (nmul C.NP0 (nrel ang0)).toI
  let h0 := mulNI C.two_invA (fsym (fadd (nmul C.nR0 C.ncx).toI ⟨0, .ofNat ((C.NP0.hi * C.sxM + 1099511627775) >>> 40)⟩))
  let J1 := nadd (nmul C.ncy S1) (nmul C.NP1 (nmul C.nsy2 L1))
  let J2 := nadd (nmul C.nct S2) (nmul C.NP2 (nmul C.nst2 L2))
  let J5 := nadd (nmul C.ncd S5) (nmul C.NP5 (nmul C.nsd2 L5))
  let hh := fadd h0 (mulNI C.two_invA (mulSym (nadd (nmul C.src1 L1) (nmul C.NP1 S1)).toI C.syM))
  match fastMkMat C.twoa C.twob C.twou C.twov C.twoCx C.twoCy C.twoCxCz C.twoCyCz C.cxcy C.abcz C.acz C.bAB C.invCx C.invCy
        C.vu1 C.uv1 C.px C.nx C.bx C.pdN C.ndN C.dbN C.j42 C.j42cd C.nb C.j40 C.src4 C.NP4 C.sxM C.syM C.szM
        none_ S1 S2 nzero nzero S5 nzero S7 S8 nzero S10
        C0 zeroI zeroI nzero nzero nzero J0 zeroI zeroI J1 J2 J5
        hh (nmul C.nst2 L2) nzero C.hp none with
  | some (m00, m11, m22, m01, m02, m12) => fastDiag3B m00 m11 m22 m01 m02 m12
  | none => false

def fastTailOwner1Ok (C : FastSignedCtx) (r3' : Nat) : Bool :=
  let zeroI : I := ⟨0, 0⟩
  let ang3 := ndivN ⟨0, C.swM⟩ C.nR3
  let C3 := flo (nsubI (nmul C.src3 ⟨r3', r3'⟩) C.NP3)
  let J3 := fsub C.cw (nmul C.NP3 (nrel ang3)).toI
  match fastMkMat C.twoa C.twob C.twou C.twov C.twoCx C.twoCy C.twoCxCz C.twoCyCz C.cxcy C.abcz C.acz C.bAB C.invCx C.invCy
        C.vu1 C.uv1 C.px C.nx C.bx C.pdN C.ndN C.dbN C.j42 C.j42cd C.nb C.j40 C.src4 C.NP4 C.sxM C.syM C.szM
        nzero nzero nzero none_ nzero nzero nzero nzero nzero nzero nzero
        zeroI C3 zeroI nzero nzero nzero zeroI J3 zeroI nzero nzero nzero
        zeroI nzero (nrel ang3) C.hp none with
  | some (m00, m11, m22, m01, m02, m12) => fastDiag3B m00 m11 m22 m01 m02 m12
  | none => false

def fastTailOwner2Ok (C : FastSignedCtx) (r4' : Nat) : Bool :=
  let zeroI : I := ⟨0, 0⟩
  let ang4 := ndivN ⟨0, C.sdM⟩ C.nR4
  let C4 := flo (nsubI (nmul C.src4 ⟨r4', r4'⟩) C.NP4)
  let J4 := fsub C.cd (nmul C.NP4 (nrel ang4)).toI
  match fastMkMat C.twoa C.twob C.twou C.twov C.twoCx C.twoCy C.twoCxCz C.twoCyCz C.cxcy C.abcz C.acz C.bAB C.invCx C.invCy
        C.vu1 C.uv1 C.px C.nx C.bx C.pdN C.ndN C.dbN C.j42 C.j42cd C.nb C.j40 C.src4 C.NP4 C.sxM C.syM C.szM
        nzero nzero nzero nzero none_ nzero nzero nzero nzero nzero nzero
        zeroI zeroI C4 nzero nzero nzero zeroI zeroI J4 nzero nzero nzero
        zeroI nzero nzero C.hp none with
  | some (m00, m11, m22, m01, m02, m12) => fastDiag3B m00 m11 m22 m01 m02 m12
  | none => false

def fastTailOwner3Ok (C : FastSignedCtx) : Bool :=
  let zeroI : I := ⟨0, 0⟩
  match fastMkMat C.twoa C.twob C.twou C.twov C.twoCx C.twoCy C.twoCxCz C.twoCyCz C.cxcy C.abcz C.acz C.bAB C.invCx C.invCy
        C.vu1 C.uv1 C.px C.nx C.bx C.pdN C.ndN C.dbN C.j42 C.j42cd C.nb C.j40 C.src4 C.NP4 C.sxM C.syM C.szM
        nzero nzero nzero nzero nzero nzero none_ nzero nzero nzero nzero
        zeroI zeroI zeroI nzero nzero nzero zeroI zeroI zeroI nzero nzero nzero
        zeroI nzero nzero C.hp none with
  | some (m00, m11, m22, m01, m02, m12) => fastDiag3B m00 m11 m22 m01 m02 m12
  | none => false

def fastSignedTailOk (C : FastSignedCtx) (d : Nat) : Bool :=
  if C.t0.lo == 0 then false
  else
    match nratioLo C.t3 C.mr3 d, nratioLo C.t4 C.mr4 d, nratioLo C.t0 C.mr0 d with
    | some r3', some r4', some r0' =>
      match fastMkSig C.t0.lo d (C.t1.hi + C.mr1), fastMkSig C.t0.lo d (C.t2.hi + C.mr2),
            fastMkSig C.t0.lo d (C.t5.hi + C.mr5), fastMkSig C.t0.lo d C.t7.hi,
            fastMkSig C.t0.lo d C.t8.hi, fastMkSig C.t0.lo d C.t10.hi with
      | some (S1, L1), some (S2, L2), some (S5, L5),
        some (S7, _), some (S8, _), some (S10, _) =>
        fastTailOwner0Ok C r0' S1 L1 S2 L2 S5 L5 S7 S8 S10 &&
        fastTailOwner1Ok C r3' &&
        fastTailOwner2Ok C r4' &&
        fastTailOwner3Ok C
      | _, _, _, _, _, _ => false
    | _, _, _ => false

def fastSignedAfterGuards (a b u v A BB U V cx cy cz cd cw ct sx sy sz sd sw_ st px nx bx pd nd db : I)
    (hp : Bool) (d : Nat) : Bool :=
  let C := mkFastSignedCtx a b u v A BB U V cx cy cz cd cw ct sx sy sz sd sw_ st px nx bx pd nd db hp
  fastSignedFiniteOk C d && fastSignedTailOk C d

def fastSignedPassW (a b u v H ax ay az ad aw : I) (hp : Bool) (sw : Option SignW) : Bool :=
  if (if hp then H.hi ≤ 0 else 0 < H.lo) then true
  else
  match sw with
  | none => false
  | some ⟨W, pct, d⟩ =>
    if d < 3 || d > 50 then false
    else
    let H' : I := if hp then ⟨imax H.lo 0, H.hi⟩ else ⟨H.lo, imin H.hi 0⟩
    let sx := fsym ax; let sy := fsym ay; let sz := fsym az
    let sd := fsym ad; let sw_ := fsym aw; let st := fsym (fadd ad aw)
    if !fastSignedCosOk a b u v sx sy sz sd sw_ st W then false
    else
    let A := W.wA; let BB := W.wB; let U := W.wU; let V := W.wV
    let cx := W.wcx; let cy := W.wcy; let cz := W.wcz
    let cd := W.wcd; let cw := W.wcw; let ct := W.wct
    let p0 := fmul u cx; let q0 := fmul v cy; let r0 := fmul b cz
    let z := fsub q0 p0; let w := fadd r0 H'
    if !fastSignedZwOk z w cx cy then false
    else
    let db := c 30
    let bx : I := if hp then ⟨0, 0⟩ else db
    let (px, nx, pd, nd) : I × I × I × I := fastSignedCoeffs p0 q0 z w hp
    if !fastSignedPctOk pct then false
    else if !fastSignedQ1Ok a b u v H' cx cy cz sx sy sz p0 q0 r0 px nx bx pd nd db pct then false
    else if !fastSignedGuard1 a b u v A BB U V cx cy cz cd cw ct pd nd db then false
    else if !fastSignedGuard2 a b u v U V then false
    else fastSignedAfterGuards a b u v A BB U V cx cy cz cd cw ct sx sy sz sd sw_ st px nx bx pd nd db hp d

def fastRetainedPassW (outer : Bool) (B : CubeBox) (W : RetW) : Bool :=
  if outer then
    let h := fsub (fadd (fsub (B 0) (B 3)) (B 2)) (B 1)
    let hc := band1000 (-45) 45
    let ax := fouterAx; let ay := fouterAy; let az := fouterAz
    match W.pos with
    | none =>
      match W.neg with
      | none => false
      | some nw =>
        if !(checkCosW ax nw.prep.wcx && checkCosW ay nw.prep.wcy && checkCosW az nw.prep.wcz) then false
        else
        let H := fadd (fadd (fsub (fmeet h hc) (fmul (B 2) (frel (fsub (Dyadic.point 1) nw.prep.wcx))))
          (fmul (B 3) (frel (fsub (Dyadic.point 1) nw.prep.wcy))))
          (fmul (B 1) (frel (fsub (Dyadic.point 1) nw.prep.wcz)))
        fastSignedPassW (B 0) (B 1) (B 2) (B 3) H ax ay az fouterAd fouterAw true none &&
        fastSignedPassW (B 0) (B 1) (B 2) (B 3) H ax ay az fouterAd fouterAw false (some nw)
    | some pw =>
      if !(checkCosW ax pw.prep.wcx && checkCosW ay pw.prep.wcy && checkCosW az pw.prep.wcz) then false
      else
      let H := fadd (fadd (fsub (fmeet h hc) (fmul (B 2) (frel (fsub (Dyadic.point 1) pw.prep.wcx))))
        (fmul (B 3) (frel (fsub (Dyadic.point 1) pw.prep.wcy))))
        (fmul (B 1) (frel (fsub (Dyadic.point 1) pw.prep.wcz)))
      fastSignedPassW (B 0) (B 1) (B 2) (B 3) H ax ay az fouterAd fouterAw true (some pw) &&
      fastSignedPassW (B 0) (B 1) (B 2) (B 3) H ax ay az fouterAd fouterAw false W.neg
  else
    match W.seed with
    | none => false
    | some sw =>
      let d := B 0; let d2 := fsq d
      let x := fmul (c 200) d2; let y := fmul (c 250) d2; let z := fmul (c 440) d2
      if !(checkRootW (middleSquareTick B) sw.m && checkCosW x sw.cx && checkCosW y sw.cy && checkCosW z sw.cz) then false
      else
      let hd := fdiv d (Dyadic.point 2)
      let a := fadd sw.m hd
      let b := fsub sw.m hd
      let u := fadd b (fmul (B 2) d2)
      let v := fadd a (fmul (B 3) d2)
      let H := fmeet (fadd (fadd (fsub (fmul (fsub (B 2) (B 3)) d2)
        (fmul u (frel (fsub (Dyadic.point 1) sw.cx))))
        (fmul v (frel (fsub (Dyadic.point 1) sw.cy))))
        (fmul b (frel (fsub (Dyadic.point 1) sw.cz)))) (fsym y)
      fastSignedPassW a b u v H x y z x z true W.pos &&
      fastSignedPassW a b u v H x y z x z false W.neg

end Sphere.Proofs.M721Work.TickForce
