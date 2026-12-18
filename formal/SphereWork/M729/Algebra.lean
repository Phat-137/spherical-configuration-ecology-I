import SphereWork.M729.Grid

namespace Sphere.Proofs.M729Work

/-!
The eight coefficients in a Jet include a common positive bias. After
mixing rows the bias is multiplied by the total weight. This permits
the kernel to evaluate every projection using natural number primitives.
-/

structure Seven (α : Type) where
  a : α
  l : α
  p : α
  q : α
  x : α
  y : α
  z : α

def Seven.map {α β : Type} (f : α → β) (t : Seven α) : Seven β :=
  ⟨f t.a, f t.l, f t.p, f t.q, f t.x, f t.y, f t.z⟩

def Seven.zip {α β γ : Type} (f : α → β → γ) (t : Seven α) (u : Seven β) : Seven γ :=
  ⟨f t.a u.a, f t.l u.l, f t.p u.p, f t.q u.q, f t.x u.x, f t.y u.y, f t.z u.z⟩

def Seven.total (t : Seven Nat) : Nat :=
  (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add t.a t.l) t.p) t.q) t.x) t.y) t.z)

structure Rows (α : Type) where
  t0 : α
  t1 : α
  t2 : α
  t3 : α
  t4 : α
  t5 : α
  t6 : α
  t7 : α
  t8 : α
  t9 : α
  t10 : α
  t11 : α
  t12 : α
  t13 : α
  t14 : α
  t15 : α

structure Jet where
  c : Nat
  d : Seven Nat

def Jet.plus (t u : Jet) : Jet := ⟨Nat.add t.c u.c, Seven.zip Nat.add t.d u.d⟩

def Jet.times (s : Nat) (t : Jet) : Jet := ⟨Nat.mul s t.c, Seven.map (Nat.mul s) t.d⟩

def bias := Nat.mul 64 den

def delta (x y : Nat) : Nat := Nat.add (Nat.sub x y) (Nat.sub y x)

def Jet.spread (g : Jet) : Nat := (Seven.map (delta bias) g.d).total

structure Blend where
  mass : Nat
  power : Nat
  jet : Jet

def Blend.part (a p : Nat) (g : Jet) : Blend :=
  let w := Nat.pow p (Nat.sub a 1)
  ⟨w, Nat.mul w p, g.times w⟩

def Blend.plus (t u : Blend) : Blend :=
  ⟨Nat.add t.mass u.mass, Nat.add t.power u.power, t.jet.plus u.jet⟩

/-- Expand the sixteen weighted entries directly to avoid intermediate
    Jet allocations in each branch of the finite cover. -/
def Blend.make (a : Nat) (p : Rows Nat) (g : Rows Jet) : Blend :=
  let w0 := Nat.pow p.t0 (Nat.sub a 1)
  let w1 := Nat.pow p.t1 (Nat.sub a 1)
  let w2 := Nat.pow p.t2 (Nat.sub a 1)
  let w3 := Nat.pow p.t3 (Nat.sub a 1)
  let w4 := Nat.mul 2 (Nat.pow p.t4 (Nat.sub a 1))
  let w5 := Nat.mul 2 (Nat.pow p.t5 (Nat.sub a 1))
  let w6 := Nat.mul 2 (Nat.pow p.t6 (Nat.sub a 1))
  let w7 := Nat.mul 2 (Nat.pow p.t7 (Nat.sub a 1))
  let w8 := Nat.mul 2 (Nat.pow p.t8 (Nat.sub a 1))
  let w9 := Nat.mul 2 (Nat.pow p.t9 (Nat.sub a 1))
  let w10 := Nat.mul 2 (Nat.pow p.t10 (Nat.sub a 1))
  let w11 := Nat.mul 2 (Nat.pow p.t11 (Nat.sub a 1))
  let w12 := Nat.mul 2 (Nat.pow p.t12 (Nat.sub a 1))
  let w13 := Nat.mul 2 (Nat.pow p.t13 (Nat.sub a 1))
  let w14 := Nat.mul 2 (Nat.pow p.t14 (Nat.sub a 1))
  let w15 := Nat.mul 2 (Nat.pow p.t15 (Nat.sub a 1))
  let mass := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) w10) w11) w12) w13) w14) w15)
  let power := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul w0 p.t0) (Nat.mul w1 p.t1)) (Nat.mul w2 p.t2)) (Nat.mul w3 p.t3)) (Nat.mul w4 p.t4)) (Nat.mul w5 p.t5)) (Nat.mul w6 p.t6)) (Nat.mul w7 p.t7)) (Nat.mul w8 p.t8)) (Nat.mul w9 p.t9)) (Nat.mul w10 p.t10)) (Nat.mul w11 p.t11)) (Nat.mul w12 p.t12)) (Nat.mul w13 p.t13)) (Nat.mul w14 p.t14)) (Nat.mul w15 p.t15))
  ⟨mass,power,⟨(Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul w0 g.t0.c) (Nat.mul w1 g.t1.c)) (Nat.mul w2 g.t2.c)) (Nat.mul w3 g.t3.c)) (Nat.mul w4 g.t4.c)) (Nat.mul w5 g.t5.c)) (Nat.mul w6 g.t6.c)) (Nat.mul w7 g.t7.c)) (Nat.mul w8 g.t8.c)) (Nat.mul w9 g.t9.c)) (Nat.mul w10 g.t10.c)) (Nat.mul w11 g.t11.c)) (Nat.mul w12 g.t12.c)) (Nat.mul w13 g.t13.c)) (Nat.mul w14 g.t14.c)) (Nat.mul w15 g.t15.c)),⟨(Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul w0 g.t0.d.a) (Nat.mul w1 g.t1.d.a)) (Nat.mul w2 g.t2.d.a)) (Nat.mul w3 g.t3.d.a)) (Nat.mul w4 g.t4.d.a)) (Nat.mul w5 g.t5.d.a)) (Nat.mul w6 g.t6.d.a)) (Nat.mul w7 g.t7.d.a)) (Nat.mul w8 g.t8.d.a)) (Nat.mul w9 g.t9.d.a)) (Nat.mul w10 g.t10.d.a)) (Nat.mul w11 g.t11.d.a)) (Nat.mul w12 g.t12.d.a)) (Nat.mul w13 g.t13.d.a)) (Nat.mul w14 g.t14.d.a)) (Nat.mul w15 g.t15.d.a)),
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul w0 g.t0.d.l) (Nat.mul w1 g.t1.d.l)) (Nat.mul w2 g.t2.d.l)) (Nat.mul w3 g.t3.d.l)) (Nat.mul w4 g.t4.d.l)) (Nat.mul w5 g.t5.d.l)) (Nat.mul w6 g.t6.d.l)) (Nat.mul w7 g.t7.d.l)) (Nat.mul w8 g.t8.d.l)) (Nat.mul w9 g.t9.d.l)) (Nat.mul w10 g.t10.d.l)) (Nat.mul w11 g.t11.d.l)) (Nat.mul w12 g.t12.d.l)) (Nat.mul w13 g.t13.d.l)) (Nat.mul w14 g.t14.d.l)) (Nat.mul w15 g.t15.d.l)),
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul w0 g.t0.d.p) (Nat.mul w1 g.t1.d.p)) (Nat.mul w2 g.t2.d.p)) (Nat.mul w3 g.t3.d.p)) (Nat.mul w4 g.t4.d.p)) (Nat.mul w5 g.t5.d.p)) (Nat.mul w6 g.t6.d.p)) (Nat.mul w7 g.t7.d.p)) (Nat.mul w8 g.t8.d.p)) (Nat.mul w9 g.t9.d.p)) (Nat.mul w10 g.t10.d.p)) (Nat.mul w11 g.t11.d.p)) (Nat.mul w12 g.t12.d.p)) (Nat.mul w13 g.t13.d.p)) (Nat.mul w14 g.t14.d.p)) (Nat.mul w15 g.t15.d.p)),
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul w0 g.t0.d.q) (Nat.mul w1 g.t1.d.q)) (Nat.mul w2 g.t2.d.q)) (Nat.mul w3 g.t3.d.q)) (Nat.mul w4 g.t4.d.q)) (Nat.mul w5 g.t5.d.q)) (Nat.mul w6 g.t6.d.q)) (Nat.mul w7 g.t7.d.q)) (Nat.mul w8 g.t8.d.q)) (Nat.mul w9 g.t9.d.q)) (Nat.mul w10 g.t10.d.q)) (Nat.mul w11 g.t11.d.q)) (Nat.mul w12 g.t12.d.q)) (Nat.mul w13 g.t13.d.q)) (Nat.mul w14 g.t14.d.q)) (Nat.mul w15 g.t15.d.q)),
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul w0 g.t0.d.x) (Nat.mul w1 g.t1.d.x)) (Nat.mul w2 g.t2.d.x)) (Nat.mul w3 g.t3.d.x)) (Nat.mul w4 g.t4.d.x)) (Nat.mul w5 g.t5.d.x)) (Nat.mul w6 g.t6.d.x)) (Nat.mul w7 g.t7.d.x)) (Nat.mul w8 g.t8.d.x)) (Nat.mul w9 g.t9.d.x)) (Nat.mul w10 g.t10.d.x)) (Nat.mul w11 g.t11.d.x)) (Nat.mul w12 g.t12.d.x)) (Nat.mul w13 g.t13.d.x)) (Nat.mul w14 g.t14.d.x)) (Nat.mul w15 g.t15.d.x)),
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul w0 g.t0.d.y) (Nat.mul w1 g.t1.d.y)) (Nat.mul w2 g.t2.d.y)) (Nat.mul w3 g.t3.d.y)) (Nat.mul w4 g.t4.d.y)) (Nat.mul w5 g.t5.d.y)) (Nat.mul w6 g.t6.d.y)) (Nat.mul w7 g.t7.d.y)) (Nat.mul w8 g.t8.d.y)) (Nat.mul w9 g.t9.d.y)) (Nat.mul w10 g.t10.d.y)) (Nat.mul w11 g.t11.d.y)) (Nat.mul w12 g.t12.d.y)) (Nat.mul w13 g.t13.d.y)) (Nat.mul w14 g.t14.d.y)) (Nat.mul w15 g.t15.d.y)),
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul w0 g.t0.d.z) (Nat.mul w1 g.t1.d.z)) (Nat.mul w2 g.t2.d.z)) (Nat.mul w3 g.t3.d.z)) (Nat.mul w4 g.t4.d.z)) (Nat.mul w5 g.t5.d.z)) (Nat.mul w6 g.t6.d.z)) (Nat.mul w7 g.t7.d.z)) (Nat.mul w8 g.t8.d.z)) (Nat.mul w9 g.t9.d.z)) (Nat.mul w10 g.t10.d.z)) (Nat.mul w11 g.t11.d.z)) (Nat.mul w12 g.t12.d.z)) (Nat.mul w13 g.t13.d.z)) (Nat.mul w14 g.t14.d.z)) (Nat.mul w15 g.t15.d.z))⟩⟩⟩

structure Clip where
  h : Jet
  lo : Nat
  hi : Nat
  i : Nat
  j : Nat

def Clip.mkRange (h : Jet) (i j : Nat) : Clip :=
  let s := h.spread
  ⟨h, Nat.sub h.c s, Nat.add h.c s, i, j⟩

def Clip.accept (c : Clip) : Bool :=
  Nat.ble c.h.spread c.h.c &&
  Nat.ble c.i 60 && Nat.ble c.j 69 && Nat.ble (height c.i) (height c.j) &&
  (Nat.beq c.j 69 || Nat.ble c.hi (Nat.add bias (height c.j)))

def rootScale : Nat := 1073741824

def Blend.root (t : Blend) (a r : Nat) : Bool :=
  Nat.ble 1 r &&
    Nat.ble (Nat.pow r a) (Nat.mul t.power (Nat.pow rootScale a))

/-- The unit factor at the left power is represented by m = n = 1.
    For the infinite endpoint use m = 0 and n = 1. -/
def ordinate (t : Blend) (r m n h y : Nat) : Nat :=
  Nat.add
    (Nat.mul (Nat.mul t.mass r) (Nat.sub (Nat.mul n (Nat.add bias h))
      (Nat.mul m (unscale h))))
    (Nat.mul (Nat.mul (Nat.mul t.power rootScale) m) y)

def gradientCost (d b L U g h : Nat) : Nat :=
  delta (Nat.add (Nat.add (Nat.mul d g) (Nat.mul L h)) (Nat.mul U bias))
        (Nat.add (Nat.add (Nat.mul d b) (Nat.mul U h)) (Nat.mul L bias))

def above (t : Blend) (h : Jet) (D A B L U : Nat) : Bool :=
  let factor := Nat.mul (Nat.sub B A) D
  let e := (Seven.zip (gradientCost factor (Nat.mul bias t.mass) L U)
    t.jet.d h.d).total
  Nat.ble (Nat.add (Nat.add (Nat.mul B L) (Nat.mul h.c U)) e)
    (Nat.add (Nat.add (Nat.mul factor t.jet.c) (Nat.mul h.c L)) (Nat.mul A U))

def project (t : Blend) (c : Clip) (r m n data : Nat) : Bool :=
  let l := height c.i
  let u := height c.j
  let L := ordinate t r m n l (pick data c.i)
  let U := ordinate t r m n u (pick data c.j)
  let D := Nat.mul n r
  let a := Nat.add bias l
  let b := Nat.add bias u
  if Nat.beq l u then above t c.h D 0 1 L L
  else if Nat.ble L U then above t c.h D (min a c.lo) b L U
  else above t c.h D a (max b c.hi) L U

def testBand (w : Band) (p : Rows Nat) (r : Nat) (g : Rows Jet) (c : Clip) : Bool :=
  let t := Blend.make w.a p g
  t.root w.a r && project t c r 1 1 w.first &&
    (Nat.beq w.a w.b ||
      if Nat.beq w.b 0 then project t c r 0 1 0 else project t c r w.a w.b w.last)

end Sphere.Proofs.M729Work
