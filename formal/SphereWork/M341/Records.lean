import SphereWork.M341.Decode

/-!
Interpret each record fieldwise. The transfer rules make it possible
to compare the computations one successful contraction at a time.
-/
namespace Sphere.Work.M341.Far.Fast

@[simp] lemma z2 : (2 : Z).val = 2 := rfl
@[simp] lemma z3 : (3 : Z).val = 3 := rfl
@[simp] lemma z4 : (4 : Z).val = 4 := rfl
@[simp] lemma z8 : (8 : Z).val = 8 := rfl
@[simp] lemma z128 : (128 : Z).val = 128 := rfl
@[simp] lemma z256 : (256 : Z).val = 256 := rfl

def toLay (v : Lay) : Cert.Lay :=
  ⟨toI v.g, toI v.f, toI v.b, toI v.c, toI v.a, toI v.U,
      toI v.V, toI v.W, toI v.L, toI v.Aiso, toI v.Qz, toI v.R00,
      toI v.R01, toI v.R02, toI v.R11, toI v.R12, toI v.R22, toI v.q0,
      toI v.q1, toI v.q2, toI v.rv0, toI v.rv1, toI v.rv2, toI v.p0,
      toI v.p1, toI v.p2, toI v.T, toI v.D, toI v.P, toI v.R2,
      toI v.A0, toI v.A1, toI v.A2⟩

@[simp] lemma toLay_mk
    (g f b c a U V W L Aiso Qz R00 R01 R02 R11 R12 R22
      q0 q1 q2 rv0 rv1 rv2 p0 p1 p2 T D P R2 A0 A1 A2 : I) :
    toLay ⟨g, f, b, c, a, U,
      V, W, L, Aiso, Qz, R00,
      R01, R02, R11, R12, R22, q0,
      q1, q2, rv0, rv1, rv2, p0,
      p1, p2, T, D, P, R2,
      A0, A1, A2⟩ =
      ⟨toI g, toI f, toI b, toI c, toI a, toI U,
      toI V, toI W, toI L, toI Aiso, toI Qz, toI R00,
      toI R01, toI R02, toI R11, toI R12, toI R22, toI q0,
      toI q1, toI q2, toI rv0, toI rv1, toI rv2, toI p0,
      toI p1, toI p2, toI T, toI D, toI P, toI R2,
      toI A0, toI A1, toI A2⟩ := rfl

@[simp] lemma toLay_g (v : Lay) : toI v.g = (toLay v).g := rfl
@[simp] lemma toLay_f (v : Lay) : toI v.f = (toLay v).f := rfl
@[simp] lemma toLay_b (v : Lay) : toI v.b = (toLay v).b := rfl
@[simp] lemma toLay_c (v : Lay) : toI v.c = (toLay v).c := rfl
@[simp] lemma toLay_a (v : Lay) : toI v.a = (toLay v).a := rfl
@[simp] lemma toLay_U (v : Lay) : toI v.U = (toLay v).U := rfl
@[simp] lemma toLay_V (v : Lay) : toI v.V = (toLay v).V := rfl
@[simp] lemma toLay_W (v : Lay) : toI v.W = (toLay v).W := rfl
@[simp] lemma toLay_L (v : Lay) : toI v.L = (toLay v).L := rfl
@[simp] lemma toLay_Aiso (v : Lay) : toI v.Aiso = (toLay v).Aiso := rfl
@[simp] lemma toLay_Qz (v : Lay) : toI v.Qz = (toLay v).Qz := rfl
@[simp] lemma toLay_R00 (v : Lay) : toI v.R00 = (toLay v).R00 := rfl
@[simp] lemma toLay_R01 (v : Lay) : toI v.R01 = (toLay v).R01 := rfl
@[simp] lemma toLay_R02 (v : Lay) : toI v.R02 = (toLay v).R02 := rfl
@[simp] lemma toLay_R11 (v : Lay) : toI v.R11 = (toLay v).R11 := rfl
@[simp] lemma toLay_R12 (v : Lay) : toI v.R12 = (toLay v).R12 := rfl
@[simp] lemma toLay_R22 (v : Lay) : toI v.R22 = (toLay v).R22 := rfl
@[simp] lemma toLay_q0 (v : Lay) : toI v.q0 = (toLay v).q0 := rfl
@[simp] lemma toLay_q1 (v : Lay) : toI v.q1 = (toLay v).q1 := rfl
@[simp] lemma toLay_q2 (v : Lay) : toI v.q2 = (toLay v).q2 := rfl
@[simp] lemma toLay_rv0 (v : Lay) : toI v.rv0 = (toLay v).rv0 := rfl
@[simp] lemma toLay_rv1 (v : Lay) : toI v.rv1 = (toLay v).rv1 := rfl
@[simp] lemma toLay_rv2 (v : Lay) : toI v.rv2 = (toLay v).rv2 := rfl
@[simp] lemma toLay_p0 (v : Lay) : toI v.p0 = (toLay v).p0 := rfl
@[simp] lemma toLay_p1 (v : Lay) : toI v.p1 = (toLay v).p1 := rfl
@[simp] lemma toLay_p2 (v : Lay) : toI v.p2 = (toLay v).p2 := rfl
@[simp] lemma toLay_T (v : Lay) : toI v.T = (toLay v).T := rfl
@[simp] lemma toLay_D (v : Lay) : toI v.D = (toLay v).D := rfl
@[simp] lemma toLay_P (v : Lay) : toI v.P = (toLay v).P := rfl
@[simp] lemma toLay_R2 (v : Lay) : toI v.R2 = (toLay v).R2 := rfl
@[simp] lemma toLay_A0 (v : Lay) : toI v.A0 = (toLay v).A0 := rfl
@[simp] lemma toLay_A1 (v : Lay) : toI v.A1 = (toLay v).A1 := rfl
@[simp] lemma toLay_A2 (v : Lay) : toI v.A2 = (toLay v).A2 := rfl

def toBox (v : Box) : Cert.Box :=
  ⟨toI v.d, toLay v.x, toLay v.y⟩

@[simp] lemma toBox_mk (d : I) (x : Lay) (y : Lay) :
    toBox ⟨d, x, y⟩ =
      ⟨toI d, toLay x, toLay y⟩ := rfl

@[simp] lemma toBox_d (v : Box) : toI v.d = (toBox v).d := rfl
@[simp] lemma toBox_x (v : Box) : toLay v.x = (toBox v).x := rfl
@[simp] lemma toBox_y (v : Box) : toLay v.y = (toBox v).y := rfl

def toBasis (v : Basis) : Cert.Basis :=
  ⟨toI v.X0, toI v.X1, toI v.X2, toI v.Y0, toI v.Y1, toI v.Y2, toI v.mx, toI v.my, toI v.px, toI v.py⟩

@[simp] lemma toBasis_mk (X0 X1 X2 Y0 Y1 Y2 mx my px py : I) :
    toBasis ⟨X0, X1, X2, Y0, Y1, Y2, mx, my, px, py⟩ =
      ⟨toI X0, toI X1, toI X2, toI Y0, toI Y1, toI Y2, toI mx, toI my, toI px, toI py⟩ := rfl

@[simp] lemma toBasis_X0 (v : Basis) : toI v.X0 = (toBasis v).X0 := rfl
@[simp] lemma toBasis_X1 (v : Basis) : toI v.X1 = (toBasis v).X1 := rfl
@[simp] lemma toBasis_X2 (v : Basis) : toI v.X2 = (toBasis v).X2 := rfl
@[simp] lemma toBasis_Y0 (v : Basis) : toI v.Y0 = (toBasis v).Y0 := rfl
@[simp] lemma toBasis_Y1 (v : Basis) : toI v.Y1 = (toBasis v).Y1 := rfl
@[simp] lemma toBasis_Y2 (v : Basis) : toI v.Y2 = (toBasis v).Y2 := rfl
@[simp] lemma toBasis_mx (v : Basis) : toI v.mx = (toBasis v).mx := rfl
@[simp] lemma toBasis_my (v : Basis) : toI v.my = (toBasis v).my := rfl
@[simp] lemma toBasis_px (v : Basis) : toI v.px = (toBasis v).px := rfl
@[simp] lemma toBasis_py (v : Basis) : toI v.py = (toBasis v).py := rfl

def toPair (p : I × I) : Cert.I × Cert.I := (toI p.1, toI p.2)

def toTriple (p : I × I × Lay) : Cert.I × Cert.I × Cert.Lay :=
  (toI p.1, toI p.2.1, toLay p.2.2)

@[simp] lemma toPair_mk (x y : I) : toPair (x, y) = (toI x, toI y) := rfl
@[simp] lemma toTriple_mk (x y : I) (z : Lay) :
    toTriple (x, y, z) = (toI x, toI y, toLay z) := rfl

lemma transferBind {α α' β β' : Type} (da : α → α') {db : β → β'}
    {x : Option α} {y : Option α'} {f : α → Option β} {g : α' → Option β'}
    (hx : Option.map da x = y) (hf : ∀ a, Option.map db (f a) = g (da a)) :
    Option.map db (x >>= f) = (y >>= g) := by
  subst y
  cases x with
  | none => rfl
  | some a => exact hf a

lemma transferIf {α β : Type} {da : α → β} {p q : Prop} [Decidable p] [Decidable q]
    {x y : Option α} {x' y' : Option β} (hp : p ↔ q)
    (hx : Option.map da x = x') (hy : Option.map da y = y') :
    Option.map da (if p then x else y) = (if q then x' else y') := by
  by_cases h : p
  · simpa only [ite_eq_left h, ite_eq_left (hp.mp h)] using hx
  · simpa only [ite_eq_right h, ite_eq_right (mt hp.mpr h)] using hy

@[simp] lemma toI_if (p : Prop) [Decidable p] (x y : I) :
    toI (if p then x else y) = if p then toI x else toI y := by
  split <;> rfl

end Sphere.Work.M341.Far.Fast
