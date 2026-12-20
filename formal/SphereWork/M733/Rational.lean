import SphereWork.M733.Jet

namespace Sphere.M733Proof.Mid
structure QJet where
  c : ℚ
  g : Fin 7 → ℚ
  r : ℚ

namespace QJet
def size (f : Fin 7 → ℚ) : ℚ :=
  |f 0| + |f 1| + |f 2| + |f 3| + |f 4| + |f 5| + |f 6|
def width (a : QJet) := a.r + size a.g
def lo (a : QJet) := a.c-a.width
def hi (a : QJet) := a.c+a.width
def add (a b : QJet) : QJet := ⟨a.c+b.c,fun i => a.g i+b.g i,a.r+b.r⟩
def scale (k : ℚ) (a : QJet) : QJet := ⟨k*a.c,fun i => k*a.g i,|k| *a.r⟩
def mul (a b : QJet) : QJet :=
  ⟨a.c*b.c,fun i => a.c*b.g i+b.c*a.g i,
    a.width*b.width+|a.c| *b.r+|b.c| *a.r⟩
def slope (a : QJet) (c k r : ℚ) : QJet := ⟨c,fun i => k*a.g i,|k| *a.r+r⟩
def inv (a : QJet) :=
  a.slope (1/a.c) (-(1/a.c)^2) ((1/a.c)^2*a.width^2/a.lo)
def encloses (b a : QJet) : Bool :=
  decide (a.r+|a.c-b.c|+size (fun i => a.g i-b.g i) ≤ b.r)

noncomputable def real (a : QJet) : Jet := ⟨a.c,fun i => a.g i,a.r⟩
def Fits (a : QJet) (x : Coord) (v : ℝ) := a.real.I x v
variable {a b : QJet} {x : Coord} {v w : ℝ}

lemma size_eq (f : Fin 7 → ℚ) : (size f : ℝ) = ∑ i, |(f i : ℝ)| := by
  simp [size,Fin.sum_univ_succ,add_assoc]
lemma width_eq (a : QJet) : (a.width : ℝ) = a.real.width := by
  simp [width,size_eq,Jet.width,real]
lemma Fits.lo_le (h : a.Fits x v) (hx : ∀ i, |x i| ≤ 1) : (a.lo:ℝ) ≤ v := by
  rw [lo,Rat.cast_sub,width_eq]
  have e := (abs_le.mp (Jet.I.width_le h hx)).1
  change a.real.c-a.real.width ≤ v
  linarith

lemma Fits.add (h : a.Fits x v) (k : b.Fits x w) : (a.add b).Fits x (v+w) := by
  have e : (a.add b).real = a.real.add b.real := by simp [QJet.add,real,Jet.add]
  rw [Fits,e];exact Jet.I.add h k
lemma Fits.scale (h : a.Fits x v) (k : ℚ) : (a.scale k).Fits x (k*v) := by
  have e : (a.scale k).real = a.real.scale k := by simp [QJet.scale,real,Jet.scale]
  rw [Fits,e];exact Jet.I.scale h k
lemma Fits.mul (h : a.Fits x v) (k : b.Fits x w) (hx : ∀ i, |x i| ≤ 1) :
    (a.mul b).Fits x (v*w) := by
  have e : (a.mul b).real = a.real.mul b.real := by
    simp [QJet.mul,Jet.mul,width_eq,real]
  rw [Fits,e];exact Jet.I.mul h k hx

lemma Fits.round (h : a.Fits x v) (hx : ∀ i, |x i| ≤ 1)
    (ok : b.encloses a = true) : b.Fits x v := by
  apply Jet.I.round h hx
  have e := of_decide_eq_true ok
  have k := Rat.cast_le (K := ℝ) |>.mpr e
  simpa [real,size_eq] using k

lemma Fits.inv (h : a.Fits x v) (hx : ∀ i, |x i| ≤ 1) (hl : 0 < a.lo)
    (hc : 0 < a.c) : a.inv.Fits x (1/v) := by
  have e : a.inv.real = a.real.slope (1/a.real.c) (-(1/a.real.c)^2)
      ((1/a.real.c)^2*a.real.width^2/(a.lo:ℝ)) := by
    simp [QJet.inv,slope,Jet.slope,width_eq,real]
  rw [Fits,e]
  exact Jet.I.inv h hx (by exact_mod_cast hl) (h.lo_le hx) (by change 0 < (a.c:ℝ);exact_mod_cast hc)

end QJet
end Sphere.M733Proof.Mid
