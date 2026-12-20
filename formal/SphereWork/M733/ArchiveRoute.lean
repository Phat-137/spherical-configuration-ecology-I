import SphereWork.M733.ArchiveCap
import SphereWork.M733.Faces
namespace Sphere.M733Proof.Mid.Archive

def QTriple.negate (a : QTriple) : QTriple := ⟨-a.x,-a.y,-a.z⟩
def Sample.flip (z : Sample) : Sample := { z with a := z.a.negate, b := z.b.negate }
theorem Bound.flip {t : Table} {z : Sample} (h : Bound t z) : Bound t z.flip := by
  intro i x q w hi hx hw hm
  have p := h hi hx hw hm
  simpa only [Sample.flip,QTriple.negate,QTriple.real,Row.atPair,Rat.cast_neg,neg_mul_neg] using p

abbrev CutOK := ℕ → ℕ → Grid → Grid → Grid → Bool

def QTriple.atGrid (a : QTriple) (v : Grid) :=
  decide (a.x = (v 0:ℚ)/16384 ∧ a.y = (v 1:ℚ)/16384 ∧ a.z = (v 2:ℚ)/16384)

lemma QTriple.atGrid_ok {a : QTriple} {v : Grid} (h : a.atGrid v = true) :
    a.real.vec = vertex v := by
  obtain ⟨hx,hy,hz⟩ := of_decide_eq_true h
  funext i
  fin_cases i <;> simp [real,Triple.vec,vertex,hx,hy,hz]

def midpoint (a b d : Grid) := decide (∀ i, 2*d i = a i + b i)
theorem midpoint_ok {a b d : Grid} (h : midpoint a b d = true) :
    vertex d = avg (vertex a) (vertex b) := by
  funext i
  have e : (2:ℝ)*(d i:ℝ) = (a i:ℝ)+(b i:ℝ) := by exact_mod_cast (of_decide_eq_true h) i
  simp only [vertex,avg]
  linarith only [e]

inductive Route (t : Table) (ok : CutOK) : Grid → Grid → Grid → Prop where
  | keep {a b d : Grid} {c : Cell} (h : c.Proved t)
      (matchGrid : (c.a.atGrid a && c.b.atGrid b && c.u.atGrid d) = true) : Route t ok a b d
  | drop {a b d : Grid} (ip im : ℕ) (h : ok ip im a b d = true) : Route t ok a b d
  | branch {a b d : Grid} (e : Grid) (h : midpoint a b e = true)
      (l : Route t ok e a d) (r : Route t ok e b d) : Route t ok a b d
  | turn {a b d : Grid} (sub : Route t ok b d a) : Route t ok a b d

variable {t : Table} {ok : CutOK} {a b d : Grid} {y : Vec3} {P : Prop}

def Kept (t : Table) (y : Vec3) (P : Prop) :=
  ∀ c : Cell, c.Proved t → Sector y c.a.real.vec c.b.real.vec c.u.real.vec P
def Dropped (ok : CutOK) (y : Vec3) (P : Prop) :=
  ∀ ip im a b d, ok ip im a b d = true → Sector y (vertex a) (vertex b) (vertex d) P

theorem Route.sector (r : Route t ok a b d) (keep : Kept t y P) (drop : Dropped ok y P) :
    Sector y (vertex a) (vertex b) (vertex d) P := by
  induction r with
  | keep hc hm =>
    obtain ⟨hab,hd⟩ := Bool.and_eq_true_iff.mp hm
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hab
    rw [← QTriple.atGrid_ok ha,← QTriple.atGrid_ok hb,← QTriple.atGrid_ok hd]
    exact keep _ hc
  | drop i j h => exact drop i j _ _ _ h
  | branch e h _ _ l r =>
    rw [midpoint_ok h] at l r
    exact bisect l r
  | turn _ ih => exact Sphere.M733Proof.rotate ih

def ax : Grid := ![16384,0,0]
def bySign (j : ℤ) : Grid := ![0,j*16384,0]
def dzSign (l : ℤ) : Grid := ![0,0,l*16384]

structure Quad (t : Table) (ok : CutOK) : Prop where
  pm : Route t ok ax (bySign 1) (dzSign (-1))
  pp : Route t ok ax (bySign 1) (dzSign 1)
  mm : Route t ok ax (bySign (-1)) (dzSign (-1))
  mp : Route t ok ax (bySign (-1)) (dzSign 1)

private lemma axis (j l : ℤ) :
    vertex ax = ![1,0,0] ∧ vertex (bySign j) = ![0,(j:ℝ),0] ∧ vertex (dzSign l) = ![0,0,(l:ℝ)] := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> fin_cases i <;> norm_num [vertex,ax,bySign,dzSign] <;> ring

theorem Quad.sectors {h k d : ℝ} (r : Quad t ok) (keep : Kept t ![h,k,d] P)
    (drop : Dropped ok ![h,k,d] P) : Sectors h k d P := by
  have aux (j l : ℤ) (a : Route t ok ax (bySign j) (dzSign l)) :
      Sector ![h,k,d] ![1,0,0] ![0,(j:ℝ),0] ![0,0,(l:ℝ)] P := by
    obtain ⟨e,f,g⟩ := axis j l
    rw [← e,← f,← g]
    exact a.sector keep drop
  rintro j l (rfl|rfl) (rfl|rfl)
  · simpa using aux _ _ r.pp
  · simpa using aux _ _ r.pm
  · simpa using aux _ _ r.mp
  · simpa using aux _ _ r.mm
end Sphere.M733Proof.Mid.Archive
