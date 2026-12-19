import SphereWork.M733.Assemble
import Mathlib.Tactic.FinCases

noncomputable section
namespace Sphere.M733Proof.Mid
open Sphere.Tasks
abbrev Coord := Fin 7 → ℝ
abbrev Box := Fin 7 → ℝ × ℝ
def coords (p : Pose) (s : ℝ) : Coord :=
  ![p.b,(p.c-p.a)/2,(p.c+p.a)/2-p.b,p.m-Real.sqrt ((1-p.b^2)/2),
    s*p.h,s*p.k,s*(p.b*p.d+p.m*p.k)]

def root (lo hi x y z h k w : ℝ) : Box :=
  ![(lo,hi),(-x,x),(-y,y),(-z,z),(-h,h),(-k,k),(-w,w)]
def first := root 0.506 0.538 0.022 0.025 0.005 0.010 0.017 0.004
def second := root 0.500 0.564 0.080 0.016 0.010 0.020 0.030 0.008

def inside (b : Box) (p : Pose) (s : ℝ) : Prop :=
  ∀ i, (b i).1 ≤ coords p s i ∧ coords p s i ≤ (b i).2

lemma roots (p : Pose) : inside first p 1 ∨ inside second p 1 := by
  have h := p.mid
  unfold twoMid at h
  dsimp only at h
  rcases h with h|h
  · left
    rcases h with ⟨hb,hx,hy,hz,hh,hk,_,hw⟩
    intro i
    fin_cases i
    · exact ⟨hb.1,hb.2⟩
    · exact abs_le.mp hx
    · exact abs_le.mp hy
    · exact abs_le.mp hz
    · simpa [coords,first,second,root,abs_le] using hh
    · simpa [coords,first,second,root,abs_le] using hk
    · simpa [coords,first,second,root,abs_le] using hw
  · right
    rcases h with ⟨hb,hx,hy,hz,hh,hk,_,hw⟩
    intro i
    fin_cases i
    · exact ⟨hb.1,hb.2⟩
    · exact abs_le.mp hx
    · exact abs_le.mp hy
    · exact abs_le.mp hz
    · simpa [coords,first,second,root,abs_le] using hh
    · simpa [coords,first,second,root,abs_le] using hk
    · simpa [coords,first,second,root,abs_le] using hw

def lower (b : Box) (i : Fin 7) (t : ℝ) := Function.update b i ((b i).1,t)
def upper (b : Box) (i : Fin 7) (t : ℝ) := Function.update b i (t,(b i).2)
def Covers (b : Box) (P : Pose → Prop) : Prop :=
  ∀ p s, (s = 1 ∨ s = -1) → inside b p s → P p

variable {b : Box} {P : Pose → Prop} {i : Fin 7} {t : ℝ}
lemma join (l : Covers (lower b i t) P) (r : Covers (upper b i t) P) : Covers b P := by
  intro p s hs h
  rcases le_total (coords p s i) t with ht|ht
  · apply l p s hs
    intro j
    by_cases e : j = i
    · subst j; simpa [lower] using And.intro (h i).1 ht
    · simpa [lower,e] using h j
  · apply r p s hs
    intro j
    by_cases e : j = i
    · subst j; simpa [upper] using And.intro ht (h i).2
    · simpa [upper,e] using h j

lemma fold (hi : 4 ≤ i.val) (symm : ∀ j : Fin 7, 4 ≤ j.val → (b j).1 = -(b j).2)
    (r : Covers (upper b i 0) P) : Covers b P := by
  intro p s hs h
  have rev (j : Fin 7) (hj : 4 ≤ j.val) : coords p (-s) j = -coords p s j := by
    fin_cases j <;> norm_num at hj <;> simp [coords]
  have take (v : ℝ) (hv : v = 1 ∨ v = -1) (e : inside b p v)
      (z : 0 ≤ coords p v i) : P p := by
    apply r p v hv
    intro j
    by_cases he : j = i
    · subst j; simpa [upper] using And.intro z (e i).2
    · simpa [upper,he] using e j
  rcases le_total 0 (coords p s i) with hz|hz
  · exact take s hs h hz
  apply take (-s) (by rcases hs with rfl|rfl <;> simp) _ (by rw [rev i hi]; linarith)
  intro j
  by_cases hj : 4 ≤ j.val
  · rw [rev j hj]
    constructor <;> linarith only [symm j hj,(h j).1,(h j).2]
  · have e : coords p (-s) j = coords p s j := by
      fin_cases j <;> norm_num at hj <;> simp [coords]
    rw [e];exact h j

def Goal (p : Pose) : Prop :=
  Configuration p.cloud → 0 ≤ p.h → 0.280 < maxDot p.cloud → Sectors p.h p.k p.d (Pass p)
theorem from_boxes (a : Covers first Goal) (b : Covers second Goal) : M202 → M401 → M201 → M733 := by
  apply close
  intro p
  rcases roots p with e|e
  · exact a p 1 (Or.inl rfl) e
  · exact b p 1 (Or.inl rfl) e
#print axioms from_boxes
end Sphere.M733Proof.Mid
