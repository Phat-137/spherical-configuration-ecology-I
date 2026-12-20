import SphereWork.M733.ExactG
import SphereWork.M733.Leaf
namespace Sphere.M733Proof.Mid
open Sphere.Tasks

def Input.VCert (a : Input) (s4 s5 s6 : ℤ) : Prop :=
  ∀ (p : Pose) (t : ℝ) (x : Coord), (t=1 ∨ t= -1) → (∀ i, |x i| ≤ 1) → a.Fits x p t → a.z.Fits x (t*(p.b*p.d+p.m*p.k)) →
    0 ≤ (s4 : ℝ) * (t*p.h) → 0 ≤ (s5 : ℝ) * (t*p.k) →
    0 ≤ (s6 : ℝ) * (t*(p.b*p.d+p.m*p.k)) →
    Narrow p → Configuration p.cloud → 0 ≤ p.h → 0.280 < maxDot p.cloud →
    Sectors p.h p.k p.d (Pass p)

namespace Forest
abbrev Region := Fin 7 → ℚ × ℚ
noncomputable def box (r : Region) : Box := fun j => ((r j).1,(r j).2)
def Valid (r : Region) := Covers (box r) Target
def left (r : Region) (i : Fin 7) (t : ℚ) : Region := Function.update r i ((r i).1,t)
def right (r : Region) (i : Fin 7) (t : ℚ) : Region := Function.update r i (t,(r i).2)

variable {r : Region}

lemma align {d : Region} (h : Valid d) (ok : ∀ j, r j = d j) : Valid r := by
  rw [funext ok]; exact h

lemma split (i : Fin 7) (t : ℚ) (l : Valid (left r i t)) (h : Valid (right r i t)) :
    Valid r := by
  apply join (P := Target) (b := box r) (i := i) (t := (t : ℝ))
  · rw [show lower (box r) i t = box (left r i t) by
      funext j; by_cases e : j = i <;> simp [lower,box,left,e]]
    exact l
  · rw [show upper (box r) i t = box (right r i t) by
      funext j; by_cases e : j = i <;> simp [upper,box,right,e]]
    exact h

lemma reflect (i : Fin 7) (h : Valid (right r i 0))
    (ok : 4 ≤ i.val ∧ ∀ j : Fin 7, 4 ≤ j.val → (r j).1 = -(r j).2) :
    Valid r := by
  apply fold (P := Target) (b := box r) ok.1
  · intro j hj
    simp only [box,ok.2 j hj,Rat.cast_neg]
  · rw [show upper (box r) i 0 = box (right r i 0) by
      funext j; by_cases e : j = i <;> simp [upper,box,right,e]]
    exact h

def spans (o : Window) (r : Region) : Bool :=
  decide (∀ i, o.mid i-o.rad i ≤ (r i).1 ∧ (r i).2 ≤ o.mid i+o.rad i)

lemma covered {o : Window} (ok : spans o r = true) : o.spans (box r) := by
  intro i
  dsimp only [box]
  exact_mod_cast (of_decide_eq_true ok) i

def signed (s : ℤ) (b : ℚ × ℚ) := decide (0 ≤ (s:ℚ)*b.1 ∧ 0 ≤ (s:ℚ)*b.2)

lemma orient {p : Pose} {t : ℝ} (h : inside (box r) p t) (i : Fin 7)
    {s : ℤ} (ok : signed s (r i) = true) : 0 ≤ (s:ℝ)*coords p t i := by
  obtain ⟨a,b⟩ := of_decide_eq_true ok
  rcases le_total 0 (s:ℝ) with e|e
  · exact le_trans (by exact_mod_cast a : 0 ≤ (s:ℝ)*((r i).1:ℝ))
      (mul_le_mul_of_nonneg_left (h i).1 e)
  · exact le_trans (by exact_mod_cast b : 0 ≤ (s:ℝ)*((r i).2:ℝ))
      (mul_le_mul_of_nonpos_left (h i).2 e)

lemma useV {a : Input} {s4 s5 s6 : ℤ} (cert : a.VCert s4 s5 s6)
    (ok : (spans a.o r && a.ok && signed s4 (r 4) && signed s5 (r 5) &&
      signed s6 (r 6)) = true) : Valid r := by
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨cover,v⟩,h⟩,k⟩,d⟩ := ok
  intro p t ht hi
  obtain ⟨x,hx,hc⟩ := Window.params (covered cover) hi
  exact cert p t x ht hx (a.sound ht hx hc v) (hc 6) (orient hi 4 h) (orient hi 5 k) (orient hi 6 d)

lemma useG (a : Input) (code : ℕ) (ok : (spans a.o r && (a.ok && a.exactG code)) = true) :
    Valid r := by
  obtain ⟨c,v⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨valid,h⟩ := Bool.and_eq_true_iff.mp v
  intro p t ht hi
  obtain ⟨x,hx,hc⟩ := Window.params (covered c) hi
  exact Input.exactG_sound hx ht (a.sound ht hx hc valid) h

def r0 : Region := ![(506/1000,538/1000),(-22/1000,22/1000),(-25/1000,25/1000),(-5/1000,5/1000),(-10/1000,10/1000),(-17/1000,17/1000),(-4/1000,4/1000)]
lemma eq0 : box r0 = first := by
  funext i
  fin_cases i <;> norm_num [box,r0,first,root]
def r1 : Region := ![(500/1000,564/1000),(-80/1000,80/1000),(-16/1000,16/1000),(-10/1000,10/1000),(-20/1000,20/1000),(-30/1000,30/1000),(-8/1000,8/1000)]
lemma eq1 : box r1 = second := by
  funext i
  fin_cases i <;> norm_num [box,r1,second,root]

theorem complete (l : Valid r0) (h : Valid r1) : M202 → M401 → M201 → M733 := by
  apply finish
  · rw [← eq0]; exact l
  · rw [← eq1]; exact h

#print axioms complete
#print axioms useG
#print axioms useV
end Forest
end Sphere.M733Proof.Mid
