import SphereWork.M733.Affine

noncomputable section
namespace Sphere.M733Proof
open Sphere.Tasks
abbrev Vec3 := Fin 3 → ℝ
def avg (a b : Vec3) : Vec3 := fun i => (a i+b i)/2

def Sector (y a b c : Vec3) (P : Prop) : Prop :=
  ∀ p q r : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r → 0 < p+q+r →
    (∀ i, y i = p*a i+q*b i+r*c i) → P

variable {y a b c : Vec3} {P : Prop}

theorem rotate (h : Sector y b c a P) : Sector y a b c P := by
  intro p q r hp hq hr ht he
  apply h q r p hq hr hp (by linarith)
  intro i
  linarith [he i]

theorem bisect (l : Sector y (avg a b) a c P) (s : Sector y (avg a b) b c P) :
    Sector y a b c P := by
  intro p q r hp hq hr ht he
  rcases le_total q p with h|h
  · apply l (2*q) (p-q) r (by positivity) (by linarith) hr (by linarith)
    intro i
    rw [he,avg]
    ring
  · apply s (2*p) (q-p) r (by positivity) (by linarith) hr (by linarith)
    intro i
    rw [he,avg]
    ring

def Sectors (h k d : ℝ) (P : Prop) : Prop :=
  ∀ j l : ℝ, (j = 1 ∨ j = -1) → (l = 1 ∨ l = -1) →
    Sector ![h,k,d] ![1,0,0] ![0,j,0] ![0,0,l] P

private lemma oriented (x : ℝ) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ x = |x| * s := by
  rcases le_total 0 x with h|h
  · exact ⟨1,Or.inl rfl,by rw [abs_of_nonneg h,mul_one]⟩
  · exact ⟨-1,Or.inr rfl,by rw [abs_of_nonpos h]; ring⟩

theorem sectors_sound {h k d : ℝ} (hh : 0 ≤ h) (hne : ¬ (h = 0 ∧ k = 0 ∧ d = 0))
    (ok : Sectors h k d P) : P := by
  obtain ⟨j,hj,ej⟩ := oriented k
  obtain ⟨l,hl,el⟩ := oriented d
  have t : 0 < h+|k|+|d| := by
    by_contra! hn
    exact hne ⟨by linarith [abs_nonneg k,abs_nonneg d],
      abs_eq_zero.mp (by linarith [abs_nonneg k,abs_nonneg d]),
      abs_eq_zero.mp (by linarith [abs_nonneg k,abs_nonneg d])⟩
  apply ok j l hj hl h |k| |d| hh (abs_nonneg _) (abs_nonneg _) t
  intro i
  fin_cases i <;> simp [ej.symm,el.symm]

/-- The three diagonal and three cross bounds apply to the same tangent
velocity for every positive degree. -/
structure Six where
  α : ℝ
  β : ℝ
  γ : ℝ
  aa : ℝ
  bb : ℝ
  cc : ℝ
  ab : ℝ
  bc : ℝ
  ca : ℝ
  ha : α*α < aa
  hb : β*β < bb
  hc : γ*γ < cc
  hab : -(α*β)/2 < ab
  hbc : -(β*γ)/2 < bc
  hca : -(γ*α)/2 < ca

def Six.bound (s : Six) (p q r : ℝ) :=
  p^2*s.aa+q^2*s.bb+r^2*s.cc+2*(p*q*s.ab+q*r*s.bc+r*p*s.ca)

theorem retained {X : Points 8}
    (w : ∀ p q r : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r → 0 < p+q+r →
      (∀ i, y i = p*a i+q*b i+r*c i) →
      ∃ v : Points 8, Tangent X v ∧
        (∀ i j, reflection mirrorNormal (X i) = X j → reflection mirrorNormal (v i) = v j) ∧
        0 ≤ edgePowerD X v 0 ∧
        ∀ n : ℕ, ∃ s : Six, s.bound p q r ≤ edgePowerD X v (n+1)) :
    Sector y a b c (Ascent X) := by
  intro p q r hp hq hr ht he
  obtain ⟨v,hv,hm,h0,hn⟩ := w p q r hp hq hr ht he
  have pos (n : ℕ) : 0 < edgePowerD X v (n+1) := by
    obtain ⟨s,hs⟩ := hn n
    exact lt_of_lt_of_le (triangle_pos hp hq hr ht s.ha s.hb s.hc s.hab s.hbc s.hca) hs
  refine ⟨v,hv,hm,?_,1,pos 0⟩
  rintro (_|n)
  · exact h0
  · exact (pos n).le

theorem from_sectors (boxes : ∀ c a b m h k d : ℝ,
    Configuration (twoFixed c a b m h k d) → twoNarrow c a b m h k d →
    0.280 < maxDot (twoFixed c a b m h k d) → twoMid c a b m h k d →
    Sectors h k d (Ascent (twoFixed c a b m h k d))) : M202 → M401 → M201 → M733 := by
  apply assemble
  intro c a b m h k d hc hn hx hm he
  exact sectors_sound hn.2.2.2.1 he (boxes c a b m h k d hc hn hx hm)

end Sphere.M733Proof
