import SphereWork.M712.PairTurn
import SphereWork.M712.Low
import SphereWork.M712.Angles
import SphereWork.M712.FixedCompare

noncomputable section
namespace Sphere.M712Bridge
open Sphere.Tasks
open scoped RealInnerProductSpace

abbrev scale : ℝ := 1000000 / 1270702

def ref (j : ℕ) := unit * (scale ^ j * shiftSum reference7 j)

def EndpointComparison (j n : ℕ) (s c : ℤ) : Prop :=
  (∃ u, Sphere.Numerics.tail s c (n+1 : ℕ) u = true ∧ ref j ≤ u) ∨
  (∃ k u v : ℤ, Sphere.Numerics.chord s c (n+1 : ℕ) k u v = true ∧
    (j:ℤ) ≤ k ∧ ((↑(n+1 : ℕ):ℤ) = k → ref j ≤ u) ∧
    ((k:ℝ)-↑(n+1 : ℕ))*ref j ≤ ((k:ℝ)-j)*u+((j:ℝ)-↑(n+1 : ℕ))*v)

def Bound (Y : Points 7) : Prop :=
  ∀ j : ℕ, 3 ≤ j → ∃ n : ℕ, ∃ z : Fin 12 → ℝ, ∃ s c : ℤ,
    n+1 ≤ j ∧ (∀ i, 0 ≤ z i) ∧
    (s:ℝ) ≤ unit * ∑ i, weight i * ((z i)^n * (scale*(1+edges Y i)-1)) ∧
    (c:ℝ) ≤ unit * ∑ i, weight i * ((z i)^n * (1 - n*(z i-1))) ∧
    EndpointComparison j n s c

theorem edges_lower (Y : Points 7) (hy : Configuration Y) (i : Fin 12) :
    0 ≤ scale * (1+edges Y i) := by
  have hh (u v : Fin 7) : 0 ≤ 1 + ⟪Y u,Y v⟫ := by
    have h := abs_real_inner_le_norm (Y u) (Y v)
    rw [hy.2,hy.2] at h
    linarith [(abs_le.mp h).1]
  fin_cases i <;> simp [edges] <;> apply hh

variable (a b m h k d : ℝ)
local notation "Y" => oneFixed a b m h k d

theorem bound_high (hc : Configuration Y) (bound : Bound Y) :
    ∀ j, 3 ≤ j → shiftSum reference7 j < shiftSum Y j := by
  intro j hj
  obtain ⟨n,z,s,c,hj',hz,hs,hb,endpoints⟩ := bound j hj
  apply fixed_compare a b m h k d j n hj' z hz scale unit (by unfold scale; norm_num)
    (by unfold unit; norm_num) s c (edges_lower Y hc) hs hb
  have hcast : ((n+1:ℕ):ℤ) ≤ (j:ℤ) := by exact_mod_cast hj'
  rcases endpoints with ⟨u,ok,hu⟩|⟨r,u,v,ok,hk,hu,hv⟩
  · exact bridgeTail ok hcast hu
  · exact bridgeChord ok hcast hk hu (by simpa only [Int.cast_natCast,ref] using hv)

def Leaf (B : Box) : Prop :=
  (1099511627776 < (B 4).1 + (B 3).1 ∨ (B 5).2 < (B 3).1) ∨
  ((∀ i, edges Y i ≤ 0.30) ∧ 0.62 ≤ a ∧ 0 ≤ b ∧ 0.55 ≤ m ∧
    h ≤ 0.26 ∧ |k| ≤ 0.20 ∧ |d| ≤ 0.20) ∨
  (edges Y 3 ≤ 0.52 ∧ (∀ i, i ≠ 3 → edges Y i ≤ 0.42) ∧ a ∈ Set.Icc 0.70 0.87 ∧
    b ∈ Set.Icc 0.07 0.28 ∧ m ∈ Set.Icc 0.62 0.80 ∧ h ≤ 0.16 ∧ |k| ≤ 0.12 ∧ |d| ≤ 0.12) ∨
  ((-a ≤ b-d ∧ b+d ≤ b-d ∧ h < 2*k) ∨
    (b-d < b+d ∧ k < 0) ∨ (0 < d ∧ 2*k < h ∧ k*(a+b) < m*d ∧ -a ≤ b-d)) ∨
  (0 < h*b-a*k ∧ 0 < a*m+h*d ∧ edges Y 7 < edges Y 6 ∧ edges Y 10 < edges Y 9) ∨
  Bound Y

theorem checked_tree {α : Type} {leaf : Box → α → Bool} {t : Tree α}
    (mom : M122) (href : M320) (bal : M711)
    (ok : check leaf initial t = true)
    (env : ∀ a b m h k d, sortedSeven a b m h k d → ∀ p, chart p a b m h k d →
      ∀ B v, contains B p → leaf B v = true → Leaf a b m h k d B) : M712 := by
  apply assemble ok
  intro f a b m h k d hf hs hp he p hc B v hm hl
  rcases env a b m h k d hs p hc B v hm hl with bad|⟨u,r,s,t,i,j,l⟩|⟨u,q,r,s,t,i,j,l⟩|bad|⟨u,v,r,s⟩|bound
  · exact (outside hc hm bad).elim
  · exact small _ _ _ _ _ _ hs u r s t i j l
  · exact large _ _ _ _ _ _ hs u q r s t i j l
  · exact (Angular.exclude_five bal hf hs hp bad).elim
  · exact (PairTurn.exclude_last _ _ _ _ _ _ hf hs hp u v r s).elim
  · exact (exclude_high mom href hs.1 hf he (bound_high _ _ _ _ _ _ hs.1 bound)).elim

end Sphere.M712Bridge

