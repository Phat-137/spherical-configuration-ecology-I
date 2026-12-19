import SphereTasks.Part7
import SphereTasks.Part4
import Mathlib.Topology.Algebra.InfiniteSum.Order

noncomputable section
open scoped RealInnerProductSpace
namespace Sphere.M712Bridge
open Sphere.Tasks

-- Adapted from SphereProofs/M402 for the half-open domain of ShiftSeries.
private lemma inner_mem_Ico {n : ℕ} {Z : Points n} (hZ : Configuration Z) {i j : Fin n}
    (hij : i < j) : ⟪Z i, Z j⟫ ∈ Set.Ico (-1:ℝ) 1 := by
  have hle : |⟪Z i, Z j⟫| ≤ 1 := by
    have h := abs_real_inner_le_norm (Z i) (Z j)
    simpa [hZ.2 i, hZ.2 j] using h
  constructor
  · linarith [neg_abs_le (⟪Z i, Z j⟫)]
  · have hne : Z i ≠ Z j := hZ.1.ne (ne_of_lt hij)
    have hpos : 0 < ‖Z i - Z j‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
    have hsq : ‖Z i - Z j‖ ^ 2 = 2 - 2 * ⟪Z i, Z j⟫ := by
      rw [norm_sub_sq_real, hZ.2 i, hZ.2 j]
      ring
    linarith

/-- Leaf 8. Only degree three needs strict comparison. -/
theorem exclude {X : Points 7} {f : ℝ → ℝ} (href : M320) (hx : Configuration X)
    (hs : ShiftSeries f) (he : Energy (dot f) X ≤ Energy (dot f) reference7)
    (hpow : ∀ n : ℕ, 0 < n → shiftSum reference7 n ≤ shiftSum X n)
    (h3 : shiftSum reference7 3 < shiftSum X 3) : False := by
  obtain ⟨c,hc1,hc2,hc3,hc,cs⟩ := hs
  have series (Z : Points 7) (hz : Configuration Z) :
      HasSum (fun k => c k * shiftSum Z k) (Energy (dot f) Z) := by
    simp only [shiftSum, Energy, dot, Finset.mul_sum]
    apply hasSum_sum
    intro i _
    apply hasSum_sum
    intro j hj
    have h := inner_mem_Ico hz (Finset.mem_filter.mp hj).2
    exact cs _ h.1 h.2
  have hn (j : ℕ) : 0 ≤ c j * shiftSum X j - c j * shiftSum reference7 j := by
    by_cases h : j = 0
    · simp [h,shiftSum,Energy,dot]
    have hpos : 0 ≤ c j := by
      rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j by omega) with rfl|rfl|rfl|hj
      · exact hc1.le
      · exact hc2.le
      · exact hc3.le
      · exact hc j hj
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hpow j (Nat.pos_of_ne_zero h)) hpos)
  have h := sum_le_hasSum {3} (fun j _ => hn j) ((series X hx).sub (series reference7 href.1))
  rw [Finset.sum_singleton] at h
  exact (not_lt.mpr he) (sub_pos.mp ((sub_pos.mpr (mul_lt_mul_of_pos_left h3 hc3)).trans_le h))

theorem secant_exclude {f : ℝ → ℝ} {a b m h k d : ℝ} (bal : M711)
    (hs : ShiftSeries f) (hx : sortedSeven a b m h k d)
    (hp : pairedCritical f (oneFixed a b m h k d))
    (hd : 0 < d) (hk : 0 ≤ k) (h2 : 2*k ≤ h) (ha : -a ≤ b-d)
    (hb : k*(a+b) < m*d) : False :=
  (not_lt.mpr ((bal f a b m h k d hs hx.1 hp).2.1 hd hk h2 ha)) hb

/-- Checked coverage under arbitrary splits. The axis is read, never searched. -/
inductive Tree (α : Type) where
  | leaf (data : α)
  | node (axis : Fin 6) (upper lower : Tree α)

abbrev Box := Fin 6 → ℤ × ℤ
def contains (b : Box) (p : Fin 6 → ℝ) :=
  ∀ i, (b i).1 ≤ p i ∧ p i ≤ (b i).2

def mid (b : Box) (i : Fin 6) := ((b i).1 + (b i).2) / 2
def hi (b : Box) (i : Fin 6) := Function.update b i (mid b i, (b i).2)
def lo (b : Box) (i : Fin 6) := Function.update b i ((b i).1, mid b i)

variable {α : Type}
def check (leaf : Box → α → Bool) (b : Box) : Tree α → Bool
  | .leaf t => leaf b t
  | .node i l r => check leaf (hi b i) l && check leaf (lo b i) r

theorem sound {leaf : Box → α → Bool} {p : Fin 6 → ℝ} {P : Prop}
    (spec : ∀ b t, contains b p → leaf b t = true → P)
    (b : Box) (t : Tree α) (mem : contains b p) (ok : check leaf b t = true) : P := by
  induction t generalizing b with
  | leaf t => exact spec b t mem ok
  | node i l r hl hr =>
    rw [check, Bool.and_eq_true] at ok
    rcases le_total (mid b i : ℝ) (p i) with h|h
    · apply hl (hi b i) _ ok.1
      intro j
      by_cases e : j = i
      · subst j; simpa [hi] using And.intro h (mem i).2
      · simpa [hi,e] using mem j
    · apply hr (lo b i) _ ok.2
      intro j
      by_cases e : j = i
      · subst j; simpa [lo] using And.intro (mem i).1 h
      · simpa [lo,e] using mem j

end Sphere.M712Bridge
