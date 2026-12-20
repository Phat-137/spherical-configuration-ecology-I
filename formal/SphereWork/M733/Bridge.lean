import SphereTasks.Part2
import SphereTasks.Part4
import SphereTasks.Part7
import SphereTasks.Batch733
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Sphere.M733Proof
open Sphere.Tasks
open scoped RealInnerProductSpace

-- Adapt the spectral argument of SphereWork/M732/Stationary to both middle regions.
def Ascent (X : Points 8) : Prop :=
  ∃ v : Points 8, Tangent X v ∧
    (∀ i j, reflection mirrorNormal (X i) = X j → reflection mirrorNormal (v i) = v j) ∧
    (∀ n, 0 ≤ edgePowerD X v n) ∧ ∃ n, 0 < edgePowerD X v n

theorem no_ascent (hM401 : M401) {f : ℝ → ℝ} {X : Points 8}
    (hf : Spectrum f) (hc : Configuration X) (hm : MaxLt X 0.370)
    (hs : mirrorCritical8 f X) : ¬ Ascent X := by
  rintro ⟨v,ht,hr,hn,k,hk⟩
  obtain ⟨c,hc₀,hser⟩ := hM401 f hf
  let w := fun n : ℕ => ((n : ℝ)+1)*c (n+1)
  have hw (n : ℕ) : 0 < w n := mul_pos (by positivity) (hc₀ _ (by omega))
  have hall : HasSum (fun n => w n * edgePowerD X v n) (firstVar f X v) := by
    simp_rw [edgePowerD,dGram,Finset.mul_sum,← mul_assoc]
    unfold firstVar
    apply hasSum_sum
    intro i _
    apply hasSum_sum
    intro j hj
    have hl := abs_real_inner_le_norm (X i) (X j)
    rw [hc.2, hc.2, mul_one] at hl
    have hh : ⟪X i,X j⟫ ∈ Set.Ico (-1 : ℝ) 1 :=
      ⟨(abs_le.mp hl).1, (hm i j (Finset.mem_filter.mp hj).2).trans (by norm_num)⟩
    exact (hser _ hh).2.mul_right _
  have hp := hall.summable.tsum_pos (fun n => mul_nonneg (hw n).le (hn n)) k (mul_pos (hw k) hk)
  rw [hall.tsum_eq, hs v ht hr] at hp
  exact lt_irrefl _ hp

def MidBoxes : Prop :=
  ∀ c a b m h k d : ℝ, Configuration (twoFixed c a b m h k d) →
    twoNarrow c a b m h k d → 0.280 < maxDot (twoFixed c a b m h k d) →
    twoMid c a b m h k d → ¬ (h = 0 ∧ k = 0 ∧ d = 0) → Ascent (twoFixed c a b m h k d)

theorem assemble (boxes : MidBoxes) : M202 → M401 → M201 → M733 := by
  intro _ h401 _ f c a b m h k d
  dsimp only
  intro hf hc hn hmax hm hs
  by_contra e
  exact no_ascent h401 hf hc hn.1 hs (boxes c a b m h k d hc hn hmax hm e)

open Sphere.M733.Batch

set_option maxRecDepth 4096 in
theorem affine_lower {n p m : ℕ} {ts : List Term}
    (hc : bounded (8*n) (ts.map Term.column))
    (h : mass (ts.map Term.column) < G) (hp : p < G) (hm : m < G)
    (ok : check (Sphere.M733.Batch.dot (8*n) (ts.map Term.column)) (mass (ts.map Term.column))
      p m (ones (8*n)) (mask (8*n)) = true)
    (j : ℕ) (hj : j < n) {S y : ℝ} (hs : 0 < S)
    (hy : (margin (affine ts) (8*j) : ℝ) ≤ S * y) :
    ((p : ℝ) - m) / S < y := by
  have a := (check_affine_iff (n := n) (ts := ts) hc h hp hm).mp ok j hj
  rw [div_lt_iff₀ hs, mul_comm y]
  apply lt_of_lt_of_le _ hy
  exact_mod_cast a

end Sphere.M733Proof
