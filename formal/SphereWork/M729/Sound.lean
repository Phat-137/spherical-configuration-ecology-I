import SphereWork.M729.RowSound
import SphereWork.M729.Domain
import SphereWork.M729.Narrow

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-!
Soundness of every tag and the induction over the cover. All numerical
checks are independent of the choice of the point in a closed box.
-/

lemma children_cover {ω : Seven ℝ} {b : Box} (h : b.Covers ω) (i : ℕ) :
    (ltBox b i).Covers ω ∨ (rtBox b i).Covers ω := by
  unfold ltBox rtBox children
  cases hc : splitBox b i with
  | none => exact .inl h
  | some p =>
    obtain ⟨l,r⟩ := p
    exact split_covers h hc

section

variable (hM428 : M428) (hM429 : M429) (hM430 : M430) (hM431 : M431) (hM432 : M432)
    {t : Index Band} (ht : t.check Band.good = true)
    {ω : Seven ℝ} (ho : Ordered ω) (h : Configuration (chart ω))
    (he : topEdgeLimits (chart ω))

include hM428 hM429 hM430 hM431 hM432 ht ho h he

lemma terminal_sound {b : Box} (hb : b.Covers ω) {tag v w : ℕ}
    (hr : terminal t b tag v = some w) : Outcome (chart ω) := by
  unfold terminal at hr
  split at hr
  · split at hr
    · rename_i hbad
      exact (not_impossible ho hb hbad).elim
    · cases hr
  split at hr
  · rename_i hready
    obtain ⟨z,hs⟩ := hb.samples hready
    split at hr
    · exact .inl (leaf_sound hM428 hM429 hM430 hM431 hM432 ht h hs hr)
    have hen := faces_ok hM432 hs
    split at hr
    · split at hr
      · rename_i hkeep
        obtain ⟨hr,hbelow⟩ := Bool.and_eq_true_iff.mp hkeep
        exact retention ho (retain_ok hM432 hs hr) (chart_lt (hen.all_below hbelow))
      · cases hr
    · split at hr
      · rename_i hbad
        exact (hen.not_forbidden hs.unit (edge_ranges he) (Bool.and_eq_true_iff.mp hbad).2).elim
      · cases hr
  · cases hr

lemma run_sound {b : Box} (hb : b.Covers ω) {fuel tags v : ℕ} {p : ℕ × ℕ}
    (hr : runTree t fuel b tags v = some p) : Outcome (chart ω) := by
  induction fuel generalizing b tags v p with
  | zero => simp only [runTree, reduceCtorEq] at hr
  | succ fuel ih =>
    rw [runTree] at hr
    split at hr
    · split at hr
      · cases hr
      · rename_i hleft
        rcases children_cover hb (Nat.mod tags 16) with hl | hr'
        · exact ih hl hleft
        · exact ih hr' hr
    · split at hr
      · cases hr
      · rename_i hleaf
        exact terminal_sound hM428 hM429 hM430 hM431 hM432 ht ho h he hb hleaf

lemma cover_sound {b : Box} (hc : Covered t b) (hb : b.Covers ω) :
    Outcome (chart ω) := by
  induction hc with
  | chunk tags v hcheck =>
    unfold checkTree at hcheck
    split at hcheck
    · cases hcheck
    · rename_i hr
      exact run_sound hM428 hM429 hM430 hM431 hM432 ht ho h he hb hr
  | join i _ _ il ir => exact (children_cover hb i).elim il ir

end

theorem conclusion (hM428 : M428) (hM429 : M429) (hM430 : M430)
    (hM431 : M431) (hM432 : M432) {t : Index Band}
    (ht : t.check Band.good = true) (hc : Covered t start) : M729 := by
  intro X hX hf he
  obtain ⟨ω,ho,rfl⟩ := to_chart hf
  exact cover_sound hM428 hM429 hM430 hM431 hM432 ht ho hX he hc (start_covers ho)

end
end Sphere.Proofs.M729Work
