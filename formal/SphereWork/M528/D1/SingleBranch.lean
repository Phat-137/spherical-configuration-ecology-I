import SphereWork.M528.D1.Connectedness
import SphereWork.M528.FiniteH

/-!
# Single-branch finite-penalty localization at a fixed exponent
-/

set_option maxHeartbeats 1200000

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Topology

namespace Sphere.Proofs.M528Work.D1

open Sphere Sphere.Tasks

lemma eventually_near_single_branch {M c s0 r : ℝ} (hs0 : 0 < s0)
    (hr : 0 < r) (hc : 0 < c) (hM : M < 1) {W Z : Points 7}
    (hW : Configuration W) (hw : MaxLe W M)
    (hmin_near : ∀ X : Points 7,
      capMin (softExp s0) M X → dist (shape X) (shape Z) < r / 2) :
    ∀ᶠ H in atTop, ∀ Y : Points 7,
      Minimum (dot (cappedPot (softExp s0) M c H)) Y → dist (shape Y) (shape Z) < r := by
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  have hfreq : ∃ᶠ H in atTop, ∃ Y : Points 7,
      Minimum (dot (cappedPot (softExp s0) M c H)) Y ∧ ¬ dist (shape Y) (shape Z) < r := by
    refine hcon.mono fun H hH => ?_
    push_neg at hH ⊢
    exact hH
  obtain ⟨Hs, hHtend, hHs⟩ := Filter.exists_seq_forall_of_frequently hfreq
  choose Ys hYmin hYfar using hHs
  have hKmem : ∀ n, Ys n ∈ unitTuples7 := fun n => (hYmin n).1.2
  obtain ⟨Y0, hY0K, φ, hφ, hYlim⟩ := isCompact_unitTuples7.tendsto_subseq hKmem
  have hHlim : Tendsto (fun n => Hs (φ n)) atTop atTop :=
    hHtend.comp hφ.tendsto_atTop
  have hcap : capMin (softExp s0) M Y0 :=
    capLimit_var (s := fun _ => s0)
      (H := fun n => Hs (φ n)) (X := fun n => Ys (φ n)) (x := Y0) (s0 := s0)
      tendsto_const_nhds hs0 hc hM hW hw hHlim (fun n => hYmin (φ n)) hYlim
  have hnear := hmin_near Y0 hcap
  have hshape_cont : Continuous (fun X : Points 7 => shape X) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun X Y => by
      simpa using Sphere.Proofs.M528Work.M522.dist_shape_le X Y).continuous
  have hdistlim : Tendsto (fun n => dist (shape (Ys (φ n))) (shape Z)) atTop
      (𝓝 (dist (shape Y0) (shape Z))) := by
    have h1 : Tendsto (fun n => shape (Ys (φ n))) atTop (𝓝 (shape Y0)) := by
      simpa [Function.comp_def] using (hshape_cont.tendsto Y0).comp hYlim
    exact h1.dist tendsto_const_nhds
  have hev : ∀ᶠ n in atTop, dist (shape (Ys (φ n))) (shape Z) < r :=
    hdistlim.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨n, hn⟩ := hev.exists
  exact hYfar (φ n) hn

end Sphere.Proofs.M528Work.D1
