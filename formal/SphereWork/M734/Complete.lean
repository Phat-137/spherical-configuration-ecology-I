import SphereWork.M734.Powers
import SphereWork.M734.Tables

noncomputable section
namespace Sphere.Proofs.M734Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open Packed

namespace MatrixBound

variable {g : Chart} {v : ℝ} {n : ℕ}

/-- The lower endpoints for b and (c+a)/2 imply t ≥ 0.553.  Even after
the full first height correction, the selected height is above 0.304. -/
theorem band_start (hg : g.Valid) (hv : g.Chosen v) : 0.304 ≤ v := by
  rcases hv.upper with h|h
  · rw [h]
    norm_num
  · have hl := (pow_le_pow_left₀ (by norm_num) hg.large 2).trans hg.H_lo
    have hu := h.trans (min_le_left _ _)
    unfold Chart.cut₀ at hu
    linarith only [hl,hu,sq_bound hg.small,sq_bound hg.d0.le]

private theorem upper_case (hg : g.Valid) (hp : g.Pos) (hv : g.Chosen (1/3))
    (hn : 5 ≤ n) (hh : g.cut₀ ≤ g.H-1/3) :
    shiftSum (antiprism (1/3)) n ≤ shiftSum g.pts n := by
  have hc : Panel.Contains ⟨33333,33334,5,0⟩ (1/3) n :=
    ⟨by norm_num [val5,dec],by norm_num [val5,dec],hn,.inl rfl⟩
  rcases le_total (g.H-1/3) 0.015 with hl|hl
  · have h : Region .high g (1/3) :=
      ⟨hg,hp,hv,⟨rfl,hh,hl⟩,by simp⟩
    exact full_score hg hv.band (by omega) (highCovered h hc)
  · have h₁ : 2*g.cut₀ ≤ g.H-1/3 := by linarith [hg.cut_hi]
    have h : Region .far g (1/3) :=
      ⟨hg,hp,hv,⟨rfl,h₁⟩,by simp⟩
    exact full_score hg hv.band (by omega) (farCovered h hc)

theorem compare_at (hg : g.Valid) (hp : g.Pos) (hv : g.Chosen v)
    (hn : 5 ≤ n) :
    shiftSum (antiprism v) n ≤ shiftSum g.pts n := by
  have hs := band_start hg hv
  have he : 0.265 < v := lt_of_lt_of_le (by norm_num) hs
  rcases le_or_gt (g.H-v) g.cut₀ with hh|hh
  · have hz : g.InZone v .core := ⟨hv.nonneg_or_floor.resolve_right he.ne',hh⟩
    have h : Region .run g v := ⟨hg,hp,hv,hz,fun _ => he⟩
    have hc : Panel.Contains ⟨30400,33334,5,0⟩ v n := by
      refine ⟨?_,?_,hn,.inl rfl⟩
      · exact le_trans (by norm_num [val5,dec]) hs
      · exact hv.band.hi.trans (by norm_num [val5,dec])
    exact full_score hg hv.band (by omega) (runCovered h hc)
  · have hu := hv.upper.resolve_right (fun t => hh.not_ge (t.trans (min_le_left _ _)))
    subst v
    exact upper_case hg hp hv hn hh.le

theorem comparison (hM428 : M428) (hg : g.Valid) (hc : Configuration g.pts) :
    ∃ l : ℝ, 0.304 ≤ l ∧ l ≤ 0.325 ∧
      ∀ n : ℕ, 5 ≤ n → shiftSum (antiprism (sharedH g.pts l)) n ≤ shiftSum g.pts n := by
  obtain ⟨v,hv⟩ := Chart.choose_height hg
  have ht := hM428 g.pts 0.265 v le_rfl (by norm_num) hv.star
  dsimp only at ht
  rw [min_eq_right hv.band.hi,max_eq_right hv.band.lo] at ht
  refine ⟨min 0.325 v,le_min (by norm_num) (band_start hg hv),min_le_left _ _,?_⟩
  intro n hn
  exact (ht.2 n hn).trans (compare_at hg (Chart.edge_pos hg hc) hv hn)

end MatrixBound

end Sphere.Proofs.M734Work
