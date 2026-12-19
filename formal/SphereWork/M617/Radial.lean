import SphereWork.M617.RadialCalculus
import SphereWork.M617.RadialBounds

/-!
For each sufficiently small positive perturbation the reduced potential has a minimum
on the negative boundary of the invariant image. The comparison neighborhood does
not depend on the perturbation. The quadratic growth constant may tend to zero.
-/

namespace Sphere.M617
open Sphere.Tasks Filter Set
open scoped Topology
noncomputable section

namespace Radial

private theorem comparison (h11 : M611) {P : ℝ × ℝ → ℝ}
    {a c r : ℝ}
    (hs : ∀ s ∈ Icc (0:ℝ) a, c * (s-r^2)^2 ≤ edge P s - edge P (r^2))
    (hv : ∀ s ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (-(s^5)) (s^5),
      DifferentiableAt ℝ (fun t => P (s,t)) v ∧ c ≤ deriv (fun t => P (s,t)) v)
    (z : ℝ × ℝ) (hz : (pentInvariant z).1 < a) :
    c * defect r z ≤ P (pentInvariant z) - P (pentInvariant (0,r)) := by
  obtain ⟨s,v,he⟩ : ∃ s v, pentInvariant z = (s,v) :=
    ⟨(pentInvariant z).1,(pentInvariant z).2,rfl⟩
  have hh := (h11.1 s v).mp ⟨z,he⟩
  rw [he] at hz
  have hsa : s ∈ Icc (0:ℝ) a := ⟨hh.1,le_of_lt hz⟩
  obtain ⟨hvl,hvu⟩ := abs_le.mp hh.2
  have hv' := lower (f := fun t => P (s,t)) (c := c) hvl
    (fun u hu => hv s hsa u ⟨hu.1,hu.2.trans hvu⟩)
  have hs' := hs s hsa
  unfold edge at hs'
  simp only [defect,he,axis]
  linarith only [hs',hv']

private theorem zero_defect (h11 : M611) {r : ℝ} {z : ℝ × ℝ} (hz : defect r z ≤ 0) :
    pentInvariant z = pentInvariant (0,r) := by
  obtain ⟨s,v,he⟩ : ∃ s v, pentInvariant z = (s,v) :=
    ⟨(pentInvariant z).1,(pentInvariant z).2,rfl⟩
  have hv := (abs_le.mp ((h11.1 s v).mp ⟨z,he⟩).2).1
  simp only [defect,he] at hz
  have hs : s = r^2 := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith only [hz,hv]) (sq_nonneg _)))
  rw [he,axis,hs]
  exact Prod.ext rfl (show v = -(r^2)^5 by rw [hs] at hv hz; linarith)

end Radial

open Radial

theorem radial_min (h11 : M611) (P : ℝ → (ℝ × ℝ) → ℝ)
    (ha : AnalyticAt ℝ (fun x : ℝ × (ℝ × ℝ) => P x.1 x.2) 0)
    (hv : 0 < phaseDer (P 0) 1) (hs : 0 < radialDer (P 0) 2)
    (h0 : radialDer (P 0) 1 = 0) (hn : ∀ᶠ η in 𝓝[>] (0:ℝ), radialDer (P η) 1 < 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ r : ℝ, 0 < r ∧ r < ε ∧
      (∀ z : ℝ × ℝ, ‖z‖ < δ → P η (pentInvariant (0,r)) ≤ P η (pentInvariant z) ∧
        (P η (pentInvariant z) = P η (pentInvariant (0,r)) →
          pentInvariant z = pentInvariant (0,r))) ∧
      (∃ d : ℝ, 0 < d ∧ ∀ᶠ z in 𝓝 ((0,r) : ℝ × ℝ),
        d * ‖z - (0,r)‖^2 ≤ P η (pentInvariant z) - P η (pentInvariant (0,r))) := by
  obtain ⟨c,hc,hcont,hzero,ρ,hρ,hreg⟩ := regularity ha hv hs h0
  have hsmall : ∀ᶠ x : ℝ in 𝓝 (0:ℝ), x < ρ ∧ x^5 < ρ ∧ x < ε^2 := by
    have ht : ContinuousAt (fun x : ℝ => x^5) 0 := by fun_prop
    exact (eventually_lt_nhds hρ).and
      ((ht.eventually (Iio_mem_nhds (by simpa using hρ))).and
        (eventually_lt_nhds (sq_pos_of_pos hε)))
  obtain ⟨a,ha0,haρ,ha5,haε⟩ :=
    (eventually_mem_nhdsWithin.and (hsmall.filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))).exists
  change 0 < a at ha0
  have hcst : Continuous (fun z : ℝ × ℝ => (pentInvariant z).1) := by
    simp only [pentInvariant]
    fun_prop
  have hne : ∀ᶠ z : ℝ × ℝ in 𝓝 0, (pentInvariant z).1 < a :=
    hcst.continuousAt.eventually (Iio_mem_nhds (by simpa [pentInvariant] using ha0))
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp hne
  refine ⟨δ,hδ,?_⟩
  have heta : ∀ᶠ η : ℝ in 𝓝 (0:ℝ), |η| < ρ ∧ -(c*a) < deriv (edge (P η)) 0 := by
    have hh : ContinuousAt (fun t : ℝ => |t|) 0 := by fun_prop
    exact (hh.eventually (Iio_mem_nhds (by simpa using hρ))).and
      (hcont.eventually (Ioi_mem_nhds (by
        change -(c*a) < deriv (edge (P 0)) 0
        rw [hzero]; exact neg_neg_of_pos (mul_pos hc ha0))))
  filter_upwards [hn,heta.filter_mono nhdsWithin_le_nhds] with η hη hnear
  have hbounds {s v : ℝ} (hsa : s ∈ Icc (0:ℝ) a) (hvv : v ∈ Icc (-(s^5)) (s^5)) :
      |s| < ρ ∧ |v| < ρ :=
    ⟨by rw [abs_of_nonneg hsa.1]; exact hsa.2.trans_lt haρ,
      (abs_le.mpr hvv).trans_lt ((pow_le_pow_left₀ hsa.1 hsa.2 5).trans_lt ha5)⟩
  have hr0 (s : ℝ) (hs' : s ∈ Icc (0:ℝ) a) :=
    hreg η s 0 hnear.1 ((abs_of_nonneg hs'.1).trans_lt (hs'.2.trans_lt haρ))
      (by simpa using hρ)
  have hder : deriv (edge (P η)) 0 < 0 :=
    (hr0 0 (left_mem_Icc.mpr ha0.le)).1.trans_lt hη
  obtain ⟨b,hb0,hba,hmin⟩ := strong_min (f := edge (P η)) hc ha0
    (fun s h => ⟨(hr0 s h).2.1,(hr0 s h).2.2.1,(hr0 s h).2.2.2.1⟩) hder hnear.2
  let r := Real.sqrt b
  have hr : 0 < r := Real.sqrt_pos.mpr hb0
  have hrsq : r^2 = b := Real.sq_sqrt hb0.le
  have hg (z : ℝ × ℝ) (hz : (pentInvariant z).1 < a) :
      c * defect r z ≤ P η (pentInvariant z) - P η (pentInvariant (0,r)) := by
    refine comparison h11 ?_ ?_ z hz
    · rw [hrsq]
      exact hmin
    · intro s hsa v hvv
      obtain ⟨hs',hv'⟩ := hbounds hsa hvv
      exact (hreg η s v hnear.1 hs' hv').2.2.2.2
  refine ⟨r,hr,(Real.sqrt_lt' hε).mpr (hba.trans haε),?_,?_⟩
  · intro z hz
    have hgz := hg z (hball (by simpa only [dist_zero_right] using hz))
    have hz' := (h11.1 (pentInvariant z).1 (pentInvariant z).2).mp ⟨z,rfl⟩
    have hdef : 0 ≤ defect r z :=
      add_nonneg (sq_nonneg _) (neg_le_iff_add_nonneg.mp (abs_le.mp hz'.2).1)
    refine ⟨sub_nonneg.mp ((mul_nonneg hc.le hdef).trans hgz),?_⟩
    intro he
    rw [he,sub_self] at hgz
    exact zero_defect h11 (nonpos_of_mul_nonpos_right hgz hc)
  · obtain ⟨d,hd,hgd⟩ := defect_growth hr
    have hzone : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,r), (pentInvariant z).1 < a :=
      hcst.continuousAt.eventually (Iio_mem_nhds (by
        change (pentInvariant (0,r)).1 < a
        rw [axis]
        exact hrsq.trans_lt hba))
    refine ⟨c*d,mul_pos hc hd,?_⟩
    filter_upwards [hgd,hzone] with z hz hz'
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hz hc.le).trans (hg z hz')

end
end Sphere.M617
