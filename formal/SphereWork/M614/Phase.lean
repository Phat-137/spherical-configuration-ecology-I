import SphereWork.M614.Gap

/-! The ray labels are false for the x-axis and true for the y-axis.
The two invariant arguments have exactly the same first component. -/
noncomputable section
open scoped RealInnerProductSpace Topology
open Filter
namespace Sphere.Proofs.M614Work
open Sphere.Tasks

open Asymptotics

def axis (r : Bool) (t : ℝ) : ℝ × ℝ := if r then (0,t) else (t,0)

@[simp] theorem axis_zero (r : Bool) : axis r 0 = 0 := by cases r <;> rfl

theorem axis_smul (r : Bool) (t : ℝ) : axis r t = t • axis r 1 := by
  cases r <;> ext <;> simp [axis]

theorem axis_analytic (r : Bool) : AnalyticAt ℝ (axis r) 0 := by
  have h : axis r = fun t : ℝ => t • axis r 1 := funext (axis_smul r)
  rw [h]
  exact (show AnalyticAt ℝ (fun t : ℝ => t) 0 from analyticAt_id).smul analyticAt_const

theorem mode_line (r : Bool) (t : ℝ) :
    criticalMode (axis r t) = t • criticalMode (axis r 1) := by
  funext i
  unfold criticalMode
  rw [Pi.smul_apply]
  split
  · exact (smul_zero t).symm
  · rw [axis_smul r t]
    apply Loc.ext3 <;> simp [Loc.xyz_apply0,Loc.xyz_apply1,Loc.xyz_apply2]
    ring

theorem mode_analytic (r : Bool) :
    AnalyticAt ℝ (fun t => criticalMode (axis r t)) 0 := by
  rw [show (fun t => criticalMode (axis r t)) = (fun t : ℝ => t • criticalMode (axis r 1)) from funext (mode_line r)]
  exact (show AnalyticAt ℝ (fun t : ℝ => t) 0 from analyticAt_id).smul analyticAt_const

def arg (r : Bool) (t : ℝ) : ℝ × ℝ := (t^2, if r then -(t^10) else t^10)

theorem inv_axis (r : Bool) (t : ℝ) : pentInvariant (axis r t) = arg r t := by
  cases r <;> simp [axis,pentInvariant,tenthHarmonic,arg]

theorem phase_eq (P : ℝ × ℝ → ℝ) (hP : AnalyticAt ℝ P 0) :
    phaseDer P 1 = fderiv ℝ P 0 (0,1) := by
  rw [phaseDer, iteratedDeriv_one]
  have hh : HasDerivAt (fun t : ℝ => (0,t)) ((0,1) : ℝ × ℝ) 0 := by
    exact (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id' (0:ℝ))
  have hd : HasFDerivAt P (fderiv ℝ P 0) ((0,0) : ℝ × ℝ) := hP.differentiableAt.hasFDerivAt
  exact (hd.comp_hasDerivAt (l := P) (f := fun t : ℝ => (0,t)) 0 hh).deriv

theorem phase_limit (P : ℝ × ℝ → ℝ) (hP : AnalyticAt ℝ P 0) :
    Tendsto (fun t => (P (arg false t) - P (arg true t))/t^10)
      (𝓝[>] (0:ℝ)) (𝓝 (2 * phaseDer P 1)) := by
  have harg (r : Bool) : Tendsto (arg r) (𝓝[>] 0) (𝓝 0) := by
    have ha : ContinuousAt (arg r) 0 := by
      cases r
      · change ContinuousAt (fun t : ℝ => (t^2,t^10)) 0
        fun_prop
      · change ContinuousAt (fun t : ℝ => (t^2,-(t^10))) 0
        fun_prop
    have h0 : arg r 0 = 0 := by ext <;> simp [arg]
    rw [← h0]
    exact ha.continuousWithinAt
  have he (t : ℝ) : arg false t - arg true t = (2*t^10) • ((0,1) : ℝ × ℝ) := by
    ext <;> simp [arg]
    ring
  have hb : (fun t => arg false t - arg true t) =O[𝓝[>] (0:ℝ)] (fun t => t^10) := by
    refine IsBigO.of_bound 2 (Eventually.of_forall fun t => ?_)
    rw [he,norm_smul,norm_mul,Prod.norm_def]
    simp
  have h := (hP.hasStrictFDerivAt.isLittleO.comp_tendsto
    ((harg false).prodMk_nhds (harg true))).trans_isBigO hb
  have ht := h.tendsto_div_nhds_zero.add_const (2 * phaseDer P 1)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Function.comp_apply,he,map_smul,smul_eq_mul,phase_eq P hP]
  field_simp
  ring

def Trial (r : Bool) (v : ℝ → Points 7) : Prop :=
  AnalyticAt ℝ v 0 ∧ v 0 = 0 ∧ ∀ t, inStableBlock (v t - criticalMode (axis r t))

theorem compare_ray {b : Bool} {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (hm : M610) (hred : reducedPent (potential b) W P)
    {r : Bool} {v : ℝ → Points 7} (hv : Trial r v) (hr : Residual b v) :
    Tendsto (fun t => (H b (v t) - P (arg r t)) / t^10) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨hw0,hw,_,δ,hδ,h⟩ := hred
  let q (t : ℝ) := criticalMode (axis r t) + W (axis r t)
  have ha : AnalyticAt ℝ q 0 :=
    (mode_analytic r).add (hw.comp_of_eq (axis_analytic r) (axis_zero r))
  have hq0 : q 0 = 0 := by
    unfold q
    rw [mode_line r 0,zero_smul,axis_zero,hw0,zero_add]
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), inStableBlock (q t - v t) ∧
      H b (q t) = P (arg r t) ∧ H b (q t) ≤ H b (v t) := by
    have ht := (axis_analytic r).continuousAt.norm.eventually_lt
      (continuousAt_const (y := δ)) (by simpa using hδ)
    have hd := (hv.1.sub (mode_analytic r)).continuousAt.norm.eventually_lt
      (continuousAt_const (y := δ)) (by simpa only [Pi.sub_apply,hv.2.1,mode_line r 0,
        zero_smul,sub_zero,norm_zero] using hδ)
    filter_upwards [ht,hd] with t ht hd
    obtain ⟨hw',_,he,hlt⟩ := h (axis r t) ht
    rw [inv_axis] at he hlt
    change P (arg r t) = H b (q t) at he
    have he' : q t - v t = W (axis r t) - (v t - criticalMode (axis r t)) := by
      unfold q
      abel
    refine ⟨he' ▸ ?_,he.symm,?_⟩
    · exact stableSpace.sub_mem (show W (axis r t) ∈ stableSpace from hw') (hv.2.2 t)
    by_cases hne : v t - criticalMode (axis r t) = W (axis r t)
    · have eq : q t = v t := by unfold q; rw [← hne]; abel
      rw [eq]
    · have he'' := hlt _ (hv.2.2 t) hd hne
      change P (arg r t) < H b (criticalMode (axis r t) + (v t - criticalMode (axis r t))) at he''
      rw [add_sub_cancel,he] at he''
      exact he''.le
  have hg := trial_gap hm b hv.1.continuousAt hv.2.1 hq0 (ha.sub hv.1)
    (hs.mono fun _ h => h.1) (hs.mono fun _ h => h.2.2) hr
  exact hg.congr' ((hs.filter_mono nhdsWithin_le_nhds).mono fun t ht => by rw [ht.2.1])

theorem read_phase {b : Bool} {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}
    (hm : M610) (hred : reducedPent (potential b) W P)
    (v : Bool → ℝ → Points 7) (hv : ∀ r, Trial r (v r)) (hr : ∀ r, Residual b (v r))
    {d : ℝ} (he : Tendsto (fun t => (H b (v false t) - H b (v true t)) / t^10)
      (𝓝[>] (0:ℝ)) (𝓝 d)) : 2 * phaseDer P 1 = d := by
  have h := ((phase_limit P hred.2.2.1).add
    (compare_ray hm hred (hv false) (hr false))).sub (compare_ray hm hred (hv true) (hr true))
  rw [add_zero,sub_zero] at h
  exact tendsto_nhds_unique (h.congr' (Eventually.of_forall fun t => by
    simp only [← add_div,← sub_div]
    ring)) he

end Sphere.Proofs.M614Work
