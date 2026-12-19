import SphereWork.M617.Local.Gap
import SphereWork.M617.Ten

/-! The ten boundary points form one orbit, uniformly for the moving family.
The radius on which the reduction is supplied separately at each q need
not be uniform. Analytic continuation gives a common neighborhood before
we take the finite intersection over the powers of the generator. -/
noncomputable section
namespace Sphere.M617.Local
open Sphere.Tasks Filter Set
open scoped Topology

variable {W : Family} {P : Profile}

def representative (W : Family) (q z : Plane) := pentChart z (W q z)

theorem solution_value {q z : Plane} (ha : GraphAt W P (q,z)) :
    chart (solution W q z) = representative W q z := by
  change pentChart z (graph W (q,z)).val = pentChart z (W q z)
  rw [ha.stable]

private theorem shape_equiv (h : Model W P)
    (T : Plane ≃ Plane) (L : Plane →L[ℝ] Plane) (hL : ∀ z, L z = T z)
    {Q : O} {σ : Equiv.Perm I}
    (fp : diagonalAction Q σ bipyramid = bipyramid)
    (cm : ∀ z, diagonalAction Q σ (criticalMode z) = criticalMode (T z)) :
    ∀ᶠ p in 𝓝 (0:Key),
      shape (representative W p.1 (T p.2)) = shape (representative W p.1 p.2) := by
  have h0 : T 0 = 0 := (hL 0).symm.trans (map_zero L)
  have hT : ContinuousAt T 0 := by
    rw [← show (L : Plane → Plane) = T from funext hL]
    exact L.continuous.continuousAt
  let g := fun p : Key => W p.1 (L p.2) - diagonalCLM Q σ (W p.1 p.2)
  have ha : AnalyticAt ℝ g 0 := by
    have hb : AnalyticAt ℝ (fun p : Key => (p.1,L p.2)) 0 :=
      analyticAt_fst.prod ((L.analyticAt _).comp analyticAt_snd)
    exact (h.analyticW.comp_of_eq hb (by simp)).sub
      (((diagonalCLM Q σ).analyticAt _).comp h.analyticW)
  have hg : ∀ᶠ p in 𝓝 (0:Key), g p = 0 := by
    apply uniform_germ ha
    filter_upwards [h.reduced] with q hq
    filter_upwards [localGeometricEqv hq T h0 hT fp cm] with z hz
    exact sub_eq_zero.mpr ((congrArg (W q) (hL z)).trans hz)
  filter_upwards [hg] with p hp
  have hw : W p.1 (T p.2) = diagonalAction Q σ (W p.1 p.2) := by
    rw [← hL]
    exact sub_eq_zero.mp hp
  unfold representative
  rw [hw, ← actionChart T fp cm, action_shape]

def advance (v : Plane) := phaseNeg (phaseTurn (2 * step) v)
def shiftKey (p : Key) : Key := (p.1, advance p.2)

private theorem shift_limit : Tendsto shiftKey (𝓝 0) (𝓝 0) := by
  let L := phaseNegCLM.comp (phaseCLM (2 * step))
  have hc : Continuous (fun p : Key => (p.1, L p.2)) :=
    continuous_fst.prodMk (L.continuous.comp continuous_snd)
  have ht := hc.tendsto (0 : Key)
  simp only [Prod.fst_zero, Prod.snd_zero, map_zero, Prod.mk_zero_zero] at ht
  exact ht

private theorem advance_shape (h : Model W P) :
    ∀ᶠ p in 𝓝 (0:Key),
      shape (representative W p.1 (advance p.2)) = shape (representative W p.1 p.2) := by
  have hs := shape_equiv h (phaseTurn (2*step)) (phaseCLM (2*step)) (fun _ => rfl)
    spinFix spinCritical
  have hn := shape_equiv h phaseNeg phaseNegCLM (fun _ => rfl) reflectFix reflectCritical
  have ht : Tendsto (fun p : Key => (p.1,phaseTurn (2*step) p.2)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun p : Key => (p.1,phaseCLM (2*step) p.2)) :=
      continuous_fst.prodMk ((phaseCLM _).continuous.comp continuous_snd)
    have he := hc.tendsto (0 : Key)
    simp only [Prod.fst_zero, Prod.snd_zero, map_zero, Prod.mk_zero_zero] at he
    exact he
  filter_upwards [hs,ht.eventually hn] with p hp hq
  exact hq.trans hp

private theorem power_shape (h : Model W P) (n : ℕ) :
    ∀ᶠ p in 𝓝 (0:Key),
      shape (representative W p.1 (advance^[n] p.2)) =
        shape (representative W p.1 p.2) := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    filter_upwards [advance_shape h, shift_limit.eventually ih] with p hp he
    rw [Function.iterate_succ_apply]
    exact he.trans hp

theorem boundary_orbit (hi : M611) (h : Model W P) :
    ∀ᶠ p in 𝓝 (0 : Plane × ℝ), 0 < p.2 → ∀ y : Plane,
      pentInvariant y = pentInvariant (0,p.2) →
        shape (representative W p.1 y) = shape (representative W p.1 (0,p.2)) := by
  have he := eventually_all.mpr (fun i : Fin 10 => power_shape h i.val)
  have ht : Tendsto (fun p : Plane × ℝ => (p.1,((0:ℝ),p.2))) (𝓝 0) (𝓝 (0:Key)) :=
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).tendsto 0
  filter_upwards [ht.eventually he] with p hp hr y hy
  obtain ⟨n, hn, heq⟩ := ten_angles hi p.2 hr y hy
  rw [heq]
  exact hp ⟨n,hn⟩

end Sphere.M617.Local
