import SphereWork.M617.Sym
import SphereWork.M617.SymRatio
import SphereWork.M617.Local.Vertical

/-!
# Symmetries along the negative endpoint

About the horizontal axis, the two poles are exchanged and the pentagon is
reflected.  On the critical plane this action fixes the sine direction.
Uniqueness of the stable response gives the symmetry on each parameter
fibre, and analytic continuation gives it on one common neighbourhood.

The pentagon reflection calculation in halfFix adapts b_aligned from
SphereWork/M618/Geometry.lean by @inertia42 (PR #834, CC BY-NC 4.0),
at c252f461427af084ff1fab56f4d4961810c2d68f.  Here it acts on the
critical mode as well as on the base configuration.
-/

noncomputable section
namespace Sphere.M617.Local
open Sphere.Tasks Filter Real
open scoped Topology

private def halfPerm : Equiv.Perm (Fin 7) where
  toFun := Sym.swapIndex
  invFun := Sym.swapIndex
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def halfIso : O := turnIsometry 0 (-1) (-1) (.inr rfl) (.inr rfl)

private lemma halfIso_apply (x : E) : halfIso x = turn 0 (-1) (-1) x := rfl

private def halfPhase : Plane ≃ Plane where
  toFun z := (-z.1,z.2)
  invFun z := (-z.1,z.2)
  left_inv z := by simp
  right_inv z := by simp

private theorem half_angle (j k : ℕ) (e : j + k = 5) :
    θ j = 2 * π - θ k := by
  have hn : (j : ℝ) + k = 5 := by exact_mod_cast e
  unfold θ step
  linear_combination (2*π/5)*hn

private theorem halfFix : diagonalAction halfIso halfPerm bipyramid = bipyramid := by
  have pair (j k : ℕ) (e : j + k = 5) :
      halfIso (bipyramid (pentRingIndex j)) = bipyramid (pentRingIndex k) := by
    rw [ringPoint,ringPoint,half_angle j k e]
    simp [halfIso_apply,turn,xyz,cos_two_pi_sub,sin_two_pi_sub]
  funext i
  rw [diagonalAction_apply]
  fin_cases i
  · change halfIso (bipyramid 1) = bipyramid 0
    norm_num [halfIso_apply,turn,xyz,bipyramid]
  · change halfIso (bipyramid 0) = bipyramid 1
    norm_num [halfIso_apply,turn,xyz,bipyramid]
  · exact pair 5 0 rfl
  · exact pair 4 1 rfl
  · exact pair 3 2 rfl
  · exact pair 2 3 rfl
  · exact pair 1 4 rfl

private theorem halfCritical (z : Plane) :
    diagonalAction halfIso halfPerm (criticalMode z) = criticalMode (halfPhase z) := by
  have pair (j k : ℕ) (e : j + k = 5) :
      halfIso (criticalMode z (pentRingIndex j)) =
        criticalMode (halfPhase z) (pentRingIndex k) := by
    have he : 2 * θ j = 2*π - (2*θ k) + 2*π := by rw [half_angle j k e]; ring
    rw [modePoint,modePoint,he,cos_add_two_pi,sin_add_two_pi,cos_two_pi_sub,sin_two_pi_sub]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [halfIso_apply,halfPhase,turn,xyz]; ring
  funext i
  rw [diagonalAction_apply]
  fin_cases i
  · change halfIso (criticalMode z 1) = criticalMode (halfPhase z) 0
    norm_num [criticalMode]
  · change halfIso (criticalMode z 0) = criticalMode (halfPhase z) 1
    norm_num [criticalMode]
  · exact pair 5 0 rfl
  · exact pair 4 1 rfl
  · exact pair 3 2 rfl
  · exact pair 2 3 rfl
  · exact pair 1 4 rfl

private theorem halfPhase_fix (r : ℝ) : halfPhase (0,r) = (0,r) := by simp [halfPhase]

private theorem halfChart {W : Family} {P : Profile} (h : Model W P) :
    ∀ᶠ p : Plane × ℝ in 𝓝 0,
    let X := pentChart (0,p.2) (W p.1 (0,p.2))
    ∀ i : Fin 7, turn 0 (-1) (-1) (X i) = X (Sym.swapIndex i) := by
  let F := fun p : Plane × ℝ => W p.1 (0,p.2)
  let L := diagonalCLM halfIso halfPerm
  have ha : AnalyticAt ℝ F 0 :=
    h.analyticW.comp_of_eq (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)) rfl
  have he : ∀ᶠ q : Plane in 𝓝 0, ∀ᶠ r : ℝ in 𝓝 0, F (q,r) - L (F (q,r)) = 0 := by
    filter_upwards [h.reduced] with q hq
    have hc : ContinuousAt halfPhase 0 := by
      change ContinuousAt (fun z : Plane => (-z.1,z.2)) _
      fun_prop
    have hf := localGeometricEqv hq halfPhase (halfPhase_fix 0) hc halfFix halfCritical
    have ht : Tendsto (fun r : ℝ => ((0,r) : Plane)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually hf] with r hr
    rw [halfPhase_fix] at hr
    exact sub_eq_zero.mpr hr
  have hu := uniform_germ (ha.sub ((L.analyticAt _).comp ha)) he
  filter_upwards [hu] with p hp
  have hw : diagonalAction halfIso halfPerm (F p) = F p := (sub_eq_zero.mp hp).symm
  have hx := actionChart halfPhase halfFix halfCritical (0,p.2) (F p)
  rw [halfPhase_fix,hw] at hx
  intro X i
  have hi : halfPerm (halfPerm i) = i := by fin_cases i <;> rfl
  have hf := congrFun hx (halfPerm i)
  rw [diagonalAction_apply,hi] at hf
  exact hf

theorem halfType_model {W : Family} {P : Profile} (h : Model W P) :
    ∀ᶠ p : Plane × ℝ in 𝓝 0, 0 < p.2 →
      Configuration (pentChart (0,p.2) (W p.1 (0,p.2))) →
      HasType (pentChart (0,p.2) (W p.1 (0,p.2))) C2 [1,2,2,2] := by
  have t : Tendsto (fun p : Plane × ℝ => (p.2,p.2⁻¹ • W p.1 (0,p.2)))
      (𝓝 0) (𝓝 0) := (continuous_snd.tendsto (0 : Plane × ℝ)).prodMk_nhds (ratio_zero h)
  filter_upwards [t.eventually (halfType h.minimum.1.1),halfChart h] with p ht hc
  intro hr hX
  have htype := ht hr
  dsimp only at htype
  rw [smul_inv_smul₀ hr.ne'] at htype
  exact htype hX hc

end Sphere.M617.Local
