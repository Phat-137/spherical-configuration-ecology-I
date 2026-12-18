import SphereWork.M614.Checker

/-!
The zero-order coefficient of a logarithm need never be computed. We
check the first ten coefficients of the derivative instead and compare
energies with the same value at the origin.
-/
noncomputable section
open scoped RealInnerProductSpace Topology
open Filter
namespace Sphere.Proofs.M614Work
open Sphere.Tasks

namespace ChartRows
variable {a a' : ChartRows} {g g' : Forces} {b r : Bool} {d d' : Seq4}

def energyTerm (b : Bool) (v : Block) (i j : Fin 7) (t : ℝ) :=
  if i < j then potential b ⟪Y (poly v t) i,Y (poly v t) j⟫ else 0

theorem energy_sum (b : Bool) (v : Block) :
    (fun t => H b (poly v t)) = fun t => ∑ i, ∑ j, energyTerm b v i j t := by
  funext t
  simp only [H,Energy,dot,Finset.sum_filter,energyTerm]

theorem Checks.edge_lt (h : Checks a g b r d) {i j : Fin 7} (hij : i < j) :
    ⟪Y (poly a.u 0) i,Y (poly a.u 0) j⟫ < 1 := by
  rw [(poly_trial h.trial).2.1,Y_zero]
  exact base_lt i j hij

theorem Checks.termData (h : Checks a g b r d) (i j : Fin 7) :
    TaylorData 10 (energyTerm b a.u i j) (tc (energyTerm b a.u i j)) := by
  refine ⟨?_,fun _ _ => rfl⟩
  unfold energyTerm
  by_cases hij : i < j
  · simp only [ite_eq_left hij]
    have ha : ContDiffAt ℝ (10:ℕ) (potential b) ⟪Y (poly a.u 0) i,Y (poly a.u 0) j⟫ :=
      (pot_analytic b (h.edge_lt hij)).contDiffAt
    exact ha.comp 0 (TaylorData.smooth (h.edgeValue i j))
  · simp only [ite_eq_right hij]
    exact contDiffAt_const

theorem Checks.termSlope (h : Checks a g b r d) (i j : Fin 7) :
    Scalar 9 (deriv (energyTerm b a.u i j)) (a.slope b i j) := by
  by_cases hij : i < j
  · have hi := h.inverseValue hij
    unfold energyTerm slope
    simp only [ite_eq_left hij]
    cases b
    · exact hi.diff
    · let e (t : ℝ) := ⟪Y (poly a.u t) i,Y (poly a.u t) j⟫
      have hd : Scalar 10 e (a.edge i j) := h.edgeValue i j
      have hs := TaylorData.smooth hd
      refine (hd.diff.mul (hi.lower (show 9 ≤ 10 by decide))).congr ?_
      have ht : e 0 < 1 := h.edge_lt hij
      filter_upwards [hs.eventually (by norm_num),hs.continuousAt.eventually (gt_mem_nhds ht)]
        with t ht' hlt
      have he := (ht'.differentiableAt (by norm_num)).hasDerivAt
      exact (((pot_hasDeriv true (t := e t) hlt).comp (h := e) t he).deriv).trans (mul_comm _ _)
  · unfold energyTerm slope
    simp only [ite_eq_right hij]
    exact (Scalar.zero 9).congr_fun fun t => (hasDerivAt_const t (0:ℝ)).deriv.symm

theorem Checks.energyData (h : Checks a g b r d) :
    TaylorData 10 (fun t => H b (poly a.u t)) (tc (fun t => H b (poly a.u t))) ∧
    Scalar 9 (deriv (fun t => H b (poly a.u t))) d := by
  have he := TaylorData.sum (s := Finset.univ) (F := fun i t => ∑ j, energyTerm b a.u i j t)
    (P := fun i k => ∑ j, tc (energyTerm b a.u i j) k)
    (fun i _ => TaylorData.sum (s := Finset.univ) (F := energyTerm b a.u i)
      (P := fun j => tc (energyTerm b a.u i j)) (fun j _ => h.termData i j))
  rw [energy_sum]
  refine ⟨⟨he.smooth,fun _ _ => rfl⟩,?_⟩
  apply Scalar.eq_of_check (x := a.totalSlope b) _ h.energy
  refine (TaylorData.derivData (n := 9) he).rewrite ?_
  intro k hk
  rw [totalSlope, Seq4.val_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Seq4.val_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (tc_deriv _ _).symm.trans (TaylorData.eq (h.termSlope i j) k hk)

theorem energy_limit {l : ℝ} (h : Checks a g b false d) (h' : Checks a' g' b true d')
    (hd : ∀ k ≤ 9, (d.sub d').val k = if k = 9 then 10*l else 0) :
    Tendsto (fun t => (H b (poly a.u t) - H b (poly a'.u t)) / t^10)
      (𝓝[>] (0:ℝ)) (𝓝 l) := by
  let f (t : ℝ) := H b (poly a.u t)
  let q (t : ℝ) := H b (poly a'.u t)
  have ha : TaylorData 10 (fun t => f t - q t) (fun k => if k = 10 then l else 0) := by
    apply (h.energyData.1.sub h'.energyData.1).rewrite
    rintro (_|k) hk
    · simp only [tc_zero,(poly_trial h.trial).2.1,(poly_trial h'.trial).2.1,sub_self]
      rfl
    · have hk' : k ≤ 9 := by omega
      have hdiff : ((k:ℝ)+1)*(tc f (k+1) - tc q (k+1)) = if k = 9 then 10*l else 0 := by
        rw [mul_sub,← tc_deriv,← tc_deriv, TaylorData.eq h.energyData.2 k hk',
          TaylorData.eq h'.energyData.2 k hk',← Seq4.val_sub,hd k hk']
      by_cases h9 : k = 9
      · subst k
        norm_num at hdiff ⊢
        exact hdiff
      · rw [ite_eq_right h9] at hdiff
        rw [ite_eq_right (show k + 1 ≠ 10 by omega)]
        exact (mul_eq_zero.mp hdiff).resolve_left (by positivity)
  have ht := ha.limit.add_const l
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [Finset.sum_eq_single_of_mem 10 (by decide : 10 ∈ Finset.range (10+1))]
  · simp [f,q]
    field_simp
    ring
  · intro k _ hk
    rw [ite_eq_right hk,zero_mul]

end ChartRows

end Sphere.Proofs.M614Work
