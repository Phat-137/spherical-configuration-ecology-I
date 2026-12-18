import SphereWork.M614.Slice

/-! Project the candidate polynomial off its prescribed linear term; the
remaining coefficients must meet every constraint in the slice. -/
noncomputable section
open scoped RealInnerProductSpace Topology
open Filter
namespace Sphere.Proofs.M614Work
open Sphere.Tasks

open Loc

def soft (r : Bool) : Block := if r then softY else softX
def variableT : Seq4 := .entries 1 (by decide) [.z,.fromInt 1]

theorem variableT_val (k : ℕ) : variableT.val k = if k = 1 then 1 else 0 := by
  rcases k with _|_|k <;> simp [variableT,Seq4.val,Seq4.entries,List.getD]

theorem fixed_mode (r : Bool) (i : Fin 7) :
    Fixed (soft r i) (criticalMode (axis r 1) i) := by
  cases r
  · exact fixed_softX i
  · exact fixed_softY i

def poly (v : Block) (t : ℝ) : Points 7 :=
  ∑ k ∈ Finset.range 6, t^k • coeffVec v k

def checkShort (x : Seq4) : Bool :=
  [6,7,8,9,10].all fun k => (x.num k).empty
def short (v : Triple) := checkShort v.x && checkShort v.y && checkShort v.z

def trialCheck (r : Bool) (v : Block) : Bool :=
  checkSeven (fun i => short (v i)) && checkSeven (fun i => Triple.check 0 (v i) .zero) &&
  checkStable (fun i => (v i).sub ((soft r i).scale variableT))

theorem short_poly {x : Seq4} (h : checkShort x = true) : Scalar 10 x.evalAt x := by
  apply x.polynomial
  intro k hlo hhi
  apply List.all_eq_true.mp h
  simp only [List.mem_cons,List.not_mem_nil]
  omega

theorem poly_coord (v : Block) (i : Fin 7) (j : Fin 3) (t : ℝ) :
    poly v t i j = ∑ k ∈ Finset.range 6, (v i).val k j*t^k := by
  unfold poly
  rw [Finset.sum_apply]
  change EuclideanSpace.proj j (∑ k ∈ Finset.range 6, (t^k • coeffVec v k) i) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => mul_comm (t^k) ((v i).val k j)

theorem poly_data {v : Block} {r : Bool} (h : trialCheck r v = true) (i : Fin 7) :
    VectorData 10 (fun t => poly v t i) (v i) := by
  simp only [trialCheck,Bool.and_eq_true] at h
  have hi := seven h.1.1 i
  simp only [short,Bool.and_eq_true] at hi
  exact ⟨(short_poly hi.1.1).congr_fun fun t => (poly_coord v i 0 t).symm,
    (short_poly hi.1.2).congr_fun fun t => (poly_coord v i 1 t).symm,
    (short_poly hi.2).congr_fun fun t => (poly_coord v i 2 t).symm⟩

theorem poly_analytic (v : Block) : AnalyticAt ℝ (poly v) 0 := by
  have h (n : ℕ) : AnalyticAt ℝ
      (fun t : ℝ => ∑ k ∈ Finset.range n, t^k • coeffVec v k) 0 := by
    induction n with
    | zero => simp only [Finset.range_zero,Finset.sum_empty]; exact analyticAt_const
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (((show AnalyticAt ℝ (fun t : ℝ => t) 0 from analyticAt_id).pow n).smul
        analyticAt_const)
  exact h 6

theorem poly_mode (r : Bool) (t : ℝ) :
    poly (fun i => (soft r i).scale variableT) t = criticalMode (axis r t) := by
  have he (k : ℕ) : coeffVec (fun i => (soft r i).scale variableT) k =
      variableT.val k • criticalMode (axis r 1) :=
    funext fun i => (fixed_mode r i).scale variableT k
  unfold poly
  rw [Finset.sum_eq_single_of_mem 1 (by decide : 1 ∈ Finset.range 6)]
  · rw [he, variableT_val,ite_eq_left rfl,one_smul,pow_one,mode_line r t]
  · intro k _ hk
    rw [he, variableT_val,ite_eq_right hk,zero_smul,smul_zero]

theorem poly_trial {v : Block} {r : Bool} (h : trialCheck r v = true) : Trial r (poly v) := by
  simp only [trialCheck,Bool.and_eq_true] at h
  refine ⟨poly_analytic v,?_,fun t => ?_⟩
  · unfold poly
    rw [Finset.sum_eq_single_of_mem 0 (by decide : 0 ∈ Finset.range 6),pow_zero,one_smul]
    · funext i
      change (v i).val 0 = 0
      rw [Triple.checked (seven h.1.2 i) (le_refl _)]
      apply ext3 <;> simp [Triple.val,Triple.zero,xyz_apply0,xyz_apply1,xyz_apply2]
    · intro k _ hk
      rw [zero_pow hk,zero_smul]
  · rw [← poly_mode r t]
    change _ ∈ stableSpace
    unfold poly
    rw [← Finset.sum_sub_distrib]
    apply stableSpace.sum_mem
    intro k hk
    rw [← smul_sub]
    apply stableSpace.smul_mem
    have hs := stable_checked h.2 (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    have he : coeffVec (fun i => (v i).sub ((soft r i).scale variableT)) k =
        coeffVec v k - coeffVec (fun i => (soft r i).scale variableT) k :=
      funext fun i => Triple.val_sub _ _ _
    rw [he] at hs
    exact hs

end Sphere.Proofs.M614Work
