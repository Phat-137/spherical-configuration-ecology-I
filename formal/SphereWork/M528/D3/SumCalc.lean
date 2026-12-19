import SphereWork.M528.D3.Helpers

/-!
# Finite-sum calculus helpers
-/

noncomputable section
open scoped BigOperators Topology
open Filter Set

namespace Sphere.Proofs.M528Work.D3
open Sphere Sphere.Tasks

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma two_ne_top_nat : (2 : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞) := by decide

lemma contDiffAt_sum_fin {k : ℕ} {f : Fin k → V → F} {x : V}
    (hf : ∀ i, ContDiffAt ℝ 2 (f i) x) :
    ContDiffAt ℝ 2 (fun y => ∑ i : Fin k, f i y) x := by
  classical
  have hgen : ∀ s : Finset (Fin k), ContDiffAt ℝ 2 (fun y => ∑ i ∈ s, f i y) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiffAt_const (c := (0 : F))
    | @insert a s ha ih =>
      have hsum : (fun y => ∑ i ∈ insert a s, f i y) =
          fun y => f a y + ∑ i ∈ s, f i y := by
        funext y; exact Finset.sum_insert ha
      rw [hsum]
      exact (hf a).add ih
  simpa using hgen Finset.univ

lemma contDiffOn_sum_fin {k : ℕ} {f : Fin k → V → F} {U : Set V}
    (hf : ∀ i, ContDiffOn ℝ 2 (f i) U) :
    ContDiffOn ℝ 2 (fun y => ∑ i : Fin k, f i y) U := by
  classical
  have hgen : ∀ s : Finset (Fin k), ContDiffOn ℝ 2 (fun y => ∑ i ∈ s, f i y) U := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiffOn_const (c := (0 : F))
    | @insert a s ha ih =>
      have hsum : (fun y => ∑ i ∈ insert a s, f i y) =
          fun y => f a y + ∑ i ∈ s, f i y := by
        funext y; exact Finset.sum_insert ha
      rw [hsum]
      exact (hf a).add ih
  simpa using hgen Finset.univ

lemma fderiv_sum_fin {k : ℕ} (f : Fin k → V → F) (z : V)
    (hf : ∀ i, DifferentiableAt ℝ (f i) z) :
    fderiv ℝ (fun y => ∑ i : Fin k, f i y) z = ∑ i : Fin k, fderiv ℝ (f i) z := by
  classical
  have hgen : ∀ s : Finset (Fin k),
      fderiv ℝ (fun y => ∑ i ∈ s, f i y) z = ∑ i ∈ s, fderiv ℝ (f i) z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hsum : (fun y => ∑ i ∈ insert a s, f i y) =
          fun y => f a y + ∑ i ∈ s, f i y := by
        funext y; exact Finset.sum_insert ha
      have hd_rest : DifferentiableAt ℝ (fun y => ∑ i ∈ s, f i y) z :=
        DifferentiableAt.fun_sum fun i _ => hf i
      have hfa : fderiv ℝ (fun y => f a y + ∑ i ∈ s, f i y) z =
          fderiv ℝ (f a) z + fderiv ℝ (fun y => ∑ i ∈ s, f i y) z :=
        fderiv_fun_add (hf a) hd_rest
      rw [hsum, hfa, Finset.sum_insert ha, ih]
  simpa using hgen Finset.univ

lemma fderiv_add_eventually {f g : V → ℝ} {z : V}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    fderiv ℝ (fun y => f y + g y) =ᶠ[𝓝 z] fun y => fderiv ℝ f y + fderiv ℝ g y := by
  filter_upwards [(hf.eventually two_ne_top_nat),
    (hg.eventually two_ne_top_nat)] with y hfy hgy
  have h1 : DifferentiableAt ℝ f y := hfy.differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ g y := hgy.differentiableAt (by norm_num)
  exact fderiv_fun_add h1 h2

lemma fderiv_fderiv_sum_fin {k : ℕ} (f : Fin k → V → ℝ) (z : V)
    (hf : ∀ i, ContDiffAt ℝ 2 (f i) z) :
    fderiv ℝ (fderiv ℝ (fun y => ∑ i : Fin k, f i y)) z =
      ∑ i : Fin k, fderiv ℝ (fderiv ℝ (f i)) z := by
  have hev : fderiv ℝ (fun y => ∑ i : Fin k, f i y) =ᶠ[𝓝 z]
      fun y => ∑ i : Fin k, fderiv ℝ (f i) y := by
    filter_upwards [Filter.eventually_all.mpr fun i => (hf i).eventually two_ne_top_nat] with y hy
    exact fderiv_sum_fin f y (fun i => (hy i).differentiableAt (by norm_num))
  rw [hev.fderiv_eq]
  refine fderiv_sum_fin (fun i y => fderiv ℝ (f i) y) z (fun i => ?_)
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ (f i)) z :=
    (hf i).fderiv_right (m := 1) (by norm_num)
  exact h1.differentiableAt (by norm_num)

lemma hessAt_sum_fin {k : ℕ} (f : Fin k → V → ℝ) {z : V}
    (hf : ∀ i, ContDiffAt ℝ 2 (f i) z) (v : V) :
    hessAt (fun y => ∑ i : Fin k, f i y) z v =
      ∑ i : Fin k, hessAt (f i) z v := by
  unfold hessAt
  have h := congrArg (fun L : V →L[ℝ] (V →L[ℝ] ℝ) => (L v) v)
    (fderiv_fderiv_sum_fin f z hf)
  simpa using h

lemma hessAt_add_sum_fin {k : ℕ} (g : V → ℝ) (c : Fin k → ℝ) (a : Fin k → V → ℝ)
    {z : V} (hg : ContDiffAt ℝ 2 g z) (ha : ∀ i, ContDiffAt ℝ 2 (a i) z) (v : V) :
    hessAt (fun y => g y + ∑ i : Fin k, c i * a i y) z v =
      hessAt g z v + ∑ i : Fin k, c i * hessAt (a i) z v := by
  have hlin : ∀ i, ContDiffAt ℝ 2 (fun y => c i * a i y) z := fun i =>
    contDiffAt_const.mul (ha i)
  have hsum : ContDiffAt ℝ 2 (fun y => ∑ i : Fin k, c i * a i y) z :=
    contDiffAt_sum_fin hlin
  have hev := fderiv_add_eventually (f := g) (g := fun y => ∑ i : Fin k, c i * a i y) hg hsum
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) z :=
    ((hg.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
  have hs1 : DifferentiableAt ℝ (fderiv ℝ (fun y => ∑ i : Fin k, c i * a i y)) z :=
    (((hsum.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num))
  have hsumh : hessAt (fun y => g y + ∑ i : Fin k, c i * a i y) z v =
      hessAt g z v + hessAt (fun y => ∑ i : Fin k, c i * a i y) z v := by
    unfold hessAt
    have hf := fderiv_fun_add hg1 hs1
    calc
      ((fderiv ℝ (fderiv ℝ (fun y => g y + ∑ i : Fin k, c i * a i y)) z) v) v
          = ((fderiv ℝ (fun y => fderiv ℝ g y +
              fderiv ℝ (fun y => ∑ i : Fin k, c i * a i y) y) z) v) v := by
            rw [hev.fderiv_eq]
      _ = ((fderiv ℝ (fderiv ℝ g) z +
              fderiv ℝ (fderiv ℝ (fun y => ∑ i : Fin k, c i * a i y)) z) v) v := by
            rw [hf]
      _ = ((fderiv ℝ (fderiv ℝ g) z) v) v +
            ((fderiv ℝ (fderiv ℝ (fun y => ∑ i : Fin k, c i * a i y)) z) v) v := by
            simp
  rw [hsumh]
  congr 1
  rw [hessAt_sum_fin (fun i => fun y => c i * a i y) hlin v]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold hessAt
  have hev2 : fderiv ℝ (fun y => c i * a i y) =ᶠ[𝓝 z]
      fun y => c i • fderiv ℝ (a i) y := by
    filter_upwards [(ha i).eventually two_ne_top_nat] with y hy
    exact fderiv_const_mul (hy.differentiableAt (by norm_num)) (c i)
  have hda : DifferentiableAt ℝ (fderiv ℝ (a i)) z :=
    (((ha i).fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
  have h2 : fderiv ℝ (fun y => c i • fderiv ℝ (a i) y) z =
      c i • fderiv ℝ (fderiv ℝ (a i)) z := by
    change fderiv ℝ (c i • fderiv ℝ (a i)) z = _
    rw [fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ (a i)) (c := c i)]
    rfl
  calc
    ((fderiv ℝ (fderiv ℝ (fun y => c i * a i y)) z) v) v
        = ((fderiv ℝ (fun y => c i • fderiv ℝ (a i) y) z) v) v := by
          rw [hev2.fderiv_eq]
    _ = ((c i • fderiv ℝ (fderiv ℝ (a i)) z) v) v := by
          rw [h2]
    _ = c i * ((fderiv ℝ (fderiv ℝ (a i)) z) v) v := by
          simp

end Sphere.Proofs.M528Work.D3

/-! ## Finset versions and norm bound -/

namespace Sphere.Proofs.M528Work.D3
open Sphere Sphere.Tasks

lemma norm_vec_sq_le_sum_sq {N : ℕ} (u : Vec N) :
    ‖u‖ ^ 2 ≤ ∑ r : Fin N, (u r) ^ 2 := by
  let S := Real.sqrt (∑ r : Fin N, (u r) ^ 2)
  have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
  have hS_sq : S ^ 2 = ∑ r : Fin N, (u r) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h_le : ‖u‖ ≤ S := by
    rw [pi_norm_le_iff_of_nonneg hS_nonneg]
    intro r
    have hsq : (u r) ^ 2 ≤ S ^ 2 := by
      rw [hS_sq]
      exact Finset.single_le_sum (f := fun j => (u j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (u r), sq_abs (u r)]
  nlinarith [norm_nonneg u]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma fderiv_sum_finset {k : ℕ} (s : Finset (Fin k)) (f : Fin k → V → F) (z : V)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    fderiv ℝ (fun y => ∑ i ∈ s, f i y) z = ∑ i ∈ s, fderiv ℝ (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun y => ∑ i ∈ insert a s, f i y) =
        fun y => f a y + ∑ i ∈ s, f i y := by
      funext y; exact Finset.sum_insert ha
    have hd_rest : DifferentiableAt ℝ (fun y => ∑ i ∈ s, f i y) z :=
      DifferentiableAt.fun_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfa : fderiv ℝ (fun y => f a y + ∑ i ∈ s, f i y) z =
        fderiv ℝ (f a) z + fderiv ℝ (fun y => ∑ i ∈ s, f i y) z :=
      fderiv_fun_add (hf a (Finset.mem_insert_self a s)) hd_rest
    rw [hsum, hfa, Finset.sum_insert ha, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma hessAt_sum_finset {k : ℕ} (s : Finset (Fin k)) (f : Fin k → V → ℝ) {z : V}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) z) (v : V) :
    hessAt (fun y => ∑ i ∈ s, f i y) z v =
      ∑ i ∈ s, hessAt (f i) z v := by
  unfold hessAt
  -- differentiate fderiv sum
  have hev : fderiv ℝ (fun y => ∑ i ∈ s, f i y) =ᶠ[𝓝 z]
      fun y => ∑ i ∈ s, fderiv ℝ (f i) y := by
    filter_upwards [Filter.eventually_all_finset s |>.mpr fun i hi =>
      (hf i hi).eventually two_ne_top_nat] with y hy
    exact fderiv_sum_finset s f y (fun i hi => (hy i hi).differentiableAt (by norm_num))
  rw [hev.fderiv_eq]
  have hsum := fderiv_sum_finset s (fun i y => fderiv ℝ (f i) y) z (fun i hi => by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ (f i)) z :=
      (hf i hi).fderiv_right (m := 1) (by norm_num)
    exact h1.differentiableAt (by norm_num))
  have h := congrArg (fun L : V →L[ℝ] (V →L[ℝ] ℝ) => (L v) v) hsum
  simpa using h

end Sphere.Proofs.M528Work.D3
