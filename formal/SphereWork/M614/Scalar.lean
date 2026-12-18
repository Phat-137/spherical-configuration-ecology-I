import SphereWork.M614.Arithmetic

/-! Scalar operations transport Taylor data. Every reciprocal is validated by
multiplication up to the actual order of use. -/
noncomputable section
open scoped RealInnerProductSpace Topology
open Filter
namespace Sphere.Proofs.M614Work
open Sphere.Tasks

def Scalar (n : ℕ) (f : ℝ → ℝ) (x : Seq4) := TaylorData n f x.val

namespace Scalar
variable {n m : ℕ} {f g : ℝ → ℝ} {x y : Seq4}

theorem value0 (h : Scalar n f x) : f 0 = x.val 0 := TaylorData.at_zero h

theorem lower (hf : Scalar n f x) (h : m ≤ n) : Scalar m f x := TaylorData.of_le hf h

theorem eq_of_check (hf : Scalar n f x) (h : Seq4.check n x y = true) :
    Scalar n f y := TaylorData.rewrite hf (fun _ hk => Seq4.checked h hk)

theorem int (n : ℕ) (a : ℤ) : Scalar n (fun _ => (a:ℝ)) (Seq4.int a) :=
  (TaylorData.const n (a : ℝ)).rewrite fun k _ => by simp [Seq4.val_int]

theorem zero (n : ℕ) : Scalar n (fun _ => 0) .z := by
  simpa only [Int.cast_zero] using! int n 0

theorem one (n : ℕ) : Scalar n (fun _ => 1) .one := by
  simpa only [Int.cast_one] using! int n 1

theorem two (n : ℕ) : Scalar n (fun _ => 2) .two := by
  simpa only [Int.cast_ofNat] using! int n 2

theorem add (hf : Scalar n f x) (hg : Scalar n g y) :
    Scalar n (fun t => f t+g t) (x.add y) :=
  (TaylorData.add hf hg).rewrite fun k _ => (Seq4.val_add _ _ k).symm

theorem sub (hf : Scalar n f x) (hg : Scalar n g y) :
    Scalar n (fun t => f t-g t) (x.sub y) :=
  (TaylorData.sub hf hg).rewrite fun k _ => (Seq4.val_sub _ _ k).symm

theorem mul (hf : Scalar n f x) (hg : Scalar n g y) :
    Scalar n (fun t => f t*g t) (x.mul y) :=
  (TaylorData.mul hf hg).rewrite fun k _ => (Seq4.val_mul _ _ k).symm

theorem diff (hf : Scalar (n+1) f x) : Scalar n (deriv f) x.diff :=
  (TaylorData.derivData hf).rewrite fun k _ => (Seq4.val_diff x k).symm

theorem inv (hf : Scalar n f x) (h : Seq4.check n (x.mul y) .one = true) :
    Scalar n (fun t => (f t)⁻¹) y := by
  apply TaylorData.inv hf
  intro k hk
  rw [← Seq4.val_mul, Seq4.checked h hk]
  simp [Seq4.one]

theorem congr (hf : Scalar n f x) (he : g =ᶠ[𝓝 0] f) : Scalar n g x :=
  ⟨(TaylorData.smooth hf).congr_of_eventuallyEq he, fun k hk =>
    (tc_congr he k).trans (TaylorData.eq hf k hk)⟩

theorem congr_fun (hf : Scalar n f x) (he : ∀ t, f t = g t) : Scalar n g x :=
  hf.congr (Eventually.of_forall fun t => (he t).symm)

end Scalar

def Seq4.sum (f : Fin 7 → Seq4) :=
  (((((f 0 |>.add (f 1)).add (f 2)).add (f 3)).add (f 4)).add (f 5)).add (f 6)

theorem Seq4.val_sum (f : Fin 7 → Seq4) (k : ℕ) :
    (Seq4.sum f).val k = ∑ i, (f i).val k := by
  simp only [Seq4.sum, Seq4.val_add, Fin.sum_univ_seven]

theorem Scalar.sum {n : ℕ} {f : Fin 7 → ℝ → ℝ} {a : Fin 7 → Seq4}
    (h : ∀ i, Scalar n (f i) (a i)) :
    Scalar n (fun t => ∑ i, f i t) (Seq4.sum a) := by
  refine (TaylorData.sum (s := Finset.univ) (F := f) (P := fun i => (a i).val)
    (fun i _ => h i)).rewrite ?_
  exact fun k _ => (Seq4.val_sum a k).symm

def Seq4.evalAt (x : Seq4) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 6, x.val k * t^k

theorem Seq4.analytic (x : Seq4) : AnalyticAt ℝ x.evalAt 0 := by
  unfold Seq4.evalAt
  have he (n : ℕ) : AnalyticAt ℝ (fun t : ℝ => ∑ k ∈ Finset.range n, x.val k * t^k) 0 := by
    induction n with
    | zero => simp only [Finset.range_zero,Finset.sum_empty]; exact analyticAt_const
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (analyticAt_const.mul ((show AnalyticAt ℝ (fun t : ℝ => t) 0 from
        analyticAt_id).pow n))
  exact he 6

theorem Seq4.polynomial (x : Seq4) (h : ∀ k, 6 ≤ k → k ≤ 10 → (x.num k).empty = true) :
    Scalar 10 x.evalAt x := by
  have hm (i : ℕ) : TaylorData 10 (fun t : ℝ => x.val i*t^i)
      (fun k => if k = i then x.val i else 0) := by
    refine ⟨by fun_prop,fun k hk => ?_⟩
    rw [tc, iteratedDeriv_const_mul (x.val i)
      (show ContDiffAt ℝ k (fun t : ℝ => t^i) 0 by fun_prop),mul_div_assoc]
    change x.val i * tc (fun t => t^i) k = _
    rw [tc_pow]
    split <;> simp
  have he := TaylorData.sum (s := Finset.range 6) (fun i _ => hm i)
  apply he.rewrite
  intro k hk
  by_cases h6 : k < 6
  · simp [h6,Finset.sum_ite_eq]
  · have hz : x.val k = 0 := by rw [Seq4.val,Z4.val_empty (h k (by omega) hk),zero_div]
    simp [Finset.sum_ite_eq,h6,hz]

end Sphere.Proofs.M614Work
