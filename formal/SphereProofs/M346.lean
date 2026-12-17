import SphereTasks.Part3
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section
namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

namespace M346Work

private lemma re_mul_conj_eq (u v : ℂ) (r : ℝ) (hu : ‖u‖ = r) (hv : ‖v‖ = r) :
    (u * starRingEnd ℂ v).re = r ^ 2 * Real.cos (Complex.arg u - Complex.arg v) := by
  have hure : u.re = r * Real.cos (Complex.arg u) := by
    have h := Complex.norm_mul_cos_arg u
    rw [hu] at h
    exact h.symm
  have huim : u.im = r * Real.sin (Complex.arg u) := by
    have h := Complex.norm_mul_sin_arg u
    rw [hu] at h
    exact h.symm
  have hvre : v.re = r * Real.cos (Complex.arg v) := by
    have h := Complex.norm_mul_cos_arg v
    rw [hv] at h
    exact h.symm
  have hvim : v.im = r * Real.sin (Complex.arg v) := by
    have h := Complex.norm_mul_sin_arg v
    rw [hv] at h
    exact h.symm
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, hure, huim, hvre, hvim]
  rw [Real.cos_sub]
  ring

private lemma four_unit_complex (z : Fin 4 → ℂ) (r : ℝ) (hr : 0 < r)
    (hnorm : ∀ i, ‖z i‖ = r)
    (hinner : ∀ i j, i ≠ j → (z i * starRingEnd ℂ (z j)).re ≤ 0) :
    ∃ (σ : Equiv.Perm (Fin 4)) (α : ℝ),
      ∀ j : Fin 4, z (σ j) = (r : ℂ) * Complex.exp (((α + (j.val : ℝ) * (Real.pi / 2)) * Complex.I)) := by
  let θ : Fin 4 → ℝ := fun i => Complex.arg (z i)
  have hθmem : ∀ i, -Real.pi < θ i ∧ θ i ≤ Real.pi := fun i => by
    have h := Complex.arg_mem_Ioc (z i)
    exact ⟨h.1, h.2⟩
  have hz_exp : ∀ i, z i = (r : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I) := fun i => by
    have h := Complex.norm_mul_exp_arg_mul_I (z i)
    rw [hnorm i] at h
    exact h.symm
  have hz_inj : Function.Injective z := by
    intro i j hij
    by_contra hne
    have h := hinner i j hne
    have hval : (z j * starRingEnd ℂ (z j)).re = r ^ 2 := by
      have hh := re_mul_conj_eq (z j) (z j) r (hnorm j) (hnorm j)
      rw [sub_self, Real.cos_zero, mul_one] at hh
      exact hh
    have hij' : z i = z j := hij
    rw [hij'] at h
    have hr2 : 0 < r ^ 2 := by positivity
    linarith
  have hθ_inj : Function.Injective θ := by
    intro i j hij
    apply hz_inj
    rw [hz_exp i, hz_exp j, hij]
  let σ : Equiv.Perm (Fin 4) := Tuple.sort θ
  have hmono : Monotone (θ ∘ σ) := Tuple.monotone_sort θ
  have hstrict : StrictMono (θ ∘ σ) := by
    intro i j hij
    have hle := hmono hij.le
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hσ : σ i = σ j := hθ_inj heq
      exact (ne_of_lt hij) (σ.injective hσ)
  let a := θ (σ 0)
  let b := θ (σ 1)
  let c := θ (σ 2)
  let d := θ (σ 3)
  have h01 : a < b := hstrict (by decide : (0 : Fin 4) < 1)
  have h12 : b < c := hstrict (by decide : (1 : Fin 4) < 2)
  have h23 : c < d := hstrict (by decide : (2 : Fin 4) < 3)
  have haz : (-Real.pi) < a ∧ a ≤ Real.pi := hθmem (σ 0)
  have hbz : (-Real.pi) < b ∧ b ≤ Real.pi := hθmem (σ 1)
  have hcz : (-Real.pi) < c ∧ c ≤ Real.pi := hθmem (σ 2)
  have hdz : (-Real.pi) < d ∧ d ≤ Real.pi := hθmem (σ 3)
  let g0 := b - a
  let g1 := c - b
  let g2 := d - c
  let g3 := a + 2 * Real.pi - d
  have hg0pos : 0 < g0 := by dsimp [g0]; linarith
  have hg1pos : 0 < g1 := by dsimp [g1]; linarith
  have hg2pos : 0 < g2 := by dsimp [g2]; linarith
  have hg3pos : 0 < g3 := by dsimp [g3]; linarith
  have hg0lt : g0 < 2 * Real.pi := by dsimp [g0]; linarith
  have hg1lt : g1 < 2 * Real.pi := by dsimp [g1]; linarith
  have hg2lt : g2 < 2 * Real.pi := by dsimp [g2]; linarith
  have hg3lt : g3 < 2 * Real.pi := by dsimp [g3]; linarith
  have hr2pos : 0 < r ^ 2 := by positivity
  have hcos0 : Real.cos g0 ≤ 0 := by
    have h := hinner (σ 1) (σ 0) (by
      intro he; have := σ.injective he; simp at this)
    have he := re_mul_conj_eq (z (σ 1)) (z (σ 0)) r (hnorm _) (hnorm _)
    have hd : θ (σ 1) - θ (σ 0) = g0 := rfl
    rw [hd] at he
    nlinarith
  have hcos1 : Real.cos g1 ≤ 0 := by
    have h := hinner (σ 2) (σ 1) (by
      intro he; have := σ.injective he; simp at this)
    have he := re_mul_conj_eq (z (σ 2)) (z (σ 1)) r (hnorm _) (hnorm _)
    have hd : θ (σ 2) - θ (σ 1) = g1 := rfl
    rw [hd] at he
    nlinarith
  have hcos2 : Real.cos g2 ≤ 0 := by
    have h := hinner (σ 3) (σ 2) (by
      intro he; have := σ.injective he; simp at this)
    have he := re_mul_conj_eq (z (σ 3)) (z (σ 2)) r (hnorm _) (hnorm _)
    have hd : θ (σ 3) - θ (σ 2) = g2 := rfl
    rw [hd] at he
    nlinarith
  have hcos3 : Real.cos g3 ≤ 0 := by
    have h := hinner (σ 0) (σ 3) (by
      intro he; have := σ.injective he; simp at this)
    have he := re_mul_conj_eq (z (σ 0)) (z (σ 3)) r (hnorm _) (hnorm _)
    have hd : θ (σ 0) - θ (σ 3) = a - d := rfl
    rw [hd] at he
    have hg3eq : g3 = (a - d) + 2 * Real.pi := by dsimp [g3]; ring
    rw [hg3eq, Real.cos_add_two_pi]
    nlinarith
  have hgeo : ∀ g : ℝ, 0 < g → Real.cos g ≤ 0 → Real.pi / 2 ≤ g := by
    intro g hg hcos
    by_contra hlt
    push Not at hlt
    have hpos : 0 < Real.cos g := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    linarith
  have hg0ge := hgeo g0 hg0pos hcos0
  have hg1ge := hgeo g1 hg1pos hcos1
  have hg2ge := hgeo g2 hg2pos hcos2
  have hg3ge := hgeo g3 hg3pos hcos3
  have hsum : g0 + g1 + g2 + g3 = 2 * Real.pi := by dsimp [g0, g1, g2, g3]; ring
  have hg0eq : g0 = Real.pi / 2 := by linarith
  have hg1eq : g1 = Real.pi / 2 := by linarith
  have hg2eq : g2 = Real.pi / 2 := by linarith
  have hg3eq : g3 = Real.pi / 2 := by linarith
  have hθ1 : θ (σ 1) = θ (σ 0) + Real.pi / 2 := by
    dsimp [g0] at hg0eq; dsimp [b, a] at hg0eq; linarith
  have hθ2 : θ (σ 2) = θ (σ 0) + Real.pi := by
    dsimp [g0, g1] at hg0eq hg1eq; dsimp [b, c, a] at hg0eq hg1eq; linarith
  have hθ3 : θ (σ 3) = θ (σ 0) + 3 * Real.pi / 2 := by
    dsimp [g0, g1, g2] at hg0eq hg1eq hg2eq
    dsimp [b, c, d, a] at hg0eq hg1eq hg2eq; linarith
  refine ⟨σ, θ (σ 0), fun j => ?_⟩
  have hθj : θ (σ j) = θ (σ 0) + (j.val : ℝ) * (Real.pi / 2) := by
    fin_cases j
    · simp
    · simpa using hθ1
    · have h2' : θ (σ 2) = θ (σ 0) + 2 * (Real.pi / 2) := by linarith
      simpa using h2'
    · have h3' : θ (σ 3) = θ (σ 0) + 3 * (Real.pi / 2) := by linarith
      simpa using h3'
  have h := hz_exp (σ j)
  rw [hθj] at h
  rw [h]
  congr 2
  push_cast
  ring


private lemma inner_eq_sum_fin3 (x y : E) : ⟪x, y⟫ = ∑ a : Fin 3, x.ofLp a * y.ofLp a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_sq_xyz (x y z : ℝ) : ‖xyz x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin3, Fin.sum_univ_three]
  have h0 : (xyz x y z).ofLp 0 = x := rfl
  have h1 : (xyz x y z).ofLp 1 = y := rfl
  have h2 : (xyz x y z).ofLp 2 = z := rfl
  rw [h0, h1, h2]
  ring

private def stdBasis (k : Fin 3) : E :=
  WithLp.toLp 2 fun j : Fin 3 => if j = k then (1 : ℝ) else 0

private lemma inner_stdBasis (x : E) (k : Fin 3) : inner ℝ x (stdBasis k) = x.ofLp k := by
  rw [PiLp.inner_apply]
  fin_cases k <;> simp [stdBasis]

private lemma norm_stdBasis (k : Fin 3) : ‖stdBasis k‖ = 1 := by
  have hsq : ‖stdBasis k‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_stdBasis]
    fin_cases k <;> simp [stdBasis]
  nlinarith [norm_nonneg (stdBasis k)]

private lemma orth_map_unit_to_z (e : E) (he : ‖e‖ = 1) : ∃ Q : O, Q e = stdBasis 2 := by
  let e2 := stdBasis 2
  by_cases h : e = e2
  · exact ⟨LinearIsometryEquiv.refl ℝ E, h⟩
  · let d := e - e2
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr h
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
    let u := (‖d‖⁻¹) • d
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), inv_mul_cancel₀ hd_pos.ne']
    have hu_sq : inner ℝ u u = 1 := by
      rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    let R : O :=
      { toFun := fun x => x - (2 * inner ℝ x u) • u
        invFun := fun x => x - (2 * inner ℝ x u) • u
        left_inv := fun x => by
          dsimp only
          have hin : inner ℝ (x - (2 * inner ℝ x u) • u) u = -inner ℝ x u := by
            rw [inner_sub_left, real_inner_smul_left, hu_sq]
            ring
          rw [hin]
          simp only [mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
        right_inv := fun x => by
          dsimp only
          have hin : inner ℝ (x - (2 * inner ℝ x u) • u) u = -inner ℝ x u := by
            rw [inner_sub_left, real_inner_smul_left, hu_sq]
            ring
          rw [hin]
          simp only [mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
        map_add' := fun x y => by
          rw [inner_add_left]
          simp only [mul_add, add_smul]
          abel
        map_smul' := fun r x => by
          rw [real_inner_smul_left]
          simp only [RingHom.id_apply, smul_sub, smul_smul]
          congr 2; ring
        norm_map' := fun x => by
          let c : ℝ := 2 * inner ℝ x u
          have h1 : inner ℝ (c • u) (c • u) = c ^ 2 := by
            rw [real_inner_smul_left, real_inner_smul_right, hu_sq]
            ring
          have h2 : inner ℝ x (c • u) = c * inner ℝ x u := real_inner_smul_right x u c
          have h3 : inner ℝ (c • u) x = c * inner ℝ x u := by
            rw [real_inner_comm]
            exact h2
          have hsq : ‖x - c • u‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
            rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3]
            dsimp [c]
            ring
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
    refine ⟨R, ?_⟩
    have hd_sq : ‖d‖ ^ 2 = 2 * inner ℝ e d := by
      have he2 : ‖e2‖ = 1 := norm_stdBasis 2
      have h1 : ‖d‖ ^ 2 = inner ℝ e e - 2 * inner ℝ e e2 + inner ℝ e2 e2 := by
        dsimp [d]
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_comm e2 e]
        ring
      have h2 : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
      have h3 : inner ℝ e2 e2 = 1 := by rw [real_inner_self_eq_norm_sq, he2, one_pow]
      have h4 : inner ℝ e d = inner ℝ e e - inner ℝ e e2 := by dsimp [d]; rw [inner_sub_right]
      linarith only [h1, h2, h3, h4]
    have hcoeff : 2 * inner ℝ e u = ‖d‖ := by
      dsimp [u]
      rw [real_inner_smul_right]
      have : 2 * (‖d‖⁻¹ * inner ℝ e d) = ‖d‖⁻¹ * (2 * inner ℝ e d) := by ring
      rw [this, ← hd_sq, sq, ← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
    calc R e = e - (2 * inner ℝ e u) • u := rfl
      _ = e - ‖d‖ • ((‖d‖⁻¹) • d) := by rw [hcoeff]
      _ = e - d := by rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
      _ = e2 := sub_sub_cancel e e2

private noncomputable def mkRotOrth (c0 s0 : ℝ) (hcs : c0 ^ 2 + s0 ^ 2 = 1) : O where
  toFun := fun v => xyz (c0 * v.ofLp 0 - s0 * v.ofLp 1) (s0 * v.ofLp 0 + c0 * v.ofLp 1) (v.ofLp 2)
  invFun := fun v => xyz (c0 * v.ofLp 0 + s0 * v.ofLp 1) (-s0 * v.ofLp 0 + c0 * v.ofLp 1) (v.ofLp 2)
  map_add' := fun x y => by
    ext a
    rcases a with ⟨a, ha⟩; interval_cases a <;> simp [xyz] <;> ring
  map_smul' := fun r x => by
    ext a
    rcases a with ⟨a, ha⟩; interval_cases a <;> simp [xyz] <;> ring
  left_inv := fun x => by
    ext a
    rcases a with ⟨a, ha⟩; interval_cases a
    · simp only [xyz, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc c0 * (c0 * x.ofLp 0 - s0 * x.ofLp 1) + s0 * (s0 * x.ofLp 0 + c0 * x.ofLp 1)
          = (c0 ^ 2 + s0 ^ 2) * x.ofLp 0 := by ring
        _ = x.ofLp 0 := by rw [hcs, one_mul]
    · simp only [xyz, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc -s0 * (c0 * x.ofLp 0 - s0 * x.ofLp 1) + c0 * (s0 * x.ofLp 0 + c0 * x.ofLp 1)
          = (c0 ^ 2 + s0 ^ 2) * x.ofLp 1 := by ring
        _ = x.ofLp 1 := by rw [hcs, one_mul]
    · rfl
  right_inv := fun x => by
    ext a
    rcases a with ⟨a, ha⟩; interval_cases a
    · simp only [xyz, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc c0 * (c0 * x.ofLp 0 + s0 * x.ofLp 1) - s0 * (-s0 * x.ofLp 0 + c0 * x.ofLp 1)
          = (c0 ^ 2 + s0 ^ 2) * x.ofLp 0 := by ring
        _ = x.ofLp 0 := by rw [hcs, one_mul]
    · simp only [xyz, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc s0 * (c0 * x.ofLp 0 + s0 * x.ofLp 1) + c0 * (-s0 * x.ofLp 0 + c0 * x.ofLp 1)
          = (c0 ^ 2 + s0 ^ 2) * x.ofLp 1 := by ring
        _ = x.ofLp 1 := by rw [hcs, one_mul]
    · rfl
  norm_map' := fun x => by
    change ‖xyz (c0 * x.ofLp 0 - s0 * x.ofLp 1) (s0 * x.ofLp 0 + c0 * x.ofLp 1) (x.ofLp 2)‖ = ‖x‖
    have hx : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin3, Fin.sum_univ_three]
      ring
    have h2 : ‖xyz (c0 * x.ofLp 0 - s0 * x.ofLp 1) (s0 * x.ofLp 0 + c0 * x.ofLp 1) (x.ofLp 2)‖ ^ 2 =
        ‖x‖ ^ 2 := by
      rw [norm_sq_xyz, hx]
      calc (c0 * x.ofLp 0 - s0 * x.ofLp 1) ^ 2 + (s0 * x.ofLp 0 + c0 * x.ofLp 1) ^ 2 + x.ofLp 2 ^ 2
          = (c0 ^ 2 + s0 ^ 2) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) + x.ofLp 2 ^ 2 := by ring
        _ = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by rw [hcs, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

private noncomputable def mkFlipOrth : O where
  toFun := fun v => xyz (v.ofLp 1) (v.ofLp 0) (v.ofLp 2)
  invFun := fun v => xyz (v.ofLp 1) (v.ofLp 0) (v.ofLp 2)
  map_add' := fun x y => by
    ext a
    rcases a with ⟨a, ha⟩; interval_cases a <;> rfl
  map_smul' := fun r x => by
    ext a
    rcases a with ⟨a, ha⟩; interval_cases a <;> rfl
  left_inv := fun x => by
    ext a
    rcases a with ⟨a, ha⟩; interval_cases a <;> rfl
  right_inv := fun x => by
    ext a
    rcases a with ⟨a, ha⟩; interval_cases a <;> rfl
  norm_map' := fun x => by
    change ‖xyz (x.ofLp 1) (x.ofLp 0) (x.ofLp 2)‖ = ‖x‖
    have hx : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin3, Fin.sum_univ_three]
      ring
    have h2 : ‖xyz (x.ofLp 1) (x.ofLp 0) (x.ofLp 2)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_xyz, hx]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

private lemma mkRotOrth_apply_cplx (u : ℂ) (hu : ‖u‖ = 1) (r z : ℝ) (ξ : ℂ) :
    mkRotOrth u.re u.im (by
        have h2 : Complex.normSq u = 1 := by rw [← Complex.sq_norm, hu, one_pow]
        simpa [Complex.normSq_apply, sq] using h2)
      (xyz (r * ξ.re) (r * ξ.im) z) =
      xyz (r * (u * ξ).re) (r * (u * ξ).im) z := by
  ext a
  rcases a with ⟨_ | _ | _ | _, ha⟩
  · simp [mkRotOrth, xyz, Complex.mul_re]; ring
  · simp [mkRotOrth, xyz, Complex.mul_im]; ring
  · simp [mkRotOrth, xyz]
  · omega

private lemma mkFlipOrth_apply_cplx (r z : ℝ) (ξ : ℂ) :
    mkFlipOrth (xyz (r * ξ.re) (r * ξ.im) z) =
      xyz (r * (Complex.I * starRingEnd ℂ ξ).re) (r * (Complex.I * starRingEnd ℂ ξ).im) z := by
  ext a
  rcases a with ⟨_ | _ | _ | _, ha⟩
  · simp [mkFlipOrth, xyz]
  · simp [mkFlipOrth, xyz]
  · simp [mkFlipOrth, xyz]
  · omega

private lemma root4_mul_mem (a b : ℂ)
    (ha : a = 1 ∨ a = Complex.I ∨ a = -1 ∨ a = -Complex.I)
    (hb : b = 1 ∨ b = Complex.I ∨ b = -1 ∨ b = -Complex.I) :
    a * b = 1 ∨ a * b = Complex.I ∨ a * b = -1 ∨ a * b = -Complex.I := by
  have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    simp [hI2]

private lemma root4_conj_mem (a : ℂ)
    (ha : a = 1 ∨ a = Complex.I ∨ a = -1 ∨ a = -Complex.I) :
    starRingEnd ℂ a = 1 ∨ starRingEnd ℂ a = Complex.I ∨
      starRingEnd ℂ a = -1 ∨ starRingEnd ℂ a = -Complex.I := by
  rcases ha with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · simp

private lemma root4_norm (a : ℂ)
    (ha : a = 1 ∨ a = Complex.I ∨ a = -1 ∨ a = -Complex.I) : ‖a‖ = 1 := by
  rcases ha with rfl | rfl | rfl | rfl <;> simp

private lemma quadrant_shift (w : ℂ) :
    ∃ ζ : ℂ, (ζ = 1 ∨ ζ = Complex.I ∨ ζ = -1 ∨ ζ = -Complex.I) ∧
      0 ≤ (w * ζ).re ∧ 0 ≤ (w * ζ).im := by
  by_cases hpp : 0 ≤ w.re ∧ 0 ≤ w.im
  · exact ⟨1, Or.inl rfl, by simpa using hpp⟩
  · by_cases hnp : w.re ≤ 0 ∧ 0 ≤ w.im
    · refine ⟨-Complex.I, Or.inr (Or.inr (Or.inr rfl)), ?_, ?_⟩
      · simpa [Complex.mul_re] using hnp.2
      · simpa [Complex.mul_im] using hnp.1
    · by_cases hnn : w.re ≤ 0 ∧ w.im ≤ 0
      · refine ⟨-1, Or.inr (Or.inr (Or.inl rfl)), ?_, ?_⟩
        · simpa using hnn.1
        · simpa using hnn.2
      · refine ⟨Complex.I, Or.inr (Or.inl rfl), ?_, ?_⟩
        · have him : w.im ≤ 0 := by
            by_contra h
            push Not at h
            by_cases hre : 0 ≤ w.re
            · exact hpp ⟨hre, h.le⟩
            · exact hnp ⟨le_of_not_ge hre, h.le⟩
          simpa [Complex.mul_re] using him
        · have hre : 0 ≤ w.re := by
            by_contra h
            push Not at h
            by_cases him : 0 ≤ w.im
            · exact hnp ⟨h.le, him⟩
            · exact hnn ⟨h.le, le_of_not_ge him⟩
          simpa [Complex.mul_im] using hre

private lemma cos_sin_arccos_pair (w : ℂ) (hw : ‖w‖ = 1) (hre : 0 ≤ w.re) (him : 0 ≤ w.im) :
    let θ := Real.arccos w.re
    0 ≤ θ ∧ θ ≤ Real.pi / 2 ∧ Real.cos θ = w.re ∧ Real.sin θ = w.im := by
  intro θ
  have hnormSq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h2 : Complex.normSq w = 1 := by rw [← Complex.sq_norm, hw, one_pow]
    simpa [Complex.normSq_apply, sq] using h2
  have hle1 : w.re ≤ 1 := by nlinarith [sq_nonneg w.im]
  have hm1 : -1 ≤ w.re := by linarith
  have hcos : Real.cos θ = w.re := Real.cos_arccos hm1 hle1
  have hsin : Real.sin θ = w.im := by
    have hs := Real.sin_arccos w.re
    have him_sq : 1 - w.re ^ 2 = w.im ^ 2 := by linarith
    rw [him_sq, Real.sqrt_sq him] at hs
    exact hs
  have h0 : 0 ≤ θ := Real.arccos_nonneg w.re
  have hpi : θ ≤ Real.pi := Real.arccos_le_pi w.re
  have hlepi2 : θ ≤ Real.pi / 2 := by
    refine (Real.strictAntiOn_cos.le_iff_ge ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨h0, hpi⟩).mp ?_
    rw [Real.cos_pi_div_two, hcos]
    exact hre
  exact ⟨h0, hlepi2, hcos, hsin⟩

private lemma root4_to_fin4 (ζ : ℂ)
    (hζ : ζ = 1 ∨ ζ = Complex.I ∨ ζ = -1 ∨ ζ = -Complex.I) :
    ∃ m : Fin 4,
      Real.cos ((m.1 : ℝ) * (Real.pi / 2)) = ζ.re ∧
      Real.sin ((m.1 : ℝ) * (Real.pi / 2)) = ζ.im := by
  rcases hζ with rfl | rfl | rfl | rfl
  · refine ⟨0, ?_, ?_⟩
    · change Real.cos (0 * (Real.pi / 2)) = (1 : ℂ).re
      rw [zero_mul, Real.cos_zero, Complex.one_re]
    · change Real.sin (0 * (Real.pi / 2)) = (1 : ℂ).im
      rw [zero_mul, Real.sin_zero, Complex.one_im]
  · refine ⟨1, ?_, ?_⟩
    · change Real.cos (1 * (Real.pi / 2)) = Complex.I.re
      rw [one_mul, Real.cos_pi_div_two, Complex.I_re]
    · change Real.sin (1 * (Real.pi / 2)) = Complex.I.im
      rw [one_mul, Real.sin_pi_div_two, Complex.I_im]
  · refine ⟨2, ?_, ?_⟩
    · change Real.cos ((2 : ℝ) * (Real.pi / 2)) = (-1 : ℂ).re
      rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Complex.neg_re,
        Complex.one_re]
    · change Real.sin ((2 : ℝ) * (Real.pi / 2)) = (-1 : ℂ).im
      rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.sin_pi, Complex.neg_im,
        Complex.one_im, neg_zero]
  · refine ⟨3, ?_, ?_⟩
    · change Real.cos ((3 : ℝ) * (Real.pi / 2)) = (-Complex.I).re
      rw [show (3 : ℝ) * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, Real.sin_pi, neg_zero, Complex.neg_re, Complex.I_re, neg_zero]
    · change Real.sin ((3 : ℝ) * (Real.pi / 2)) = (-Complex.I).im
      rw [show (3 : ℝ) * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two, Real.cos_pi, Complex.neg_im, Complex.I_im]

private def P4 (ζ : ℂ) : Prop :=
  ζ = 1 ∨ ζ = Complex.I ∨ ζ = -1 ∨ ζ = -Complex.I

private lemma P4.mul {a b : ℂ} (ha : P4 a) (hb : P4 b) : P4 (a * b) :=
  root4_mul_mem a b ha hb

private lemma P4.conj {a : ℂ} (ha : P4 a) : P4 (starRingEnd ℂ a) :=
  root4_conj_mem a ha

private lemma P4.norm {a : ℂ} (ha : P4 a) : ‖a‖ = 1 := root4_norm a ha

private lemma P4.I : P4 Complex.I := Or.inr (Or.inl rfl)

private lemma P4.conj_mul_self {a : ℂ} (ha : P4 a) : starRingEnd ℂ a * a = 1 := by
  rcases ha with rfl | rfl | rfl | rfl <;> simp

private lemma P4.mul_conj_self {a : ℂ} (ha : P4 a) : a * starRingEnd ℂ a = 1 := by
  rw [mul_comm]; exact P4.conj_mul_self ha

private def qexp (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

private lemma qexp_add (x y : ℝ) : qexp (x + y) = qexp x * qexp y := by
  unfold qexp
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma qexp_neg (x : ℝ) : qexp (-x) = starRingEnd ℂ (qexp x) := by
  unfold qexp
  have h : ((-x : ℝ) : ℂ) * Complex.I = starRingEnd ℂ (((x : ℝ) : ℂ) * Complex.I) := by
    simp [map_mul, Complex.conj_I]
  rw [h, Complex.exp_conj]

private lemma qexp_re (x : ℝ) : (qexp x).re = Real.cos x := by
  unfold qexp
  rw [Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re]

private lemma qexp_im (x : ℝ) : (qexp x).im = Real.sin x := by
  unfold qexp
  rw [Complex.exp_mul_I]
  simp [Complex.sin_ofReal_re]

private lemma qexp_zero : qexp 0 = 1 := by
  simp [qexp]

private lemma qexp_pi_div_two : qexp (Real.pi / 2) = Complex.I := by
  unfold qexp
  have h : ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.exp_pi_div_two_mul_I

private lemma qexp_pi : qexp Real.pi = -1 := by
  unfold qexp
  have h : ((Real.pi : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) * Complex.I := rfl
  exact Complex.exp_pi_mul_I

private lemma qexp_norm (x : ℝ) : ‖qexp x‖ = 1 := by
  unfold qexp
  exact Complex.norm_exp_ofReal_mul_I x

private lemma qexp_conj_mul_self (x : ℝ) : starRingEnd ℂ (qexp x) * qexp x = 1 := by
  rw [← qexp_neg, ← qexp_add]
  have : -x + x = 0 := by ring
  rw [this, qexp_zero]

private lemma P4.quarter_mem (j : Fin 4) : P4 (qexp ((j.val : ℝ) * (Real.pi / 2))) := by
  rcases j with ⟨j, hj⟩
  interval_cases j
  · left
    change qexp ((0 : ℝ) * (Real.pi / 2)) = 1
    rw [zero_mul, qexp_zero]
  · right; left
    change qexp ((1 : ℝ) * (Real.pi / 2)) = Complex.I
    rw [one_mul, qexp_pi_div_two]
  · right; right; left
    change qexp ((2 : ℝ) * (Real.pi / 2)) = -1
    rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi / 2 by ring, qexp_add,
      qexp_pi_div_two, Complex.I_mul_I]
  · right; right; right
    change qexp ((3 : ℝ) * (Real.pi / 2)) = -Complex.I
    rw [show (3 : ℝ) * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring, qexp_add,
      qexp_pi, qexp_pi_div_two]
    ring

private lemma P4.exists_quarter {ζ : ℂ} (hζ : P4 ζ) :
    ∃ j : Fin 4, ζ = qexp ((j.val : ℝ) * (Real.pi / 2)) := by
  obtain ⟨j, hc, hs⟩ := root4_to_fin4 ζ hζ
  refine ⟨j, ?_⟩
  apply Complex.ext
  · rw [qexp_re, hc]
  · rw [qexp_im, hs]

private lemma unit_re_sq_add_im_sq {u : ℂ} (hu : ‖u‖ = 1) : u.re ^ 2 + u.im ^ 2 = 1 := by
  have h2 : Complex.normSq u = 1 := by rw [← Complex.sq_norm, hu, one_pow]
  simpa [Complex.normSq_apply, sq] using h2

private lemma unit_mul_conj {u : ℂ} (hu : ‖u‖ = 1) : u * starRingEnd ℂ u = 1 := by
  rw [Complex.mul_conj]
  have h2 : Complex.normSq u = 1 := by rw [← Complex.sq_norm, hu, one_pow]
  simp [h2]

private lemma unit_conj_mul {u : ℂ} (hu : ‖u‖ = 1) : starRingEnd ℂ u * u = 1 := by
  rw [mul_comm]; exact unit_mul_conj hu

private lemma exp_split (α x : ℝ) :
    Complex.exp (((α + x : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((α : ℂ) * Complex.I) * Complex.exp ((x : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring


theorem verifiedM346_aux (hM336 : M336) (hM338 : M338) (hM307 : M307) : M346 := by
  intro X hcap hbest
  have hcap0 : capped8 X := hcap
  change (Configuration X ∧ Design2 X) ∧ MaxLe X (1 / 3) at hcap
  obtain ⟨⟨hcfg, hD2⟩, hmax⟩ := hcap
  obtain ⟨Y, Z, hbl, hbeta_le⟩ := hM336 X 1 hcap0 hbest
  have hbl0 : bestLayers X Y Z 1 := hbl
  obtain ⟨hcap', hbest', hnorm, hsortY, hsortZ⟩ := hbl
  obtain ⟨⟨σ, hYσ, hZσ⟩, hcYsq, hcZ⟩ := hnorm
  rcases hM338 X Y Z 1 hbl0 with ⟨hbetaSum, hlenDev, haxBound, hcentBound⟩
  -- betaSum nonnegative and zero
  have hYS : 0 ≤ betaSum Y := Finset.sum_nonneg fun i _ => sq_nonneg (beta4 Y i)
  have hZS : 0 ≤ betaSum Z := Finset.sum_nonneg fun i _ => sq_nonneg (beta4 Z i)
  have hsum0 : betaSum Y + betaSum Z = 0 := by
    have h := hbetaSum
    norm_num at h
    exact h
  have hY0 : betaSum Y = 0 := le_antisymm (by linarith) hYS
  have hZ0 : betaSum Z = 0 := le_antisymm (by linarith) hZS
  have hbetaY : ∀ a : Fin 3, beta4 Y a = 0 := fun a => by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (beta4 Y i))).mp hY0 a (Finset.mem_univ a)
    exact sq_eq_zero_iff.mp h
  have hbetaZ : ∀ a : Fin 3, beta4 Z a = 0 := fun a => by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (beta4 Z i))).mp hZ0 a (Finset.mem_univ a)
    exact sq_eq_zero_iff.mp h
  -- norms of layers
  have hYnorm : ∀ i : Fin 4, ‖Y i‖ = Real.sqrt 3 := by
    intro i
    rw [hYσ i, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3), hcfg.2,
      mul_one]
  have hZnorm : ∀ i : Fin 4, ‖Z i‖ = Real.sqrt 3 := by
    intro i
    rw [hZσ i, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3), hcfg.2,
      mul_one]
  -- center inner products with each layer
  have hcenterY : ∀ i : Fin 4, ⟪center4 Y, Y i⟫ = ‖center4 Y‖ ^ 2 := by
    intro i
    have hexp := (hM307 Y (Real.sqrt 3) hYnorm).1 i
    rw [hexp, inner_add_right, inner_sum]
    have hsum : ∑ a : Fin 3, ⟪center4 Y, signs4 i a • axis4 Y a⟫ = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [inner_smul_right]
      have hb : ⟪center4 Y, axis4 Y a⟫ = beta4 Y a := rfl
      rw [hb, hbetaY a, mul_zero]
    rw [hsum, add_zero]
    exact real_inner_self_eq_norm_sq (center4 Y)
  have hcenterZ : ∀ i : Fin 4, ⟪center4 Z, Z i⟫ = ‖center4 Z‖ ^ 2 := by
    intro i
    have hexp := (hM307 Z (Real.sqrt 3) hZnorm).1 i
    rw [hexp, inner_add_right, inner_sum]
    have hsum : ∑ a : Fin 3, ⟪center4 Z, signs4 i a • axis4 Z a⟫ = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [inner_smul_right]
      have hb : ⟪center4 Z, axis4 Z a⟫ = beta4 Z a := rfl
      rw [hb, hbetaZ a, mul_zero]
    rw [hsum, add_zero]
    exact real_inner_self_eq_norm_sq (center4 Z)
  have hcYnorm : ‖center4 Y‖ = 1 := by
    have hnon : 0 ≤ ‖center4 Y‖ := norm_nonneg _
    nlinarith
  have hcZsq : ‖center4 Z‖ ^ 2 = 1 := by
    rw [hcZ, norm_neg, hcYsq]
  have hYinner_c : ∀ i : Fin 4, ⟪center4 Y, Y i⟫ = 1 := by
    intro i; rw [hcenterY i, hcYsq]
  have hZinner_c : ∀ i : Fin 4, ⟪center4 Y, Z i⟫ = -1 := by
    intro i
    have h := hcenterZ i
    rw [hcZsq] at h
    rw [hcZ, inner_neg_left] at h
    linarith
  -- map unit center to z-axis
  let c := center4 Y
  have hc_norm : ‖c‖ = 1 := hcYnorm
  obtain ⟨Q0, hQ0c⟩ := orth_map_unit_to_z c hc_norm
  let Xn : Points 8 := fun k => Q0 (X k)
  have hXn_inj : Function.Injective Xn := by
    intro i j hij
    exact hcfg.1 (Q0.injective hij)
  have hXn_norm : ∀ k : Fin 8, ‖Xn k‖ = 1 := by
    intro k
    change ‖Q0 (X k)‖ = 1
    rw [Q0.norm_map, hcfg.2 k]
  -- coordinate z at top/bottom
  have hinner_Xc_top : ∀ i : Fin 4, ⟪X (σ (Fin.castAdd 4 i)), c⟫ = 1 / Real.sqrt 3 := by
    intro i
    have h := hYinner_c i
    rw [hYσ i] at h
    rw [inner_smul_right] at h
    have hs : (Real.sqrt 3 : ℝ) ≠ 0 := by positivity
    rw [real_inner_comm]
    rw [eq_div_iff hs]
    linarith
  have hinner_Xc_bot : ∀ j : Fin 4, ⟪X (σ (Fin.natAdd 4 j)), c⟫ = -(1 / Real.sqrt 3) := by
    intro j
    have h := hZinner_c j
    rw [hZσ j] at h
    rw [inner_smul_right] at h
    have hs : (Real.sqrt 3 : ℝ) ≠ 0 := by positivity
    rw [real_inner_comm]
    have hneg : ⟪c, X (σ (Fin.natAdd 4 j))⟫ = -1 / Real.sqrt 3 := by
      rw [eq_div_iff hs]
      linarith
    rw [hneg]
    ring
  have htop_z : ∀ i : Fin 4, (Xn (σ (Fin.castAdd 4 i))).ofLp 2 = 1 / Real.sqrt 3 := by
    intro i
    rw [show (Xn (σ (Fin.castAdd 4 i))).ofLp 2 = ⟪Xn (σ (Fin.castAdd 4 i)), stdBasis 2⟫ from
      (inner_stdBasis _ 2).symm]
    change ⟪Q0 (X (σ (Fin.castAdd 4 i))), stdBasis 2⟫ = _
    rw [← hQ0c, Q0.inner_map_map]
    exact hinner_Xc_top i
  have hbot_z : ∀ j : Fin 4, (Xn (σ (Fin.natAdd 4 j))).ofLp 2 = -(1 / Real.sqrt 3) := by
    intro j
    rw [show (Xn (σ (Fin.natAdd 4 j))).ofLp 2 = ⟪Xn (σ (Fin.natAdd 4 j)), stdBasis 2⟫ from
      (inner_stdBasis _ 2).symm]
    change ⟪Q0 (X (σ (Fin.natAdd 4 j))), stdBasis 2⟫ = _
    rw [← hQ0c, Q0.inner_map_map]
    exact hinner_Xc_bot j
  -- horizontal unit complex coordinates
  let r : ℝ := Real.sqrt (2 / 3)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hr_eq : r = Real.sqrt 2 / Real.sqrt 3 := by
    rw [show r = Real.sqrt (2 / 3) from rfl, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) 3]
  let w : Fin 8 → ℂ := fun k => ⟨(Xn k).ofLp 0 / r, (Xn k).ofLp 1 / r⟩
  have hsplit : ∀ k : Fin 8,
      (∃ i : Fin 4, k = σ (Fin.castAdd 4 i)) ∨ (∃ j : Fin 4, k = σ (Fin.natAdd 4 j)) := by
    intro k
    let l := σ.symm k
    have hk : σ l = k := σ.apply_symm_apply k
    rw [← hk]
    refine Fin.addCases (m := 4) (n := 4) (motive := fun l : Fin 8 =>
      (∃ i : Fin 4, σ l = σ (Fin.castAdd 4 i)) ∨
      (∃ j : Fin 4, σ l = σ (Fin.natAdd 4 j))) ?_ ?_ l
    · intro i; exact Or.inl ⟨i, rfl⟩
    · intro j; exact Or.inr ⟨j, rfl⟩
  have hzsq : ∀ k : Fin 8, (Xn k).ofLp 2 ^ 2 = 1 / 3 := by
    intro k
    rcases hsplit k with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [htop_z i]
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    · rw [hbot_z j]
      rw [neg_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hw_norm : ∀ k : Fin 8, ‖w k‖ = 1 := by
    intro k
    have hni : (Xn k).ofLp 0 ^ 2 + (Xn k).ofLp 1 ^ 2 + (Xn k).ofLp 2 ^ 2 = 1 := by
      have h1 := hXn_norm k
      have h2 : ‖Xn k‖ ^ 2 = 1 := by rw [h1, one_pow]
      rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin3, Fin.sum_univ_three] at h2
      linarith [show (Xn k).ofLp 0 ^ 2 = (Xn k).ofLp 0 * (Xn k).ofLp 0 from sq _,
        show (Xn k).ofLp 1 ^ 2 = (Xn k).ofLp 1 * (Xn k).ofLp 1 from sq _,
        show (Xn k).ofLp 2 ^ 2 = (Xn k).ofLp 2 * (Xn k).ofLp 2 from sq _]
    have hnormSq : Complex.normSq (w k) = 1 := by
      have hsum : (Xn k).ofLp 0 ^ 2 + (Xn k).ofLp 1 ^ 2 = r ^ 2 := by
        rw [hr_sq]
        linarith [hzsq k]
      simp only [Complex.normSq_apply, w, ← sq]
      calc ((Xn k).ofLp 0 / r) ^ 2 + ((Xn k).ofLp 1 / r) ^ 2
          = ((Xn k).ofLp 0 ^ 2 + (Xn k).ofLp 1 ^ 2) / r ^ 2 := by ring
        _ = r ^ 2 / r ^ 2 := by rw [hsum]
        _ = 1 := div_self (pow_ne_zero 2 hr_pos.ne')
    have h2 : ‖w k‖ ^ 2 = 1 := by rw [Complex.sq_norm, hnormSq]
    exact (sq_eq_one_iff.mp h2).resolve_right (by linarith [norm_nonneg (w k)])
  have hw_xyz : ∀ k : Fin 8, Xn k = xyz (r * (w k).re) (r * (w k).im) ((Xn k).ofLp 2) := by
    intro k
    ext a
    rcases a with ⟨a, ha⟩
    interval_cases a
    · simp [xyz, w, mul_div_cancel₀ _ hr_pos.ne']
    · simp [xyz, w, mul_div_cancel₀ _ hr_pos.ne']
    · simp [xyz]
  have hmax_any : ∀ k l : Fin 8, k ≠ l → ⟪X k, X l⟫ ≤ 1 / 3 := by
    intro k l hkl
    rcases lt_or_gt_of_ne hkl with h | h
    · exact hmax k l h
    · rw [real_inner_comm]
      exact hmax l k h
  have hw_re_formula : ∀ k l : Fin 8,
      (w k * starRingEnd ℂ (w l)).re =
        (⟪Xn k, Xn l⟫ - (Xn k).ofLp 2 * (Xn l).ofLp 2) / r ^ 2 := by
    intro k l
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, inner_eq_sum_fin3,
      Fin.sum_univ_three]
    simp only [w]
    field_simp [hr_pos.ne']
    ring
  have hw_top_inner_le : ∀ i j : Fin 4, i ≠ j →
      (w (σ (Fin.castAdd 4 i)) * starRingEnd ℂ (w (σ (Fin.castAdd 4 j)))).re ≤ 0 := by
    intro i j hij
    have hform := hw_re_formula (σ (Fin.castAdd 4 i)) (σ (Fin.castAdd 4 j))
    have hkl : σ (Fin.castAdd 4 i) ≠ σ (Fin.castAdd 4 j) := by
      intro h
      exact hij (Fin.castAdd_inj.mp (σ.injective h))
    have hXle : ⟪Xn (σ (Fin.castAdd 4 i)), Xn (σ (Fin.castAdd 4 j))⟫ ≤ 1 / 3 := by
      change ⟪Q0 (X (σ (Fin.castAdd 4 i))), Q0 (X (σ (Fin.castAdd 4 j)))⟫ ≤ 1 / 3
      rw [Q0.inner_map_map]
      exact hmax_any _ _ hkl
    have hzi := htop_z i
    have hzj := htop_z j
    have hnum : ⟪Xn (σ (Fin.castAdd 4 i)), Xn (σ (Fin.castAdd 4 j))⟫ -
        (Xn (σ (Fin.castAdd 4 i))).ofLp 2 * (Xn (σ (Fin.castAdd 4 j))).ofLp 2 ≤ 0 := by
      rw [hzi, hzj]
      have : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = 1 / 3 := by
        have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := by
          rw [← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        rw [div_mul_div_comm, one_mul, hs]
      linarith
    rw [hform]
    rw [div_le_iff₀ (by positivity : 0 < r ^ 2)]
    simpa using hnum
  have hw_bot_inner_le : ∀ i j : Fin 4, i ≠ j →
      (w (σ (Fin.natAdd 4 i)) * starRingEnd ℂ (w (σ (Fin.natAdd 4 j)))).re ≤ 0 := by
    intro i j hij
    have hform := hw_re_formula (σ (Fin.natAdd 4 i)) (σ (Fin.natAdd 4 j))
    have hkl : σ (Fin.natAdd 4 i) ≠ σ (Fin.natAdd 4 j) := by
      intro h
      exact hij (Fin.natAdd_inj 4 |>.mp (σ.injective h))
    have hXle : ⟪Xn (σ (Fin.natAdd 4 i)), Xn (σ (Fin.natAdd 4 j))⟫ ≤ 1 / 3 := by
      change ⟪Q0 (X (σ (Fin.natAdd 4 i))), Q0 (X (σ (Fin.natAdd 4 j)))⟫ ≤ 1 / 3
      rw [Q0.inner_map_map]
      exact hmax_any _ _ hkl
    have hzi := hbot_z i
    have hzj := hbot_z j
    have hnum : ⟪Xn (σ (Fin.natAdd 4 i)), Xn (σ (Fin.natAdd 4 j))⟫ -
        (Xn (σ (Fin.natAdd 4 i))).ofLp 2 * (Xn (σ (Fin.natAdd 4 j))).ofLp 2 ≤ 0 := by
      rw [hzi, hzj]
      have : (-(1 / Real.sqrt 3)) * (-(1 / Real.sqrt 3)) = 1 / 3 := by
        have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := by
          rw [← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        rw [neg_mul_neg, div_mul_div_comm, one_mul, hs]
      linarith
    rw [hform]
    rw [div_le_iff₀ (by positivity : 0 < r ^ 2)]
    simpa using hnum
  -- apply four_unit_complex to both layers
  let ztop : Fin 4 → ℂ := fun i => w (σ (Fin.castAdd 4 i))
  let zbot : Fin 4 → ℂ := fun i => w (σ (Fin.natAdd 4 i))
  obtain ⟨σY, α, hYsq0⟩ := four_unit_complex ztop 1 (by norm_num)
    (fun i => hw_norm _) (fun i j hij => hw_top_inner_le i j hij)
  obtain ⟨σZ, β, hZsq0⟩ := four_unit_complex zbot 1 (by norm_num)
    (fun i => hw_norm _) (fun i j hij => hw_bot_inner_le i j hij)
  have hYsq : ∀ j : Fin 4, ztop (σY j) =
      Complex.exp (((α + (j.val : ℝ) * (Real.pi / 2)) * Complex.I)) := by
    intro j; simpa using hYsq0 j
  have hZsq : ∀ j : Fin 4, zbot (σZ j) =
      Complex.exp (((β + (j.val : ℝ) * (Real.pi / 2)) * Complex.I)) := by
    intro j; simpa using hZsq0 j
  -- relative unit and quadrant choice
  let uα : ℂ := qexp α
  let uβ : ℂ := qexp β
  have huα_norm : ‖uα‖ = 1 := qexp_norm α
  have huβ_norm : ‖uβ‖ = 1 := qexp_norm β
  let wrel : ℂ := uβ * starRingEnd ℂ uα
  have hwrel_norm : ‖wrel‖ = 1 := by
    rw [norm_mul, huβ_norm, Complex.norm_conj, huα_norm, mul_one]
  obtain ⟨ζ0, hζ0, hwrelζ0_re, hwrelζ0_im⟩ := quadrant_shift wrel
  let w1 : ℂ := wrel * ζ0
  have hw1_norm : ‖w1‖ = 1 := by
    rw [norm_mul, hwrel_norm, P4.norm hζ0, mul_one]
  let θ0 : ℝ := Real.arccos w1.re
  obtain ⟨hθ0_nonneg, hθ0_le_pi2, hθ0_cos, hθ0_sin⟩ :=
    cos_sin_arccos_pair w1 hw1_norm hwrelζ0_re hwrelζ0_im
  have hw1_eq : w1 = qexp θ0 := by
    apply Complex.ext
    · rw [qexp_re, hθ0_cos]
    · rw [qexp_im, hθ0_sin]
  let u1 : ℂ := starRingEnd ℂ uα * ζ0
  have hu1_norm : ‖u1‖ = 1 := by
    rw [norm_mul, Complex.norm_conj, huα_norm, P4.norm hζ0, one_mul]
  have hu1_sq : u1.re ^ 2 + u1.im ^ 2 = 1 := unit_re_sq_add_im_sq hu1_norm
  let Q1 : O := mkRotOrth u1.re u1.im hu1_sq
  have hQ1_apply : ∀ k : Fin 8, Q1 (Xn k) =
      xyz (r * (u1 * w k).re) (r * (u1 * w k).im) ((Xn k).ofLp 2) := by
    intro k
    rw [hw_xyz k]
    exact mkRotOrth_apply_cplx u1 hu1_norm r _ (w k)
  have htop_w_form : ∀ j : Fin 4,
      w (σ (Fin.castAdd 4 (σY j))) = uα * qexp ((j.val : ℝ) * (Real.pi / 2)) := by
    intro j
    have h := hYsq j
    change w (σ (Fin.castAdd 4 (σY j))) = _ at h
    rw [h]
    have hs := exp_split α ((j.val : ℝ) * (Real.pi / 2))
    simpa [uα, qexp] using hs
  have hbot_w_form : ∀ j : Fin 4,
      w (σ (Fin.natAdd 4 (σZ j))) = uβ * qexp ((j.val : ℝ) * (Real.pi / 2)) := by
    intro j
    have h := hZsq j
    change w (σ (Fin.natAdd 4 (σZ j))) = _ at h
    rw [h]
    have hs := exp_split β ((j.val : ℝ) * (Real.pi / 2))
    simpa [uβ, qexp] using hs
  have htop_u1 : ∀ j : Fin 4,
      u1 * w (σ (Fin.castAdd 4 (σY j))) = ζ0 * qexp ((j.val : ℝ) * (Real.pi / 2)) := by
    intro j
    rw [htop_w_form j]
    dsimp [u1]
    have hconj : starRingEnd ℂ uα * uα = 1 := unit_conj_mul huα_norm
    calc (starRingEnd ℂ uα * ζ0) * (uα * qexp ((j.val : ℝ) * (Real.pi / 2)))
        = ζ0 * ((starRingEnd ℂ uα * uα) * qexp ((j.val : ℝ) * (Real.pi / 2))) := by ring
      _ = ζ0 * qexp ((j.val : ℝ) * (Real.pi / 2)) := by rw [hconj, one_mul]
  have hbot_u1 : ∀ j : Fin 4,
      u1 * w (σ (Fin.natAdd 4 (σZ j))) = w1 * qexp ((j.val : ℝ) * (Real.pi / 2)) := by
    intro j
    rw [hbot_w_form j]
    dsimp [u1, w1, wrel]
    ring
  let T : ℝ → Set E := fun φ => {p | ∃ j : Fin 4, ∃ h : ℝ, Sign h ∧
      let a := (j.val : ℝ) * (Real.pi / 2) + (if h = 1 then 0 else φ)
      p = xyz (r * Real.cos a) (r * Real.sin a) (h / Real.sqrt 3)}
  by_cases hcase : θ0 ≤ Real.pi / 4
  · -- case 1: no flip
    let φ : ℝ := θ0
    let Q : O := Q0.trans Q1
    have hQ_apply : ∀ k : Fin 8, Q (X k) = Q1 (Xn k) := by
      intro k; rfl
    refine ⟨Q, φ, ?_, ?_, ?_⟩
    · exact hθ0_nonneg
    · exact hcase
    · ext p
      constructor
      · rintro ⟨k, rfl⟩
        change Q (X k) ∈ T φ
        rw [hQ_apply k, hQ1_apply k]
        rcases hsplit k with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · -- top point
          let j0 : Fin 4 := σY.symm i
          have hji : σY j0 = i := σY.apply_symm_apply i
          have htop_i : u1 * w (σ (Fin.castAdd 4 i)) =
              ζ0 * qexp ((j0.val : ℝ) * (Real.pi / 2)) := by
            rw [← hji]
            exact htop_u1 j0
          have hP : P4 (ζ0 * qexp ((j0.val : ℝ) * (Real.pi / 2))) :=
            P4.mul hζ0 (P4.quarter_mem j0)
          obtain ⟨j', hj'⟩ := P4.exists_quarter hP
          refine ⟨j', 1, Or.inl rfl, ?_⟩
          rw [htop_i, hj', qexp_re, qexp_im, htop_z i]
          simp
        · -- bottom point
          let j0 : Fin 4 := σZ.symm i
          have hji : σZ j0 = i := σZ.apply_symm_apply i
          have hbot_i : u1 * w (σ (Fin.natAdd 4 i)) =
              w1 * qexp ((j0.val : ℝ) * (Real.pi / 2)) := by
            rw [← hji]
            exact hbot_u1 j0
          refine ⟨j0, -1, Or.inr rfl, ?_⟩
          rw [hbot_i, hw1_eq, ← qexp_add, qexp_re, qexp_im, hbot_z i]
          have hne : (-1 : ℝ) ≠ 1 := by norm_num
          simp only [hne, ↓reduceIte]
          have hang : (j0.val : ℝ) * (Real.pi / 2) + φ = θ0 + (j0.val : ℝ) * (Real.pi / 2) := by
            dsimp [φ]; ring
          rw [hang]
          congr 1
          ring
      · rintro ⟨j, h, hs, hp⟩
        rcases hs with h_eq | h_eq
        · -- h = 1
          subst h
          let ζneed : ℂ := starRingEnd ℂ ζ0 * qexp ((j.val : ℝ) * (Real.pi / 2))
          have hζneed : P4 ζneed := P4.mul (P4.conj hζ0) (P4.quarter_mem j)
          obtain ⟨i, hi⟩ := P4.exists_quarter hζneed
          refine ⟨σ (Fin.castAdd 4 (σY i)), ?_⟩
          change Q (X (σ (Fin.castAdd 4 (σY i)))) = p
          rw [hQ_apply, hQ1_apply]
          have hwtop := htop_u1 i
          rw [hwtop, ← hi]
          have hzz : ζ0 * (starRingEnd ℂ ζ0 * qexp ((j.val : ℝ) * (Real.pi / 2))) =
              qexp ((j.val : ℝ) * (Real.pi / 2)) := by
            rw [← mul_assoc, P4.mul_conj_self hζ0, one_mul]
          rw [show ζ0 * ζneed = ζ0 * (starRingEnd ℂ ζ0 * qexp ((j.val : ℝ) * (Real.pi / 2))) from rfl,
            hzz, qexp_re, qexp_im, htop_z (σY i)]
          rw [hp]
          rw [hr_eq]
          simp
        · -- h = -1
          subst h
          refine ⟨σ (Fin.natAdd 4 (σZ j)), ?_⟩
          change Q (X (σ (Fin.natAdd 4 (σZ j)))) = p
          rw [hQ_apply, hQ1_apply]
          have hwbot := hbot_u1 j
          rw [hwbot, hw1_eq, ← qexp_add, qexp_re, qexp_im, hbot_z (σZ j)]
          rw [hp]
          have hne : (-1 : ℝ) ≠ 1 := by norm_num
          simp only [hne, ↓reduceIte]
          have hang : (j.val : ℝ) * (Real.pi / 2) + φ = θ0 + (j.val : ℝ) * (Real.pi / 2) := by
            dsimp [φ]; ring
          rw [hang]
          congr 1
          ring
  · -- case 2: flip
    let φ : ℝ := Real.pi / 2 - θ0
    have hφ0 : 0 ≤ φ := by dsimp [φ]; linarith [hθ0_le_pi2]
    have hφpi4 : φ ≤ Real.pi / 4 := by dsimp [φ]; linarith
    let flipO : O := mkFlipOrth
    let Q : O := (Q0.trans Q1).trans flipO
    have hQ_apply : ∀ k : Fin 8, Q (X k) = flipO (Q1 (Xn k)) := by
      intro k; rfl
    refine ⟨Q, φ, hφ0, hφpi4, ?_⟩
    ext p
    constructor
    · rintro ⟨k, rfl⟩
      change Q (X k) ∈ T φ
      rw [hQ_apply k, hQ1_apply k]
      rcases hsplit k with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · -- top point under flip
        let j0 : Fin 4 := σY.symm i
        have hji : σY j0 = i := σY.apply_symm_apply i
        have htop_i : u1 * w (σ (Fin.castAdd 4 i)) =
            ζ0 * qexp ((j0.val : ℝ) * (Real.pi / 2)) := by
          rw [← hji]; exact htop_u1 j0
        rw [htop_i]
        rw [mkFlipOrth_apply_cplx]
        have hP : P4 (Complex.I * starRingEnd ℂ (ζ0 * qexp ((j0.val : ℝ) * (Real.pi / 2)))) :=
          P4.mul P4.I (P4.conj (P4.mul hζ0 (P4.quarter_mem j0)))
        obtain ⟨j', hj'⟩ := P4.exists_quarter hP
        refine ⟨j', 1, Or.inl rfl, ?_⟩
        rw [hj', qexp_re, qexp_im, htop_z i]
        simp [xyz]
      · -- bottom point under flip
        let j0 : Fin 4 := σZ.symm i
        have hji : σZ j0 = i := σZ.apply_symm_apply i
        have hbot_i : u1 * w (σ (Fin.natAdd 4 i)) =
            w1 * qexp ((j0.val : ℝ) * (Real.pi / 2)) := by
          rw [← hji]; exact hbot_u1 j0
        rw [hbot_i, hw1_eq, ← qexp_add]
        rw [mkFlipOrth_apply_cplx]
        let xj : ℝ := (j0.val : ℝ) * (Real.pi / 2)
        have hflip_eq : Complex.I * starRingEnd ℂ (qexp (θ0 + xj)) =
            qexp φ * starRingEnd ℂ (qexp xj) := by
          rw [show Complex.I = qexp (Real.pi / 2) by rw [qexp_pi_div_two]]
          rw [← qexp_neg (θ0 + xj)]
          calc qexp (Real.pi / 2) * qexp (-(θ0 + xj))
              = qexp (Real.pi / 2) * (qexp (-θ0) * qexp (-xj)) := by
                  rw [show -(θ0 + xj) = -θ0 + -xj by ring, qexp_add]
            _ = (qexp (Real.pi / 2) * qexp (-θ0)) * qexp (-xj) := by ring
            _ = qexp (Real.pi / 2 + -θ0) * qexp (-xj) := by rw [← qexp_add]
            _ = qexp φ * qexp (-xj) := by
                  rw [show Real.pi / 2 + -θ0 = φ by dsimp [φ]; ring]
            _ = qexp φ * starRingEnd ℂ (qexp xj) := by rw [qexp_neg xj]
        rw [hflip_eq]
        have hζx : P4 (starRingEnd ℂ (qexp xj)) := by
          apply P4.conj
          simpa [xj] using P4.quarter_mem j0
        obtain ⟨j', hj'⟩ := P4.exists_quarter hζx
        refine ⟨j', -1, Or.inr rfl, ?_⟩
        rw [hj', ← qexp_add, qexp_re, qexp_im, hbot_z i]
        have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp only [hne, ↓reduceIte]
        have hang : (j'.val : ℝ) * (Real.pi / 2) + φ = φ + (j'.val : ℝ) * (Real.pi / 2) := by ring
        rw [hang]
        congr 1
        ring
    · rintro ⟨j, h, hs, hp⟩
      rcases hs with h_eq | h_eq
      · -- h = 1 top under flip
        subst h
        let ζneed0 : ℂ := Complex.I * starRingEnd ℂ (qexp ((j.val : ℝ) * (Real.pi / 2)))
        have hζneed0 : P4 ζneed0 := P4.mul P4.I (P4.conj (P4.quarter_mem j))
        let ζneed : ℂ := starRingEnd ℂ ζ0 * ζneed0
        have hζneed : P4 ζneed := P4.mul (P4.conj hζ0) hζneed0
        obtain ⟨i, hi⟩ := P4.exists_quarter hζneed
        refine ⟨σ (Fin.castAdd 4 (σY i)), ?_⟩
        change Q (X (σ (Fin.castAdd 4 (σY i)))) = p
        rw [hQ_apply, hQ1_apply]
        have hwtop := htop_u1 i
        have hprod : ζ0 * qexp ((i.val : ℝ) * (Real.pi / 2)) = ζneed0 := by
          rw [show ζ0 * qexp ((i.val : ℝ) * (Real.pi / 2)) = ζ0 * ζneed from by
            rw [hi]]
          dsimp [ζneed]
          rw [← mul_assoc, P4.mul_conj_self hζ0, one_mul]
        rw [hwtop, hprod]
        rw [mkFlipOrth_apply_cplx]
        have hflip_top : Complex.I * starRingEnd ℂ ζneed0 =
            qexp ((j.val : ℝ) * (Real.pi / 2)) := by
          dsimp [ζneed0]
          rw [map_mul, Complex.conj_I, starRingEnd_self_apply]
          have hI2 : Complex.I * -Complex.I = (1 : ℂ) := by
            rw [mul_neg, Complex.I_mul_I]; ring
          rw [← mul_assoc, hI2, one_mul]
        rw [hflip_top, qexp_re, qexp_im, htop_z (σY i)]
        rw [hp]
        simp [hr_eq, Real.sqrt_div]
      · -- h = -1 bottom under flip
        subst h
        let ζb : ℂ := starRingEnd ℂ (qexp ((j.val : ℝ) * (Real.pi / 2)))
        have hζb : P4 ζb := P4.conj (P4.quarter_mem j)
        obtain ⟨j0, hj0⟩ := P4.exists_quarter hζb
        refine ⟨σ (Fin.natAdd 4 (σZ j0)), ?_⟩
        change Q (X (σ (Fin.natAdd 4 (σZ j0)))) = p
        rw [hQ_apply, hQ1_apply]
        have hwbot := hbot_u1 j0
        rw [hwbot, hw1_eq, ← qexp_add]
        rw [mkFlipOrth_apply_cplx]
        have hflip_bot : Complex.I * starRingEnd ℂ (qexp (θ0 + (j0.val : ℝ) * (Real.pi / 2))) =
            qexp (φ + (j.val : ℝ) * (Real.pi / 2)) := by
          rw [show Complex.I = qexp (Real.pi / 2) by rw [qexp_pi_div_two]]
          rw [← qexp_neg (θ0 + (j0.val : ℝ) * (Real.pi / 2))]
          have hj0' : qexp ((j0.val : ℝ) * (Real.pi / 2)) =
              starRingEnd ℂ (qexp ((j.val : ℝ) * (Real.pi / 2))) := hj0.symm
          have hj0'' : qexp (-((j0.val : ℝ) * (Real.pi / 2))) =
              qexp ((j.val : ℝ) * (Real.pi / 2)) := by
            rw [qexp_neg, hj0']
            simp
          calc qexp (Real.pi / 2) * qexp (-(θ0 + (j0.val : ℝ) * (Real.pi / 2)))
              = qexp (Real.pi / 2) * (qexp (-θ0) * qexp (-((j0.val : ℝ) * (Real.pi / 2)))) := by
                  rw [show -(θ0 + (j0.val : ℝ) * (Real.pi / 2)) =
                    -θ0 + -((j0.val : ℝ) * (Real.pi / 2)) by ring, qexp_add]
            _ = (qexp (Real.pi / 2) * qexp (-θ0)) * qexp (-((j0.val : ℝ) * (Real.pi / 2))) := by ring
            _ = qexp (Real.pi / 2 + -θ0) * qexp ((j.val : ℝ) * (Real.pi / 2)) := by
                  rw [← qexp_add, hj0'']
            _ = qexp (φ + (j.val : ℝ) * (Real.pi / 2)) := by
                  rw [show Real.pi / 2 + -θ0 = φ by dsimp [φ]; ring, ← qexp_add]
        rw [hflip_bot, qexp_re, qexp_im, hbot_z (σZ j0)]
        rw [hp]
        have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp only [hne, ↓reduceIte]
        have hang : (j.val : ℝ) * (Real.pi / 2) + φ = φ + (j.val : ℝ) * (Real.pi / 2) := by ring
        rw [hang]
        congr 1
        ring


end M346Work

theorem verifiedM346 (hM336 : M336) (hM338 : M338) (hM307 : M307) : M346 :=
  M346Work.verifiedM346_aux hM336 hM338 hM307

end Sphere.Proofs
