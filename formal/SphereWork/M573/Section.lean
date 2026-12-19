import SphereWork.M573.Basic
import SphereAudit

/-!
Minimize total squared distance over the compact orbit. Comparing with
rotations in each coordinate plane gives the symmetry equations of the
polar section, without choosing eigenvectors.

The two transport lemmas at the end adapt ChouYuanjue’s cap_copy and moment_copy in
Phat-137/spherical-configuration-ecology-I, formal/SphereWork/M571/Representatives.lean
(c252f461427af084ff1fab56f4d4961810c2d68f, CC BY-NC 4.0, see LICENSE).
Original contribution https://github.com/Phat-137/spherical-configuration-ecology-I/pull/797
They specialize the moment to order two and use the local argument order.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter
namespace Sphere.Work.M573
open Sphere.Tasks

private lemma two_terms (a b : A) (hab : a ≠ b) (g : A → ℝ)
    (h : ∀ i, i ≠ a → i ≠ b → g i = 0) : (∑ i, g i) = g a + g b := by
  have he : g = fun i => (if i = a then g a else 0) + (if i = b then g b else 0) := by
    funext i
    by_cases hia : i = a
    · subst i; simp [hab]
    by_cases hib : i = b
    · subst i; simp [Ne.symm hab]
    simp [hia, hib, h i hia hib]
  calc
    _ = ∑ i, ((if i = a then g a else 0) + (if i = b then g b else 0)) :=
      congrArg (fun f => ∑ i, f i) he
    _ = _ := by simp [Finset.sum_add_distrib]

private def rot (a b : A) (r t : ℝ) : E →ₗ[ℝ] E where
  toFun x := WithLp.toLp 2 (fun i =>
    if i = a then r * x a + t * x b else if i = b then r * x b - t * x a else x i)
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' l x := by
    ext i
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

private lemma rot_apply (a b : A) (r t : ℝ) (x : E) (i : A) :
    rot a b r t x i = if i = a then r*x a + t*x b else if i = b then r*x b - t*x a else x i :=
  rfl

private lemma rot_norm {a b : A} (hab : a ≠ b) {r t : ℝ} (h : r^2 + t^2 = 1)
    (x : E) : ‖rot a b r t x‖ = ‖x‖ := by
  have he : ‖rot a b r t x‖^2 - ‖x‖^2 = 0 := by
    rw [norm_coords, norm_coords, ← Finset.sum_sub_distrib, two_terms a b hab]
    · simp [rot_apply, Ne.symm hab]
      linear_combination ((x a)^2 + (x b)^2) * h
    · intro i hia hib
      simp [rot_apply, hia, hib]
  nlinarith [norm_nonneg x, norm_nonneg (rot a b r t x)]

private def loss (Y : V) := ∑ i, ‖Y i - cubeRep i‖^2
private def score (Y : V) := ∑ i, ∑ a, cubeSigns i a * Y i a

private lemma loss_diff (Y Z : V) (hn : ∀ i, ‖Z i‖ = ‖Y i‖) :
    loss Y - loss Z = 2 * z * (score Z - score Y) := by
  unfold loss score
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_sub_sq_real, norm_sub_sq_real, hn, inner_coords, inner_coords]
  have he (T : V) :
      (∑ a, T i a * cubeRep i a) = z * ∑ a, cubeSigns i a * T i a := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [rep_apply]
    ring
  rw [he, he]
  ring

private lemma score_rot (Y : V) {a b : A} (hab : a ≠ b) (r t : ℝ) :
    score (fun i => rot a b r t (Y i)) - score Y =
      (r-1) * ((∑ i, cubeSigns i a * Y i a) + (∑ i, cubeSigns i b * Y i b)) +
      t * ((∑ i, cubeSigns i a * Y i b) - (∑ i, cubeSigns i b * Y i a)) := by
  unfold score
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib, two_terms a b hab]
  · simp [rot_apply, Ne.symm hab]
    ring
  · intro j hja hjb
    simp [rot_apply, hja, hjb]

private lemma optimum {x y : ℝ}
    (h : ∀ r t : ℝ, r^2 + t^2 = 1 → (r-1)*x + t*y ≤ 0) : y = 0 := by
  by_contra hy
  let R := Real.sqrt (x^2+y^2)
  have hr : 0 < R := Real.sqrt_pos_of_pos (by positivity)
  have hs : R^2 = x^2+y^2 := Real.sq_sqrt (by positivity)
  have ht : (x/R)^2 + (y/R)^2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hs, div_self (by positivity)]
  have hle := h _ _ ht
  have hlt : x < R := by nlinarith [sq_pos_of_ne_zero hy]
  have he : (x/R - 1)*x + y/R*y = R-x := by
    field_simp
    nlinarith
  linarith

private lemma min_section {X Y : V} (hY : Y ∈ Copies X) (hmin : IsMinOn loss (Copies X) Y) :
    cubeSection Y := by
  intro a b
  by_cases hab : a = b
  · subst b; rfl
  apply sub_eq_zero.mp
  apply optimum (x := (∑ i, cubeSigns i a * Y i a) + ∑ i, cubeSigns i b * Y i b)
  intro r t hrt
  let L : E →ₗᵢ[ℝ] E := ⟨rot a b r t, rot_norm hab hrt⟩
  let Z : V := fun i => rot a b r t (Y i)
  have hZ : Z ∈ Copies X := by
    obtain ⟨Q,σ,h⟩ := hY
    refine ⟨Q.trans (L.toLinearIsometryEquiv rfl), σ, fun i => ?_⟩
    change rot a b r t (Y i) = rot a b r t (Q (X (σ i)))
    rw [h]
  have he := loss_diff Y Z (fun i => rot_norm hab hrt _)
  rw [← score_rot Y hab]
  change score Z - score Y ≤ 0
  apply nonpos_of_mul_nonpos_right _ (mul_pos (by norm_num : (0:ℝ) < 2) z_pos)
  rw [← he]
  exact sub_nonpos.mpr (hmin hZ)

lemma section_near {X : V} {r : ℝ} (hr : 0 < r)
    (h : dist (shape X) (shape cubeRep) < r/4) :
    ∃ Y ∈ Copies X, cubeSection Y ∧ dist Y cubeRep < r := by
  have hc : Continuous loss := by unfold loss; fun_prop
  obtain ⟨Y,hY,hmin⟩ := (copies_compact X).exists_isMinOn ⟨X,self_mem_copies X⟩ hc.continuousOn
  obtain ⟨Q,σ,hQ⟩ := (shape_dist_le_iff cubeRep X (show 0 ≤ r/4 by positivity)).mp
    (by rw [dist_comm]; exact h.le)
  let Z : V := fun i => Q (X (σ i))
  have hZ : Z ∈ Copies X := ⟨Q,σ,fun _ => rfl⟩
  have hz : loss Z ≤ 8*(r/4)^2 := by
    have he (i : Fin 8) : ‖Z i - cubeRep i‖^2 ≤ (r/4)^2 := by
      rw [norm_sub_rev]
      exact pow_le_pow_left₀ (norm_nonneg _) (hQ i) _
    simpa [loss] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
  refine ⟨Y,hY,min_section hY hmin, ?_⟩
  have hl : loss Y < r^2 := by
    have hle : loss Y ≤ loss Z := hmin hZ
    nlinarith
  apply lt_of_le_of_lt (b := Real.sqrt (loss Y))
  · apply (dist_pi_le_iff (Real.sqrt_nonneg _)).mpr
    intro i
    rw [dist_eq_norm]
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
      (f := fun j => ‖Y j - cubeRep j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  exact (Real.sqrt_lt (by unfold loss; positivity) hr.le).mpr hl

lemma move_cap {X Y : V} {q : ℝ} (h : Y ∈ Copies X) (hx : centerCap q X) : centerCap q Y := by
  obtain ⟨Q,σ,hσ⟩ := h
  rw [show Y = (fun i => Q (X (σ i))) from funext hσ]
  refine ⟨⟨Q.injective.comp (hx.1.1.comp σ.injective), fun i => (Q.norm_map _).trans (hx.1.2 _)⟩,
    ?_, ?_⟩
  · change (∑ i, Q (X (σ i))) = 0
    rw [← map_sum, Equiv.sum_comp σ X, hx.2.1, map_zero]
  · intro i j hij
    rw [Q.inner_map_map]
    rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with h' | h'
    · exact hx.2.2 _ _ h'
    · rw [real_inner_comm]
      exact hx.2.2 _ _ h'

lemma move_moment {X Y : V} (h : Y ∈ Copies X) : moment Y 2 = moment X 2 :=
  Sphere.energy_eq_of_shape_eq _ (fun x y => by simp [dot, real_inner_comm x y])
    (fun Q x y => by simp [dot, Q.inner_map_map]) ((shape_eq_iff _ _).mpr h)

end Sphere.Work.M573
