import SphereWork.M617.Local.Model

/-!
# The ten phases over the lower boundary

The combined action is a rotation by minus π/5. Its first ten iterates
are distinct and lie over the lower endpoint. The fibre count in M611
then exhausts this endpoint without a choice of argument for each point.
-/
namespace Sphere.M617.Local
open Real Sphere.Tasks
noncomputable section

private def phasePoint (r : ℝ) (n : ℕ) : Plane :=
  (r * sin (n * (π/5)), r * cos (n * (π/5)))

private theorem phasePoint_iterate (r : ℝ) (n : ℕ) :
    (fun v : Plane => phaseNeg (phaseTurn (2 * step) v))^[n] (0,r) =
      phasePoint r n := by
  induction n with
  | zero => simp [phasePoint]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change (-(cos (2*step) * (phasePoint r n).1 - sin (2*step) * (phasePoint r n).2),
      -(sin (2*step) * (phasePoint r n).1 + cos (2*step) * (phasePoint r n).2)) = _
    rw [show 2*step = π - π/5 by unfold step; ring,cos_pi_sub,sin_pi_sub]
    apply Prod.ext <;> simp only [phasePoint,Nat.cast_succ,add_mul,one_mul,sin_add,cos_add] <;> ring

private theorem phasePoint_injective {r : ℝ} (hr : 0 < r) :
    Function.Injective (fun i : Fin 10 => phasePoint r i.val) := by
  intro i j he
  have hs : sin (i.val * (π/5)) = sin (j.val * (π/5)) :=
    mul_left_cancel₀ hr.ne' (congrArg Prod.fst he)
  have hc : cos (i.val * (π/5)) = cos (j.val * (π/5)) :=
    mul_left_cancel₀ hr.ne' (congrArg Prod.snd he)
  have hb (k : Fin 10) : 0 ≤ (k.val:ℝ)*(π/5) ∧ (k.val:ℝ)*(π/5) < 2*π := by
    have hk : (k.val:ℝ) < 10 := by exact_mod_cast k.isLt
    exact ⟨by positivity, (mul_lt_mul_of_pos_right hk (by positivity : 0 < π/5)).trans_eq
      (by ring)⟩
  have hz : (i.val:ℝ)*(π/5) - (j.val:ℝ)*(π/5) = 0 := by
    apply (cos_eq_one_iff_of_lt_of_lt (by linarith [(hb i).1,(hb j).2])
      (by linarith [(hb j).1,(hb i).2])).mp
    rw [cos_sub,hc,hs,← sq,← sq,cos_sq_add_sin_sq]
  have hv : (i.val:ℝ) = j.val :=
    mul_right_cancel₀ (by positivity : π/5 ≠ 0) (sub_eq_zero.mp hz)
  exact Fin.ext (by exact_mod_cast hv)

private theorem phasePoint_value (hi : M611) (r : ℝ) (n : ℕ) :
    pentInvariant (phasePoint r n) = (r^2, -(r^2)^5) := by
  have h := hi.2.1 r (π/2 - n*(π/5))
  rw [cos_pi_div_two_sub,sin_pi_div_two_sub,
    show 10 * (π/2 - (n:ℝ)*(π/5)) = π + (2:ℕ)*(2*π) - n*(2*π) by norm_num; ring,
    cos_sub_nat_mul_two_pi,cos_add_nat_mul_two_pi,cos_pi] at h
  exact h.trans (by apply Prod.ext <;> dsimp; ring)

theorem ten_angles (hi : M611) (r : ℝ) (hr : 0 < r) (z : Plane)
    (he : pentInvariant z = pentInvariant (0,r)) :
    ∃ n : ℕ, n < 10 ∧ z = (fun v : Plane => phaseNeg (phaseTurn (2 * step) v))^[n] (0,r) := by
  let f := fun i : Fin 10 => phasePoint r i.val
  let F := {y : Plane | pentInvariant y = (r^2, -(r^2)^5)}
  have hF : F.ncard = 10 := by
    have h := hi.2.2 (r^2) (-(r^2)^5) (by positivity)
      (by rw [abs_neg, abs_of_pos (by positivity : 0 < (r^2)^5)])
    rw [ite_eq_left (by rw [abs_neg, abs_of_pos (by positivity : 0 < (r^2)^5)])] at h
    exact h
  have hsub : Set.range f ⊆ F := by
    rintro _ ⟨i,rfl⟩
    exact phasePoint_value hi r i.val
  have hcard : (Set.range f).ncard = 10 := by
    rw [Set.ncard_range_of_injective (phasePoint_injective hr)]
    simp
  have heq : Set.range f = F := Set.eq_of_subset_of_ncard_le hsub
    (by rw [hcard,hF]) (Set.finite_of_ncard_pos (by rw [hF]; decide))
  have hz : z ∈ F := by
    change pentInvariant z = _
    rw [he]
    simpa [phasePoint] using phasePoint_value hi r 0
  rw [← heq] at hz
  obtain ⟨i,hi⟩ := hz
  exact ⟨i.val,i.isLt,hi.symm.trans (phasePoint_iterate r i.val).symm⟩

end
end Sphere.M617.Local
