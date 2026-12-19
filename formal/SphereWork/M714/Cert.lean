import SphereWork.M714.Bundle
namespace Sphere.M714Work.Moving
open Sphere.Tasks Sphere.M715 Sphere.SevenSlope
set_option maxHeartbeats 1800000

def Bundle.passes (b : Bundle) (B : Q) : Bool :=
  decide (0 < (b.s 7).lo ∧ (b.t 7).hi + 1 < M715.R.S ∧ 0 ≤ B.lo ∧
     ∀ i, (0 ≤ (b.g i).lo ∨ (b.t 7).hi + 1 ≤ (b.t i).lo) ∧
       ((b.g i).hi ≤ 0 ∨ (b.all i = true ∧ 0 ≤ b.cost i) ∨
         (b.flip.all i = true ∧ 0 ≤ B.lo+b.flip.cost i)))

variable {b : Bundle} {H : ℝ} {z a : Fin 12 → ℝ}

theorem Bundle.Has.powers {B : Q} {f : ℝ}
    (d : b.Has H z a) (hp : 0 < H) (old : M404)
    (mass : ∑ i, a i = 0) (moment : ∑ i, a i*z i = H*f) (hf : B.Has f)
    (ok : b.passes B = true) (hz : ∀ i, z i ∈ Set.Icc (-1:ℝ) 1) :
    (∀ n : ℕ, 0 ≤ ∑ i, a i*(1+z i)^n) ∧ 0 < ∑ i, a i*(1+z i)^2 := by
  simp only [Bundle.passes,decide_eq_true_eq] at ok
  have nn {n : ℤ} (v : 0 ≤ n) : 0 ≤ M715.decode n :=
    div_nonneg (Int.cast_nonneg v) (by change (0:ℝ) ≤ 68719476736; norm_num)
  have first : 0 ≤ ∑ i, a i*(1+z i) := by
    simp only [mul_add,mul_one,Finset.sum_add_distrib,mass,zero_add,moment]
    exact mul_nonneg hp.le (hf.nonneg ok.2.2.1)
  have breaks : Breaks a z := by
    apply knots_of_terms
    intro i pos
    rcases (ok.2.2.2 i).2 with n|r|l
    · have e : ((b.g i).hi : ℝ) ≤ 0 := by exact_mod_cast n
      exfalso
      linarith only [e,(d.hg i).2,pos]
    · exact Or.inl ((mul_nonneg hp.le (nn r.2)).trans (d.cost hp i r.1))
    · right
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,mass,moment,zero_mul,sub_zero]
      have p := nn l.2
      rw [show M715.decode (B.lo+b.flip.cost i) = M715.decode B.lo + M715.decode (b.flip.cost i) by
        simp [M715.decode,add_div]] at p
      have t := mul_nonneg hp.le p
      rw [mul_add] at t
      exact t.trans (add_le_add (mul_le_mul_of_nonneg_left (lower_decode hf le_rfl) hp.le) (d.flip.cost hp i l.1))
  let w := ((b.t 7).hi + 1 : ℝ)/68719476736
  have hi : 0 < a 7 := by
    have p : (0:ℝ) < (b.s 7).lo := by exact_mod_cast ok.1
    have m : 0 < a 7/H := by linarith only [p,(d.single 7 (by decide)).1]
    exact (div_pos_iff_of_pos_right hp).mp m
  have gap : z 7 < w := by unfold w; linarith only [(d.ht 7).2]
  have hw : w ∈ Set.Ioo (-1:ℝ) 1 := by
    refine ⟨(hz 7).1.trans_lt gap,?_⟩
    have e : ((b.t 7).hi : ℝ) + 1 < 68719476736 := by exact_mod_cast ok.2.1
    unfold w; linarith only [e]
  refine higher old hz mass.ge first breaks hi hw gap ?_ mass
  intro j hn
  rcases (ok.2.2.2 j).1 with h|h
  · exact False.elim (hn.not_ge ((d.hg j).nonneg h))
  have e : ((b.t 7).hi : ℝ) + 1 ≤ (b.t j).lo := by exact_mod_cast h
  unfold w; linarith only [e,(d.ht j).1]
end Sphere.M714Work.Moving
