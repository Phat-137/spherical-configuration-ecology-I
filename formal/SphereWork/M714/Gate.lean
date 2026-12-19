import SphereWork.M714.Lift
namespace Sphere.M714Work
open Sphere.Tasks Sphere.SevenSlope
set_option maxHeartbeats 1800000

abbrev Q := M715.R

def hinge (g t : Fin 12 → Q) (i : Fin 12) : Q :=
  M715.total fun j => if i = j then M715.zero else (g j).mul ((t j).sub (t i)).pos

def gate (g t : Fin 12 → Q) (s m : Q) : Bool :=
  decide (0 ≤ s.lo ∧ 0 < (s.add m).lo ∧ ∀ i, (g i).hi ≤ 0 ∨
    0 ≤ (hinge g t i).lo ∨
    0 ≤ ((m.sub (s.mul (t i))).add (hinge g (fun j => (t j).neg) i)).lo)

theorem hinge_ok {g t : Fin 12 → Q} {b z : Fin 12 → ℝ}
    (hg : ∀ i, (g i).Has (b i)) (ht : ∀ i, (t i).Has (z i)) (i : Fin 12) :
    (hinge g t i).Has (truncPower b z 1 (z i)) := by
  apply M715.total_ok
  intro j
  split
  · subst j
    simpa using M715.zero_ok
  · rw [pow_one]
    exact (hg j).mul ((ht j).sub (ht i)).pos

private theorem nn {u : Q} {x : ℝ} (h : u.Has x) (p : 0 ≤ u.lo) : 0 ≤ x := by
  have e : (0:ℝ) ≤ u.lo := by exact_mod_cast p
  linarith only [e,h.1]

theorem gate_ok {g t : Fin 12 → Q} {s m : Q} {X W : Points 7}
    (hg : ∀ i, (g i).Has (M715.weights X W i))
    (ht : ∀ i, (t i).Has (M715.knots X i))
    (hs : s.Has (∑ i, M715.weights X W i))
    (hm : m.Has (∑ i, M715.weights X W i*M715.knots X i))
    (h : gate g t s m = true) : jumps X W := by
  simp only [gate,decide_eq_true_eq] at h
  refine ⟨nn hs h.1,?_,?_⟩
  · simp only [mul_add,mul_one,Finset.sum_add_distrib]
    have p : (0:ℝ) < (s.add m).lo := by exact_mod_cast h.2.1
    linarith only [p,(hs.add hm).1]
  intro i pos
  rcases h.2.2 i with n|r|l
  · have e : ((g i).hi : ℝ) ≤ 0 := by exact_mod_cast n
    exfalso
    linarith only [e,(hg i).2,pos]
  · exact Or.inl (nn (hinge_ok hg ht i) r)
  · right
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    exact nn ((hm.sub (hs.mul (ht i))).add
      (hinge_ok (z := -M715.knots X) hg (fun j => (ht j).neg) i)) l
end Sphere.M714Work
