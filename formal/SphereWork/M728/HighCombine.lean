import SphereWork.M728.HighFixed

namespace Sphere.Work.M728
open scoped BigOperators
noncomputable section

def sideHighPower (n : ℕ) (v : Fin 4 → ℝ) : ℝ :=
  normalizedEdge (v 0)^n + (normalizedEdge (v 1)^n)/2 +
    2*normalizedEdge (v 2)^n + 2*normalizedEdge (v 3)^n

/-- The two side vectors share their second entry, counted once in the sum. -/
def highPicked (fixed : ℝ) (a b : Fin 4 → ℝ) : Fin 12 → ℝ :=
  ![fixed,a 1,a 0,b 0,a 2,a 2,b 2,b 2,a 3,a 3,b 3,b 3]

lemma highPicked_sum (fixed : ℝ) (a b : Fin 4 → ℝ) (n : ℕ) (h : a 1 = b 1) :
    (∑ i, normalizedEdge (highPicked fixed a b i)^n) =
    normalizedEdge fixed ^ n+sideHighPower n a+sideHighPower n b := by
  norm_num [Fin.sum_univ_succ, highPicked, sideHighPower, ← h] <;> ring

theorem high_combine_sides {n : ℕ} {fixed t lam C D delta x y : ℝ} {a b : Fin 4 → ℝ}
    (hAB : a 1=b 1) (hshift : x+y+t=2)
    (hFF : C < normalizedEdge fixed ^ n+lam*t)
    (hL : (D-C)/2+delta < sideHighPower n a+lam*(x-1))
    (hR : (D-C)/2-delta < sideHighPower n b+lam*(y-1)) :
    D < ∑ i, normalizedEdge (highPicked fixed a b i)^n := by
  rw [highPicked_sum fixed a b n hAB]
  have hm := congrArg (fun u : ℝ => lam*u) hshift
  nlinarith only [hm,hFF,hL,hR]

end
end Sphere.Work.M728
