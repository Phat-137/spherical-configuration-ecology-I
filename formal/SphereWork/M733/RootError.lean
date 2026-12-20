import SphereWork.M733.Rational

namespace Sphere.M733Proof.Mid.QJet

def root (a : QJet) (c l : ℚ) :=
  let d := |a.c-c^2|
  a.slope c (1/(2*c)) ((1/(2*c))*(d+((a.width+d)/(l+c))^2))

variable {a : QJet} {x : Coord} {v : ℝ}

lemma root_err {u c l d : ℝ} {j : Jet}
    (h : j.I x (u^2)) (hx : ∀ i, |x i| ≤ 1)
    (hc : 0 < c) (hl : 0 < l) (hv : l ≤ u) (hd : |j.c-c^2| ≤ d) :
    (j.slope c (1/(2*c)) ((1/(2*c))*(d+((j.width+d)/(l+c))^2))).I x u := by
  have hp := hl.trans_le hv
  have hw : |u-c| ≤ (j.width+d)/(l+c) := by
    rw [le_div_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_left (add_le_add_left hv c) (abs_nonneg (u-c))).trans
    rw [← abs_of_pos (add_pos hp hc),← abs_mul,mul_comm (u-c),← sq_sub_sq]
    exact (abs_sub_le _ j.c _).trans (add_le_add (h.width_le hx) hd)
  apply h.slope
  rw [show u-c-1/(2*c)*(u^2-j.c) = 1/(2*c)*((j.c-c^2)-(u-c)^2) by field_simp;ring,
    abs_mul,abs_of_pos (show 0 < 1/(2*c) by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have e := pow_le_pow_left₀ (abs_nonneg _) hw 2
  rw [sq_abs] at e
  exact (abs_sub _ _).trans (add_le_add hd (by rwa [abs_of_nonneg (sq_nonneg _)]))

lemma Fits.root (h : a.Fits x (v^2)) (hx : ∀ i, |x i| ≤ 1) (hv : 0 ≤ v)
    {c l : ℚ} (hc : 0 < c) (hl : 0 < l) (hlow : l^2 ≤ a.lo) :
    (a.root c l).Fits x v := by
  have lb : (l:ℝ)^2 ≤ (a.lo:ℝ) := by exact_mod_cast hlow
  have bound := le_of_sq_le_sq (lb.trans (h.lo_le hx)) hv
  have s := root_err (j:=a.real) h hx (show 0 < (c:ℝ) by exact_mod_cast hc)
    (show 0 < (l:ℝ) by exact_mod_cast hl) bound le_rfl
  simpa [Fits,QJet.root,slope,real,Jet.slope,width_eq] using s

open Sphere.M733.Batch
def column (t : Term) (j : ℕ) (s : ℚ) : QJet :=
  ⟨t.value (8*j)/s,fun i => t.value (8*j+(i.val+1))/s,t.error j/s⟩

lemma column_le {t : Term} {j : ℕ} {s : ℚ} {u : ℕ → ℝ}
    (h : (column t j s).Fits (fun i => u (i.val+1)) v) (hs : 0 < s) :
    |(s:ℝ)*v - plane t.value (8*j) u| ≤ (t.error j:ℝ) := by
  have hp : (0:ℝ) < s := by exact_mod_cast hs
  have k := mul_le_mul_of_nonneg_left h hp.le
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp] at k
  have e : (s:ℝ)*(column t j s).real.eval (fun i => u (i.val+1)) = plane t.value (8*j) u := by
    simp [Jet.eval,real,column,Fin.sum_univ_succ,plane,mul_add,← mul_assoc,
      mul_div_cancel₀ _ hp.ne']
    <;> field_simp <;> ring
  rw [mul_sub,e] at k
  simpa [real,column,mul_div_cancel₀ _ hp.ne'] using k

#print axioms Fits.root
#print axioms column_le
end Sphere.M733Proof.Mid.QJet
