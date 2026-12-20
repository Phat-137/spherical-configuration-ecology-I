import SphereWork.M733.Rows

noncomputable section
namespace Sphere.M733Proof.Mid

/-- Seven shared signed offsets. Errors are bounded independently of the offsets. -/
structure Jet where
  c : ℝ
  g : Fin 7 → ℝ
  r : ℝ

namespace Jet
def eval (a : Jet) (x : Coord) := a.c + ∑ i, a.g i*x i
def width (a : Jet) := a.r + ∑ i, |a.g i|
def I (a : Jet) (x : Coord) (v : ℝ) := |v-a.eval x| ≤ a.r
def fixed (c : ℝ) : Jet := ⟨c,fun _ => 0,0⟩
def add (a b : Jet) : Jet := ⟨a.c+b.c,fun i => a.g i+b.g i,a.r+b.r⟩
def scale (k : ℝ) (a : Jet) : Jet := ⟨k*a.c,fun i => k*a.g i,|k| *a.r⟩
def mul (a b : Jet) : Jet :=
  ⟨a.c*b.c,fun i => a.c*b.g i+b.c*a.g i,
    a.width*b.width+|a.c| *b.r+|b.c| *a.r⟩

variable {a b : Jet} {x : Coord} {v w : ℝ}
lemma norm (g : Fin 7 → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    |∑ i, g i*x i| ≤ ∑ i, |g i| := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  simpa using mul_le_mul_of_nonneg_left (hx i) (abs_nonneg (g i))

lemma I.width_le (h : a.I x v) (hx : ∀ i, |x i| ≤ 1) : |v-a.c| ≤ a.width := by
  rw [show v-a.c = v-a.eval x + ∑ i, a.g i*x i by unfold eval; ring]
  exact (abs_add_le _ _).trans (add_le_add h (norm a.g hx))

lemma I.fixed (v : ℝ) (x : Coord) : (Jet.fixed v).I x v := by simp [Jet.fixed,I,eval]

lemma I.add (h : a.I x v) (k : b.I x w) : (a.add b).I x (v+w) := by
  have e : (a.add b).eval x = a.eval x+b.eval x := by
    simp [eval,Jet.add,add_mul,Finset.sum_add_distrib];ring
  unfold I
  rw [e, show v+w-(a.eval x+b.eval x)=(v-a.eval x)+(w-b.eval x) by ring]
  exact (abs_add_le _ _).trans (add_le_add h k)

lemma I.scale (h : a.I x v) (k : ℝ) : (a.scale k).I x (k*v) := by
  have e : (a.scale k).eval x = k*a.eval x := by
    simp [eval,Jet.scale,mul_add,mul_assoc,Finset.mul_sum]
  unfold I
  rw [e,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

lemma I.mul (h : a.I x v) (k : b.I x w) (hx : ∀ i, |x i| ≤ 1) :
    (a.mul b).I x (v*w) := by
  have e : v*w-(a.mul b).eval x =
      (v-a.c)*(w-b.c)+a.c*(w-b.eval x)+b.c*(v-a.eval x) := by
    simp only [eval,Jet.mul,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  unfold I
  rw [e]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (h.width_le hx) (k.width_le hx) (abs_nonneg _)
      ((abs_nonneg _).trans (h.width_le hx))) (mul_le_mul_of_nonneg_left k (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

lemma I.round (h : a.I x v) (hx : ∀ i, |x i| ≤ 1)
    (e : a.r+|a.c-b.c|+(∑ i, |a.g i-b.g i|) ≤ b.r) : b.I x v := by
  have id : v-b.eval x = (v-a.eval x)+(a.c-b.c)+∑ i, (a.g i-b.g i)*x i := by
    simp only [eval,sub_mul,Finset.sum_sub_distrib];ring
  unfold I
  rw [id]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add h le_rfl)) (norm (fun i => a.g i-b.g i) hx)).trans e)

def slope (a : Jet) (c k r : ℝ) : Jet := ⟨c,fun i => k*a.g i,|k| *a.r+r⟩
lemma I.slope (h : a.I x v) {c k r : ℝ} (e : |w-c-k*(v-a.c)| ≤ r) :
    (a.slope c k r).I x w := by
  have id : w-(a.slope c k r).eval x = k*(v-a.eval x)+(w-c-k*(v-a.c)) := by
    simp only [eval,Jet.slope,mul_assoc,← Finset.mul_sum];ring
  unfold I
  rw [id]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h (abs_nonneg _)) e

lemma I.inv (h : a.I x v) (hx : ∀ i, |x i| ≤ 1) {l : ℝ} (hl : 0 < l)
    (hv : l ≤ v) (hc : 0 < a.c) :
    (a.slope (1/a.c) (-(1/a.c)^2) ((1/a.c)^2*a.width^2/l)).I x (1/v) := by
  apply h.slope
  have vp := hl.trans_le hv
  have e : 1/v-1/a.c- -(1/a.c)^2*(v-a.c) = (1/a.c)^2*(v-a.c)^2/v := by
    field_simp;ring
  rw [e,abs_of_nonneg (by positivity)]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (h.width_le hx) 2) (sq_nonneg _))
    hl hv

lemma I.root (h : a.I x (v^2)) {c l : ℝ} (hc : 0 < c) (he : c^2 = a.c)
    (hl : 0 < l) (hv : l ≤ v) (hx : ∀ i, |x i| ≤ 1) :
    (a.slope c (1/(2*c)) ((1/(2*c))*(a.width/(l+c))^2)).I x v := by
  have hp := hl.trans_le hv
  have hw : |v-c| ≤ a.width/(l+c) := by
    rw [le_div_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_left (add_le_add_left hv c) (abs_nonneg (v-c))).trans
    rw [← abs_of_pos (add_pos hp hc),← abs_mul,mul_comm (v-c),← sq_sub_sq,he]
    exact h.width_le hx
  apply h.slope
  rw [show v-c-1/(2*c)*(v^2-a.c) = -(1/(2*c)*(v-c)^2) by rw [← he];field_simp;ring,
    abs_neg,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_left₀ (abs_nonneg _) hw 2) (by positivity)

end Jet
end Sphere.M733Proof.Mid
