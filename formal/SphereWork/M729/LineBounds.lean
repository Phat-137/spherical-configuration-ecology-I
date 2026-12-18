import SphereWork.M729.Lines
import SphereWork.M729.Envelope

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-! Semantics of a two-variable line and its error term. -/

def Fits (g : Line) (x a b : ℝ) (m e : ℕ) : Prop :=
  ∃ T V U E : ℝ, Near den T g.t m e ∧ Near den V g.v m e ∧ Near den U g.u m e ∧
    Near den E g.e m e ∧ |x - (T + V*a + U*b)| ≤ E

namespace Fits

variable {g h : Line} {x y a b : ℝ} {m n e f : ℕ}

lemma add (hg : Fits g x a b m e) (hh : Fits h y a b n f)
    (hm : m+n ≤ 64 := by decide) : Fits (g.add h) (x+y) a b (m+n) (e+f) := by
  obtain ⟨T,V,U,E,ht,hv,hu,he,hg⟩ := hg
  obtain ⟨t,v,u,F,kt,kv,ku,ke,hh⟩ := hh
  simp only [Fits, Line.add]
  refine ⟨T+t,V+v,U+u,E+F,ht.add kt hm,hv.add kv hm,hu.add ku hm,he.add ke hm,?_⟩
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hg,abs_le.mp hh]

lemma scale {c : ℝ} {q : ℕ} (hg : Fits g x a b m e) (hc : Near den c q 1 0)
    (hm : 1*m ≤ 64 := by decide) : Fits (g.scale q) (c*x) a b m (e+2) := by
  obtain ⟨T,V,U,E,ht,hv,hu,he,hg⟩ := hg
  have hw {v : ℝ} {u : ℕ} (w : Near den v u 1 0) {r t} (h : Near den r t m e) :
      Near den (v*r) (ml den u t) m (e+2) := by
    simpa only [one_mul, zero_mul, zero_add, mul_one] using
      w.mul h hm (by decide) (by simp)
  simp only [Fits, Line.scale]
  refine ⟨c*T,c*V,c*U,|c| * E,hw hc ht,hw hc hv,hw hc hu,hw hc.abs he,?_⟩
  rw [show c*x-(c*T + c*V*a + c*U*b) = c*(x-(T+V*a+U*b)) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left hg (abs_nonneg _)

lemma bound (hg : Fits g x a b m e) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |x*den - (((g.t:ℝ)-bias) + ((g.v:ℝ)-bias)*a + ((g.u:ℝ)-bias)*b)| ≤
      (g.e:ℝ)-bias + 4*e := by
  obtain ⟨T,V,U,E,ht,hv,hu,he,hg⟩ := hg
  have h₁ := ht.err
  have h₂ := hv.err.component ha
  have h₃ := hu.err.component hb
  have h₄ := he.err
  have h₅ := mul_le_mul_of_nonneg_right hg den_pos.le
  rw [show |x - (T+V*a+U*b)| * den = |(x - (T+V*a+U*b))*den| by
    rw [abs_mul, abs_of_pos den_pos]] at h₅
  unfold Close at h₁ h₄
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁, abs_le.mp h₂, abs_le.mp h₃,
    abs_le.mp h₄, abs_le.mp h₅, bias_real]

lemma upper (hg : Fits g x a b m e) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    x*den ≤ (g.both:ℝ) - 2*bias + ((g.v:ℝ)-bias)*a + ((g.u:ℝ)-bias)*b + 4*e := by
  rw [Line.both, Nat.add_eq, Nat.cast_add]
  linarith only [(abs_le.mp (hg.bound ha hb)).2]

lemma range (hg : Fits g x a b m e) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |x*den - ((g.t:ℝ)-bias)| ≤
      delta bias g.v + (delta bias g.u:ℝ) + ((g.e:ℝ)-bias) + 4*e := by
  have aux (n : ℕ) {c : ℝ} (h : |c| ≤ 1) : |((n:ℝ)-bias)*c| ≤ delta bias n := by
    rw [abs_mul, delta_cast, abs_sub_comm (bias:ℝ)]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (mul_one _)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (hg.bound ha hb),
    abs_le.mp (aux g.v ha), abs_le.mp (aux g.u hb)]

end Fits

end
end Sphere.Proofs.M729Work
