import SphereWork.M712.Circ
namespace Sphere.M712Bridge.Fx
open Sphere.Tasks Real

structure Arc where
  span : R
  centre : R
  g : Fin 6 → R

def Arc.rad (u : Arc) := absR (mul piBound (sub u.span u.centre))
def Arc.plus (u v : Arc) : Arc := ⟨add u.span v.span,add u.centre v.centre,fun i => add (u.g i) (v.g i)⟩
def Arc.minus (u v : Arc) : Arc := ⟨sub u.span v.span,sub u.centre v.centre,fun i => sub (u.g i) (v.g i)⟩
def Arc.axis (b : Box) (i : Fin 6) : Arc :=
  ⟨b i,point (mid b i),fun j => if i = j then Ione else point 0⟩
def Arc.fixed (r : R) : Arc := ⟨r,r,fun _ => point 0⟩

noncomputable def offset (b : Box) (p : Fin 6 → ℝ) (i : Fin 6) :=
  π*(p i/unit-(mid b i:ℝ)/unit)

def Arc.Ok (u : Arc) (x : Fin 6 → ℝ) (v : ℝ) : Prop :=
  ∃ c : ℝ, ∃ d : Fin 6 → ℝ, Fits u.span v ∧ Fits u.span c ∧ Fits u.centre c ∧
    (∀ i, Fits (u.g i) (d i)) ∧ π*(v-c) = ∑ i, d i*x i

theorem zero_fit : Fits (point 0) 0 := by norm_num [Fits,point]

variable {u v : Arc} {x : Fin 6 → ℝ} {a b : ℝ}
theorem Arc.Ok.plus (hu : u.Ok x a) (hv : v.Ok x b) : (u.plus v).Ok x (a+b) := by
  obtain ⟨c,d,f,g,h,j,k⟩ := hu
  obtain ⟨C,D,F,G,H,J,K⟩ := hv
  refine ⟨c+C,fun i => d i+D i,f.add F,g.add G,h.add H,fun i => (j i).add (J i),?_⟩
  simp only [add_mul,Finset.sum_add_distrib,← k,← K]
  ring

theorem Arc.Ok.minus (hu : u.Ok x a) (hv : v.Ok x b) : (u.minus v).Ok x (a-b) := by
  obtain ⟨c,d,f,g,h,j,k⟩ := hu
  obtain ⟨C,D,F,G,H,J,K⟩ := hv
  refine ⟨c-C,fun i => d i-D i,f.sub F,g.sub G,h.sub H,fun i => (j i).sub (J i),?_⟩
  simp only [sub_mul,Finset.sum_sub_distrib,← k,← K]
  ring

theorem Arc.const_ok {r : R} (ha : Fits r a) : (fixed r).Ok x a :=
  ⟨a,fun _ => 0,ha,ha,ha,fun _ => zero_fit,by simp⟩

theorem Arc.axis_ok {B : Box} {p : Fin 6 → ℝ} (hm : contains B p) (i : Fin 6) :
    (axis B i).Ok (offset B p) (p i/unit) := by
  have ok : (B i).1 ≤ (B i).2 := by exact_mod_cast (hm i).1.trans (hm i).2
  refine ⟨(mid B i:ℝ)/unit,fun j => if i=j then 1 else 0,?_,?_,point_ok _,?_,?_⟩
  · unfold Fits; rw [mul_div_cancel₀ _ pos.ne']; exact hm i
  · change Fits (B i) _
    unfold Fits; rw [mul_div_cancel₀ _ pos.ne']
    exact_mod_cast (show (B i).1 ≤ mid B i ∧ mid B i ≤ (B i).2 by unfold mid; omega)
  · intro j; by_cases he : i=j
    · simpa [axis,he] using one_ok
    · simpa [axis,he] using zero_fit
  · simp [ite_mul,offset]

theorem seg_fit {I : R} (ha : Fits I a) (hb : Fits I b)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : Fits I (a+t*(b-a)) := by
  unfold Fits at *
  constructor <;> nlinarith only [mul_le_mul_of_nonneg_left ha.1 (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hb.1 ht.1,mul_le_mul_of_nonneg_left hb.2 ht.1]

end Sphere.M712Bridge.Fx
