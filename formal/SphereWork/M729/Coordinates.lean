import SphereWork.M729.Samples

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-!
Coordinates for the prescribed labelling. The last projection has
angle -z. Its y-coordinate is negated before taking the half-sum and
half-difference with the other side projection.
-/

open Real

def latitude (x : ℝ) := x ∈ Set.Icc ((1034/1024)/2) (π/2)

structure Ordered (ω : Seven ℝ) : Prop where
  a : ω.a ∈ Set.Icc ((1034/1024)/2) (π-(1034/1024)/2)
  l : latitude ω.l
  p : latitude ω.p
  q : latitude ω.q
  x : 0 ≤ ω.x
  xm : ω.x ≤ min ω.a (π-ω.a)
  y : ω.a ≤ ω.y
  z : ω.a ≤ ω.z
  lower : π ≤ ω.y+ω.z
  upper : ω.y+ω.z ≤ 2*π
  bound : max ω.y ω.z ≤ π+ω.a

def px (v u : ℝ) := cos v*cos u
def py (v u : ℝ) := cos v*sin u

def chart (ω : Seven ℝ) : Points 8 :=
  ![xyz (cos ω.a) (sin ω.a) 0, xyz (cos ω.a) (-sin ω.a) 0,
    xyz (px ω.l ω.x) (py ω.l ω.x) (sin ω.l), xyz (px ω.l ω.x) (py ω.l ω.x) (-sin ω.l),
    xyz (px ω.p ω.y) (py ω.p ω.y) (sin ω.p), xyz (px ω.p ω.y) (py ω.p ω.y) (-sin ω.p),
    xyz (px ω.q ω.z) (-py ω.q ω.z) (sin ω.q), xyz (px ω.q ω.z) (-py ω.q ω.z) (-sin ω.q)]

lemma latitude.cos_nonneg {x : ℝ} (h : latitude x) : 0 ≤ cos x :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [h.1, Real.pi_pos], h.2⟩

lemma latitude.sin_nonneg {x : ℝ} (h : latitude x) : 0 ≤ sin x :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [h.1]) (by linarith [h.2, Real.pi_pos])

lemma to_chart {X : Points 8} (h : separatedFixed X) :
    ∃ ω : Seven ℝ, Ordered ω ∧ X = chart ω := by
  obtain ⟨a,l,p,q,x,y,z,ha,hl,hp,hq,hx,hxm,hy,hz,hlo,hhi,hm,hX⟩ := h
  refine ⟨⟨a,l,p,q,x,y,z⟩, ⟨ha,hl,hp,hq,hx,hxm,hy,hz,hlo,hhi,hm⟩, ?_⟩
  have hr (t : ℝ) (ht : latitude t) : Real.sqrt (1-sin t^2) = cos t := by
    rw [show 1-sin t^2 = cos t^2 by linarith [Real.sin_sq_add_cos_sq t],
      Real.sqrt_sq ht.cos_nonneg]
  rw [hX]
  simp [chart, polar, px, py, hr l hl, hr p hp, hr q hq]

def coeffC (ω : Seven ℝ) := cos ω.a
def coeffA (ω : Seven ℝ) := px ω.l ω.x
def coeffB (ω : Seven ℝ) := -(px ω.p ω.y + px ω.q ω.z)/2
def coeffM (ω : Seven ℝ) := (py ω.p ω.y + py ω.q ω.z)/2
def coeffH (ω : Seven ℝ) := py ω.l ω.x
def coeffK (ω : Seven ℝ) := (py ω.q ω.z - py ω.p ω.y)/2
def coeffD (ω : Seven ℝ) := (px ω.p ω.y - px ω.q ω.z)/2

lemma Ordered.coeffH_nonneg {ω : Seven ℝ} (h : Ordered ω) : 0 ≤ coeffH ω :=
  mul_nonneg h.l.cos_nonneg (sin_nonneg_of_nonneg_of_le_pi h.x
    ((h.xm.trans (min_le_left _ _)).trans (by linarith [h.a.2])))

lemma recover {ω : Seven ℝ} (h : Ordered ω) :
    chart ω = twoFixed (coeffC ω) (coeffA ω) (coeffB ω) (coeffM ω)
      (coeffH ω) (coeffK ω) (coeffD ω) := by
  have hc : rimRadius (cos ω.a) = sin ω.a := by
    unfold rimRadius
    rw [show 1-cos ω.a^2 = sin ω.a^2 by linarith [sin_sq_add_cos_sq ω.a],
      Real.sqrt_sq (sin_nonneg_of_nonneg_of_le_pi (by linarith [h.a.1]) (by linarith [h.a.2]))]
  have hroot (v u : ℝ) (hv : latitude v) :
      Real.sqrt (1 - px v u ^ 2 - py v u ^ 2) = sin v := by
    have he : 1 - px v u ^ 2 - py v u ^ 2 = sin v ^ 2 := by
      unfold px py
      linarith only [sin_sq_add_cos_sq v, congrArg (fun t => cos v^2*t) (sin_sq_add_cos_sq u)]
    rw [he, Real.sqrt_sq hv.sin_nonneg]
  have h₁ : -coeffB ω + coeffD ω = px ω.p ω.y := by unfold coeffB coeffD; ring
  have h₂ : -coeffB ω - coeffD ω = px ω.q ω.z := by unfold coeffB coeffD; ring
  have h₃ : coeffM ω - coeffK ω = py ω.p ω.y := by unfold coeffM coeffK; ring
  have h₄ : -coeffM ω - coeffK ω = -py ω.q ω.z := by unfold coeffM coeffK; ring
  rw [twoFixed, h₁, h₂, h₃, h₄]
  simp only [chart, coeffC, coeffA, coeffH, hc, pairPoint, pairBack, neg_sq,
    hroot _ _ h.l, hroot _ _ h.p, hroot _ _ h.q]

private lemma flip_xyz (x y z : ℝ) :
    reflection (xyz 0 0 1) (xyz x y z) = xyz x y (-z) := by
  rw [reflection, inner_xyz]
  ext i
  fin_cases i <;> simp [xyz]
  ring

lemma chart_mirror (ω : Seven ℝ) : Mirror (chart ω) (xyz 0 0 1) := by
  have h : ∀ y ∈ Set.range (chart ω), reflection (xyz 0 0 1) y ∈ Set.range (chart ω) := by
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ⟨0, by simp [chart, flip_xyz]⟩
    · exact ⟨1, by simp [chart, flip_xyz]⟩
    · exact ⟨3, by simp [chart, flip_xyz]⟩
    · exact ⟨2, by simp [chart, flip_xyz]⟩
    · exact ⟨5, by simp [chart, flip_xyz]⟩
    · exact ⟨4, by simp [chart, flip_xyz]⟩
    · exact ⟨7, by simp [chart, flip_xyz]⟩
    · exact ⟨6, by simp [chart, flip_xyz]⟩
  constructor
  · have hs : ‖xyz 0 0 1‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_xyz]
      norm_num
    nlinarith [norm_nonneg (xyz 0 0 1)]
  · apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact h x hx
    · rintro x hx
      refine ⟨_, h x hx, ?_⟩
      obtain ⟨i,rfl⟩ := hx
      fin_cases i <;> simp [chart, flip_xyz]

end
end Sphere.Proofs.M729Work
