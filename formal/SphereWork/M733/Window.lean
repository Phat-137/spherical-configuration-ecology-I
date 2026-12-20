import SphereWork.M733.RootError

noncomputable section
namespace Sphere.M733Proof.Mid
structure Window where
  mid : Fin 7 → ℚ
  rad : Fin 7 → ℚ

def Window.var (o : Window) (i : Fin 7) : QJet :=
  ⟨o.mid i,fun j => if j=i then o.rad i else 0,0⟩

def Window.spans (o : Window) (b : Box) : Prop :=
  ∀ i, (o.mid i : ℝ)-o.rad i ≤ (b i).1 ∧ (b i).2 ≤ (o.mid i : ℝ)+o.rad i

lemma Window.params {o : Window} {b : Box} {p : Pose} {s : ℝ}
    (ho : o.spans b) (h : inside b p s) :
    ∃ x : Coord, (∀ i, |x i| ≤ 1) ∧ ∀ i, (o.var i).Fits x (coords p s i) := by
  have one (i : Fin 7) : ∃ u : ℝ, |u| ≤ 1 ∧
      coords p s i = (o.mid i : ℝ)+o.rad i*u := by
    have e : |coords p s i-(o.mid i:ℝ)| ≤ (o.rad i:ℝ) := by
      rw [abs_le];constructor <;> linarith only [(h i).1,(h i).2,(ho i).1,(ho i).2]
    rcases ((abs_nonneg _).trans e).eq_or_lt with eq|pos
    · refine ⟨0,by simp,?_⟩
      have hz := abs_nonpos_iff.mp (e.trans_eq eq.symm)
      linarith
    refine ⟨(coords p s i-o.mid i)/o.rad i,?_,?_⟩
    · rw [abs_div,abs_of_pos pos,div_le_iff₀ pos,one_mul];exact e
    · rw [mul_div_cancel₀ _ pos.ne'];ring
  choose x hx he using one
  refine ⟨x,hx,fun i => ?_⟩
  rw [he]
  simp [QJet.Fits,Jet.I,Jet.eval,QJet.real,var,apply_ite (fun v : ℚ => (v:ℝ)),ite_mul]

lemma Pose.ub (p : Pose) : 1/2 ≤ p.u := by linarith [p.plus,p.minus]

lemma Pose.lift (p : Pose) {s : ℝ} (hs : s=1 ∨ s= -1) :
    let y := coords p s
    p.c = y 0 + y 2 + y 1 ∧ p.a = y 0 + y 2 - y 1 ∧
    p.m = Real.sqrt ((1-(y 0)^2)/2) + y 3 ∧
    s*p.d = (y 6-p.m*y 5)/y 0 ∧
    s*p.e = y 6 / p.u ∧
    p.u = (Real.sqrt (1-p.b^2-p.m^2-(s*p.d)^2-(s*p.k)^2+2*y 6) +
           Real.sqrt (1-p.b^2-p.m^2-(s*p.d)^2-(s*p.k)^2-2*y 6))/2 := by
  have hb : 0 < p.b := by
    have e := p.mid
    unfold Sphere.Tasks.twoMid at e
    dsimp only at e
    rcases e with e|e <;> linarith [e.1.1]
  have hu : 0 < p.u := by linarith [p.ub]
  have ss : s^2 = 1 := by rcases hs with rfl|rfl <;> norm_num
  have hp : 0 ≤ p.u+s*p.e := by rcases hs with rfl|rfl <;> linarith [p.plus,p.minus]
  have hm : 0 ≤ p.u-s*p.e := by rcases hs with rfl|rfl <;> linarith [p.plus,p.minus]
  change p.c = p.b+((p.c+p.a)/2-p.b)+(p.c-p.a)/2 ∧
    p.a = p.b+((p.c+p.a)/2-p.b)-(p.c-p.a)/2 ∧
    p.m = Real.sqrt ((1-p.b^2)/2)+(p.m-Real.sqrt ((1-p.b^2)/2)) ∧
    s*p.d = (s*(p.b*p.d+p.m*p.k)-p.m*(s*p.k))/p.b ∧
    s*p.e = s*(p.b*p.d+p.m*p.k)/p.u ∧
    p.u = (Real.sqrt (1-p.b^2-p.m^2-(s*p.d)^2-(s*p.k)^2+2*(s*(p.b*p.d+p.m*p.k))) +
           Real.sqrt (1-p.b^2-p.m^2-(s*p.d)^2-(s*p.k)^2-2*(s*(p.b*p.d+p.m*p.k))))/2
  refine ⟨by ring,by ring,by ring,?_,?_,?_⟩
  · apply (eq_div_iff hb.ne').mpr;ring
  · change s*p.e = s*(p.b*p.d+p.m*p.k)/p.u
    apply (eq_div_iff hu.ne').mpr;rw [← p.ue];ring
  · have e1 : 1-p.b^2-p.m^2-(s*p.d)^2-(s*p.k)^2+2*(s*(p.b*p.d+p.m*p.k)) =
        (p.u+s*p.e)^2 := by
      rw [← p.ue,add_sq,mul_pow,mul_pow,mul_pow,ss,p.u2];ring
    have e2 : 1-p.b^2-p.m^2-(s*p.d)^2-(s*p.k)^2-2*(s*(p.b*p.d+p.m*p.k)) =
        (p.u-s*p.e)^2 := by
      rw [← p.ue,sub_sq,mul_pow,mul_pow,mul_pow,ss,p.u2];ring
    rw [e1,e2,Real.sqrt_sq hp,Real.sqrt_sq hm]; ring

#print axioms Pose.lift
end Sphere.M733Proof.Mid
