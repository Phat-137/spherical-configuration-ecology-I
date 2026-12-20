import SphereWork.M715.Tag
namespace Sphere.M715
open Sphere.Tasks Sphere.Numerics

structure Score where
  y : ℤ
  p : ℤ
  z : ℤ
  x : ℤ
  w : ℤ

def Score.OK (s : Score) : Prop :=
  lower s.y s.p s.z s.x = true ∧ 0 ≤ s.w

theorem extraScore {a b c d : ℤ} (h : lower a b c d = true) : 0 ≤ a := by
  simp only [lower,decide_eq_true_eq] at h
  exact h.1

theorem Row.weaken {t : Row} {a : AtData} {u : R} {n : ℤ} {s : ℕ}
    (hn : 0 ≤ n) (h : t.test a u n s = true) : t.test a u 0 s = true := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  exact ⟨h.1,hn.trans h.2⟩

def Witness.reuse (v : Witness) (s : Score) :=
  let o := v.ord
  let t := v.atK
  o.test && o.n.check v.direct v.other v.order v.alt &&
    v.x.test t o.X s.x 1 && v.y.test t o.Yh s.y 2 && v.p.test t o.Pp s.p 3 &&
    v.z.test t o.Z s.z 0 && (decide (isZeroI o.W1) || v.w.test t o.W s.w 0) &&
    v.n.test t o.n.Np v.direct 0

theorem Witness.weaken {v : Witness} {s : Score} (hs : s.OK) (h : v.reuse s = true) :
    v.test = true := by
  simp only [Score.OK,lower,decide_eq_true_eq] at hs
  obtain ⟨⟨a,b,c,d⟩,e⟩ := hs
  simp only [reuse,test,Bool.and_eq_true,Bool.or_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨r,x⟩,y⟩,p⟩,z⟩,w⟩,n⟩ := h
  exact ⟨⟨⟨⟨⟨⟨r,Row.weaken d x⟩,Row.weaken a y⟩,Row.weaken b p⟩,Row.weaken c z⟩,
    w.imp_right (Row.weaken e)⟩,n⟩

def slotReuse (s : Option Payload) (c : Chart) (H R0 w δ : R) (sp sy : Bool) (r : Score) :=
  match s with
  | none => slot none c H R0 w δ sp sy
  | some f => f.speed.valid c H R0 w δ &&
    (f.make (f.speed.terms c H R0 w δ sy) sp sy).reuse r

theorem slot_weaken {s : Option Payload} {c : Chart} {H R0 w δ : R} {sp sy : Bool} {r : Score}
    (hr : r.OK) (h : slotReuse s c H R0 w δ sp sy r = true) :
    slot s c H R0 w δ sp sy = true := by
  cases s with
  | none => exact h
  | some f =>
    change (_ && _) = true at h ⊢
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp h).1,
      Witness.weaken hr (Bool.and_eq_true_iff.mp h).2⟩

structure Marks where
  nn : Score
  np : Score
  pn : Score
  pp : Score

def Marks.valid (r : Marks) := r.nn.OK ∧ r.np.OK ∧ r.pn.OK ∧ r.pp.OK

def recheck (s : Four) (r : Marks) (p : Box36) (b : Bool) :=
  let c := initial p b
  let D := deltaI p c
  let f := fun x y => slotReuse (s.get x y) c (p 3) (p 4) (p 5) D x y
  decide (0 < (R.two.mul c.ell).lo ∧ safeTerms c) &&
  f false false r.nn && f false true r.np && f true false r.pn && f true true r.pp

theorem reuseNode (old : M404) {p : Box36} {b : Bool} (s : Four) (r : Marks) (hr : r.valid)
    (ok : recheck s r (tighten p b) b = true) : NodeOK b p := by
  apply ordinary_node old s
  simp only [recheck,Four.test,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
  obtain ⟨⟨⟨⟨⟨a,d⟩,h1⟩,h2⟩,h3⟩,h4⟩ := ok
  refine ⟨a,d,?_⟩
  intro x y
  cases x <;> cases y
  · exact slot_weaken hr.1 h1
  · exact slot_weaken hr.2.1 h2
  · exact slot_weaken hr.2.2.1 h3
  · exact slot_weaken hr.2.2.2 h4

theorem oldNode {p : Box36} {b : Bool} (l u : Fin 6 → ℤ)
    (f : ∀ {x : Params}, (∀ i, (l i:ℝ) ≤ 68719476736*x i ∧ 68719476736*x i ≤ (u i:ℝ)) →
        ¬ viable b x)
    (h : ∀ i, p i = ⟨l i,u i⟩) : NodeOK b p := by
  apply oldLeaf
  intro x hx
  apply f
  intro i
  simpa only [h i] using hx i

end Sphere.M715
