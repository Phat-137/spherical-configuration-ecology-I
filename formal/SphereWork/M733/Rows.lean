import SphereWork.M733.Polar

noncomputable section
namespace Sphere.M733Proof.Mid
open Sphere.M733.Batch

def Row.columns (w : Row) : List ℝ :=
  [w.hh,w.hk,w.kk,w.hd,w.kd,w.dd,w.B,w.C,w.M]

def weights (a b v : Triple) : List ℝ :=
  [a.x*b.x,a.x*b.y+a.y*b.x,a.y*b.y,a.x*b.z+a.z*b.x,a.y*b.z+a.z*b.y,a.z*b.z,
    v.x,v.y,v.z]

def products : List ℝ → List ℝ → ℝ
  | u::us,v::vs => u*v + products us vs
  | _,_ => 0

lemma products_eq (w : Row) (a b v : Triple) :
    products (weights a b v) w.columns = w.atPair a b v := by
  simp only [products,weights,Row.columns,Row.atPair]
  ring

/-- Indexed by position, so two equal rounded columns can have distinct exact values. -/
inductive Match (j : ℕ) (x : ℕ → ℝ) (D S : ℝ) :
    List Term → List ℝ → List ℝ → Prop
  | nil : Match j x D S [] [] []
  | cons {t : Term} {w f : ℝ} {ts ws fs}
    (hw : (t.weight : ℝ) = D*w)
    (hf : |S*f - plane t.value (8*j) x| ≤ (t.error j : ℝ))
    (tail : Match j x D S ts ws fs) : Match j x D S (t::ts) (w::ws) (f::fs)

lemma Match.bound {j x D S ts ws fs} (h : Match j x D S ts ws fs) :
    plane (affine ts) (8*j) x ≤ D*S*products ws fs := by
  induction h with
  | nil => simp [products,plane,affine]
  | @cons t w f ts ws fs hw hf _ ih =>
    rw [plane_cons,products]
    have e := mul_le_mul_of_nonneg_left hf (abs_nonneg (t.weight:ℝ))
    rw [← abs_mul] at e
    have k : (t.weight.natAbs:ℝ) = |(t.weight:ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [k,hw]
    rw [hw] at e
    linarith only [ih,(abs_le.mp e).1]

set_option maxRecDepth 4096 in
lemma unpack {n p m raw bias lanes marks j : ℕ} {ts : List Term}
    {D S L : ℝ} {x : ℕ → ℝ} {a b v : Triple} {w : Row}
    (ok : check raw bias p m lanes marks = true)
    (eq : raw = Sphere.M733.Batch.dot (8*n) (ts.map Term.column))
    (eb : bias = mass (ts.map Term.column))
    (el : lanes = ones (8*n)) (em : marks = mask (8*n))
    (hc : bounded (8*n) (ts.map Term.column))
    (h : bias < G) (hp : p < G) (hm : m < G) (hj : j < n)
    (hd : 0 < D) (hs : 0 < S) (hl : D*S*L = (p:ℝ)-m)
    (hx : ∀ i, |x i| ≤ 1) (fit : Match j x D S ts (weights a b v) w.columns) :
    L < w.atPair a b v := by
  have a1 := Sphere.Numerics.rows ok eq eb el em hc h hp hm j hj
  have a2 : (p:ℝ)-m < (margin (affine ts) (8*j) : ℝ) := by exact_mod_cast a1
  apply (mul_lt_mul_iff_right₀ (mul_pos hd hs)).mp
  rw [hl,← products_eq]
  exact a2.trans_le ((plane_min _ _ hx).trans fit.bound)

#print axioms unpack
end Sphere.M733Proof.Mid
