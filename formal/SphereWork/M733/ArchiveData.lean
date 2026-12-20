import SphereWork.M733.Pack

namespace Sphere.M733Proof.Mid.Archive
open Sphere.M733.Batch

structure QTriple where
  x : ℚ
  y : ℚ
  z : ℚ

noncomputable def QTriple.real (a : QTriple) : Triple := ⟨a.x,a.y,a.z⟩

structure Sample where
  a : QTriple
  b : QTriple
  v : QTriple
  L : ℚ
  D : ℚ
  u : List ℤ
  bias : ℕ
  p : ℕ
  m : ℕ

structure Col where
  value : Array ℤ
  error : Array ℤ

def Col.term (c : Col) (w : ℤ) : Term :=
  ⟨w, fun i => c.value[i]?.getD 0, fun i => c.error[i]?.getD 0⟩

structure Table where
  n : ℕ
  s : ℚ
  cols : List Col

def Table.matches (t : Table) (j : ℕ) (q : QForm) :=
  colCheck j t.s (t.cols.map (fun c => c.term 0)) q.columns

def terms (cs : List Col) (u : List ℤ) := List.zipWith Col.term cs u

def Sample.coeffs (z : Sample) : List ℚ :=
  let a := z.a
  let b := z.b
  [a.x*b.x,a.x*b.y+a.y*b.x,a.y*b.y,a.x*b.z+a.z*b.x,a.y*b.z+a.z*b.y,
    a.z*b.z,z.v.x,z.v.y,z.v.z]

lemma Sample.coeffs_real (z : Sample) :
    z.coeffs.map (fun r => (r:ℝ)) = weights z.a.real z.b.real z.v.real := by
  simp [Sample.coeffs,QTriple.real,weights]

def Sample.valid (z : Sample) (s : ℚ) :=
  decide (0 < z.D ∧ z.D*s*z.L = (z.p:ℚ)-z.m ∧ z.u.map (fun w => (w:ℚ)) =
    z.coeffs.map (fun x => z.D*x) ∧ z.bias = (z.u.map (fun w => w.natAbs*Sphere.M733.Batch.O)).sum ∧
    z.bias < G ∧ z.p < G ∧ z.m < G)

lemma weights_ok {cs : List Col} {us : List ℤ} {rs : List ℚ} {D : ℚ}
    (len : cs.length = us.length)
    (eq : us.map (fun w => (w:ℚ)) = rs.map (fun x => D*x)) :
    List.Forall₂ (fun (t : Term) w => (t.weight:ℝ) = (D:ℝ)*w)
      (terms cs us) (rs.map (fun r => (r:ℝ))) := by
  induction cs generalizing us rs with
  | nil =>
    cases us <;> cases rs <;> simp_all [terms]
  | cons c cs ih =>
    cases us with
    | nil => simp at len
    | cons u us =>
      cases rs with
      | nil => simp at eq
      | cons r rs =>
        change (u:ℚ)::us.map (fun w => (w:ℚ)) = D*r::rs.map (fun x => D*x) at eq
        rw [List.cons.injEq] at eq
        simp only [List.length_cons,Nat.succ.injEq] at len
        exact .cons (show (u:ℝ) = (D:ℝ)*r by exact_mod_cast eq.1) (ih len eq.2)

lemma col_weight {cs : List Col} {us : List ℤ} (len : cs.length = us.length)
    (j : ℕ) (s : ℚ) (vs : List QJet) :
    colCheck j s (terms cs us) vs = colCheck j s (cs.map (fun c => c.term 0)) vs := by
  induction cs generalizing us vs with
  | nil => cases us <;> simp_all [terms]
  | cons c cs ih =>
    cases us with
    | nil => simp at len
    | cons u us =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      cases vs with
      | nil => rfl
      | cons v vs =>
        change ((QJet.column (c.term 0) j s).encloses v && colCheck j s (terms cs us) vs) = _
        rw [ih len]
        rfl

end Sphere.M733Proof.Mid.Archive
