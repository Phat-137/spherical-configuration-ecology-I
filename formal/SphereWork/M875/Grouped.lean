import SphereWork.M875.IntegerStep

namespace Sphere.Work.M875.Grouped

def part (c : CertDataF) (i n : ℕ) : CertDataF :=
  { c with eq := (c.eq.drop i).take n }

theorem step (a b : List KValF) (c : CertDataF)
    (ha : a.length = (evalRowZero c.d).length)
    (hb : b.length = (evalRowZero c.d).length)
    (h : sumStepF a (certChunk1 c) b = true) :
    ((certChunk1 c).map (List.map KValF.toK)).foldl vecAddK (a.map KValF.toK) = b.map KValF.toK := by
  apply sumStepF_sound c.d a b _ ha _ hb h
  intro r hr
  apply certRowsF_len c
  rw [certRowsF_eq_chunks]
  simp [hr]

private lemma fq_complete (x y : FQ) (h : x.toQ = y.toQ) : fqEq x y = true := by
  have hx : (x.denom : ℚ) ≠ 0 := by unfold FQ.denom; positivity
  have hy : (y.denom : ℚ) ≠ 0 := by unfold FQ.denom; positivity
  have hh := (div_eq_div_iff hx hy).mp h
  simp only [fqEq, decide_eq_true_eq, beq_iff_eq]
  exact_mod_cast hh

private lemma complete (xs ys : List KValF) (h : xs.map KValF.toK = ys.map KValF.toK) :
    (xs.zipWith KValF.eqb ys).all id = true := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      have h1 : x.1.toQ = y.1.toQ := congrArg Prod.fst h.1
      have h2 : x.2.toQ = y.2.toQ := congrArg Prod.snd h.1
      simp [KValF.eqb, fq_complete _ _ h1, fq_complete _ _ h2, ih _ h.2]

theorem finish (a b : List KValF) (rows : List (List KValF))
    (hl : a.length = b.length)
    (h : (rows.map (List.map KValF.toK)).foldl vecAddK (a.map KValF.toK) = b.map KValF.toK) :
    sumStepF a rows b = true := by
  unfold sumStepF
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨beq_iff_eq.mpr hl, complete _ _ ?_⟩
  rw [foldl_vecAddKF_toK]
  exact h

end Sphere.Work.M875.Grouped
