import SphereWork.M712.Linear
namespace Sphere.M712Bridge.Fx
open Sphere.Tasks

/-- Transport a previously proved strict comparison by bounding only
the difference in the two outward roundings. -/
theorem transport {n s c u s' c' u' : ℤ} (old : u < n*s+c)
    (gap : u'-u ≤ n*(s'-s)+(c'-c)) : u' < n*s'+c' := by
  rw [mul_sub] at gap
  omega

/-- Each bit is supplied offline, false for direct intervals and true for
the centered Taylor bound. All degrees and tangent points stay fixed. -/
def scheduled (B : Box) (n : ℕ) : List Bool → Windows → Bool
  | [r], .tail w u =>
    let z := planned B r w n
    nonneg w && decide (0 ≤ z.s ∧ (refI (n+1)).2 - u ≤ ((n+1:ℕ):ℤ)*(z.s-w.s) + (z.c-w.c))
  | r::rs, .chord w k u v rest =>
    let z := planned B r w n
    nonneg w && decide ((refI (n+1)).2 - u ≤ ((n+1:ℕ):ℤ)*(z.s-w.s) + (z.c-w.c) ∧
      (refI k).2 - v ≤ (k:ℤ)*(z.s-w.s) + (z.c-w.c)) && scheduled B k rs rest
  | _, _ => false

theorem scheduled_ok {B : Box} {a b m h k d : ℝ} {p : Fin 6 → ℝ}
    (hc : chart p a b m h k d) (hm : contains B p) (hi : inside B = true)
    (href : M320) {n : ℕ} {rs : List Bool} {ws : Windows}
    (ar : Arithmetic n ws) (ok : scheduled B n rs ws = true) :
    Cover (oneFixed a b m h k d) n := by
  induction ws generalizing n rs with
  | tail w u =>
    cases rs with
    | nil => simp [scheduled] at ok
    | cons r rs =>
      cases rs with
      | cons => simp [scheduled] at ok
      | nil =>
        rw [scheduled] at ok
        obtain ⟨hn,hv⟩ := Bool.and_eq_true_iff.mp ok
        have hh := of_decide_eq_true hv
        rw [Arithmetic,Sphere.Numerics.tail] at ar
        have ht := of_decide_eq_true ar
        intro j hj
        refine ⟨n,planned B r w n,hj,planned_ok hc hm hi r n hn,?_⟩
        exact tail_endpoint href hj (u:=(refI (n+1)).2) (decide_eq_true ⟨ht.1,hh.1,transport ht.2.2 hh.2⟩) le_rfl
  | chord w k u v rest ih =>
    cases rs with
    | nil => simp [scheduled] at ok
    | cons r rs =>
      rw [scheduled] at ok
      obtain ⟨h,hr⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨hn,hv⟩ := Bool.and_eq_true_iff.mp h
      have hh := of_decide_eq_true hv
      rw [Arithmetic,Sphere.Numerics.chord] at ar
      have ht := of_decide_eq_true ar.1
      intro j hj
      rcases le_or_gt j k with hk|hk
      · refine ⟨n,planned B r w n,hj,planned_ok hc hm hi r n hn,?_⟩
        exact chord_endpoint href hj hk (u:=(refI (n+1)).2) (v:=(refI k).2)
          (decide_eq_true ⟨ht.1,ht.2.1,transport ht.2.2.1 hh.1,transport ht.2.2.2 hh.2⟩) le_rfl le_rfl
      · exact ih ar.2 hr j hk

theorem byJet {B : Box} (rs : List Bool) (ws : Windows) (ar : Arithmetic 2 ws)
    (ok : (inside B && scheduled B 2 rs ws) = true) : Closed B := by
  obtain ⟨hi,hcheck⟩ := Bool.and_eq_true_iff.mp ok
  intro href a b m h k d p hc _ hm
  have hbnd := bound_of_cover (scheduled_ok hc hm hi href ar hcheck)
  exact ⟨B,hm,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hbnd))))⟩

end Sphere.M712Bridge.Fx
