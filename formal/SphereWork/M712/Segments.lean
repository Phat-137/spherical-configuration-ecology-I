import Init

namespace Sphere.M712Bridge

/-- A segment stores its inclusive right end and lower affine function in fixed-point units. -/
structure Segment where
  last : Nat
  slope : Int
  intercept : Int

def gap (upper : Nat → Int) (s : Segment) (k : Nat) :=
  s.intercept + s.slope * k - upper k

def endpoints (upper : Nat → Int) (a : Nat) (s : Segment) :=
  decide (a ≤ s.last ∧ 0 < gap upper s a ∧ 0 < gap upper s s.last)

theorem positive_of_ends (g : Nat → Int) {a b : Nat} (ha : 0 < g a) (hb : 0 < g b)
    (step : ∀ j, a ≤ j → j + 2 ≤ b → g j + g (j+2) ≤ 2*g (j+1)) :
    ∀ k, a ≤ k → k ≤ b → 0 < g k := by
  intro k hk hkb
  apply Classical.byContradiction
  intro bad
  obtain ⟨j, haj, hjk, hj, hjprev⟩ : ∃ j, a ≤ j ∧ j ≤ k ∧ g j ≤ 0 ∧ 0 < g (j-1) := by
    clear hkb
    induction k with
    | zero => have he : a = 0 := by omega
              subst a; omega
    | succ k ih =>
      by_cases h : 0 < g k
      · exact ⟨k+1,hk,Nat.le_refl _,by omega,h⟩
      · have hk' : a ≤ k := by
          apply Classical.byContradiction; intro hh
          have he : a = k+1 := by omega
          subst a; omega
        obtain ⟨j,u,v,w,z⟩ := ih hk' h
        exact ⟨j,u,by omega,w,z⟩
  have haj' : a < j := by
    apply Classical.byContradiction; intro hh
    have he : a = j := by omega
    subst a; omega
  have hd (i : Nat) (hji : j ≤ i) (hib : i ≤ b) : g i ≤ 0 ∧ g i ≤ g (i-1) := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases hn : i < j
      · have he : j = i+1 := by omega
        rw [← he]; omega
      obtain ⟨u,v⟩ := ih (by omega) (by omega)
      have h := step (i-1) (by omega) (by omega)
      rw [show i-1+2 = i+1 by omega, show i-1+1 = i by omega] at h
      simp only [Nat.add_sub_cancel]
      omega
  have := (hd b (by omega) (by omega)).1
  omega

theorem endpoints_sound {upper : Nat → Int} {a : Nat} {s : Segment}
    (ok : endpoints upper a s = true)
    (conv : ∀ j, a ≤ j → j+2 ≤ s.last → 2*upper (j+1) ≤ upper j + upper (j+2)) :
    ∀ k, a ≤ k → k ≤ s.last → 0 < gap upper s k := by
  obtain ⟨_,ha,hb⟩ := of_decide_eq_true ok
  apply positive_of_ends _ ha hb
  intro j hj he
  have h := conv j hj he
  unfold gap
  simp only [Int.natCast_add, Int.mul_add, Int.natCast_one, Int.mul_one]
  have eq : ((2 : Nat) : Int) = 1+1 := by decide
  rw [eq, Int.mul_add, Int.mul_one]
  omega

end Sphere.M712Bridge

