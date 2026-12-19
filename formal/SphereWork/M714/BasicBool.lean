import SphereWork.M714.Leaves
namespace Sphere.M714Work
set_option maxHeartbeats 2000000

def gridCheck (q w hc kc wide : Int) (l u : Grid) (code : Nat) : Bool :=
  decide ((∀ i, 0 ≤ l i) ∧ u 5 ≤ 33554432 ∧
  ((code = 1 ∧ (u 0*u 5+2*u 1*(33554432-l 5) < 2*l 2*l 4 ∨
    (u 0+u 1)*33554432 < 3*l 2*l 4 ∨
    (u 0+u 1)*(33554432-l 5) < l 2*l 4)) ∨
   (code = 2 ∧ (hc*33554432^2 < 1000*(l 5*l 3) ∨
    kc*33554432^2 < 1000*((33554432-u 5)*l 3) ∨
    kc*33554432^2 < 1000*(l 4*l 3) ∨
    q*33554432^2 < 1000*(l 1*33554432+(l 4*l 3)) ∨
    u 1*33554432-(l 4*l 3) < -(u 0)*33554432 ∨
    wide*33554432^2 < 1000*(l 2*33554432+((33554432-u 5)*l 3)))) ∨
   (code = 3 ∧ (1000*(33554432^4-(l 0*33554432)^2-(l 5*l 3)^2) < w*33554432^4 ∨
    2000*(33554432^4-(l 1*33554432+(l 4*l 3))^2-(max 0 (l 2*33554432-(33554432-l 5)*u 3))^2) < (1000-q)*33554432^4 ∨
    2000*(33554432^4-(l 2*33554432+((33554432-u 5)*l 3))^2-(max 0 (l 1*33554432-u 4*u 3))^2) < (1000-q)*33554432^4 ∨
    2000*(33554432^4-(l 2*33554432+((33554432-u 5)*l 3))^2-(max 0 ((l 4*l 3)-u 1*33554432))^2) < (1000-q)*33554432^4))))

def check (l u : Grid) (code : Nat) (large : Bool) : Bool :=
  if large then gridCheck 420 240 160 120 843 l u code
  else gridCheck 300 350 260 200 807 l u code

private theorem mx (a b : ℝ) (e : a = 33554432^2*b) :
    max 0 a = 33554432^2 * max 0 b := by
  rw [e,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 33554432^2),mul_zero]

theorem gridCheck_sound {q w hc kc wide : Int} {l u : Grid} {code : Nat}
    (ok : gridCheck q w hc kc wide l u code = true) :
    basic (q/1000) (w/1000) (hc/1000) (kc/1000) (wide/1000) l u code := by
  simp only [gridCheck, decide_eq_true_eq] at ok
  obtain ⟨nn, hu, pr⟩ := ok
  refine ⟨fun i => div_nonneg (by exact_mod_cast nn i) (by norm_num), ?_, ?_⟩
  · unfold decode
    rw [div_le_iff₀ (by norm_num), one_mul]
    exact_mod_cast hu
  rcases pr with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · refine Or.inl ⟨rfl,?_⟩
    simp only [first, decode]
    rcases h with h|h|h
    · left; have r : (u 0 : ℝ)*(u 5 : ℝ)+2*(u 1 : ℝ)*(33554432-(l 5 : ℝ)) < 2*(l 2 : ℝ)*(l 4 : ℝ) := by exact_mod_cast h
      linarith only [r]
    · right; left; have r : ((u 0 : ℝ)+(u 1 : ℝ))*33554432 < 3*(l 2 : ℝ)*(l 4 : ℝ) := by exact_mod_cast h
      linarith only [r]
    · right; right; have r : ((u 0 : ℝ)+(u 1 : ℝ))*(33554432-(l 5 : ℝ)) < (l 2 : ℝ)*(l 4 : ℝ) := by exact_mod_cast h
      linarith only [r]
  · refine Or.inr (Or.inl ⟨rfl,?_⟩)
    simp only [second, hl, kl, dl, decode]
    rcases h with h|h|h|h|h|h
    · left; have r : (hc : ℝ)*33554432^2 < 1000*((l 5 : ℝ)*(l 3 : ℝ)) := by exact_mod_cast h
      linarith only [r]
    · right; left; have r : (kc : ℝ)*33554432^2 < 1000*((33554432-(u 5 : ℝ))*(l 3 : ℝ)) := by exact_mod_cast h
      linarith only [r]
    · right; right; left; have r : (kc : ℝ)*33554432^2 < 1000*((l 4 : ℝ)*(l 3 : ℝ)) := by exact_mod_cast h
      linarith only [r]
    · right; right; right; left; have r : (q : ℝ)*33554432^2 < 1000*((l 1 : ℝ)*33554432+((l 4 : ℝ)*(l 3 : ℝ))) := by exact_mod_cast h
      linarith only [r]
    · right; right; right; right; left; have r : (u 1 : ℝ)*33554432-((l 4 : ℝ)*(l 3 : ℝ)) < -((u 0 : ℝ))*33554432 := by exact_mod_cast h
      linarith only [r]
    · right; right; right; right; right; have r : (wide : ℝ)*33554432^2 < 1000*((l 2 : ℝ)*33554432+((33554432-(u 5 : ℝ))*(l 3 : ℝ))) := by exact_mod_cast h
      linarith only [r]
  · refine Or.inr (Or.inr ⟨rfl,?_⟩)
    simp only [third, hl, kl, dl, decode]
    rcases h with h|h|h|h
    · left; have r : 1000*(33554432^4-((l 0 : ℝ)*33554432)^2-((l 5 : ℝ)*(l 3 : ℝ))^2) < (w : ℝ)*33554432^4 := by exact_mod_cast h
      linarith only [r]
    · right; left; have r : 2000*(33554432^4-((l 1 : ℝ)*33554432+((l 4 : ℝ)*(l 3 : ℝ)))^2-(max 0 ((l 2 : ℝ)*33554432-(33554432-(l 5 : ℝ))*(u 3 : ℝ)))^2) < (1000-(q : ℝ))*33554432^4 := by exact_mod_cast h
      rw [mx ((l 2 : ℝ)*33554432-(33554432-(l 5 : ℝ))*(u 3 : ℝ)) ((l 2 : ℝ)/33554432-(1-(l 5 : ℝ)/33554432)*((u 3 : ℝ)/33554432)) (by ring)] at r
      linarith only [r]
    · right; right; left; have r : 2000*(33554432^4-((l 2 : ℝ)*33554432+((33554432-(u 5 : ℝ))*(l 3 : ℝ)))^2-(max 0 ((l 1 : ℝ)*33554432-(u 4 : ℝ)*(u 3 : ℝ)))^2) < (1000-(q : ℝ))*33554432^4 := by exact_mod_cast h
      rw [mx ((l 1 : ℝ)*33554432-(u 4 : ℝ)*(u 3 : ℝ)) ((l 1 : ℝ)/33554432-(u 4 : ℝ)/33554432*((u 3 : ℝ)/33554432)) (by ring)] at r
      linarith only [r]
    · right; right; right; have r : 2000*(33554432^4-((l 2 : ℝ)*33554432+((33554432-(u 5 : ℝ))*(l 3 : ℝ)))^2-(max 0 (((l 4 : ℝ)*(l 3 : ℝ))-(u 1 : ℝ)*33554432))^2) < (1000-(q : ℝ))*33554432^4 := by exact_mod_cast h
      rw [mx (((l 4 : ℝ)*(l 3 : ℝ))-(u 1 : ℝ)*33554432) ((l 4 : ℝ)/33554432*((l 3 : ℝ)/33554432)-(u 1 : ℝ)/33554432) (by ring)] at r
      linarith only [r]

theorem check_sound {l u : Grid} {code : Nat} {large : Bool}
    (ok : check l u code large = true) {x : Params} (hx : x ∈ domain l u) :
    Good (if large then capsB else capsA) x := by
  cases large <;> simp only [check, Bool.false_eq_true, ↓reduceIte] at *
  · have h := basic_sound (gridCheck_sound ok) hx
    norm_num [capsA] at h ⊢
    exact h
  · have h := basic_sound (gridCheck_sound ok) hx
    norm_num [capsB] at h ⊢
    exact h
end Sphere.M714Work
