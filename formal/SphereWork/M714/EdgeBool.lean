import SphereWork.M714.Leaves
namespace Sphere.M714Work
set_option maxHeartbeats 1400000

def edgeCheck (q p : Int) (l u : Grid) : Bool :=
  decide ((∀ i, 0 ≤ l i) ∧ u 5 ≤ 33554432 ∧
    ((3*q-1000)*33554432^4 < 2000*((l 1*33554432)^2-(u 4*u 3)^2-(u 2*33554432)^2+((33554432-u 5)*l 3)^2) ∨
     (10*q-p)*33554432^4 < 10000*(-(u 0*33554432*(u 1*33554432+u 4*u 3))+l 5*l 3*l 2*33554432-u 5*u 3*(33554432-l 5)*u 3) ∨
     (10*q-p)*33554432^4 < 10000*(-(u 0*u 1*33554432^2)+l 0*l 4*l 3*33554432-u 5*u 3*(u 2*33554432+(33554432-l 5)*u 3))))

def check4 (l u : Grid) (code : Nat) (large : Bool) : Bool :=
  (code == 4) && if large then edgeCheck 420 2638 l u else edgeCheck 300 3500 l u

theorem edgeCheck_sound {q p : Int} {w hc kc wide : ℝ} {l u : Grid}
    (ok : edgeCheck q p l u = true)
    (hp : (p:ℝ)/10000 ≤ Real.sqrt w * Real.sqrt ((1-(q:ℝ)/1000)/2))
    {x : Params} (hx : x ∈ domain l u) :
    Good (Bounds (q/1000) w hc kc wide) x := by
  simp only [edgeCheck, decide_eq_true_eq] at ok
  obtain ⟨nn, hu, h⟩ := ok
  refine fourth_sound (fun i => div_nonneg (by exact_mod_cast nn i) (by norm_num)) ?_ ?_ hx
  · unfold decode
    rw [div_le_iff₀ (by norm_num), one_mul]
    exact_mod_cast hu
  simp only [fourth, hl, kl, dl, decode]
  rcases h with h|h|h
  · left
    have r : (3*(q : ℝ)-1000)*33554432^4 < 2000*(((l 1 : ℝ)*33554432)^2-((u 4 : ℝ)*(u 3 : ℝ))^2-((u 2 : ℝ)*33554432)^2+((33554432-(u 5 : ℝ))*(l 3 : ℝ))^2) := by exact_mod_cast h
    linarith only [r,hp]
  · right; left
    have r : (10*(q : ℝ)-(p : ℝ))*33554432^4 < 10000*(-((u 0 : ℝ)*33554432*((u 1 : ℝ)*33554432+(u 4 : ℝ)*(u 3 : ℝ)))+(l 5 : ℝ)*(l 3 : ℝ)*(l 2 : ℝ)*33554432-(u 5 : ℝ)*(u 3 : ℝ)*(33554432-(l 5 : ℝ))*(u 3 : ℝ)) := by exact_mod_cast h
    linarith only [r,hp]
  · right; right
    have r : (10*(q : ℝ)-(p : ℝ))*33554432^4 < 10000*(-((u 0 : ℝ)*(u 1 : ℝ)*33554432^2)+(l 0 : ℝ)*(l 4 : ℝ)*(l 3 : ℝ)*33554432-(u 5 : ℝ)*(u 3 : ℝ)*((u 2 : ℝ)*33554432+(33554432-(l 5 : ℝ))*(u 3 : ℝ))) := by exact_mod_cast h
    linarith only [r,hp]

theorem check4_sound {l u : Grid} {code : Nat} {large : Bool}
    (ok : check4 l u code large = true) {x : Params} (hx : x ∈ domain l u) :
    Good (if large then capsB else capsA) x := by
  cases large <;> simp only [check4, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at *
  · unfold capsA
    have qa : (0.30:ℝ) = (300 : Int)/1000 := by norm_num
    rw [qa]
    refine edgeCheck_sound ok.2 ?_ hx
    rw [← Real.sqrt_mul (by norm_num)]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  · unfold capsB
    have qb : (0.42:ℝ) = (420 : Int)/1000 := by norm_num
    rw [qb]
    refine edgeCheck_sound ok.2 ?_ hx
    rw [← Real.sqrt_mul (by norm_num)]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
end Sphere.M714Work
