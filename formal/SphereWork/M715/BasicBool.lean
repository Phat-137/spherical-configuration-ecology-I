import SphereWork.M715.Prune

namespace Sphere.M715

private abbrev D : Int := 68719476736

def check (l u : Fin 6 → Int) (code : Nat) (large : Bool) : Bool :=
  let k := l 3 * (D-u 4)
  let d := l 3 * l 4
  let h := 2 * l 5 * k
  decide (code = 1 ∧ (∀ i, 0 ≤ l i) ∧ u 4 ≤ D ∧
    ((l 0*l 5+l 1*D)*(D-u 4) ≥ u 2*u 4*D ∨
    100*(l 1*D+d) > (if large then 42 else 30)*D^2 ∨
    100*max k d > (if large then 12 else 20)*D^2 ∨
    100*h > (if large then 16 else 26)*D^3 ∨
    100*(l 2*D+k)^2 > (if large then 71 else 65)*D^4 ∨
    100*((l 0*D^2)^2+h^2) > (if large then 76 else 65)*D^6))

private theorem caps {x : Params} {large : Bool} (hv : viable large x) :
    let k := (1-x 4)*x 3
    let d := x 4*x 3
    let h := 2*x 5*k
    100*(x 1+d) ≤ (if large then (42:ℝ) else 30) ∧
    100*max k d ≤ (if large then (12:ℝ) else 20) ∧
    100*h ≤ (if large then (16:ℝ) else 26) ∧
    100*(x 2+k)^2 ≤ (if large then (71:ℝ) else 65) ∧
    100*((x 0)^2+h^2) ≤ (if large then (76:ℝ) else 65) := by
  cases large <;> simp only [viable, Bool.false_eq_true, ite_false, ite_true] at hv ⊢ <;>
    obtain ⟨_,hf,hh,hk',hd⟩ := hv <;>
    have hm' := max_le hk' hd <;>
    refine ⟨by linarith only [hf.1],by linarith only [hm'],by linarith only [hh],?_,?_⟩
  all_goals first | linarith only [hf.2.1] | linarith only [hf.2.2.2.1,sq_nonneg (x 1-x 4*x 3)]

set_option maxHeartbeats 2200000 in
theorem check_sound {l u : Fin 6 → Int} {code : Nat} {large : Bool} {x : Params}
    (ok : check l u code large = true)
    (hx : ∀ i, (l i : ℝ) ≤ 68719476736 * x i ∧ 68719476736 * x i ≤ (u i : ℝ)) :
    ¬ viable large x := by
  intro hv
  simp only [check, decide_eq_true_eq] at ok
  obtain ⟨_,hn,hur,dis⟩ := ok
  let S : ℝ := 68719476736
  have hs : 0 < S := by norm_num [S]
  have lo (i) : 0 ≤ (l i : ℝ) := by exact_mod_cast hn i
  have hi (i) : 0 ≤ (u i : ℝ) := (lo i).trans ((hx i).1.trans (hx i).2)
  have ur : (u 4 : ℝ) ≤ S := by unfold S; exact_mod_cast hur
  have r : 0 ≤ S-(u 4 : ℝ) := sub_nonneg.mpr ur
  have r' : S-(u 4 : ℝ) ≤ S*(1-x 4) := by rw [mul_sub,mul_one]; exact sub_le_sub_left (hx 4).2 _
  have K := mul_le_mul (hx 3).1 r' r ((lo 3).trans (hx 3).1)
  have Dd := mul_le_mul (hx 3).1 (hx 4).1 (lo 4) ((lo 3).trans (hx 3).1)
  let k := (1-x 4)*x 3
  let d := x 4*x 3
  let h := 2*x 5*k
  have kl : (l 3 : ℝ)*(S-u 4) ≤ S^2*k := by unfold k; linarith only [K]
  have dl : (l 3 : ℝ)*l 4 ≤ S^2*d := by unfold d; linarith only [Dd]
  have hh := mul_le_mul (hx 5).1 kl (mul_nonneg (lo 3) r) ((lo 5).trans (hx 5).1)
  have hl : 2*(l 5 : ℝ)*(l 3*(S-u 4)) ≤ S^3*h := by unfold h; linarith only [hh]
  obtain ⟨cb,ck,ch,cm,ca⟩ := caps hv
  change 100*(x 1+d) ≤ _ at cb
  change 100*max k d ≤ _ at ck
  change 100*h ≤ _ at ch
  change 100*(x 2+k)^2 ≤ _ at cm
  change 100*((x 0)^2+h^2) ≤ _ at ca
  have ps : 0 < S^3 := by positivity
  rcases dis with z|z|z|z|z|z
  · have z' : ((l 0:ℝ)*l 5+l 1*S)*(S-u 4) ≥ (u 2:ℝ)*u 4*S := by unfold S; exact_mod_cast z
    have ab := add_le_add (mul_le_mul (hx 0).1 (hx 5).1 (lo 5) ((lo 0).trans (hx 0).1))
      (mul_le_mul_of_nonneg_right (hx 1).1 hs.le)
    have left := mul_le_mul ab r' r ((add_nonneg (mul_nonneg (lo 0) (lo 5)) (mul_nonneg (lo 1) hs.le)).trans ab)
    have right := mul_le_mul_of_nonneg_right (mul_le_mul (hx 2).2 (hx 4).2 ((lo 4).trans (hx 4).1) (hi 2)) hs.le
    have mix := mul_pos ps hv.1
    linarith only [left,right,mix,z']
  · have z' : 100*((l 1:ℝ)*S+l 3*l 4) > (if large then (42:ℝ) else 30)*S^2 := by unfold S; exact_mod_cast z
    linarith only [z',dl,mul_le_mul_of_nonneg_right cb (sq_nonneg S),mul_le_mul_of_nonneg_right (hx 1).1 hs.le]
  · have z' : 100*max ((l 3:ℝ)*(S-u 4)) ((l 3:ℝ)*l 4) > (if large then (12:ℝ) else 20)*S^2 := by unfold S; exact_mod_cast z
    have maxl := max_le (kl.trans (mul_le_mul_of_nonneg_left (le_max_left k d) (sq_nonneg S)))
      (dl.trans (mul_le_mul_of_nonneg_left (le_max_right k d) (sq_nonneg S)))
    linarith only [z',maxl,mul_le_mul_of_nonneg_right ck (sq_nonneg S)]
  · have z' : 100*(2*(l 5:ℝ)*(l 3*(S-u 4))) > (if large then (16:ℝ) else 26)*S^3 := by unfold S; exact_mod_cast z
    linarith only [z',hl,mul_le_mul_of_nonneg_right ch ps.le]
  · have z' : 100*((l 2:ℝ)*S+l 3*(S-u 4))^2 > (if large then (71:ℝ) else 65)*S^4 := by unfold S; exact_mod_cast z
    have ml := add_le_add (mul_le_mul_of_nonneg_right (hx 2).1 hs.le) kl
    have m2 := pow_le_pow_left₀ (add_nonneg (mul_nonneg (lo 2) hs.le) (mul_nonneg (lo 3) r)) ml 2
    linarith only [z',m2,mul_le_mul_of_nonneg_right cm (show 0 ≤ S^4 by positivity)]
  · have z' : 100*(((l 0:ℝ)*S^2)^2+(2*(l 5:ℝ)*(l 3*(S-u 4)))^2) > (if large then (76:ℝ) else 65)*S^6 := by unfold S; exact_mod_cast z
    have a2 := pow_le_pow_left₀ (lo 0) (hx 0).1 2
    have h2 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) (lo 5)) (mul_nonneg (lo 3) r)) hl 2
    linarith only [z',mul_le_mul_of_nonneg_right a2 (show 0 ≤ S^4 by positivity),h2,
      mul_le_mul_of_nonneg_right ca (show 0 ≤ S^6 by positivity)]

end Sphere.M715

