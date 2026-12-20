import SphereWork.M712.JetRow
namespace Sphere.M712Bridge.Fx
open Sphere.Tasks

def offI (B : Box) (j : Fin 6) := mul piBound (sub (B j) (point (mid B j)))
theorem off_ok {B : Box} {p : Fin 6 → ℝ} (hm : contains B p) (j : Fin 6) :
    Fits (offI B j) (offset B p j) := by
  have h : Fits (B j) (p j/unit) := by unfold Fits;rw [mul_div_cancel₀ _ pos.ne'];exact hm j
  exact pi_ok.mul (h.sub (point_ok _))

def linearI (B : Box) (T : Fin 12 → Jet) (Z : Fin 12 → ℤ) (n : ℕ) :=
  let f := fun i => power (point (Z i)) n
  let c := weightedTotal (fun i => mul (f i) (sub (mul Iscale (add Ione (T i).b)) Ione))
  let g := fun j => weightedTotal (fun i => mul (mul (f i) Iscale) ((T i).g j))
  add c (total (fun j => mul (g j) (offI B j)))

private theorem lower (x : Fin 6 → ℝ) (b f t : Fin 12 → ℝ) (d : Fin 12 → Fin 6 → ℝ)
    (hf : ∀ i, 0 ≤ f i) (h : ∀ i, b i + ∑ j, d i j * x j ≤ t i) :
    (∑ i, weight i * (f i * (scale * (1+b i)-1))) +
      (∑ j, (∑ i, weight i * (f i * scale * d i j)) * x j) ≤
      ∑ i, weight i * (f i * (scale * (1+t i)-1)) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (f := fun j i => weight i * (f i * scale * d i j) * x j),
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hw : 0 ≤ weight i := by unfold weight;split <;> norm_num
  have hs : 0 ≤ weight i * (f i * scale) := mul_nonneg hw (mul_nonneg (hf i) (by unfold scale;norm_num))
  have hz := mul_le_mul_of_nonneg_left (h i) hs
  rw [mul_add,Finset.mul_sum] at hz
  simp only [← mul_assoc] at hz ⊢
  linarith only [hz]

theorem linear_ok {B : Box} {p : Fin 6 → ℝ} {T : Fin 12 → Jet} {t : Fin 12 → ℝ}
    (hm : contains B p) (ht : ∀ i, (T i).Ok (offset B p) (t i))
    (Z : Fin 12 → ℤ) (n : ℕ) (hn : ∀ i, 0 ≤ Z i) :
    ((linearI B T Z n).1:ℝ) ≤ unit * ∑ i, weight i * (((Z i:ℝ)/unit)^n * (scale*(1+t i)-1)) := by
  unfold Jet.Ok at ht
  choose b d hb hd h using (fun i => (ht i).2)
  have hp (i : Fin 12) := power_ok (point_ok (Z i)) n
  have hc := weighted_ok (fun i => (hp i).mul ((scale_ok.mul (one_ok.add (hb i))).sub one_ok))
  have hg (j : Fin 6) := weighted_ok (fun i => ((hp i).mul scale_ok).mul (hd i j))
  have he := hc.add (total_ok (fun j => (hg j).mul (off_ok hm j)))
  exact le_trans he.1 (mul_le_mul_of_nonneg_left (lower _ _ _ _ _
    (fun i => pow_nonneg (div_nonneg (by exact_mod_cast hn i) pos.le) n) h) pos.le)

def planned (B : Box) (jetRoute : Bool) (w : Witness) (n : ℕ) : Witness :=
  let slope := if jetRoute then (linearI B (jets B) w.Z n).1
               else (slopeI (fun i => cap ((tight B).T i)) w.Z n).1
  ⟨w.Z,slope,(interceptI w.Z n).1⟩

theorem planned_ok {B : Box} {a b m h k d : ℝ} {p : Fin 6 → ℝ} {w : Witness}
    (hc : chart p a b m h k d) (hm : contains B p) (hi : inside B = true)
    (route : Bool) (n : ℕ) (ok : nonneg w = true) :
    Minorant (oneFixed a b m h k d) (planned B route w n) n := by
  have hn : ∀ i, 0 ≤ w.Z i := of_decide_eq_true ok
  have hp (i : Fin 12) := power_ok (point_ok (w.Z i)) n
  have H := (tight_ok hc hm hi).ht
  have J := jets_ok hc hm (root_mem hm hi)
  have hs := weighted_ok (fun i => (hp i).mul ((scale_ok.mul (one_ok.add ((H i).cap (J i).1))).sub one_ok))
  have hl := linear_ok hm J w.Z n hn
  have hb := weighted_ok (fun i => (hp i).mul (one_ok.sub (times_ok ((point_ok (w.Z i)).sub one_ok) n)))
  refine ⟨fun i => (w.Z i : ℝ)/unit,fun i => div_nonneg (by exact_mod_cast hn i) pos.le,?_,hb.1⟩
  cases route
  · exact hs.1
  · exact hl

end Sphere.M712Bridge.Fx
