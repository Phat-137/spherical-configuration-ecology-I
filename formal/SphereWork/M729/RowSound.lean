import SphereWork.M729.Tree
import SphereWork.M729.Enumeration
import SphereWork.M729.Height

namespace Sphere.Proofs.M729Work
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-!
Successful decoding of a row is used only as a witness for test_band_sound.
The initial power in the stream is fixed, each following initial power
is the preceding endpoint plus one, and the last row goes to infinity.
-/

lemma rows_sound (hM430 : M430) (hM431 : M431)
    {t : Index Band} (ht : t.check Band.good = true)
    {X : Points 8} {vals : Fin 28 → ℝ} (hm : matching X vals)
    {z : Seven ℝ} (hz : UnitOffsets z) {g : Rows Jet} (hg : Minorants g z vals)
    {c : Clip} (hc : c.Valid z)
    {fuel a v rest : ℕ} (hr : readRows t g c fuel a v = some rest) :
    ∀ k, a ≤ k → shiftSum (antiprism (c.v z)) k ≤ shiftSum X k := by
  induction fuel generalizing a v with
  | zero => simp only [readRows, reduceCtorEq] at hr
  | succ fuel ih =>
    let u := request t g v
    rw [readRows] at hr
    split at hr
    · rename_i hrow
      simp only [Bool.and_eq_true, Nat.beq_eq] at hrow
      have hw : u.w.good = true := Index.checked ht (Nat.mod v 512)
      intro k hk
      have ha : u.w.a ≤ k := hrow.1.trans_le hk
      have hres := test_band_sound hM430 hM431 hw hm hz hg hc hrow.2 k ha
      by_cases hb : u.w.b = 0
      · exact hres (.inl hb)
      by_cases hu : k ≤ u.w.b
      · exact hres (.inr hu)
      rw [ite_eq_right (fun h => hb (Nat.beq_eq.mp h))] at hr
      exact ih hr k (Nat.succ_le_of_lt (lt_of_not_ge hu))
    · cases hr

lemma leaf_sound (hM428 : M428) (hM429 : M429) (hM430 : M430)
    (hM431 : M431) (hM432 : M432)
    {t : Index Band} (ht : t.check Band.good = true)
    {ω z : Seven ℝ} {b : Box} (h : Configuration (chart ω)) (hs : Samples b ω z)
    {v rest : ℕ} (hr : readLeaf t b v = some rest) :
    compareFromFive (chart ω) := by
  unfold readLeaf at hr
  dsimp only at hr
  split at hr
  · rename_i hw
    simp only [Bool.and_eq_true] at hw
    have hvalid := Clip.valid hs.unit hw.2
    have hcmp := rows_sound hM430 hM431 ht (chart_matching h) hs.unit
      (faces_ok hM432 hs).minorants hvalid hr
    exact use_height hM428 hvalid.lower (height_bound hM429 hM432 h hs hw.1 (Nat.mul 786432000 (fieldAt v 13 524288))) hcmp
  · cases hr

end
end Sphere.Proofs.M729Work
