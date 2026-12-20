import SphereWork.M733.Forms
namespace Sphere.M733Proof.Mid
open Sphere.M733.Batch
def QForm.columns (q : QForm) : List QJet := [q.hh,q.hk,q.kk,q.hd,q.kd,q.dd,q.B,q.C,q.M]
inductive CoversCols (x : Coord) : List QJet → List ℝ → Prop
  | nil : CoversCols x [] []
  | cons {a u as' us} : QJet.Fits a x u → CoversCols x as' us → CoversCols x (a::as') (u::us)
lemma QForm.Fits.cols {q : QForm} {w : Row} {x : Coord} (h : q.Fits x w) :
    CoversCols x q.columns w.columns :=
  .cons h.hh (.cons h.hk (.cons h.kk (.cons h.hd (.cons h.kd (.cons h.dd (.cons h.B (.cons h.C (.cons h.M (.nil)))))))))
def colCheck (j : ℕ) (s : ℚ) : List Term → List QJet → Bool
  | [],[] => true
  | t::ts,c::cs => (QJet.column t j s).encloses c && colCheck j s ts cs
  | _,_ => false
lemma colMatch {j : ℕ} {s : ℚ} {D : ℝ} {x : ℕ → ℝ}
    {ts : List Term} {cs : List QJet} {vs ws : List ℝ}
    (hx : ∀ i, |x i| ≤ 1) (hs : 0 < s)
    (hw : List.Forall₂ (fun (t : Term) w => (t.weight:ℝ) = D*w) ts ws)
    (hc : CoversCols (fun i => x (i.val+1)) cs vs)
    (ok : colCheck j s ts cs = true) :
    Match j x D s ts ws vs := by
  induction hw generalizing cs vs with
  | nil =>
    cases hc with
    | nil => exact .nil
    | cons => simp [colCheck] at ok
  | cons h _ ih =>
    cases hc with
    | nil => simp [colCheck] at ok
    | cons f fs =>
      rw [colCheck,Bool.and_eq_true] at ok
      exact .cons h (QJet.column_le (f.round (fun _ => hx _) ok.1) hs) (ih fs ok.2)
#print axioms colMatch
end Sphere.M733Proof.Mid
