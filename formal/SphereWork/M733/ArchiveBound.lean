import SphereWork.M733.ArchivePack
namespace Sphere.M733Proof.Mid.Archive
open Sphere.M733.Batch

/-- Checked once for a complete archive leaf. -/
structure Frame (t : Table) (ps ms : List ℕ) (lanes marks : ℕ) : Prop where
  linked : Linked (8*t.n) t.cols ps ms
  positive : 0 < t.s
  lanesEq : lanes = ones (8*t.n)
  maskEq : marks = mask (8*t.n)

/-- The original theorem is passed as an equality. The conversion to
Batch.dot uses distributivity and the per-column packing identities. -/
def Sample.old (z : Sample) (ps ms : List ℕ) (lanes marks : ℕ) : Prop :=
  check (packed ps (z.u.map Int.toNat) + packed ms (z.u.map (fun w => (-w).toNat)))
    z.bias z.p z.m lanes marks = true

lemma bind {z : Sample} {ps ms wp wm : List ℕ} {lanes marks rp rm : ℕ}
    (ep : rp = packed ps wp) (em : rm = packed ms wm)
    (hp : wp = z.u.map Int.toNat) (hm : wm = z.u.map (fun w => (-w).toNat))
    (h : check (rp+rm) z.bias z.p z.m lanes marks = true) :
    z.old ps ms lanes marks := by
  unfold Sample.old
  rw [← hp,← hm,← ep,← em]
  exact h

def Bound (t : Table) (z : Sample) : Prop :=
  ∀ {j : ℕ} {x : ℕ → ℝ} {q : QForm} {w : Row},
    j < t.n → (∀ i, |x i| ≤ 1) → q.Fits (fun i => x (i.val+1)) w →
    t.matches j q = true → (z.L:ℝ) < w.atPair z.a.real z.b.real z.v.real

theorem transfer {t : Table} {ps ms : List ℕ} {lanes marks : ℕ}
    (frame : Frame t ps ms lanes marks) {z : Sample} (len : t.cols.length = z.u.length)
    (valid : z.valid t.s = true) (old : z.old ps ms lanes marks) : Bound t z := by
  intro j x q w hj hx hc hcol
  obtain ⟨boundedCols,rawEq,massEq⟩ := frame.linked.use len
  unfold Sample.valid at valid
  obtain ⟨hd,hl,coeff,biasEq,h,hp,hm⟩ := of_decide_eq_true valid
  have hw := weights_ok len coeff
  rw [Sample.coeffs_real] at hw
  have hmch := colMatch hx frame.positive hw hc.cols
    ((col_weight len j t.s q.columns).trans hcol)
  have hD : 0 < (z.D:ℝ) := by exact_mod_cast hd
  have hS : 0 < (t.s:ℝ) := by exact_mod_cast frame.positive
  have hL : (z.D:ℝ)*t.s*z.L = (z.p:ℝ)-z.m := by exact_mod_cast hl
  exact unpack old rawEq (biasEq.trans massEq.symm) frame.lanesEq frame.maskEq
    boundedCols h hp hm hj hD hS hL hx hmch

#print axioms transfer
end Sphere.M733Proof.Mid.Archive
