import SphereWork.M712.Check
namespace Sphere.M712Bridge.Fx
open Sphere.Tasks

def inside (B : Box) := decide (∀ i, (initial i).1 ≤ (B i).1 ∧ (B i).2 ≤ (initial i).2)

theorem root_mem {B : Box} {p : Fin 6 → ℝ} (hm : contains B p) (h : inside B = true) :
    contains initial p := by
  unfold inside at h
  intro i
  obtain ⟨hl,hu⟩ := of_decide_eq_true h i
  exact ⟨le_trans (by exact_mod_cast hl) (hm i).1,le_trans (hm i).2 (by exact_mod_cast hu)⟩

/-- An arithmetic leaf stores the address of its external degree proof. -/
inductive Entry where
  | region (tag : ℕ)
  | degree (address : ℕ)

def accepts (index : Box → ℕ → Bool) (B : Box) : Entry → Bool
  | .region tag => inside B && selected B tag
  | .degree k => index B k

theorem connect {index : Box → ℕ → Bool} {t : Tree Entry}
    (mom : M122) (href : M320) (bal : M711)
    (ok : check (accepts index) initial t = true)
    (degree : ∀ a b m h k d, sortedSeven a b m h k d → ∀ p, chart p a b m h k d →
      ∀ B v, contains B p → index B v = true → Bound (oneFixed a b m h k d)) : M712 := by
  apply checked_tree mom href bal ok
  intro a b m h k d hs p hc B v hm hv
  cases v with
  | region tag =>
    rw [accepts,Bool.and_eq_true] at hv
    exact selected_ok hc (root_mem hm hv.1) hm hv.2
  | degree k =>
    right; right; right; right; right
    exact degree a b m h _ d hs p hc B k hm hv

end Sphere.M712Bridge.Fx

