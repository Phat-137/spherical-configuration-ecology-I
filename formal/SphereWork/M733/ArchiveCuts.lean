import SphereWork.M733.ArchiveRoute
namespace Sphere.M733Proof.Mid.Archive
open Sphere.Numerics
structure Ledger where
  codes : Array ℕ
  rows : Array (List ℤ)

namespace Ledger
def validRow : List ℤ → Bool
  | [l,u,pa,qa,pb,qb,pc,qc] => cut l u pa qa pb qb pc qc
  | _ => false

def Good (l : Ledger) : Prop := ∀ i (hi : i < l.rows.size), validRow l.rows[i] = true

theorem checked {l : Ledger} (h : l.rows.toList.all validRow = true) : l.Good := by
  intro i hi
  apply List.all_eq_true.mp h
  simpa using (show l.rows[i] ∈ l.rows from Array.getElem_mem hi)

theorem cons {a : List ℤ} {as : List (List ℤ)} (h : validRow a = true)
    (hs : as.all validRow = true) : (a::as).all validRow = true :=
  Bool.and_eq_true_iff.mpr ⟨h,hs⟩

end Ledger
end Sphere.M733Proof.Mid.Archive
