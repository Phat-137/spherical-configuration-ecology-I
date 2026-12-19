import SphereWork.M733.ArchivePack

namespace Sphere.M733Proof.Mid.Archive

/-- Read the archived linear form on the nine coordinate vectors. -/
def entries (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : List ℕ :=
  [f 1 0 0 0 0 0 0 0 0,
    f 0 1 0 0 0 0 0 0 0,
    f 0 0 1 0 0 0 0 0 0,
    f 0 0 0 1 0 0 0 0 0,
    f 0 0 0 0 1 0 0 0 0,
    f 0 0 0 0 0 1 0 0 0,
    f 0 0 0 0 0 0 1 0 0,
    f 0 0 0 0 0 0 0 1 0,
    f 0 0 0 0 0 0 0 0 1]
lemma entries_eq (a b c d e f g h i j k l m n p q r s : ℕ) :
    a*j + b*k + c*l + d*m + e*n + f*p + g*q + h*r + i*s = packed (entries (fun j k l m n p q r s => a*j + b*k + c*l + d*m + e*n + f*p + g*q + h*r + i*s)) [j,k,l,m,n,p,q,r,s] := by
  simp only [entries, packed, accumulate, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.zero_add]

end Sphere.M733Proof.Mid.Archive
