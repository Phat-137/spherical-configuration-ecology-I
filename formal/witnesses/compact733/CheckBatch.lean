import SphereTasks.Batch733

open Sphere.M733.Batch

namespace Test733

example {n mass p m : Nat} {f : Vec} (h : mass < G) (hp : p < G) (hm : m < G)
    (hf : ∀ i, i < 8*n → f i ≤ 2*mass) :
    check (pack (8*n) f) mass p m (ones (8*n)) (mask (8*n)) = true ↔
      ∀ j, j < n → rowOK f mass p m (8*j) := check_iff h hp hm hf

example {n p m : Nat} {xs : Columns} (hc : bounded (8*n) xs)
    (h : mass xs < G) (hp : p < G) (hm : m < G)
    (ok : check (dot (8*n) xs) (mass xs) p m (ones (8*n)) (mask (8*n)) = true) :
    ∀ j, j < n → (p : Int) - m < margin (weighted xs) (8*j) :=
  (check_dot_iff hc h hp hm).mp ok

example {n p m : Nat} {ts : List Term}
    (hc : bounded (8*n) (ts.map Term.column))
    (h : mass (ts.map Term.column) < G) (hp : p < G) (hm : m < G)
    (ok : check (dot (8*n) (ts.map Term.column)) (mass (ts.map Term.column))
      p m (ones (8*n)) (mask (8*n)) = true) :
    ∀ j, j < n → (p : Int) - m < margin (affine ts) (8*j) :=
  (check_affine_iff hc h hp hm).mp ok

def cols : Columns := [(1, fun i => if i = 0 then 10 else if i = 8 then 9 else -1)]

-- The signed margins are 3 and 2. Equality in just the last row must fail.
example : check (dot 16 cols) (mass cols) 1 0 (ones 16) (mask 16) = true := by decide +kernel
example : check (dot 16 cols) (mass cols) 2 0 (ones 16) (mask 16) = false := by decide +kernel

def neg : Columns := [(2, fun i => if i = 0 then -2 else 1)]
example : check (dot 8 neg) (mass neg) 0 19 (ones 8) (mask 8) = true := by decide +kernel
example : check (dot 8 neg) (mass neg) 0 18 (ones 8) (mask 8) = false := by decide +kernel

-- Both signs incur the remainder. Each row has centre 2*(8-1) + 3*(6-2)
-- and seven gradient entries of absolute value 2, hence margin 12.
def table : List Term :=
  [⟨2, fun i => if i%8 = 0 then 8 else 1, fun _ => 1⟩,
   ⟨-3, fun i => if i%8 = 0 then -6 else 0, fun _ => 2⟩]

private theorem bound : bounded 16 (table.map Term.column) := by
  intro c hc i _
  simp only [table, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> simp [Term.column] <;> split <;> decide

theorem both_rows : ∀ j, j < 2 → (11 : Int) - (0 : Nat) < margin (affine table) (8*j) := by
  apply (check_affine_iff (n := 2) (p := 11) (m := 0) bound
    (by decide +kernel) (by decide) (by decide)).mp
  decide +kernel

example : check (dot 16 (table.map Term.column)) (mass (table.map Term.column))
    12 0 (ones 16) (mask 16) = false := by decide +kernel

end Test733

#print axioms Test733.both_rows

#print axioms Sphere.M733.Batch.check_iff
#print axioms Sphere.M733.Batch.check_dot_iff
#print axioms Sphere.M733.Batch.check_affine_iff
