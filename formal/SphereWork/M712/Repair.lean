import SphereWork.M712.Windows
namespace Sphere.M712Bridge.Fx
open Sphere.Tasks

def bounded (T : Fin 12 → R) (n : ℕ) (w : Witness) : Witness :=
  ⟨w.Z, (slopeI T w.Z n).1, (interceptI w.Z n).1⟩

def nonneg (w : Witness) : Bool := decide (∀ i, 0 ≤ w.Z i)

def adjust (T : Fin 12 → R) (n : ℕ) : Windows → Windows
  | .tail w u =>
    if validLine T w n && decide ((refI (n+1)).2 ≤ u) then .tail w u
    else .tail (bounded T n w) (refI (n+1)).2
  | .chord w k u v rest =>
    let r := adjust T k rest
    if validLine T w n && decide ((refI (n+1)).2 ≤ u) && decide ((refI k).2 ≤ v)
    then .chord w k u v r
    else .chord (bounded T n w) k (refI (n+1)).2 (refI k).2 r

/-- Leave the old kernel comparison alone when the interval bounds imply
its inputs. Otherwise check the replacement row at the very same degrees. -/
def delta (T : Fin 12 → R) (n : ℕ) : Windows → Bool
  | .tail w u =>
    if validLine T w n && decide ((refI (n+1)).2 ≤ u) then true
    else let b := bounded T n w
         nonneg w && Sphere.Numerics.tail b.s b.c (n+1:ℕ) (refI (n+1)).2
  | .chord w k u v rest =>
    let r := delta T k rest
    if validLine T w n && decide ((refI (n+1)).2 ≤ u) && decide ((refI k).2 ≤ v)
    then r
    else let b := bounded T n w
         nonneg w && Sphere.Numerics.chord b.s b.c (n+1:ℕ) k (refI (n+1)).2 (refI k).2 && r

theorem bounded_ok (T : Fin 12 → R) (n : ℕ) (w : Witness) (hn : nonneg w = true) :
    validLine T (bounded T n w) n = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hn,decide_eq_true le_rfl⟩,decide_eq_true le_rfl⟩

theorem delta_ok {T : Fin 12 → R} {n : ℕ} {ws : Windows}
    (ar : Arithmetic n ws) (ok : delta T n ws = true) :
    Arithmetic n (adjust T n ws) ∧ checkWindows (validLine T) n (adjust T n ws) = true := by
  induction ws generalizing n with
  | tail w u =>
    rw [adjust]
    rw [delta] at ok
    split
    next h => exact ⟨ar,h⟩
    next h =>
      rw [ite_eq_right h] at ok
      obtain ⟨hn,ha⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨ha,by simp [checkWindows,bounded_ok T n w hn]⟩
  | chord w k u v rest ih =>
    simp only [adjust]
    simp only [delta] at ok
    rw [Arithmetic] at ar
    split
    next h =>
      rw [ite_eq_left h] at ok
      obtain ⟨a,b⟩ := ih ar.2 ok
      exact ⟨⟨ar.1,a⟩,by rw [checkWindows,Bool.and_eq_true]; exact ⟨h,b⟩⟩
    next h =>
      rw [ite_eq_right h] at ok
      obtain ⟨hn,hr⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨hn,ha⟩ := Bool.and_eq_true_iff.mp hn
      obtain ⟨a,b⟩ := ih ar.2 hr
      exact ⟨⟨ha,a⟩,by simp [checkWindows,bounded_ok T n w hn,b]⟩

def repair (B : Box) (ws : Windows) := inside B && delta (row B).T 2 ws

theorem repair_ok {B : Box} {ws : Windows} (ar : Arithmetic 2 ws)
    (ok : repair B ws = true) : ∃ w, Arithmetic 2 w ∧ degreeCheck B w = true := by
  obtain ⟨hi,h⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ha,hb⟩ := delta_ok ar h
  exact ⟨_,ha,Bool.and_eq_true_iff.mpr ⟨hi,hb⟩⟩


theorem assemble_repaired {index : Box → ℕ → Bool} {t : Tree Entry}
    (mom : M122) (href : M320) (bal : M711)
    (ok : check (accepts index) initial t = true)
    (degrees : ∀ B v, index B v = true → ∃ ws, Arithmetic 2 ws ∧ repair B ws = true) :
    M712 := by
  apply assemble_natural mom href bal ok
  intro B v h
  obtain ⟨ws,a,x⟩ := degrees B v h
  exact repair_ok a x

end Sphere.M712Bridge.Fx
