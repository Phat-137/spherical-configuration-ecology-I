import SphereWork.M715.Witness
namespace Sphere.M715

def R.limit (a : R) (n : ℤ) : R := ⟨a.lo,min a.hi n⟩
def R.shorten (a b : R) (n : ℤ) :=
  if 0 < b.lo then a.limit (R.up (n*R.S) b.lo) else a

theorem R.Has.limit {a : R} {x : ℝ} {n : ℤ} (h : a.Has x)
    (hn : x*68719476736 ≤ (n:ℝ)) : (a.limit n).Has x := by
  refine ⟨h.1,?_⟩
  simp only [R.limit,Int.cast_min]
  exact le_min h.2 hn

theorem R.Has.shorten {a b : R} {x y : ℝ} {n : ℤ} (h : a.Has x) (g : b.Has y)
    (hx : 0 ≤ x) (hn : x*y*68719476736 ≤ (n:ℝ)) : (a.shorten b n).Has x := by
  unfold R.shorten
  split
  · rename_i hb
    apply h.limit
    have j : n*R.S ≤ R.up (n*R.S) b.lo*b.lo := by
      unfold R.up
      rw [neg_mul]
      exact neg_le_neg_iff.mp (by simpa using Int.ediv_mul_le (-(n*R.S)) hb.ne')
    have k : (n:ℝ)*68719476736 ≤ (R.up (n*R.S) b.lo:ℝ)*b.lo := by
      unfold R.S at *
      exact_mod_cast j
    apply le_of_mul_le_mul_right _ (by exact_mod_cast hb : (0:ℝ) < b.lo)
    linarith only [mul_le_mul_of_nonneg_left g.1 hx,hn,k]
  · exact h

def R.cutLow (a m v : R) :=
  let V : R := ⟨v.lo,v.lo⟩
  let M : R := ⟨m.hi,m.hi⟩
  if 0 < m.hi+v.lo then ⟨max a.lo (V.div (M.add V)).lo,a.hi⟩ else a

theorem R.Has.cutLow {a m v : R} {x y z : ℝ} (h : a.Has x) (g : m.Has y)
    (f : v.Has z) (hx : x ∈ Set.Icc (0:ℝ) 1) (he : z*(1-x) < y*x) :
    (a.cutLow m v).Has x := by
  let V : R := ⟨v.lo,v.lo⟩
  let M : R := ⟨m.hi,m.hi⟩
  have hv : V.Has (decode v.lo) := by
    change (_:ℝ) ≤ (v.lo:ℝ)/68719476736*68719476736 ∧ (v.lo:ℝ)/68719476736*68719476736 ≤ _
    simp [V]
  have hm : M.Has (decode m.hi) := by
    change (_:ℝ) ≤ (m.hi:ℝ)/68719476736*68719476736 ∧ (m.hi:ℝ)/68719476736*68719476736 ≤ _
    simp [M]
  unfold R.cutLow
  split
  · rename_i hd
    have hd' := hm.add hv
    have hg := hv.div hd' hd
    have he' : decode v.lo/(decode m.hi+decode v.lo) ≤ x := by
      apply (div_le_iff₀ (hd'.strict hd)).mpr
      linarith only [he,mul_le_mul_of_nonneg_right (lower_decode f le_rfl) (sub_nonneg.mpr hx.2),
        mul_le_mul_of_nonneg_right (upper_decode g le_rfl) hx.1]
    refine ⟨?_,h.2⟩
    simp only [Int.cast_max]
    exact max_le h.1 (hg.1.trans (by linarith only [he']))
  · exact h

end Sphere.M715
