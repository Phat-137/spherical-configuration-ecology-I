import SphereWork.M721.TailOwners
import SphereWork.M721.ForceRealTerms
import SphereWork.M721.ShiftedRowsGeometry

/-! The tail checker omits only favorable contributions to the actual
force. The retained C1 derivative still enters h; its angular square
can be discarded independently. -/
noncomputable section
namespace Sphere.Proofs.M721Work
open Sphere.Tasks

lemma actual_row_C_nonnegative (n : ℕ) (a b u v x y z : ℝ) (i : Fin 6)
    (hQ : Configuration (fourFixed a b u v x y z))
    (hp : tableBase a b u v i≤0)
    (hc : 0≤Real.cos (tableAngle x y z i)) :
    0≤(actualForceTerms n a b u v x y z).C i := by
  have ht := shifted_table_mean_nonnegative a b u v x y z hQ i
  have hs := pair_nonnegative (tableAmp a b u v i*Real.sin (tableAngle x y z i)) ht n
  change 0≤(tableAmp a b u v i)^2*Real.cos (tableAngle x y z i)*
      (actualRowState n a b u v x y z i).2-
      tableBase a b u v i*(actualRowState n a b u v x y z i).1
  exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hp hs.1).trans
    (mul_nonneg (mul_nonneg (sq_nonneg _) hc) hs.2))

theorem actual_tail_omission_signs (n : ℕ) (a b u v x y z N : ℝ)
    (hQ : Configuration (fourFixed a b u v x y z))
    (ha : 0≤a) (hb : 0≤b) (hu : 0≤u) (hv : 0≤v)
    (hx : 0≤Real.cos x) (hy : 0≤Real.cos y) (hz : 0≤Real.cos z)
    (hxy : 0≤Real.cos (x-y)) (hxz : 0≤Real.cos (x-z)) (hN : 0≤N) :
    let T := actualForceTerms n a b u v x y z
    0≤2*T.C 1*T.cy ∧ 0≤2*T.C 2*T.cx*T.cz ∧ 0≤T.C 5*T.cx*T.cy ∧
    0≤(2*T.v*T.S 9/T.cy)*N ∧ 0≤T.a*T.b*T.cz*(T.S 6+T.S 7) := by
  let T := actualForceTerms n a b u v x y z
  have h1 : 0≤T.C 1 := actual_row_C_nonnegative n a b u v x y z 1 hQ
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv) ha) hy
  have h2 : 0≤T.C 2 := actual_row_C_nonnegative n a b u v x y z 2 hQ
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hb) hxz
  have h5 : 0≤T.C 5 := actual_row_C_nonnegative n a b u v x y z 5 hQ
    (sub_nonpos_of_le ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)).trans (mul_nonneg hu hv))) hxy
  obtain ⟨h6,h7⟩ := shifted_mirror_rows_nonnegative a b u v x y z hQ
  have hS6 : 0≤T.S 6 := pow_nonneg h6 _
  have hS7 : 0≤T.S 7 := pow_nonneg h7 _
  have hS9 : 0≤T.S 9 := pow_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (sq_nonneg v)) _
  exact ⟨mul_nonneg (mul_nonneg (by norm_num) h1) hy,
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h2) hx) hz,
    mul_nonneg (mul_nonneg h5 hx) hy,
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hv) hS9) hy) hN,
    mul_nonneg (mul_nonneg (mul_nonneg ha hb) hz) (add_nonneg hS6 hS7)⟩

end Sphere.Proofs.M721Work
