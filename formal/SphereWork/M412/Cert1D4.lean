import SphereWork.M412.Mono
import SphereWork.M412.Mono2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped BigOperators
namespace Sphere.Proofs.M412Cert
open Sphere.Work.M412
private def plan_R4c : Plan1 := (.fork (.fork (.fork .leaf (.fork (.fork (.fork (.fork (.fork .leaf (.fork .leaf .leaf)) .leaf) .leaf) .leaf) .leaf)) .leaf) (.fork (.fork (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork (.fork .leaf .leaf) .leaf))))) .leaf) .leaf))
private def plan_RL4_2c : Plan1 := (.fork .leaf (.fork (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))) .leaf))
private def plan_RL4_3c : Plan1 := (.fork .leaf (.fork (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))) .leaf))
private def plan_Z4_1c : Plan1 := .leaf
private def plan_Z4_2c : Plan1 := .leaf
private def plan_Z4_3c : Plan1 := .leaf

def R4c : List Int := [103244605171929, -1923247710000576, 11527340802891372, -23942389361751504, 16000000000000000]
def RL4_2c : List Int := [1342372756645989, -3716242461432576, 11527340802891372, -23942389361751504, 16000000000000000]
def RL4_3c : List Int := [592360641004347, -1751264880921288, 5763670401445686, -11971194680875752, 8000000000000000]
def Z4_1c : List Int := [7757409976275740384595954456202637567567, 325498316091717255930886561220417057755228899, 214360194764258332426749490865369196265119501, 64669574704732828169381562535219225566084033, 8724535659075341555083808581680000000000000]
def Z4_2c : List Int := [1000344144585229220533096311049211315962183, 1848418768153872496095409641957682727256936651, 1885172336090091196147042533189324756073120149, 645474018620351231042509079172850744585981017, 100616636081830486193727897858840000000000000]
def Z4_3c : List Int := [1059961465756195139033733189738161617560547, 1852874146725821374956355934679750124750253559, 1954264064747099019806773646404411368665531241, 706110757252995507726139453804178648518654653, 117180677702278878473726576639640000000000000]

theorem R_4_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 4 R4c u := by
  have hlen : (bern1Z 4 R4c).length = 4+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z plan_R4c (bern1Z 4 R4c) = true := by decide +kernel
  have h := check1Z_sound plan_R4c (bern1Z 4 R4c) 4 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 4 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 4 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem RL2_4_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 4 RL4_2c u := by
  have hlen : (bern1Z 4 RL4_2c).length = 4+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z plan_RL4_2c (bern1Z 4 RL4_2c) = true := by decide +kernel
  have h := check1Z_sound plan_RL4_2c (bern1Z 4 RL4_2c) 4 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 4 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 4 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem RL3_4_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 4 RL4_3c u := by
  have hlen : (bern1Z 4 RL4_3c).length = 4+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z plan_RL4_3c (bern1Z 4 RL4_3c) = true := by decide +kernel
  have h := check1Z_sound plan_RL4_3c (bern1Z 4 RL4_3c) 4 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 4 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 4 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem Z1_4_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 4 Z4_1c u := by
  have hlen : (bern1Z 4 Z4_1c).length = 4+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z plan_Z4_1c (bern1Z 4 Z4_1c) = true := by decide +kernel
  have h := check1Z_sound plan_Z4_1c (bern1Z 4 Z4_1c) 4 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 4 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 4 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem Z2_4_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 4 Z4_2c u := by
  have hlen : (bern1Z 4 Z4_2c).length = 4+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z plan_Z4_2c (bern1Z 4 Z4_2c) = true := by decide +kernel
  have h := check1Z_sound plan_Z4_2c (bern1Z 4 Z4_2c) 4 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 4 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 4 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac

theorem Z3_4_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalMonoZ 4 Z4_3c u := by
  have hlen : (bern1Z 4 Z4_3c).length = 4+1 := by
    unfold bern1Z
    simp [List.length_map, List.length_range]
  have hchk : check1Z plan_Z4_3c (bern1Z 4 Z4_3c) = true := by decide +kernel
  have h := check1Z_sound plan_Z4_3c (bern1Z 4 Z4_3c) 4 hlen hchk u hu0 hu1
  rw [bernEval_bern1Z 4 (by norm_num) (by norm_num)] at h
  have hfac : (0:ℝ) < (Lbin 4 : ℝ) := by norm_num [Lbin]
  exact nonneg_of_mul_nonneg_right h hfac


end Sphere.Proofs.M412Cert
end
