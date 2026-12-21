import SphereWork.M813.S000
import SphereWork.M813.S001
import SphereWork.M813.S002
import SphereWork.M813.S003
import SphereWork.M813.S004
import SphereWork.M813.S005
import SphereWork.M813.S006
import SphereWork.M813.S007
import SphereWork.M813.S008
import SphereWork.M813.S009
import SphereWork.M813.S010
import SphereWork.M813.S011
import SphereWork.M813.S012
import SphereWork.M813.S013
import SphereWork.M813.S014
import SphereWork.M813.S015
import SphereWork.M813.S016
import SphereWork.M813.S017
import SphereWork.M813.S018
import SphereWork.M813.S019
import SphereWork.M813.S020
import SphereWork.M813.S021
import SphereWork.M813.S022
import SphereWork.M813.S023
import SphereWork.M813.S024
import SphereWork.M813.S025
import SphereWork.M813.S026
import SphereWork.M813.S027
import SphereWork.M813.S028
import SphereWork.M813.S029
import SphereWork.M813.S030
import SphereWork.M813.S031
import SphereWork.M813.S032
import SphereWork.M813.S033
import SphereWork.M813.S034
import SphereWork.M813.S035
import SphereWork.M813.S036
import SphereWork.M813.S037
import SphereWork.M813.S038
import SphereWork.M813.S039
import SphereWork.M813.S040
import SphereWork.M813.S041
import SphereWork.M813.S042
import SphereWork.M813.S043
import SphereWork.M813.S044
import SphereWork.M813.S045
import SphereWork.M813.S046
import SphereWork.M813.S047
import SphereWork.M813.S048
import SphereWork.M813.S049
import SphereWork.M813.S050
import SphereWork.M813.S051
import SphereWork.M813.S052
import SphereWork.M813.S053
import SphereWork.M813.S054
import SphereWork.M813.S055
import SphereWork.M813.S056
import SphereWork.M813.S057
import SphereWork.M813.S058
import SphereWork.M813.S059
import SphereWork.M813.S060
import SphereWork.M813.S061
import SphereWork.M813.S062
import SphereWork.M813.S063
import SphereWork.M813.S064
import SphereWork.M813.S065
import SphereWork.M813.S066
import SphereWork.M813.S067
import SphereWork.M813.S068
import SphereWork.M813.S069
import SphereWork.M813.S070
import SphereWork.M813.S071
import SphereWork.M813.S072
import SphereWork.M813.S073
import SphereWork.M813.S074
import SphereWork.M813.S075
import SphereWork.M813.S076
import SphereWork.M813.S077
import SphereWork.M813.S078
import SphereWork.M813.S079
import SphereWork.M813.S080
import SphereWork.M813.S081
import SphereWork.M813.S082
import SphereWork.M813.S083
import SphereWork.M813.S084
import SphereWork.M813.S085
import SphereWork.M813.S086
import SphereWork.M813.S087
import SphereWork.M813.S088
import SphereWork.M813.S089
import SphereWork.M813.S090
import SphereWork.M813.S091
import SphereWork.M813.S092
import SphereWork.M813.S093
import SphereWork.M813.S094
import SphereWork.M813.S095
import SphereWork.M813.S096
import SphereWork.M813.S097
import SphereWork.M813.S098
import SphereWork.M813.S099
import SphereWork.M813.S100
import SphereWork.M813.S101
import SphereWork.M813.S102
import SphereWork.M813.S103
import SphereWork.M813.S104
import SphereWork.M813.S105
import SphereWork.M813.S106
import SphereWork.M813.S107
import SphereWork.M813.S108
import SphereWork.M813.S109
import SphereWork.M813.S110
import SphereWork.M813.S111
import SphereWork.M813.S112
import SphereWork.M813.S113
import SphereWork.M813.S114
import SphereWork.M813.S115
import SphereWork.M813.S116
import SphereWork.M813.S117
import SphereWork.M813.S118
import SphereWork.M813.S119
import SphereWork.M813.S120
import SphereWork.M813.S121
import SphereWork.M813.S122
import SphereWork.M813.S123
import SphereWork.M813.S124
import SphereWork.M813.S125
import SphereWork.M813.S126
import SphereWork.M813.S127
import SphereWork.M813.S128
import SphereWork.M813.S129
import SphereWork.M813.S130
import SphereWork.M813.S131
import SphereWork.M813.S132
import SphereWork.M813.S133
import SphereWork.M813.S134
import SphereWork.M813.S135
import SphereWork.M813.S136
import SphereWork.M813.S137
import SphereWork.M813.S138
import SphereWork.M813.S139
import SphereWork.M813.S140
import SphereWork.M813.S141
import SphereWork.M813.S142
import SphereWork.M813.S143

namespace Sphere.Work.M813

private lemma node_0 {v : ℝ} (hv : (5368709 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (5566567 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (5465916 : ℝ) with hle | hgt
  · exact sound_S000 ⟨hv.1, hle⟩
  · exact sound_S001 ⟨hgt.le, hv.2⟩

private lemma node_1 {v : ℝ} (hv : (5566567 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (5778943 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (5670845 : ℝ) with hle | hgt
  · exact sound_S002 ⟨hv.1, hle⟩
  · exact sound_S003 ⟨hgt.le, hv.2⟩

private lemma node_2 {v : ℝ} (hv : (5368709 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (5778943 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (5566567 : ℝ) with hle | hgt
  · exact node_0 ⟨hv.1, hle⟩
  · exact node_1 ⟨hgt.le, hv.2⟩

private lemma node_3 {v : ℝ} (hv : (5778943 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (6007441 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (5891069 : ℝ) with hle | hgt
  · exact sound_S004 ⟨hv.1, hle⟩
  · exact sound_S005 ⟨hgt.le, hv.2⟩

private lemma node_4 {v : ℝ} (hv : (6128295 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (6386724 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (6256051 : ℝ) with hle | hgt
  · exact sound_S007 ⟨hv.1, hle⟩
  · exact sound_S008 ⟨hgt.le, hv.2⟩

private lemma node_5 {v : ℝ} (hv : (6007441 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (6386724 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (6128295 : ℝ) with hle | hgt
  · exact sound_S006 ⟨hv.1, hle⟩
  · exact node_4 ⟨hgt.le, hv.2⟩

private lemma node_6 {v : ℝ} (hv : (5778943 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (6386724 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (6007441 : ℝ) with hle | hgt
  · exact node_3 ⟨hv.1, hle⟩
  · exact node_5 ⟨hgt.le, hv.2⟩

private lemma node_7 {v : ℝ} (hv : (5368709 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (6386724 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (5778943 : ℝ) with hle | hgt
  · exact node_2 ⟨hv.1, hle⟩
  · exact node_6 ⟨hgt.le, hv.2⟩

private lemma node_8 {v : ℝ} (hv : (6386724 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (6664278 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (6522696 : ℝ) with hle | hgt
  · exact sound_S009 ⟨hv.1, hle⟩
  · exact sound_S010 ⟨hgt.le, hv.2⟩

private lemma node_9 {v : ℝ} (hv : (6664278 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (6965649 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (6811809 : ℝ) with hle | hgt
  · exact sound_S011 ⟨hv.1, hle⟩
  · exact sound_S012 ⟨hgt.le, hv.2⟩

private lemma node_10 {v : ℝ} (hv : (6386724 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (6965649 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (6664278 : ℝ) with hle | hgt
  · exact node_8 ⟨hv.1, hle⟩
  · exact node_9 ⟨hgt.le, hv.2⟩

private lemma node_11 {v : ℝ} (hv : (6965649 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (7293865 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (7126201 : ℝ) with hle | hgt
  · exact sound_S013 ⟨hv.1, hle⟩
  · exact sound_S014 ⟨hgt.le, hv.2⟩

private lemma node_12 {v : ℝ} (hv : (7472170 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (7847742 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (7655647 : ℝ) with hle | hgt
  · exact sound_S016 ⟨hv.1, hle⟩
  · exact sound_S017 ⟨hgt.le, hv.2⟩

private lemma node_13 {v : ℝ} (hv : (7293865 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (7847742 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (7472170 : ℝ) with hle | hgt
  · exact sound_S015 ⟨hv.1, hle⟩
  · exact node_12 ⟨hgt.le, hv.2⟩

private lemma node_14 {v : ℝ} (hv : (6965649 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (7847742 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (7293865 : ℝ) with hle | hgt
  · exact node_11 ⟨hv.1, hle⟩
  · exact node_13 ⟨hgt.le, hv.2⟩

private lemma node_15 {v : ℝ} (hv : (6386724 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (7847742 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (6965649 : ℝ) with hle | hgt
  · exact node_10 ⟨hv.1, hle⟩
  · exact node_14 ⟨hgt.le, hv.2⟩

private lemma node_16 {v : ℝ} (hv : (5368709 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (7847742 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (6386724 : ℝ) with hle | hgt
  · exact node_7 ⟨hv.1, hle⟩
  · exact node_15 ⟨hgt.le, hv.2⟩

private lemma node_17 {v : ℝ} (hv : (7847742 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (8260216 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (8049055 : ℝ) with hle | hgt
  · exact sound_S018 ⟨hv.1, hle⟩
  · exact sound_S019 ⟨hgt.le, hv.2⟩

private lemma node_18 {v : ℝ} (hv : (8260216 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (8714892 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (8481910 : ℝ) with hle | hgt
  · exact sound_S020 ⟨hv.1, hle⟩
  · exact sound_S021 ⟨hgt.le, hv.2⟩

private lemma node_19 {v : ℝ} (hv : (7847742 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (8714892 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (8260216 : ℝ) with hle | hgt
  · exact node_17 ⟨hv.1, hle⟩
  · exact node_18 ⟨hgt.le, hv.2⟩

private lemma node_20 {v : ℝ} (hv : (8714892 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (9222572 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (8959985 : ℝ) with hle | hgt
  · exact sound_S022 ⟨hv.1, hle⟩
  · exact sound_S023 ⟨hgt.le, hv.2⟩

private lemma node_21 {v : ℝ} (hv : (9494892 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (10085946 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (9782291 : ℝ) with hle | hgt
  · exact sound_S025 ⟨hv.1, hle⟩
  · exact sound_S026 ⟨hgt.le, hv.2⟩

private lemma node_22 {v : ℝ} (hv : (9222572 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (10085946 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (9494892 : ℝ) with hle | hgt
  · exact sound_S024 ⟨hv.1, hle⟩
  · exact node_21 ⟨hgt.le, hv.2⟩

private lemma node_23 {v : ℝ} (hv : (8714892 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (10085946 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (9222572 : ℝ) with hle | hgt
  · exact node_20 ⟨hv.1, hle⟩
  · exact node_22 ⟨hgt.le, hv.2⟩

private lemma node_24 {v : ℝ} (hv : (7847742 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (10085946 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (8714892 : ℝ) with hle | hgt
  · exact node_19 ⟨hv.1, hle⟩
  · exact node_23 ⟨hgt.le, hv.2⟩

private lemma node_25 {v : ℝ} (hv : (10085946 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (10747264 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (10407130 : ℝ) with hle | hgt
  · exact sound_S027 ⟨hv.1, hle⟩
  · exact sound_S028 ⟨hgt.le, hv.2⟩

private lemma node_26 {v : ℝ} (hv : (10747264 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (11490752 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (11107901 : ℝ) with hle | hgt
  · exact sound_S029 ⟨hv.1, hle⟩
  · exact sound_S030 ⟨hgt.le, hv.2⟩

private lemma node_27 {v : ℝ} (hv : (10085946 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (11490752 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (10747264 : ℝ) with hle | hgt
  · exact node_25 ⟨hv.1, hle⟩
  · exact node_26 ⟨hgt.le, hv.2⟩

private lemma node_28 {v : ℝ} (hv : (11490752 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (12338357 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (11904809 : ℝ) with hle | hgt
  · exact sound_S031 ⟨hv.1, hle⟩
  · exact sound_S032 ⟨hgt.le, hv.2⟩

private lemma node_29 {v : ℝ} (hv : (12800367 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (13820026 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (13293343 : ℝ) with hle | hgt
  · exact sound_S034 ⟨hv.1, hle⟩
  · exact sound_S035 ⟨hgt.le, hv.2⟩

private lemma node_30 {v : ℝ} (hv : (12338357 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (13820026 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (12800367 : ℝ) with hle | hgt
  · exact sound_S033 ⟨hv.1, hle⟩
  · exact node_29 ⟨hgt.le, hv.2⟩

private lemma node_31 {v : ℝ} (hv : (11490752 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (13820026 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (12338357 : ℝ) with hle | hgt
  · exact node_28 ⟨hv.1, hle⟩
  · exact node_30 ⟨hgt.le, hv.2⟩

private lemma node_32 {v : ℝ} (hv : (10085946 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (13820026 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (11490752 : ℝ) with hle | hgt
  · exact node_27 ⟨hv.1, hle⟩
  · exact node_31 ⟨hgt.le, hv.2⟩

private lemma node_33 {v : ℝ} (hv : (7847742 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (13820026 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (10085946 : ℝ) with hle | hgt
  · exact node_24 ⟨hv.1, hle⟩
  · exact node_32 ⟨hgt.le, hv.2⟩

private lemma node_34 {v : ℝ} (hv : (5368709 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (13820026 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (7847742 : ℝ) with hle | hgt
  · exact node_16 ⟨hv.1, hle⟩
  · exact node_33 ⟨hgt.le, hv.2⟩

private lemma node_35 {v : ℝ} (hv : (13820026 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (14986855 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (14383431 : ℝ) with hle | hgt
  · exact sound_S036 ⟨hv.1, hle⟩
  · exact sound_S037 ⟨hgt.le, hv.2⟩

private lemma node_36 {v : ℝ} (hv : (14986855 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (16340668 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (15633890 : ℝ) with hle | hgt
  · exact sound_S038 ⟨hv.1, hle⟩
  · exact sound_S039 ⟨hgt.le, hv.2⟩

private lemma node_37 {v : ℝ} (hv : (13820026 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (16340668 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (14986855 : ℝ) with hle | hgt
  · exact node_35 ⟨hv.1, hle⟩
  · exact node_36 ⟨hgt.le, hv.2⟩

private lemma node_38 {v : ℝ} (hv : (16340668 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (17891540 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (17087913 : ℝ) with hle | hgt
  · exact sound_S040 ⟨hv.1, hle⟩
  · exact sound_S041 ⟨hgt.le, hv.2⟩

private lemma node_39 {v : ℝ} (hv : (18756392 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (20690187 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (19687533 : ℝ) with hle | hgt
  · exact sound_S043 ⟨hv.1, hle⟩
  · exact sound_S044 ⟨hgt.le, hv.2⟩

private lemma node_40 {v : ℝ} (hv : (17891540 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (20690187 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (18756392 : ℝ) with hle | hgt
  · exact sound_S042 ⟨hv.1, hle⟩
  · exact node_39 ⟨hgt.le, hv.2⟩

private lemma node_41 {v : ℝ} (hv : (16340668 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (20690187 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (17891540 : ℝ) with hle | hgt
  · exact node_38 ⟨hv.1, hle⟩
  · exact node_40 ⟨hgt.le, hv.2⟩

private lemma node_42 {v : ℝ} (hv : (13820026 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (20690187 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (16340668 : ℝ) with hle | hgt
  · exact node_37 ⟨hv.1, hle⟩
  · exact node_41 ⟨hgt.le, hv.2⟩

private lemma node_43 {v : ℝ} (hv : (20690187 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (22930860 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (21769601 : ℝ) with hle | hgt
  · exact sound_S045 ⟨hv.1, hle⟩
  · exact sound_S046 ⟨hgt.le, hv.2⟩

private lemma node_44 {v : ℝ} (hv : (22930860 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (25540380 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (24200578 : ℝ) with hle | hgt
  · exact sound_S047 ⟨hv.1, hle⟩
  · exact sound_S048 ⟨hgt.le, hv.2⟩

private lemma node_45 {v : ℝ} (hv : (20690187 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (25540380 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (22930860 : ℝ) with hle | hgt
  · exact node_43 ⟨hv.1, hle⟩
  · exact node_44 ⟨hgt.le, hv.2⟩

private lemma node_46 {v : ℝ} (hv : (25540380 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (28500619 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (26973398 : ℝ) with hle | hgt
  · exact sound_S049 ⟨hv.1, hle⟩
  · exact sound_S050 ⟨hgt.le, hv.2⟩

private lemma node_47 {v : ℝ} (hv : (30120719 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (33618875 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (31829408 : ℝ) with hle | hgt
  · exact sound_S052 ⟨hv.1, hle⟩
  · exact sound_S053 ⟨hgt.le, hv.2⟩

private lemma node_48 {v : ℝ} (hv : (28500619 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (33618875 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (30120719 : ℝ) with hle | hgt
  · exact sound_S051 ⟨hv.1, hle⟩
  · exact node_47 ⟨hgt.le, hv.2⟩

private lemma node_49 {v : ℝ} (hv : (25540380 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (33618875 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (28500619 : ℝ) with hle | hgt
  · exact node_46 ⟨hv.1, hle⟩
  · exact node_48 ⟨hgt.le, hv.2⟩

private lemma node_50 {v : ℝ} (hv : (20690187 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (33618875 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (25540380 : ℝ) with hle | hgt
  · exact node_45 ⟨hv.1, hle⟩
  · exact node_49 ⟨hgt.le, hv.2⟩

private lemma node_51 {v : ℝ} (hv : (13820026 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (33618875 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (20690187 : ℝ) with hle | hgt
  · exact node_42 ⟨hv.1, hle⟩
  · exact node_50 ⟨hgt.le, hv.2⟩

private lemma node_52 {v : ℝ} (hv : (33618875 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (37406462 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (35474827 : ℝ) with hle | hgt
  · exact sound_S054 ⟨hv.1, hle⟩
  · exact sound_S055 ⟨hgt.le, hv.2⟩

private lemma node_53 {v : ℝ} (hv : (37406462 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (41249053 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (39328239 : ℝ) with hle | hgt
  · exact sound_S056 ⟨hv.1, hle⟩
  · exact sound_S057 ⟨hgt.le, hv.2⟩

private lemma node_54 {v : ℝ} (hv : (33618875 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (41249053 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (37406462 : ℝ) with hle | hgt
  · exact node_52 ⟨hv.1, hle⟩
  · exact node_53 ⟨hgt.le, hv.2⟩

private lemma node_55 {v : ℝ} (hv : (41249053 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (45006147 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (43145260 : ℝ) with hle | hgt
  · exact sound_S058 ⟨hv.1, hle⟩
  · exact sound_S059 ⟨hgt.le, hv.2⟩

private lemma node_56 {v : ℝ} (hv : (46833262 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (50393503 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (48628473 : ℝ) with hle | hgt
  · exact sound_S061 ⟨hv.1, hle⟩
  · exact sound_S062 ⟨hgt.le, hv.2⟩

private lemma node_57 {v : ℝ} (hv : (45006147 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (50393503 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (46833262 : ℝ) with hle | hgt
  · exact sound_S060 ⟨hv.1, hle⟩
  · exact node_56 ⟨hgt.le, hv.2⟩

private lemma node_58 {v : ℝ} (hv : (41249053 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (50393503 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (45006147 : ℝ) with hle | hgt
  · exact node_55 ⟨hv.1, hle⟩
  · exact node_57 ⟨hgt.le, hv.2⟩

private lemma node_59 {v : ℝ} (hv : (33618875 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (50393503 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (41249053 : ℝ) with hle | hgt
  · exact node_54 ⟨hv.1, hle⟩
  · exact node_58 ⟨hgt.le, hv.2⟩

private lemma node_60 {v : ℝ} (hv : (50393503 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (53868006 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (52159139 : ℝ) with hle | hgt
  · exact sound_S063 ⟨hv.1, hle⟩
  · exact sound_S064 ⟨hgt.le, hv.2⟩

private lemma node_61 {v : ℝ} (hv : (53868006 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (57209793 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (55551139 : ℝ) with hle | hgt
  · exact sound_S065 ⟨hv.1, hle⟩
  · exact sound_S066 ⟨hgt.le, hv.2⟩

private lemma node_62 {v : ℝ} (hv : (50393503 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (57209793 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (53868006 : ℝ) with hle | hgt
  · exact node_60 ⟨hv.1, hle⟩
  · exact node_61 ⟨hgt.le, hv.2⟩

private lemma node_63 {v : ℝ} (hv : (57209793 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (60458335 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (58845164 : ℝ) with hle | hgt
  · exact sound_S067 ⟨hv.1, hle⟩
  · exact sound_S068 ⟨hgt.le, hv.2⟩

private lemma node_64 {v : ℝ} (hv : (62050344 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (65200808 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (63622152 : ℝ) with hle | hgt
  · exact sound_S070 ⟨hv.1, hle⟩
  · exact sound_S071 ⟨hgt.le, hv.2⟩

private lemma node_65 {v : ℝ} (hv : (60458335 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (65200808 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (62050344 : ℝ) with hle | hgt
  · exact sound_S069 ⟨hv.1, hle⟩
  · exact node_64 ⟨hgt.le, hv.2⟩

private lemma node_66 {v : ℝ} (hv : (57209793 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (65200808 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (60458335 : ℝ) with hle | hgt
  · exact node_63 ⟨hv.1, hle⟩
  · exact node_65 ⟨hgt.le, hv.2⟩

private lemma node_67 {v : ℝ} (hv : (50393503 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (65200808 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (57209793 : ℝ) with hle | hgt
  · exact node_62 ⟨hv.1, hle⟩
  · exact node_66 ⟨hgt.le, hv.2⟩

private lemma node_68 {v : ℝ} (hv : (33618875 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (65200808 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (50393503 : ℝ) with hle | hgt
  · exact node_59 ⟨hv.1, hle⟩
  · exact node_67 ⟨hgt.le, hv.2⟩

private lemma node_69 {v : ℝ} (hv : (13820026 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (65200808 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (33618875 : ℝ) with hle | hgt
  · exact node_51 ⟨hv.1, hle⟩
  · exact node_68 ⟨hgt.le, hv.2⟩

private lemma node_70 {v : ℝ} (hv : (5368709 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (65200808 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (13820026 : ℝ) with hle | hgt
  · exact node_34 ⟨hv.1, hle⟩
  · exact node_69 ⟨hgt.le, hv.2⟩

private lemma node_71 {v : ℝ} (hv : (65200808 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (68250694 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (66734568 : ℝ) with hle | hgt
  · exact sound_S072 ⟨hv.1, hle⟩
  · exact sound_S073 ⟨hgt.le, hv.2⟩

private lemma node_72 {v : ℝ} (hv : (68250694 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (71233036 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (69749945 : ℝ) with hle | hgt
  · exact sound_S074 ⟨hv.1, hle⟩
  · exact sound_S075 ⟨hgt.le, hv.2⟩

private lemma node_73 {v : ℝ} (hv : (65200808 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (71233036 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (68250694 : ℝ) with hle | hgt
  · exact node_71 ⟨hv.1, hle⟩
  · exact node_72 ⟨hgt.le, hv.2⟩

private lemma node_74 {v : ℝ} (hv : (71233036 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (74153415 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (72700650 : ℝ) with hle | hgt
  · exact sound_S076 ⟨hv.1, hle⟩
  · exact sound_S077 ⟨hgt.le, hv.2⟩

private lemma node_75 {v : ℝ} (hv : (75591945 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (78452418 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (77040859 : ℝ) with hle | hgt
  · exact sound_S079 ⟨hv.1, hle⟩
  · exact sound_S080 ⟨hgt.le, hv.2⟩

private lemma node_76 {v : ℝ} (hv : (74153415 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (78452418 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (75591945 : ℝ) with hle | hgt
  · exact sound_S078 ⟨hv.1, hle⟩
  · exact node_75 ⟨hgt.le, hv.2⟩

private lemma node_77 {v : ℝ} (hv : (71233036 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (78452418 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (74153415 : ℝ) with hle | hgt
  · exact node_74 ⟨hv.1, hle⟩
  · exact node_76 ⟨hgt.le, hv.2⟩

private lemma node_78 {v : ℝ} (hv : (65200808 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (78452418 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (71233036 : ℝ) with hle | hgt
  · exact node_73 ⟨hv.1, hle⟩
  · exact node_77 ⟨hgt.le, hv.2⟩

private lemma node_79 {v : ℝ} (hv : (78452418 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (81238315 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (79851402 : ℝ) with hle | hgt
  · exact sound_S081 ⟨hv.1, hle⟩
  · exact sound_S082 ⟨hgt.le, hv.2⟩

private lemma node_80 {v : ℝ} (hv : (81238315 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (83977818 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (82613635 : ℝ) with hle | hgt
  · exact sound_S083 ⟨hv.1, hle⟩
  · exact sound_S084 ⟨hgt.le, hv.2⟩

private lemma node_81 {v : ℝ} (hv : (78452418 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (83977818 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (81238315 : ℝ) with hle | hgt
  · exact node_79 ⟨hv.1, hle⟩
  · exact node_80 ⟨hgt.le, hv.2⟩

private lemma node_82 {v : ℝ} (hv : (83977818 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (86674474 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (85331284 : ℝ) with hle | hgt
  · exact sound_S085 ⟨hv.1, hle⟩
  · exact sound_S086 ⟨hgt.le, hv.2⟩

private lemma node_83 {v : ℝ} (hv : (88030286 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (90668434 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (89353927 : ℝ) with hle | hgt
  · exact sound_S088 ⟨hv.1, hle⟩
  · exact sound_S089 ⟨hgt.le, hv.2⟩

private lemma node_84 {v : ℝ} (hv : (86674474 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (90668434 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (88030286 : ℝ) with hle | hgt
  · exact sound_S087 ⟨hv.1, hle⟩
  · exact node_83 ⟨hgt.le, hv.2⟩

private lemma node_85 {v : ℝ} (hv : (83977818 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (90668434 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (86674474 : ℝ) with hle | hgt
  · exact node_82 ⟨hv.1, hle⟩
  · exact node_84 ⟨hgt.le, hv.2⟩

private lemma node_86 {v : ℝ} (hv : (78452418 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (90668434 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (83977818 : ℝ) with hle | hgt
  · exact node_81 ⟨hv.1, hle⟩
  · exact node_85 ⟨hgt.le, hv.2⟩

private lemma node_87 {v : ℝ} (hv : (65200808 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (90668434 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (78452418 : ℝ) with hle | hgt
  · exact node_78 ⟨hv.1, hle⟩
  · exact node_86 ⟨hgt.le, hv.2⟩

private lemma node_88 {v : ℝ} (hv : (90668434 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (93271480 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (91974174 : ℝ) with hle | hgt
  · exact sound_S090 ⟨hv.1, hle⟩
  · exact sound_S091 ⟨hgt.le, hv.2⟩

private lemma node_89 {v : ℝ} (hv : (93271480 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (95842098 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (94560681 : ℝ) with hle | hgt
  · exact sound_S092 ⟨hv.1, hle⟩
  · exact sound_S093 ⟨hgt.le, hv.2⟩

private lemma node_90 {v : ℝ} (hv : (90668434 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (95842098 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (93271480 : ℝ) with hle | hgt
  · exact node_88 ⟨hv.1, hle⟩
  · exact node_89 ⟨hgt.le, hv.2⟩

private lemma node_91 {v : ℝ} (hv : (95842098 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (98404186 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (97116028 : ℝ) with hle | hgt
  · exact sound_S094 ⟨hv.1, hle⟩
  · exact sound_S095 ⟨hgt.le, hv.2⟩

private lemma node_92 {v : ℝ} (hv : (99663909 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (102163759 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (100917012 : ℝ) with hle | hgt
  · exact sound_S097 ⟨hv.1, hle⟩
  · exact sound_S098 ⟨hgt.le, hv.2⟩

private lemma node_93 {v : ℝ} (hv : (98404186 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (102163759 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (99663909 : ℝ) with hle | hgt
  · exact sound_S096 ⟨hv.1, hle⟩
  · exact node_92 ⟨hgt.le, hv.2⟩

private lemma node_94 {v : ℝ} (hv : (95842098 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (102163759 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (98404186 : ℝ) with hle | hgt
  · exact node_91 ⟨hv.1, hle⟩
  · exact node_93 ⟨hgt.le, hv.2⟩

private lemma node_95 {v : ℝ} (hv : (90668434 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (102163759 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (95842098 : ℝ) with hle | hgt
  · exact node_90 ⟨hv.1, hle⟩
  · exact node_94 ⟨hgt.le, hv.2⟩

private lemma node_96 {v : ℝ} (hv : (102163759 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (104639192 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (103404404 : ℝ) with hle | hgt
  · exact sound_S099 ⟨hv.1, hle⟩
  · exact sound_S100 ⟨hgt.le, hv.2⟩

private lemma node_97 {v : ℝ} (hv : (104639192 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (107092178 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (105868378 : ℝ) with hle | hgt
  · exact sound_S101 ⟨hv.1, hle⟩
  · exact sound_S102 ⟨hgt.le, hv.2⟩

private lemma node_98 {v : ℝ} (hv : (102163759 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (107092178 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (104639192 : ℝ) with hle | hgt
  · exact node_96 ⟨hv.1, hle⟩
  · exact node_97 ⟨hgt.le, hv.2⟩

private lemma node_99 {v : ℝ} (hv : (107092178 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (109545079 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (108331437 : ℝ) with hle | hgt
  · exact sound_S103 ⟨hv.1, hle⟩
  · exact sound_S104 ⟨hgt.le, hv.2⟩

private lemma node_100 {v : ℝ} (hv : (110754008 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (113158561 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (111958432 : ℝ) with hle | hgt
  · exact sound_S106 ⟨hv.1, hle⟩
  · exact sound_S107 ⟨hgt.le, hv.2⟩

private lemma node_101 {v : ℝ} (hv : (109545079 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (113158561 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (110754008 : ℝ) with hle | hgt
  · exact sound_S105 ⟨hv.1, hle⟩
  · exact node_100 ⟨hgt.le, hv.2⟩

private lemma node_102 {v : ℝ} (hv : (107092178 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (113158561 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (109545079 : ℝ) with hle | hgt
  · exact node_99 ⟨hv.1, hle⟩
  · exact node_101 ⟨hgt.le, hv.2⟩

private lemma node_103 {v : ℝ} (hv : (102163759 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (113158561 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (107092178 : ℝ) with hle | hgt
  · exact node_98 ⟨hv.1, hle⟩
  · exact node_102 ⟨hgt.le, hv.2⟩

private lemma node_104 {v : ℝ} (hv : (90668434 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (113158561 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (102163759 : ℝ) with hle | hgt
  · exact node_95 ⟨hv.1, hle⟩
  · exact node_103 ⟨hgt.le, hv.2⟩

private lemma node_105 {v : ℝ} (hv : (65200808 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (113158561 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (90668434 : ℝ) with hle | hgt
  · exact node_87 ⟨hv.1, hle⟩
  · exact node_104 ⟨hgt.le, hv.2⟩

private lemma node_106 {v : ℝ} (hv : (113158561 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (115546675 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (114354574 : ℝ) with hle | hgt
  · exact sound_S108 ⟨hv.1, hle⟩
  · exact sound_S109 ⟨hgt.le, hv.2⟩

private lemma node_107 {v : ℝ} (hv : (115546675 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (117939955 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (116735056 : ℝ) with hle | hgt
  · exact sound_S110 ⟨hv.1, hle⟩
  · exact sound_S111 ⟨hgt.le, hv.2⟩

private lemma node_108 {v : ℝ} (hv : (113158561 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (117939955 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (115546675 : ℝ) with hle | hgt
  · exact node_106 ⟨hv.1, hle⟩
  · exact node_107 ⟨hgt.le, hv.2⟩

private lemma node_109 {v : ℝ} (hv : (117939955 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (120299627 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (119121384 : ℝ) with hle | hgt
  · exact sound_S112 ⟨hv.1, hle⟩
  · exact sound_S113 ⟨hgt.le, hv.2⟩

private lemma node_110 {v : ℝ} (hv : (121474849 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (123816915 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (122647226 : ℝ) with hle | hgt
  · exact sound_S115 ⟨hv.1, hle⟩
  · exact sound_S116 ⟨hgt.le, hv.2⟩

private lemma node_111 {v : ℝ} (hv : (120299627 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (123816915 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (121474849 : ℝ) with hle | hgt
  · exact sound_S114 ⟨hv.1, hle⟩
  · exact node_110 ⟨hgt.le, hv.2⟩

private lemma node_112 {v : ℝ} (hv : (117939955 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (123816915 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (120299627 : ℝ) with hle | hgt
  · exact node_109 ⟨hv.1, hle⟩
  · exact node_111 ⟨hgt.le, hv.2⟩

private lemma node_113 {v : ℝ} (hv : (113158561 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (123816915 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (117939955 : ℝ) with hle | hgt
  · exact node_108 ⟨hv.1, hle⟩
  · exact node_112 ⟨hgt.le, hv.2⟩

private lemma node_114 {v : ℝ} (hv : (123816915 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (126148867 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (124984071 : ℝ) with hle | hgt
  · exact sound_S117 ⟨hv.1, hle⟩
  · exact sound_S118 ⟨hgt.le, hv.2⟩

private lemma node_115 {v : ℝ} (hv : (126148867 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (128491601 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (127331128 : ℝ) with hle | hgt
  · exact sound_S119 ⟨hv.1, hle⟩
  · exact sound_S120 ⟨hgt.le, hv.2⟩

private lemma node_116 {v : ℝ} (hv : (123816915 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (128491601 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (126148867 : ℝ) with hle | hgt
  · exact node_114 ⟨hv.1, hle⟩
  · exact node_115 ⟨hgt.le, hv.2⟩

private lemma node_117 {v : ℝ} (hv : (128491601 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (130806937 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (129650153 : ℝ) with hle | hgt
  · exact sound_S121 ⟨hv.1, hle⟩
  · exact sound_S122 ⟨hgt.le, hv.2⟩

private lemma node_118 {v : ℝ} (hv : (131962093 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (134268073 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (133115756 : ℝ) with hle | hgt
  · exact sound_S124 ⟨hv.1, hle⟩
  · exact sound_S125 ⟨hgt.le, hv.2⟩

private lemma node_119 {v : ℝ} (hv : (130806937 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (134268073 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (131962093 : ℝ) with hle | hgt
  · exact sound_S123 ⟨hv.1, hle⟩
  · exact node_118 ⟨hgt.le, hv.2⟩

private lemma node_120 {v : ℝ} (hv : (128491601 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (134268073 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (130806937 : ℝ) with hle | hgt
  · exact node_117 ⟨hv.1, hle⟩
  · exact node_119 ⟨hgt.le, hv.2⟩

private lemma node_121 {v : ℝ} (hv : (123816915 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (134268073 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (128491601 : ℝ) with hle | hgt
  · exact node_116 ⟨hv.1, hle⟩
  · exact node_120 ⟨hgt.le, hv.2⟩

private lemma node_122 {v : ℝ} (hv : (113158561 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (134268073 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (123816915 : ℝ) with hle | hgt
  · exact node_113 ⟨hv.1, hle⟩
  · exact node_121 ⟨hgt.le, hv.2⟩

private lemma node_123 {v : ℝ} (hv : (134268073 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (136588657 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (135419169 : ℝ) with hle | hgt
  · exact sound_S126 ⟨hv.1, hle⟩
  · exact sound_S127 ⟨hgt.le, hv.2⟩

private lemma node_124 {v : ℝ} (hv : (136588657 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (138885912 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (137737698 : ℝ) with hle | hgt
  · exact sound_S128 ⟨hv.1, hle⟩
  · exact sound_S129 ⟨hgt.le, hv.2⟩

private lemma node_125 {v : ℝ} (hv : (134268073 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (138885912 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (136588657 : ℝ) with hle | hgt
  · exact node_123 ⟨hv.1, hle⟩
  · exact node_124 ⟨hgt.le, hv.2⟩

private lemma node_126 {v : ℝ} (hv : (138885912 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (141180402 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (140033443 : ℝ) with hle | hgt
  · exact sound_S130 ⟨hv.1, hle⟩
  · exact sound_S131 ⟨hgt.le, hv.2⟩

private lemma node_127 {v : ℝ} (hv : (142326923 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (144619117 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (143473113 : ℝ) with hle | hgt
  · exact sound_S133 ⟨hv.1, hle⟩
  · exact sound_S134 ⟨hgt.le, hv.2⟩

private lemma node_128 {v : ℝ} (hv : (141180402 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (144619117 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (142326923 : ℝ) with hle | hgt
  · exact sound_S132 ⟨hv.1, hle⟩
  · exact node_127 ⟨hgt.le, hv.2⟩

private lemma node_129 {v : ℝ} (hv : (138885912 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (144619117 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (141180402 : ℝ) with hle | hgt
  · exact node_126 ⟨hv.1, hle⟩
  · exact node_128 ⟨hgt.le, hv.2⟩

private lemma node_130 {v : ℝ} (hv : (134268073 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (144619117 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (138885912 : ℝ) with hle | hgt
  · exact node_125 ⟨hv.1, hle⟩
  · exact node_129 ⟨hgt.le, hv.2⟩

private lemma node_131 {v : ℝ} (hv : (144619117 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (146930447 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (145784467 : ℝ) with hle | hgt
  · exact sound_S135 ⟨hv.1, hle⟩
  · exact sound_S136 ⟨hgt.le, hv.2⟩

private lemma node_132 {v : ℝ} (hv : (146930447 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (149223015 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (148076587 : ℝ) with hle | hgt
  · exact sound_S137 ⟨hv.1, hle⟩
  · exact sound_S138 ⟨hgt.le, hv.2⟩

private lemma node_133 {v : ℝ} (hv : (144619117 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (149223015 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (146930447 : ℝ) with hle | hgt
  · exact node_131 ⟨hv.1, hle⟩
  · exact node_132 ⟨hgt.le, hv.2⟩

private lemma node_134 {v : ℝ} (hv : (149223015 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (151517209 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (150369851 : ℝ) with hle | hgt
  · exact sound_S139 ⟨hv.1, hle⟩
  · exact sound_S140 ⟨hgt.le, hv.2⟩

private lemma node_135 {v : ℝ} (hv : (152665204 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (154981283 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (153813948 : ℝ) with hle | hgt
  · exact sound_S142 ⟨hv.1, hle⟩
  · exact sound_S143 ⟨hgt.le, hv.2⟩

private lemma node_136 {v : ℝ} (hv : (151517209 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (154981283 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (152665204 : ℝ) with hle | hgt
  · exact sound_S141 ⟨hv.1, hle⟩
  · exact node_135 ⟨hgt.le, hv.2⟩

private lemma node_137 {v : ℝ} (hv : (149223015 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (154981283 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (151517209 : ℝ) with hle | hgt
  · exact node_134 ⟨hv.1, hle⟩
  · exact node_136 ⟨hgt.le, hv.2⟩

private lemma node_138 {v : ℝ} (hv : (144619117 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (154981283 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (149223015 : ℝ) with hle | hgt
  · exact node_133 ⟨hv.1, hle⟩
  · exact node_137 ⟨hgt.le, hv.2⟩

private lemma node_139 {v : ℝ} (hv : (134268073 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (154981283 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (144619117 : ℝ) with hle | hgt
  · exact node_130 ⟨hv.1, hle⟩
  · exact node_138 ⟨hgt.le, hv.2⟩

private lemma node_140 {v : ℝ} (hv : (113158561 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (154981283 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (134268073 : ℝ) with hle | hgt
  · exact node_122 ⟨hv.1, hle⟩
  · exact node_139 ⟨hgt.le, hv.2⟩

private lemma node_141 {v : ℝ} (hv : (65200808 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (154981283 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (113158561 : ℝ) with hle | hgt
  · exact node_105 ⟨hv.1, hle⟩
  · exact node_140 ⟨hgt.le, hv.2⟩

private lemma node_142 {v : ℝ} (hv : (5368709 : ℝ) ≤ (S_val : ℝ) * v ∧ (S_val : ℝ) * v ≤ (154981283 : ℝ)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) := by
  rcases le_or_gt ((S_val : ℝ) * v) (65200808 : ℝ) with hle | hgt
  · exact node_70 ⟨hv.1, hle⟩
  · exact node_141 ⟨hgt.le, hv.2⟩

private lemma t0_le : (5368709 : ℝ) ≤ (S_val : ℝ) * (1 / 50 : ℝ) := by
  unfold S_val; norm_num

private lemma t1_eq : (ivInv sq3IV).h = (154981283 : ℤ) := by decide

private lemma le_t1 {v : ℝ} (hv : v ≤ 1 / Real.sqrt 3) : (S_val : ℝ) * v ≤ (154981283 : ℝ) := by
  have hi := (inIV_inv inIV_sq3 (by unfold sq3IV S_val; decide)).2
  rw [t1_eq, ← one_div] at hi
  have hm : (S_val : ℝ) * v ≤ (S_val : ℝ) * (1 / Real.sqrt 3) := mul_le_mul_of_nonneg_left hv S_posR.le
  exact le_trans hm hi

theorem m813_tree_sound {v : ℝ} (hv : v ∈ Set.Icc (1 / 50 : ℝ) (1 / Real.sqrt 3)) :
    let ds := shellsR v
    ((S_val : ℝ) * (ds[11]!).1 ≥ (refMinZ : ℝ)) ∧
    (∀ i : ℕ, i < 12 → i ≠ 11 → (cutExact : ℝ) ≤ (S_val : ℝ) * (ds[i]!).1) ∧
    (∀ u : ℝ, (cutExact : ℝ) ≤ (S_val : ℝ) * u → truncSumR (shellsR 0) u ≤ truncSumR (shellsR v) u) :=
  node_142 ⟨le_trans t0_le (mul_le_mul_of_nonneg_left hv.1 S_posR.le), le_t1 hv.2⟩

end Sphere.Work.M813
