import SphereWork.M728.AngleGaps
import SphereWork.M728.CosTaylorInteger
import SphereWork.M728.TrigGrid
import SphereWork.M728.LowRemainderInterval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Sphere.Proofs.M728Work

open DInterval

/-- Rigorously verified cosine intervals at knots `π * k / 256` for `0 ≤ k ≤ 128`. -/
def csHalf (k : Nat) : DInterval :=
  (if k ≤ 64 then (if k ≤ 32 then (if k ≤ 16 then (if k ≤ 8 then (if k ≤ 4 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then ⟨1099511627775,1099511627776⟩ else ⟨1099428836563,1099428836583⟩) else ⟨1099180475421,1099180475441⟩) else (if k ≤ 3 then ⟨1098766581742,1098766581763⟩ else ⟨1098187217857,1098187217878⟩)) else (if k ≤ 6 then (if k ≤ 5 then ⟨1097442471017,1097442471038⟩ else ⟨1096532453378,1096532453399⟩) else (if k ≤ 7 then ⟨1095457301984,1095457302006⟩ else ⟨1094217178751,1094217178773⟩))) else (if k ≤ 12 then (if k ≤ 10 then (if k ≤ 9 then ⟨1092812270434,1092812270456⟩ else ⟨1091242788610,1091242788634⟩) else (if k ≤ 11 then ⟨1089508969635,1089508969659⟩ else ⟨1087611074617,1087611074642⟩)) else (if k ≤ 14 then (if k ≤ 13 then ⟨1085549389371,1085549389397⟩ else ⟨1083324224381,1083324224407⟩) else (if k ≤ 15 then ⟨1080935914747,1080935914774⟩ else ⟨1078384820141,1078384820170⟩)))) else (if k ≤ 24 then (if k ≤ 20 then (if k ≤ 18 then (if k ≤ 17 then ⟨1075671324747,1075671324776⟩ else ⟨1072795837208,1072795837238⟩) else (if k ≤ 19 then ⟨1069758790562,1069758790594⟩ else ⟨1066560642178,1066560642210⟩)) else (if k ≤ 22 then (if k ≤ 21 then ⟨1063201873683,1063201873717⟩ else ⟨1059682990897,1059682990933⟩) else (if k ≤ 23 then ⟨1056004523751,1056004523788⟩ else ⟨1052167026207,1052167026245⟩))) else (if k ≤ 28 then (if k ≤ 26 then (if k ≤ 25 then ⟨1048171076179,1048171076219⟩ else ⟨1044017275443,1044017275485⟩) else (if k ≤ 27 then ⟨1039706249545,1039706249589⟩ else ⟨1035238647710,1035238647756⟩)) else (if k ≤ 30 then (if k ≤ 29 then ⟨1030615142742,1030615142790⟩ else ⟨1025836430926,1025836430975⟩) else (if k ≤ 31 then ⟨1020903231915,1020903231968⟩ else ⟨1015816288635,1015816288687⟩))))) else (if k ≤ 48 then (if k ≤ 40 then (if k ≤ 36 then (if k ≤ 34 then (if k ≤ 33 then ⟨1010576367156,1010576367212⟩ else ⟨1005184256593,1005184256651⟩) else (if k ≤ 35 then ⟨999640768980,999640769041⟩ else ⟨993946739144,993946739206⟩)) else (if k ≤ 38 then (if k ≤ 37 then ⟨988103024584,988103024649⟩ else ⟨982110505342,982110505410⟩) else (if k ≤ 39 then ⟨975970083872,975970083943⟩ else ⟨969682684897,969682684970⟩))) else (if k ≤ 44 then (if k ≤ 42 then (if k ≤ 41 then ⟨963249255275,963249255351⟩ else ⟨956670763860,956670763940⟩) else (if k ≤ 43 then ⟨949948201348,949948201429⟩ else ⟨943082580128,943082580213⟩)) else (if k ≤ 46 then (if k ≤ 45 then ⟨936074934142,936074934230⟩ else ⟨928926318714,928926318806⟩) else (if k ≤ 47 then ⟨921637810400,921637810495⟩ else ⟨914210506821,914210506918⟩)))) else (if k ≤ 56 then (if k ≤ 52 then (if k ≤ 50 then (if k ≤ 49 then ⟨906645526501,906645526602⟩ else ⟨898944008700,898944008804⟩) else (if k ≤ 51 then ⟨891107113238,891107113347⟩ else ⟨883136020323,883136020435⟩)) else (if k ≤ 54 then (if k ≤ 53 then ⟨875031930373,875031930489⟩ else ⟨866796063832,866796063952⟩) else (if k ≤ 55 then ⟨858429660990,858429661114⟩ else ⟨849933981801,849933981929⟩))) else (if k ≤ 60 then (if k ≤ 58 then (if k ≤ 57 then ⟨841310305679,841310305811⟩ else ⟨832559931320,832559931456⟩) else (if k ≤ 59 then ⟨823684176498,823684176638⟩ else ⟨814684377869,814684378013⟩)) else (if k ≤ 62 then (if k ≤ 61 then ⟨805561890767,805561890918⟩ else ⟨796318089010,796318089165⟩) else (if k ≤ 63 then ⟨786954364677,786954364836⟩ else ⟨777472127912,777472128074⟩)))))) else (if k ≤ 96 then (if k ≤ 80 then (if k ≤ 72 then (if k ≤ 68 then (if k ≤ 66 then (if k ≤ 65 then ⟨767872806703,767872806872⟩ else ⟨758157846674,758157846849⟩) else (if k ≤ 67 then ⟨748328710862,748328711043⟩ else ⟨738386879498,738386879682⟩)) else (if k ≤ 70 then (if k ≤ 69 then ⟨728333849786,728333849976⟩ else ⟨718171135677,718171135873⟩) else (if k ≤ 71 then ⟨707900267636,707900267838⟩ else ⟨697522792416,697522792622⟩))) else (if k ≤ 76 then (if k ≤ 74 then (if k ≤ 73 then ⟨687040272832,687040273045⟩ else ⟨676454287509,676454287728⟩) else (if k ≤ 75 then ⟨665766430658,665766430885⟩ else ⟨654978311833,654978312062⟩)) else (if k ≤ 78 then (if k ≤ 77 then ⟨644091555680,644091555918⟩ else ⟨633107801712,633107801955⟩) else (if k ≤ 79 then ⟨622028704032,622028704284⟩ else ⟨610855931122,610855931380⟩)))) else (if k ≤ 88 then (if k ≤ 84 then (if k ≤ 82 then (if k ≤ 81 then ⟨599591165554,599591165819⟩ else ⟨588236103762,588236104034⟩) else (if k ≤ 83 then ⟨576792455776,576792456055⟩ else ⟨565261944968,565261945254⟩)) else (if k ≤ 86 then (if k ≤ 85 then ⟨553646307790,553646308084⟩ else ⟨541947293514,541947293816⟩) else (if k ≤ 87 then ⟨530166663970,530166664281⟩ else ⟨518306193276,518306193591⟩))) else (if k ≤ 92 then (if k ≤ 90 then (if k ≤ 89 then ⟨506367667575,506367667900⟩ else ⟨494352884767,494352885099⟩) else (if k ≤ 91 then ⟨482263654233,482263654575⟩ else ⟨470101796565,470101796915⟩)) else (if k ≤ 94 then (if k ≤ 93 then ⟨457869143295,457869143654⟩ else ⟨445567536620,445567536986⟩) else (if k ≤ 95 then ⟨433198829107,433198829485⟩ else ⟨420764883448,420764883832⟩))))) else (if k ≤ 112 then (if k ≤ 104 then (if k ≤ 100 then (if k ≤ 98 then (if k ≤ 97 then ⟨408267572143,408267572538⟩ else ⟨395708777246,395708777651⟩) else (if k ≤ 99 then ⟨383090390061,383090390474⟩ else ⟨370414310873,370414311294⟩)) else (if k ≤ 102 then (if k ≤ 101 then ⟨357682448650,357682449082⟩ else ⟨344896720766,344896721210⟩) else (if k ≤ 103 then ⟨332059052705,332059053160⟩ else ⟨319171377771,319171378237⟩))) else (if k ≤ 108 then (if k ≤ 106 then (if k ≤ 105 then ⟨306235636805,306235637280⟩ else ⟨293253777875,293253778364⟩) else (if k ≤ 107 then ⟨280227756005,280227756503⟩ else ⟨267159532867,267159533376⟩)) else (if k ≤ 110 then (if k ≤ 109 then ⟨254051076485,254051077005⟩ else ⟨240904360945,240904361479⟩) else (if k ≤ 111 then ⟨227721366094,227721366638⟩ else ⟨214504077244,214504077799⟩)))) else (if k ≤ 120 then (if k ≤ 116 then (if k ≤ 114 then (if k ≤ 113 then ⟨201254484867,201254485434⟩ else ⟨187974584306,187974584887⟩) else (if k ≤ 115 then ⟨174666375464,174666376059⟩ else ⟨161331862507,161331863113⟩)) else (if k ≤ 118 then (if k ≤ 117 then ⟨147973053568,147973054187⟩ else ⟨134591960427,134591961059⟩) else (if k ≤ 119 then ⟨121190598234,121190598882⟩ else ⟨107770985181,107770985842⟩))) else (if k ≤ 124 then (if k ≤ 122 then (if k ≤ 121 then ⟨94335142215,94335142892⟩ else ⟨80885092723,80885093413⟩) else (if k ≤ 123 then ⟨67422862235,67422862940⟩ else ⟨53950478110,53950478828⟩)) else (if k ≤ 126 then (if k ≤ 125 then ⟨40469969241,40469969975⟩ else ⟨26983365743,26983366496⟩) else (if k ≤ 127 then ⟨13492698649,13492699418⟩ else ⟨-390,388⟩)))))))

private def checkCsHalfRange (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 =>
      let T := cosineTaylorI (mul piBounds (ofRat lo 256))
      decide (csHalf lo = T) && checkCsHalfRange (lo + 1) n

private theorem checkCsHalf_0 : checkCsHalfRange 0 32 = true := by decide
private theorem checkCsHalf_1 : checkCsHalfRange 32 32 = true := by decide
private theorem checkCsHalf_2 : checkCsHalfRange 64 32 = true := by decide
private theorem checkCsHalf_3 : checkCsHalfRange 96 33 = true := by decide

private theorem checkCsHalfRange_sound {lo n : Nat} (h : checkCsHalfRange lo n = true)
    {k : Nat} (hlo : lo ≤ k) (hhi : k < lo + n) :
    csHalf k = cosineTaylorI (mul piBounds (ofRat k 256)) := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    simp only [checkCsHalfRange, Bool.and_eq_true] at h
    by_cases he : k = lo
    · subst he; exact of_decide_eq_true h.1
    · exact ih h.2 (by omega) (by omega)

private theorem csHalf_eq_taylor {k : Nat} (hk : k ≤ 128) :
    csHalf k = cosineTaylorI (mul piBounds (ofRat k 256)) := by
  by_cases h1 : k < 32
  · exact checkCsHalfRange_sound checkCsHalf_0 (by omega) h1
  · by_cases h2 : k < 64
    · exact checkCsHalfRange_sound checkCsHalf_1 (by omega) h2
    · by_cases h3 : k < 96
      · exact checkCsHalfRange_sound checkCsHalf_2 (by omega) h3
      · exact checkCsHalfRange_sound checkCsHalf_3 (by omega) (by omega)

theorem csHalf_sound {k : Nat} (hk : k ≤ 128) :
    Contains (csHalf k) (Real.cos (Real.pi * ((k : ℝ) / 256))) := by
  rw [csHalf_eq_taylor hk]
  have harg := contains_mul pi_bounds_sound (contains_ofRat k 256 (by decide))
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk128 : (k : ℝ) ≤ 128 := by exact_mod_cast hk
  have h0 : 0 ≤ Real.pi * ((k : ℝ) / 256) := by positivity
  have h4 : Real.pi * ((k : ℝ) / 256) ≤ 4 := by
    have : (k : ℝ) / 256 ≤ 1/2 := by linarith
    have hp : Real.pi ≤ 4 := Real.pi_lt_four.le
    nlinarith [Real.pi_pos]
  simpa only [Int.cast_natCast, Int.cast_ofNat] using cosineTaylorI_sound harg h0 h4

def cosKnot (j : Nat) : DInterval :=
  if j ≤ 128 then csHalf j else neg (csHalf (256 - j))

def sinKnot (j : Nat) : DInterval :=
  if j ≤ 128 then csHalf (128 - j) else csHalf (j - 128)

theorem cosKnot_sound {j : Nat} (hj : j ≤ 256) :
    Contains (cosKnot j) (Real.cos (Real.pi * ((j : ℝ) / 256))) := by
  unfold cosKnot
  split_ifs with h
  · exact csHalf_sound h
  · have hsub : 256 - j ≤ 128 := by omega
    have hc := contains_neg (csHalf_sound hsub)
    have he : -Real.cos (Real.pi * (((256 - j : Nat) : ℝ) / 256)) =
        Real.cos (Real.pi * ((j : ℝ) / 256)) := by
      have hjr : ((256 - j : Nat) : ℝ) = 256 - (j : ℝ) := by
        exact_mod_cast Nat.cast_sub (R := ℝ) hj
      rw [hjr, show Real.pi * ((256 - (j : ℝ)) / 256) = Real.pi - Real.pi * ((j : ℝ) / 256) by ring,
        Real.cos_pi_sub, neg_neg]
    rwa [he] at hc

theorem sinKnot_sound {j : Nat} (hj : j ≤ 256) :
    Contains (sinKnot j) (Real.sin (Real.pi * ((j : ℝ) / 256))) := by
  unfold sinKnot
  split_ifs with h
  · have hsub : 128 - j ≤ 128 := by omega
    have hc := csHalf_sound hsub
    have he : Real.cos (Real.pi * (((128 - j : Nat) : ℝ) / 256)) =
        Real.sin (Real.pi * ((j : ℝ) / 256)) := by
      have hjr : ((128 - j : Nat) : ℝ) = 128 - (j : ℝ) := Nat.cast_sub h
      rw [hjr, show Real.pi * ((128 - (j : ℝ)) / 256) = Real.pi / 2 - Real.pi * ((j : ℝ) / 256) by ring,
        Real.cos_pi_div_two_sub]
    rwa [he] at hc
  · have hsub : j - 128 ≤ 128 := by omega
    have hc := csHalf_sound hsub
    have he : Real.cos (Real.pi * (((j - 128 : Nat) : ℝ) / 256)) =
        Real.sin (Real.pi * ((j : ℝ) / 256)) := by
      have hjr : ((j - 128 : Nat) : ℝ) = (j : ℝ) - 128 := Nat.cast_sub (by omega)
      rw [hjr, show Real.pi * (((j : ℝ) - 128) / 256) = -(Real.pi / 2 - Real.pi * ((j : ℝ) / 256)) by ring,
        Real.cos_neg, Real.cos_pi_div_two_sub]
    rwa [he] at hc

private theorem sin_ge_sub_cube_div_six {u : ℝ} (hu : 0 ≤ u) :
    u - u^3 / 6 ≤ Real.sin u := by
  have hd : ∀ s : ℝ, HasDerivAt (fun r => Real.sin r - (r - r^3/6)) (Real.cos s - (1 - s^2/2)) s := by
    intro s
    have q := (Real.hasDerivAt_sin s).sub ((hasDerivAt_id s).sub (((hasDerivAt_id s).pow 3).div_const 6))
    refine q.congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat]
    ring
  have hm : MonotoneOn (fun r => Real.sin r - (r - r^3/6)) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · exact fun s _ => (hd s).continuousAt.continuousWithinAt
    · exact fun s _ => (hd s).hasDerivWithinAt
    · intro s _
      linarith [Real.one_sub_sq_div_two_le_cos (x := s)]
  have h0 := hm (by simp : (0 : ℝ) ∈ Set.Ici 0) hu hu
  simp at h0; linarith

private theorem cos_le_taylor4 (u : ℝ) : Real.cos u ≤ 1 - u^2 / 2 + u^4 / 24 := by
  have helper : ∀ x : ℝ, 0 ≤ x → Real.cos x ≤ 1 - x^2 / 2 + x^4 / 24 := by
    intro x hx
    have hd : ∀ s : ℝ, HasDerivAt (fun r => (1 - r^2/2 + r^4/24) - Real.cos r)
        (Real.sin s - (s - s^3/6)) s := by
      intro s
      have q := (((hasDerivAt_const s (1:ℝ)).sub (((hasDerivAt_id s).pow 2).div_const 2)).add
        (((hasDerivAt_id s).pow 4).div_const 24)).sub (Real.hasDerivAt_cos s)
      refine q.congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat]
      ring
    have hm : MonotoneOn (fun r => (1 - r^2/2 + r^4/24) - Real.cos r) (Set.Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      · exact fun s _ => (hd s).continuousAt.continuousWithinAt
      · exact fun s _ => (hd s).hasDerivWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        linarith [sin_ge_sub_cube_div_six hs.le]
    have h0 := hm (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
    simp at h0; linarith
  by_cases h : 0 ≤ u
  · exact helper u h
  · have := helper (-u) (by linarith)
    have he1 : (-u)^2 = u^2 := by ring
    have he2 : (-u)^4 = u^4 := by ring
    rwa [Real.cos_neg, he1, he2] at this

theorem sin_ge_sub_cube_div_six_pub {u : ℝ} (hu : 0 ≤ u) :
    u - u^3 / 6 ≤ Real.sin u := sin_ge_sub_cube_div_six hu

theorem cos_le_taylor4_pub (u : ℝ) : Real.cos u ≤ 1 - u^2 / 2 + u^4 / 24 := cos_le_taylor4 u

/-- Step `grid / 256 = 2^32`. -/
def step256 : Int := 4294967296

/-- Sound Q40 evaluation of `angularCos (x / grid)` for `0 ≤ x ≤ grid` using 256 knots
    and degree-4/3 local Taylor expansion. -/
def cp256 (x : Int) : DInterval :=
  let xc := max 0 (min grid x)
  let j := min 256 ((xc + 2147483648) / step256).toNat
  let d := xc - (j : Int) * step256
  let u := mul piBounds ⟨d, d⟩
  let u2 := squareI u
  let u3 := mul u2 u
  let cu : DInterval := ⟨max (-grid) (grid - up u2.hi 2), min grid (grid - down u2.lo 2 + 66)⟩
  let su : DInterval :=
    if 0 ≤ d then ⟨u.lo - up u3.hi 6, u.hi⟩
    else ⟨u.lo, u.hi - down u3.lo 6⟩
  clip (sub (mul (cosKnot j) cu) (mul (sinKnot j) su)) unitI

theorem cp256_sound {x : Int} (hx0 : 0 ≤ x) (hx1 : x ≤ grid) :
    Contains (cp256 x) (angularCos ((x : ℝ) / (grid : ℝ))) := by
  have hxc : max 0 (min grid x) = x := by rw [min_eq_right hx1, max_eq_right hx0]
  unfold cp256
  dsimp only
  rw [hxc]
  let j := min 256 ((x + 2147483648) / step256).toNat
  let d := x - (j : Int) * step256
  have hj256 : j ≤ 256 := Nat.min_le_left _ _
  have hd_bound : -2147483648 ≤ d ∧ d ≤ 2147483648 := by
    change -2147483648 ≤ x - (j : Int) * step256 ∧ x - (j : Int) * step256 ≤ 2147483648
    unfold j step256
    unfold grid at hx1
    omega
  have hd_eq : Contains ⟨d, d⟩ ((d : ℝ) / (grid : ℝ)) := contains_singleton d
  have hu : Contains (mul piBounds ⟨d, d⟩) (Real.pi * ((d : ℝ) / (grid : ℝ))) :=
    contains_mul pi_bounds_sound hd_eq
  set ur : ℝ := Real.pi * ((d : ℝ) / (grid : ℝ))
  have hu2 := contains_squareI hu
  have hu3 := contains_mul hu2 hu
  have hgridR : (grid : ℝ) = 1099511627776 := by norm_num [grid]
  have hd_abs : |(d : ℝ) / (grid : ℝ)| ≤ 1 / 512 := by
    rw [abs_div, abs_of_pos cast_grid_pos, div_le_iff₀ cast_grid_pos, hgridR]
    have h1 : (-2147483648 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_bound.1
    have h2 : (d : ℝ) ≤ 2147483648 := by exact_mod_cast hd_bound.2
    rw [abs_le]; constructor <;> linarith
  have hur_abs : |ur| ≤ Real.pi / 512 := by
    change |Real.pi * ((d : ℝ) / (grid : ℝ))| ≤ _
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_left hd_abs Real.pi_pos.le
    linarith
  have hc_err : (grid : ℝ) * (ur^4 / 24) ≤ 66 := by
    have h1 : |ur| ≤ (3.15 : ℝ) / 512 := hur_abs.trans (by linarith [Real.pi_lt_d2])
    have h4 : ur^4 ≤ ((3.15 : ℝ) / 512)^4 := by
      have := pow_le_pow_left₀ (abs_nonneg ur) h1 4
      rwa [show |ur|^4 = ur^4 by rw [show (4:Nat)=2*2 by rfl, pow_mul, pow_mul, sq_abs]] at this
    rw [hgridR]; nlinarith [h4]
  have hcu : Contains ⟨max (-grid) (grid - up (squareI (mul piBounds ⟨d, d⟩)).hi 2),
      min grid (grid - down (squareI (mul piBounds ⟨d, d⟩)).lo 2 + 66)⟩ (Real.cos ur) := by
    let U2 := squareI (mul piBounds ⟨d, d⟩)
    have hlo1 : (U2.lo : ℝ) ≤ (grid : ℝ) * ur^2 := hu2.1
    have hhi1 : (grid : ℝ) * ur^2 ≤ (U2.hi : ℝ) := hu2.2
    have hup : (U2.hi : ℝ) ≤ (up U2.hi 2 : ℝ) * 2 := by exact_mod_cast le_up_mul U2.hi (by decide)
    have hdn : (down U2.lo 2 : ℝ) * 2 ≤ (U2.lo : ℝ) := by exact_mod_cast down_mul_le U2.lo (by decide)
    have hcl := Real.one_sub_sq_div_two_le_cos (x := ur)
    have hcr := cos_le_taylor4 ur
    have hml := mul_le_mul_of_nonneg_left hcl cast_grid_pos.le
    have hmr := mul_le_mul_of_nonneg_left hcr cast_grid_pos.le
    have hcos_lo : -(grid : ℝ) ≤ (grid : ℝ) * Real.cos ur := by
      simpa using mul_le_mul_of_nonneg_left (Real.neg_one_le_cos ur) cast_grid_pos.le
    have hcos_hi : (grid : ℝ) * Real.cos ur ≤ (grid : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one ur) cast_grid_pos.le
    change ((max (-grid) (grid - up U2.hi 2) : Int) : ℝ) ≤ (grid : ℝ) * Real.cos ur ∧
      (grid : ℝ) * Real.cos ur ≤ ((min grid (grid - down U2.lo 2 + 66) : Int) : ℝ)
    constructor
    · rcases le_total (-grid) (grid - up U2.hi 2) with h|h
      · rw [max_eq_right h]; push_cast; linarith
      · rw [max_eq_left h]; push_cast; exact hcos_lo
    · rcases le_total grid (grid - down U2.lo 2 + 66) with h|h
      · rw [min_eq_left h]; exact hcos_hi
      · rw [min_eq_right h]; push_cast; linarith
  have hsu : Contains (if 0 ≤ d then ⟨(mul piBounds ⟨d, d⟩).lo - up (mul (squareI (mul piBounds ⟨d, d⟩)) (mul piBounds ⟨d, d⟩)).hi 6, (mul piBounds ⟨d, d⟩).hi⟩
      else ⟨(mul piBounds ⟨d, d⟩).lo, (mul piBounds ⟨d, d⟩).hi - down (mul (squareI (mul piBounds ⟨d, d⟩)) (mul piBounds ⟨d, d⟩)).lo 6⟩) (Real.sin ur) := by
    let U := mul piBounds ⟨d, d⟩
    let U3 := mul (squareI U) U
    have h3l : (U3.lo : ℝ) ≤ (grid : ℝ) * ur^3 := by
      simpa only [show ur^2 * ur = ur^3 by ring] using hu3.1
    have h3h : (grid : ℝ) * ur^3 ≤ (U3.hi : ℝ) := by
      simpa only [show ur^2 * ur = ur^3 by ring] using hu3.2
    split_ifs with hd0
    · have h0 : 0 ≤ ur := mul_nonneg Real.pi_pos.le (div_nonneg (by exact_mod_cast hd0) cast_grid_pos.le)
      have hup : (U3.hi : ℝ) ≤ (up U3.hi 6 : ℝ) * 6 := by exact_mod_cast le_up_mul U3.hi (by decide)
      have hsl := mul_le_mul_of_nonneg_left (sin_ge_sub_cube_div_six h0) cast_grid_pos.le
      have hsr := mul_le_mul_of_nonneg_left (Real.sin_le h0) cast_grid_pos.le
      change ((U.lo - up U3.hi 6 : Int) : ℝ) ≤ (grid : ℝ) * Real.sin ur ∧ (grid : ℝ) * Real.sin ur ≤ (U.hi : ℝ)
      push_cast; constructor <;> linarith [hu.1, hu.2]
    · have h0 : 0 ≤ -ur := by
        have : (d : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hd0
        have : ur ≤ 0 := mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (div_nonpos_of_nonpos_of_nonneg this cast_grid_pos.le)
        linarith
      have hdn : (down U3.lo 6 : ℝ) * 6 ≤ (U3.lo : ℝ) := by exact_mod_cast down_mul_le U3.lo (by decide)
      have hsl := mul_le_mul_of_nonneg_left (sin_ge_sub_cube_div_six h0) cast_grid_pos.le
      have hsr := mul_le_mul_of_nonneg_left (Real.sin_le h0) cast_grid_pos.le
      rw [Real.sin_neg] at hsl hsr
      change (U.lo : ℝ) ≤ (grid : ℝ) * Real.sin ur ∧ (grid : ℝ) * Real.sin ur ≤ ((U.hi - down U3.lo 6 : Int) : ℝ)
      push_cast; constructor <;> linarith [hu.1, hu.2]
  have hcomb := contains_sub (contains_mul (cosKnot_sound hj256) hcu) (contains_mul (sinKnot_sound hj256) hsu)
  have heq : Real.cos (Real.pi * ((j : ℝ) / 256)) * Real.cos ur -
      Real.sin (Real.pi * ((j : ℝ) / 256)) * Real.sin ur =
      angularCos ((x : ℝ) / (grid : ℝ)) := by
    rw [← Real.cos_add]
    unfold angularCos
    congr 1
    change Real.pi * ((j : ℝ) / 256) + Real.pi * (((x - (j : Int) * step256 : Int) : ℝ) / (grid : ℝ)) =
      Real.pi * ((x : ℝ) / (grid : ℝ))
    push_cast
    rw [hgridR]; norm_num [step256]; ring
  rw [heq] at hcomb
  exact contains_clip hcomb (contains_unitI ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)

def cp256Clamped (x : Int) : DInterval := cp256 (max 0 (min grid x))

theorem cp256_mono_sound {a b : Int} {t : ℝ}
    (ha : (a : ℝ) ≤ (grid : ℝ) * t) (hb : (grid : ℝ) * t ≤ (b : ℝ))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (cp256Clamped b).lo ≤ (grid : ℝ) * angularCos t ∧
      (grid : ℝ) * angularCos t ≤ (cp256Clamped a).hi := by
  let ac := max 0 (min grid a)
  let bc := max 0 (min grid b)
  have ha0 : 0 ≤ ac := le_max_left _ _
  have ha1 : ac ≤ grid := max_le (by norm_num [grid]) (min_le_left _ _)
  have hb0 : 0 ≤ bc := le_max_left _ _
  have hb1 : bc ≤ grid := max_le (by norm_num [grid]) (min_le_left _ _)
  have hat : (ac : ℝ) / (grid : ℝ) ≤ t := by
    rw [div_le_iff₀ cast_grid_pos, mul_comm]
    change ((max 0 (min grid a) : Int) : ℝ) ≤ (grid : ℝ) * t
    have ht' : 0 ≤ (grid : ℝ) * t := mul_nonneg cast_grid_pos.le ht0
    have htg : (grid : ℝ) * t ≤ (grid : ℝ) := by simpa using mul_le_mul_of_nonneg_left ht1 cast_grid_pos.le
    rcases le_total 0 (min grid a) with h|h
    · rw [max_eq_right h]
      exact (by exact_mod_cast min_le_right grid a : ((min grid a : Int) : ℝ) ≤ (a : ℝ)).trans ha
    · rw [max_eq_left h, Int.cast_zero]; exact ht'
  have htb : t ≤ (bc : ℝ) / (grid : ℝ) := by
    rw [le_div_iff₀ cast_grid_pos, mul_comm]
    change (grid : ℝ) * t ≤ ((max 0 (min grid b) : Int) : ℝ)
    have htg : (grid : ℝ) * t ≤ (grid : ℝ) := by simpa using mul_le_mul_of_nonneg_left ht1 cast_grid_pos.le
    have : (grid : ℝ) * t ≤ ((min grid b : Int) : ℝ) := by
      rcases le_total grid b with h'|h'
      · rw [min_eq_left h']; exact htg
      · rw [min_eq_right h']; exact hb
    exact this.trans (by exact_mod_cast le_max_right 0 (min grid b))
  have ha_c := cp256_sound ha0 ha1
  have hb_c := cp256_sound hb0 hb1
  have hanti1 : angularCos ((bc : ℝ) / (grid : ℝ)) ≤ angularCos t := by
    apply Real.strictAntiOn_cos.antitoneOn
    · exact ⟨mul_nonneg Real.pi_pos.le ht0, by simpa using mul_le_mul_of_nonneg_left ht1 Real.pi_pos.le⟩
    · refine ⟨mul_nonneg Real.pi_pos.le (div_nonneg (by exact_mod_cast hb0) cast_grid_pos.le), ?_⟩
      have : (bc : ℝ) / (grid : ℝ) ≤ 1 := (div_le_one cast_grid_pos).mpr (by exact_mod_cast hb1)
      simpa using mul_le_mul_of_nonneg_left this Real.pi_pos.le
    · exact mul_le_mul_of_nonneg_left htb Real.pi_pos.le
  have hanti2 : angularCos t ≤ angularCos ((ac : ℝ) / (grid : ℝ)) := by
    apply Real.strictAntiOn_cos.antitoneOn
    · refine ⟨mul_nonneg Real.pi_pos.le (div_nonneg (by exact_mod_cast ha0) cast_grid_pos.le), ?_⟩
      have : (ac : ℝ) / (grid : ℝ) ≤ 1 := (div_le_one cast_grid_pos).mpr (by exact_mod_cast ha1)
      simpa using mul_le_mul_of_nonneg_left this Real.pi_pos.le
    · exact ⟨mul_nonneg Real.pi_pos.le ht0, by simpa using mul_le_mul_of_nonneg_left ht1 Real.pi_pos.le⟩
    · exact mul_le_mul_of_nonneg_left hat Real.pi_pos.le
  exact ⟨hb_c.1.trans (mul_le_mul_of_nonneg_left hanti1 cast_grid_pos.le),
    (mul_le_mul_of_nonneg_left hanti2 cast_grid_pos.le).trans ha_c.2⟩

/-- Cosine on `[0, 1]`. -/
def cos256 (A : DInterval) : DInterval := ⟨(cp256Clamped A.hi).lo, (cp256Clamped A.lo).hi⟩

theorem cos256_sound {A : DInterval} {t : ℝ} (hA : Contains A t) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Contains (cos256 A) (angularCos t) :=
  cp256_mono_sound hA.1 hA.2 ht0 ht1

/-- Sine on `[0, 1]`, reduced to `cos256 |t - 1/2|`. -/
def sin256 (A : DInterval) : DInterval := cos256 (absI (sub A (ofRat 1 2)))

theorem sin256_sound {A : DInterval} {t : ℝ} (hA : Contains A t) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Contains (sin256 A) (angularSin t) := by
  have hsub := contains_absI (contains_sub hA (contains_ofRat 1 2 (by decide)))
  have h1 : 0 ≤ |t - 1/2| := abs_nonneg _
  have h2 : |t - 1/2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hc := cos256_sound (by simpa only [Int.cast_one, Int.cast_ofNat] using hsub) h1 h2
  have he : angularCos |t - 1/2| = angularSin t := by
    unfold angularCos angularSin
    by_cases ht : 1/2 ≤ t
    · rw [abs_of_nonneg (by linarith),
        show Real.pi * (t - 1/2) = -(Real.pi / 2 - Real.pi * t) by ring,
        Real.cos_neg, Real.cos_pi_div_two_sub]
    · rw [abs_of_neg (by linarith),
        show Real.pi * -(t - 1/2) = Real.pi / 2 - Real.pi * t by ring,
        Real.cos_pi_div_two_sub]
  rwa [he] at hc

/-- Cosine on `[0, 2]`, used for `x + y`. -/
def cxy256 (A : DInterval) : DInterval :=
  if A.hi ≤ grid then cos256 A
  else if grid ≤ A.lo then cos256 (sub (singleton (2 * grid)) A)
  else ⟨-grid, max (cp256Clamped A.lo).hi (cp256Clamped (2 * grid - A.hi)).hi⟩

theorem cxy256_sound {A : DInterval} {t : ℝ} (hA : Contains A t) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    Contains (cxy256 A) (angularCos t) := by
  have h2 : Contains (singleton (2 * grid)) (2 : ℝ) := by
    have h := contains_singleton (2 * grid)
    have he : ((2 * grid : Int) : ℝ) / (grid : ℝ) = 2 := by
      push_cast; field_simp [cast_grid_pos.ne']
    rwa [he] at h
  have hsym : angularCos (2 - t) = angularCos t := by
    unfold angularCos
    rw [show Real.pi * (2 - t) = -(Real.pi * t) + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg]
  unfold cxy256
  split_ifs with h1 h2g
  · have ht1 : t ≤ 1 := by
      have : (grid : ℝ) * t ≤ (grid : ℝ) := hA.2.trans (by exact_mod_cast h1)
      nlinarith [cast_grid_pos]
    exact cos256_sound hA ht0 ht1
  · have ht1 : 1 ≤ t := by
      have : (grid : ℝ) ≤ (grid : ℝ) * t := (by exact_mod_cast h2g : (grid : ℝ) ≤ (A.lo : ℝ)).trans hA.1
      nlinarith [cast_grid_pos]
    rw [← hsym]
    exact cos256_sound (contains_sub h2 hA) (by linarith) (by linarith)
  · have hlo : -(grid : ℝ) ≤ (grid : ℝ) * angularCos t := by
      unfold angularCos
      simpa using mul_le_mul_of_nonneg_left (Real.neg_one_le_cos _) cast_grid_pos.le
    refine ⟨by push_cast; exact hlo, ?_⟩
    change (grid : ℝ) * angularCos t ≤ ((max (cp256Clamped A.lo).hi (cp256Clamped (2 * grid - A.hi)).hi : Int) : ℝ)
    by_cases ht1 : t ≤ 1
    · have hc := (cp256_mono_sound hA.1 (by simpa using mul_le_mul_of_nonneg_left ht1 cast_grid_pos.le) ht0 ht1).2
      exact hc.trans (by exact_mod_cast le_max_left _ _)
    · have ht' : 1 ≤ t := le_of_not_ge ht1
      have hsub := contains_sub h2 hA
      have hc := (cp256_mono_sound hsub.1 (by simpa using mul_le_mul_of_nonneg_left (show 2 - t ≤ 1 by linarith) cast_grid_pos.le) (by linarith) (by linarith)).2
      rw [hsym] at hc
      have he : (sub (singleton (2 * grid)) A).lo = 2 * grid - A.hi := rfl
      rw [he] at hc
      exact hc.trans (by exact_mod_cast le_max_right _ _)

/-- Sine on `[0, 2]`, used for `x + y`. -/
def sy256 (A : DInterval) : DInterval :=
  if A.hi ≤ grid then sin256 A
  else if grid ≤ A.lo then neg (sin256 (sub (singleton (2 * grid)) A))
  else unitI

theorem sy256_sound {A : DInterval} {t : ℝ} (hA : Contains A t) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    Contains (sy256 A) (angularSin t) := by
  have h2 : Contains (singleton (2 * grid)) (2 : ℝ) := by
    have h := contains_singleton (2 * grid)
    have he : ((2 * grid : Int) : ℝ) / (grid : ℝ) = 2 := by
      push_cast; field_simp [cast_grid_pos.ne']
    rwa [he] at h
  unfold sy256
  split_ifs with h1 h2g
  · have ht1 : t ≤ 1 := by
      have : (grid : ℝ) * t ≤ (grid : ℝ) := hA.2.trans (by exact_mod_cast h1)
      nlinarith [cast_grid_pos]
    exact sin256_sound hA ht0 ht1
  · have ht1 : 1 ≤ t := by
      have : (grid : ℝ) ≤ (grid : ℝ) * t := (by exact_mod_cast h2g : (grid : ℝ) ≤ (A.lo : ℝ)).trans hA.1
      nlinarith [cast_grid_pos]
    have hsym : -angularSin (2 - t) = angularSin t := by
      unfold angularSin
      rw [show Real.pi * (2 - t) = -(Real.pi * t) + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_neg, neg_neg]
    rw [← hsym]
    exact contains_neg (sin256_sound (contains_sub h2 hA) (by linarith) (by linarith))
  · exact contains_unitI ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩

end Sphere.Proofs.M728Work
