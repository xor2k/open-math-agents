import OMAStatements.S_mo_309912
import Mathlib

/-!
Solution with n = 9. The ten vertices of a regular simplex get integer coordinates in R^9 (an
orthogonal basis of the sum-zero hyperplane of Z^10 with all norms 10). V and W are spanned by four
integer vectors each, all vectors of V orthogonal to all vectors of W; they are rational
perturbations of the Fourier modes 1,2 and 3,4 on Z/10, so that both projections are neighborly
cyclic 4-polytopes. For every vertex and every edge a vector of the subspace is listed whose inner
product with the vertices is maximal exactly on that face; this gives strict exposure.
-/

namespace OMA.P_mo_309912

open Set OMA.S_mo_309912

theorem hull_face {n : ℕ} (v : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) (F : Set (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (hF : ∀ i ∈ F, inner ℝ u (v i) = c) (hN : ∀ i, i ∉ F → inner ℝ u (v i) < c) :
    convexHull ℝ (range v) ⊆
      {z | inner ℝ u z ≤ c ∧ (c ≤ inner ℝ u z → z ∈ convexHull ℝ (v '' F))} := by
  apply convexHull_min
  · rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ F
    · exact ⟨(hF i hi).le, fun _ => subset_convexHull ℝ _ (mem_image_of_mem v hi)⟩
    · exact ⟨(hN i hi).le, fun h => absurd h (not_le.mpr (hN i hi))⟩
  · intro x hx y hy a b ha hb hab
    have hx1 := hx.1
    have hy1 := hy.1
    have e : inner ℝ u (a • x + b • y) = a * inner ℝ u x + b * inner ℝ u y := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
    refine ⟨?_, ?_⟩
    · rw [e]
      have hc1 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      have q1 := mul_le_mul_of_nonneg_left hx1 ha
      have q2 := mul_le_mul_of_nonneg_left hy1 hb
      linarith
    · intro h
      rw [e] at h
      rcases eq_or_lt_of_le ha with ha0 | ha0
      · have hb1 : b = 1 := by linarith
        subst ha0; subst hb1
        simp only [zero_smul, one_smul, zero_add]
        apply hy.2; linarith
      rcases eq_or_lt_of_le hb with hb0 | hb0
      · have ha1 : a = 1 := by linarith
        subst hb0; subst ha1
        simp only [zero_smul, one_smul, add_zero]
        apply hx.2; linarith
      have hc1 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      have h1 : c ≤ inner ℝ u x := by
        by_contra hc
        push_neg at hc
        have q1 := mul_lt_mul_of_pos_left hc ha0
        have q2 := mul_le_mul_of_nonneg_left hy1 hb
        linarith
      have h2 : c ≤ inner ℝ u y := by
        by_contra hc
        push_neg at hc
        have q1 := mul_lt_mul_of_pos_left hc hb0
        have q2 := mul_le_mul_of_nonneg_left hx1 ha
        linarith
      exact convex_convexHull ℝ _ (hx.2 h1) (hy.2 h2) ha hb hab

theorem hull_eq {n : ℕ} (v : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) (F : Set (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (hF : ∀ i ∈ F, inner ℝ u (v i) = c) :
    convexHull ℝ (v '' F) ⊆ {z | inner ℝ u z = c} := by
  apply convexHull_min
  · rintro _ ⟨i, hi, rfl⟩
    exact hF i hi
  · intro x hx y hy a b _ _ hab
    have hx' : inner ℝ u x = c := hx
    have hy' : inner ℝ u y = c := hy
    show inner ℝ u (a • x + b • y) = c
    rw [inner_add_right, inner_smul_right, inner_smul_right, hx', hy', ← add_mul, hab, one_mul]

theorem exposed_of {n : ℕ} (v : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (F : Set (Fin (n + 1))) (hne : F.Nonempty)
    (u : EuclideanSpace ℝ (Fin n)) (hu : u ∈ V) (c : ℝ)
    (hF : ∀ i ∈ F, inner ℝ u (v i) = c) (hN : ∀ i, i ∉ F → inner ℝ u (v i) < c) :
    ExposedIn v V.starProjection F := by
  have hπ : ∀ x, inner ℝ u (V.starProjection x) = inner ℝ u x := by
    intro x
    rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hu]
  have hle := hull_face v F u c hF hN
  have heq := hull_eq v F u c hF
  have hsub : convexHull ℝ (v '' F) ⊆ convexHull ℝ (range v) :=
    convexHull_mono (image_subset_range v F)
  refine ⟨?_, ?_⟩
  · intro _
    refine ⟨innerSL ℝ u, ?_⟩
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z, hsub hz, rfl⟩, ?_⟩
      rintro y ⟨w, hw, rfl⟩
      rw [innerSL_apply_apply, innerSL_apply_apply, hπ, hπ, heq hz]
      exact (hle hw).1
    · rintro ⟨⟨z, hz, rfl⟩, hmax⟩
      obtain ⟨i0, hi0⟩ := hne
      have h := hmax (V.starProjection (v i0)) ⟨v i0, subset_convexHull ℝ _ (mem_range_self i0), rfl⟩
      rw [innerSL_apply_apply, innerSL_apply_apply, hπ, hπ, hF i0 hi0] at h
      exact ⟨z, (hle hz).2 h, rfl⟩
  · ext z
    constructor
    · rintro ⟨hz, z', hz', hE⟩
      apply (hle hz).2
      have h1 : inner ℝ u z' = c := heq hz'
      rw [← hπ z, ← hE, hπ, h1]
    · intro hz
      exact ⟨hsub hz, z, hz, rfl⟩

/-- integer vector as a point of R^9 -/
noncomputable def vec (f : Fin 9 → ℤ) : EuclideanSpace ℝ (Fin 9) :=
  WithLp.toLp 2 (fun l => (f l : ℝ))

theorem inner_vec (f g : Fin 9 → ℤ) :
    inner ℝ (vec f) (vec g) = ((∑ l, f l * g l : ℤ) : ℝ) := by
  simp only [vec, PiLp.inner_apply]
  push_cast
  apply Finset.sum_congr rfl
  intro l _
  simp [mul_comm]

noncomputable def sub (B : Fin 4 → Fin 9 → ℤ) : Submodule ℝ (EuclideanSpace ℝ (Fin 9)) :=
  Submodule.span ℝ (range fun k => vec (B k))

def val (X : Fin 10 → Fin 9 → ℤ) (B : Fin 4 → Fin 9 → ℤ) (C : Fin 10 → Fin 10 → Fin 4 → ℤ)
    (i j m : Fin 10) : ℤ :=
  ∑ k, C i j k * ∑ l, B k l * X m l

def Good (X : Fin 10 → Fin 9 → ℤ) (B : Fin 4 → Fin 9 → ℤ) (C : Fin 10 → Fin 10 → Fin 4 → ℤ) :
    Prop :=
  ∀ i j m, val X B C i j j = val X B C i j i ∧
    (m = i ∨ m = j ∨ val X B C i j m < val X B C i j i)

theorem exposed_pair (X : Fin 10 → Fin 9 → ℤ) (B : Fin 4 → Fin 9 → ℤ)
    (C : Fin 10 → Fin 10 → Fin 4 → ℤ) (h : Good X B C) (i j : Fin 10) :
    ExposedIn (fun m => vec (X m)) (sub B).starProjection {i, j} := by
  have key : ∀ m, inner ℝ (∑ k, (C i j k : ℝ) • vec (B k)) (vec (X m)) =
      ((val X B C i j m : ℤ) : ℝ) := by
    intro m
    rw [sum_inner]
    simp only [val, real_inner_smul_left, inner_vec]
    push_cast
    rfl
  apply exposed_of _ _ _ ⟨i, by simp⟩ (∑ k, (C i j k : ℝ) • vec (B k))
    (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self k)))
    ((val X B C i j i : ℤ) : ℝ)
  · rintro m (rfl | rfl)
    · exact key _
    · rw [key, (h i m m).1]
  · intro m hm
    rw [key]
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hm
    rcases (h i j m).2 with h1 | h1 | h1
    · exact absurd h1 hm.1
    · exact absurd h1 hm.2
    · exact_mod_cast h1

theorem rank_two (B : Fin 4 → Fin 9 → ℤ) (p q : Fin 9) (h0 : B 0 q = 0) (h1 : B 0 p ≠ 0)
    (h2 : B 1 q ≠ 0) : 2 ≤ Module.finrank ℝ (sub B) := by
  have hli : LinearIndependent ℝ ![vec (B 0), vec (B 1)] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hq := congrArg (fun x : EuclideanSpace ℝ (Fin 9) => x q) hst
    have hp := congrArg (fun x : EuclideanSpace ℝ (Fin 9) => x p) hst
    simp only [vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hq hp
    rw [h0] at hq
    have h2' : (B 1 q : ℝ) ≠ 0 := by exact_mod_cast h2
    have h1' : (B 0 p : ℝ) ≠ 0 := by exact_mod_cast h1
    have ht : t = 0 := by
      have : t * (B 1 q : ℝ) = 0 := by simpa using hq
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h h2'
    subst ht
    have hs : s * (B 0 p : ℝ) = 0 := by simpa using hp
    rcases mul_eq_zero.mp hs with h | h
    · exact ⟨h, rfl⟩
    · exact absurd h h1'
  have hc : Module.finrank ℝ (Submodule.span ℝ (range ![vec (B 0), vec (B 1)])) = 2 := by
    simpa using finrank_span_eq_card hli
  have hsub : Submodule.span ℝ (range ![vec (B 0), vec (B 1)]) ≤ sub B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    fin_cases a
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
  calc 2 = _ := hc.symm
    _ ≤ _ := Submodule.finrank_mono hsub

def tab2 (t : List (List ℤ)) (r c : ℕ) : ℤ := (t.getD r []).getD c 0

def X : Fin 10 → Fin 9 → ℤ := fun m l => tab2
  [[0, 0, 2, 0, 1, 0, 0, 2, 0],
    [1, 1, -1, 1, -1, 1, 1, 1, 1],
    [-1, 2, 0, 0, 1, -1, 0, -1, 1],
    [-1, -2, -1, 1, 1, 0, 0, 0, 1],
    [1, -1, 1, -1, -1, -1, 1, -1, 1],
    [0, 0, 0, -1, 1, 2, 1, -1, -1],
    [-1, 0, -1, -2, -1, 0, -1, 1, 0],
    [-1, 0, 0, 1, -1, -1, 1, 0, -2],
    [2, 0, -1, 0, 1, -1, -1, 0, -1],
    [0, 0, 1, 1, -1, 1, -2, -1, 0]] m.val l.val

def BV : Fin 4 → Fin 9 → ℤ := fun k l => tab2
  [[5, 0, 0, 10, 0, -7, -11, 0, -8],
    [0, 5, 0, 4, 0, 0, -1, 4, 1],
    [0, 0, 5, -5, 0, 8, 5, 2, 6],
    [0, 0, 0, 7, 5, -3, 1, -3, 11]] k.val l.val

def BW : Fin 4 → Fin 9 → ℤ := fun k l => tab2
  [[-134, -20, 121, 25, -71, -60, 0, 0, 0],
    [11, 1, -5, 0, -1, 0, 5, 0, 0],
    [7, -20, -18, 0, 18, 5, 0, 25, 0],
    [26, -5, -14, 0, -61, -10, 0, 0, 25]] k.val l.val

def CV : Fin 10 → Fin 10 → Fin 4 → ℤ := fun i j k => tab2
  [[37847, 30558, 71286, -5367],
    [3590, 18917, 13187, -1726],
    [1272, 547, 1737, 1715],
    [486, -126, 902, 669],
    [16751, -14338, 42294, 15793],
    [3872, -605, 11545, -3391],
    [8459, 23414, 17270, -26510],
    [7804, 31265, 5427, -18047],
    [77, 280, 20, -76],
    [16771, -1068, 23636, -235],
    [3590, 18917, 13187, -1726],
    [-18331, 86034, 3117, 1398],
    [-22721, 49736, -19335, 8714],
    [2541, -459, 11725, 9819],
    [-734, -10, 3225, 2332],
    [-6569, 4961, 2314, 313],
    [-3976, 7225, -2443, -2635],
    [-193, 1434, -460, -348],
    [7139, 41208, -5497, -648],
    [23, 50, 10, 16],
    [1272, 547, 1737, 1715],
    [-22721, 49736, -19335, 8714],
    [-39792, 46958, -50981, 26591],
    [-16612, -2319, -27821, 22008],
    [-8649, 536, 323, 5579],
    [-29418, 4877, -17479, 4063],
    [-43173, 16692, -45104, -2048],
    [-26316, 27749, -47601, -267],
    [2199, 13224, -8311, 6385],
    [15483, 13873, 10274, 18664],
    [486, -126, 902, 669],
    [2541, -459, 11725, 9819],
    [-16612, -2319, -27821, 22008],
    [-11796, -44639, -25448, 40051],
    [165, -3896, 200, 1874],
    [-2905, -754, -2805, 310],
    [-29792, -13695, -38500, 1507],
    [-24623, -24932, -47899, 3188],
    [1815, -8792, -5213, 4855],
    [24811, -15478, 24751, 25494],
    [16751, -14338, 42294, 15793],
    [-734, -10, 3225, 2332],
    [-8649, 536, 323, 5579],
    [165, -3896, 200, 1874],
    [10787, -79972, 26856, 19258],
    [3781, -38632, 19678, -760],
    [-1869, -2498, -2883, -160],
    [-8799, -35856, -23486, -3322],
    [6015, -26840, -673, -657],
    [9727, -14180, 11990, 2664],
    [3872, -605, 11545, -3391],
    [-6569, 4961, 2314, 313],
    [-29418, 4877, -17479, 4063],
    [-2905, -754, -2805, 310],
    [3781, -38632, 19678, -760],
    [-8204, -35061, 20823, -19401],
    [-15384, -1312, -3448, -19251],
    [292, -8097, -1949, -2157],
    [12997, -33240, 8260, -12681],
    [6361, -7495, 7951, -4394],
    [8459, 23414, 17270, -26510],
    [-3976, 7225, -2443, -2635],
    [-43173, 16692, -45104, -2048],
    [-29792, -13695, -38500, 1507],
    [-1869, -2498, -2883, -160],
    [-15384, -1312, -3448, -19251],
    [-37167, 19552, -36371, -38178],
    [-21774, 15365, -34459, -20652],
    [3446, -4032, 2939, -4410],
    [16472, -4604, 18323, -22150],
    [7804, 31265, 5427, -18047],
    [-193, 1434, -460, -348],
    [-26316, 27749, -47601, -267],
    [-24623, -24932, -47899, 3188],
    [-8799, -35856, -23486, -3322],
    [292, -8097, -1949, -2157],
    [-21774, 15365, -34459, -20652],
    [-25119, 20554, -64047, -24786],
    [-1153, 2585, -27975, -7284],
    [664, 432, 615, -974],
    [77, 280, 20, -76],
    [7139, 41208, -5497, -648],
    [2199, 13224, -8311, 6385],
    [1815, -8792, -5213, 4855],
    [6015, -26840, -673, -657],
    [12997, -33240, 8260, -12681],
    [3446, -4032, 2939, -4410],
    [-1153, 2585, -27975, -7284],
    [28325, -17096, -10790, -2304],
    [32222, -18369, 19271, 1440],
    [16771, -1068, 23636, -235],
    [23, 50, 10, 16],
    [15483, 13873, 10274, 18664],
    [24811, -15478, 24751, 25494],
    [9727, -14180, 11990, 2664],
    [6361, -7495, 7951, -4394],
    [16472, -4604, 18323, -22150],
    [664, 432, 615, -974],
    [32222, -18369, 19271, 1440],
    [63450, -26888, 65555, 2738]] (10 * i.val + j.val) k.val

def CW : Fin 10 → Fin 10 → Fin 4 → ℤ := fun i j k => tab2
  [[40174, 363425, 107718, -65420],
    [57264, 952725, 192134, -30162],
    [3941, -418325, -30859, -75668],
    [33782, 111675, 215377, -52001],
    [55698, 713175, 189698, 4996],
    [42316, 904400, 65281, -276673],
    [2682, -43050, 7161, 3701],
    [153638, 1647150, 173363, -207349],
    [11047, 237110, 33900, -21777],
    [11847, -523050, 11757, -2926],
    [57264, 952725, 192134, -30162],
    [-19297, 1267725, 81958, 239521],
    [-75201, 74625, -422296, 31313],
    [72124, 840150, 512519, 117508],
    [14893, 515275, -14077, 76326],
    [-14802, 392550, -173377, -24754],
    [-877, -14130, 1725, 3687],
    [57654, 1127925, 128134, -61252],
    [-37547, 655225, 92098, 60441],
    [-134273, -1092900, -385318, 208019],
    [3941, -418325, -30859, -75668],
    [-75201, 74625, -422296, 31313],
    [-104698, -1153325, -777158, -192726],
    [-67516, -1789800, -15671, -55647],
    [-879, 207170, -100745, -13196],
    [-52442, -182125, -357452, -205264],
    [-2659, -53545, -1238, -315],
    [66937, 899100, -282768, -178091],
    [-11001, -56325, -37391, 6178],
    [-81174, -1308450, -476129, 22237],
    [33782, 111675, 215377, -52001],
    [72124, 840150, 512519, 117508],
    [-67516, -1789800, -15671, -55647],
    [2679, -1585125, 765969, 91853],
    [100139, 643525, 407769, 136118],
    [-25577, -436025, 21223, -20079],
    [-55033, -1982775, 368437, 210269],
    [48973, 63875, 164178, 64811],
    [-39796, -264550, 340649, -3032],
    [-1611, -74505, 438, -1015],
    [55698, 713175, 189698, 4996],
    [14893, 515275, -14077, 76326],
    [-879, 207170, -100745, -13196],
    [100139, 643525, 407769, 136118],
    [151343, 2518225, -110267, 127006],
    [6457, 361765, -61333, -33026],
    [12893, -78060, 52431, 56395],
    [28821, 384935, -6961, -9494],
    [7115, 231900, -11679, -18797],
    [-3629, -371125, -258679, 177842],
    [42316, 904400, 65281, -276673],
    [-14802, 392550, -173377, -24754],
    [-52442, -182125, -357452, -205264],
    [-25577, -436025, 21223, -20079],
    [6457, 361765, -61333, -33026],
    [-97479, 380625, -374219, -383903],
    [-30360, -447020, -12661, 9817],
    [101359, 2690175, -169426, -323437],
    [-65317, 465250, -86297, -169824],
    [-20432, -239500, -29077, 11151],
    [2682, -43050, 7161, 3701],
    [-877, -14130, 1725, 3687],
    [-2659, -53545, -1238, -315],
    [-55033, -1982775, 368437, 210269],
    [12893, -78060, 52431, 56395],
    [-30360, -447020, -12661, 9817],
    [-30045, -832270, 56419, 98637],
    [2257, -14120, 5810, 4228],
    [-18833, -226965, -2691, 18050],
    [-102452, -2480225, -82292, 284076],
    [153638, 1647150, 173363, -207349],
    [57654, 1127925, 128134, -61252],
    [66937, 899100, -282768, -178091],
    [48973, 63875, 164178, 64811],
    [28821, 384935, -6961, -9494],
    [101359, 2690175, -169426, -323437],
    [2257, -14120, 5810, 4228],
    [277097, 3307350, 73212, -254911],
    [110519, 2637975, 87284, -224892],
    [69111, -574625, -49674, 64967],
    [11047, 237110, 33900, -21777],
    [-37547, 655225, 92098, 60441],
    [-11001, -56325, -37391, 6178],
    [-39796, -264550, 340649, -3032],
    [7115, 231900, -11679, -18797],
    [-65317, 465250, -86297, -169824],
    [-18833, -226965, -2691, 18050],
    [110519, 2637975, 87284, -224892],
    [-19458, 195865, 13348, -20073],
    [-162439, -1535250, -300254, 136577],
    [11847, -523050, 11757, -2926],
    [-134273, -1092900, -385318, 208019],
    [-81174, -1308450, -476129, 22237],
    [-1611, -74505, 438, -1015],
    [-3629, -371125, -258679, 177842],
    [-20432, -239500, -29077, 11151],
    [-102452, -2480225, -82292, 284076],
    [69111, -574625, -49674, 64967],
    [-162439, -1535250, -300254, 136577],
    [-32600, -674115, -109384, 61488]] (10 * i.val + j.val) k.val

theorem goodV : Good X BV CV := by
  unfold Good
  decide +kernel

theorem goodW : Good X BW CW := by
  unfold Good
  decide +kernel

theorem distX : ∀ i j : Fin 10, i ≠ j → ∑ l, (X i l - X j l) ^ 2 = 20 := by
  decide +kernel

theorem orthVW : ∀ k k' : Fin 4, ∑ l, BV k l * BW k' l = 0 := by
  decide +kernel

end OMA.P_mo_309912

open OMA.P_mo_309912 in
theorem OMA.solution : type_of% @OMA.S_mo_309912.main := by
  refine ⟨9, by norm_num, fun m => vec (X m), Real.sqrt 20, by positivity, ?_, sub BV, sub BW,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [EuclideanSpace.dist_eq]
    congr 1
    have h := distX i j hij
    have h' : ((∑ l, (X i l - X j l) ^ 2 : ℤ) : ℝ) = 20 := by rw [h]; norm_num
    rw [← h']
    push_cast
    apply Finset.sum_congr rfl
    intro l _
    simp [vec, Real.dist_eq, sq_abs]
  · apply Submodule.isOrtho_span.mpr
    rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩
    rw [inner_vec, orthVW k k']
    norm_num
  · exact rank_two BV 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact rank_two BW 3 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro i
    have h := exposed_pair X BV CV goodV i i
    rwa [Set.pair_eq_singleton] at h
  · intro i
    have h := exposed_pair X BW CW goodW i i
    rwa [Set.pair_eq_singleton] at h
  · intro i j _
    exact ⟨fun _ => exposed_pair X BW CW goodW i j, fun _ => exposed_pair X BV CV goodV i j⟩
