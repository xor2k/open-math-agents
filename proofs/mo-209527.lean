import OMAStatements.S_mo_209527

namespace OMA.Sol_mo_209527

open scoped RealInnerProductSpace
open Filter Matrix OMA.S_mo_209527

private lemma weight_one {d : ℝ} (hd : weightTable 1 d) : d = 1 / 2 := by
  rcases hd with ⟨n, k, hk, hkn, hn, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
    ⟨h, _⟩ | ⟨h, _⟩
  · have hn' : n = 1 := by omega
    have hk' : k = 1 := by omega
    subst n
    subst k
    rcases h with h | ⟨h, _⟩ | ⟨h, _⟩
    · norm_num at h ⊢
      exact h
    · omega
    · omega
  all_goals omega

private lemma weight_le {r : ℕ} {d : ℝ} (hd : weightTable r d) : d ≤ 8 * (r : ℝ) := by
  rcases hd with ⟨n, k, hk, hkn, hnr, h⟩ | ⟨hr, h⟩ | ⟨hr, h⟩ | ⟨hr, h⟩ |
    ⟨hr, h⟩ | ⟨hr, h⟩
  · have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hnr' : (n : ℝ) ≤ r := by exact_mod_cast hnr
    rcases h with rfl | ⟨_, rfl | rfl | rfl⟩ | ⟨_, rfl⟩
    · have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hprod := mul_le_mul_of_nonneg_left
        (show (n : ℝ) + 1 - k ≤ (n : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) k])
        (Nat.cast_nonneg (α := ℝ) k)
      exact ((div_le_iff₀ hpos).2 hprod).trans (by linarith)
    all_goals linarith [Nat.cast_nonneg (α := ℝ) r]
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
    rcases h with rfl | rfl <;> linarith
  · have hr' : (4 : ℝ) ≤ r := by exact_mod_cast hr
    rcases h with rfl | rfl | rfl | rfl <;> linarith
  · have hr' : (6 : ℝ) ≤ r := by exact_mod_cast hr
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  · have hr' : (7 : ℝ) ≤ r := by exact_mod_cast hr
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  · have hr' : (8 : ℝ) ≤ r := by exact_mod_cast hr
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

private lemma weight_bound {E : Type*} [NormedAddCommGroup E] {r : ℕ}
    (b : Fin r → E) (hb : ∀ i, weightTable r (‖b i‖ ^ 2)) :
    weightConstant b ≤ bound r := by
  by_cases hr : r = 1
  · subst r
    change Real.sqrt ((∑ i, ‖b i‖ ^ 2) / 2) ≤ 1 / 2
    rw [Fin.sum_univ_one, weight_one (hb 0)]
    rw [show (1 : ℝ) / 2 / 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · have hsum : ∑ i : Fin r, ‖b i‖ ^ 2 ≤ (r : ℝ) * (8 * (r : ℝ)) :=
      (Finset.sum_le_sum fun i _ => weight_le (hb i)).trans_eq (by simp)
    simp only [weightConstant, bound, if_neg hr]
    calc
      _ ≤ Real.sqrt ((2 * (r : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := Real.sqrt_sq (by positivity)

private lemma minimize {B : Type*} [MetricSpace B] [CompleteSpace B]
    (F : Set B) (hne : F.Nonempty) (hclosed : IsClosed F)
    (hmid : ∀ x ∈ F, ∀ y ∈ F, ∃ z ∈ F, mid x y z)
    (φ : B → ℝ) (hφ : ∀ q, 0 ≤ φ q)
    (hlip : ∀ x y, φ x ≤ φ y + dist x y)
    (hcn : ∀ x y z, mid x y z → φ z ^ 2 ≤ (φ x ^ 2 + φ y ^ 2) / 2 - dist x y ^ 2 / 4) :
    ∃ p ∈ F, (∀ q ∈ F, φ p ≤ φ q) ∧ (∀ q ∈ F, φ q ≤ φ p → q = p) := by
  let ψ : B → ℝ := fun q => φ q ^ 2
  let R := sInf (ψ '' F)
  have hR : ∀ q ∈ F, R ≤ ψ q := by
    intro q hq
    exact csInf_le ⟨0, by rintro _ ⟨v, _, rfl⟩; exact sq_nonneg _⟩ ⟨q, hq, rfl⟩
  have happ : ∀ n : ℕ, ∃ q ∈ F, ψ q < R + 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨_, ⟨q, hq, rfl⟩, h⟩ :=
      exists_lt_of_csInf_lt (hne.image ψ)
        (lt_add_of_pos_right R (show 0 < 1 / ((n : ℝ) + 1) by positivity))
    exact ⟨q, hq, h⟩
  choose q hq hq' using happ
  have hdist : ∀ x ∈ F, ∀ y ∈ F, dist x y ^ 2 ≤ 2 * (ψ x - R) + 2 * (ψ y - R) := by
    intro x hx y hy
    obtain ⟨z, hz, hm⟩ := hmid x hx y hy
    have hc : ψ z ≤ (ψ x + ψ y) / 2 - dist x y ^ 2 / 4 := hcn x y z hm
    linarith [hR z hz]
  have hcauchy : CauchySeq q := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε ^ 2 / 4 by positivity)
    refine ⟨N, fun n hn m hm => ?_⟩
    have hmono : ∀ k : ℕ, N ≤ k → 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      intro k hk
      gcongr
    have hlt : dist (q n) (q m) ^ 2 < ε ^ 2 := by
      linarith [hdist (q n) (hq n) (q m) (hq m), hq' n, hq' m, hmono n hn, hmono m hm]
    by_contra! h
    exact hlt.not_ge (by gcongr)
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hpF := hclosed.mem_of_tendsto hp (Filter.Eventually.of_forall hq)
  have hl : LipschitzWith 1 φ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
    constructor
    · linarith [hlip y x, dist_comm x y]
    · linarith [hlip x y]
  have hlim : Filter.Tendsto (ψ ∘ q) Filter.atTop (nhds (ψ p)) :=
    (hl.continuous.pow 2).continuousAt.tendsto.comp hp
  have hlim' : Filter.Tendsto (fun n : ℕ => R + 1 / ((n : ℝ) + 1))
      Filter.atTop (nhds R) := by
    simpa using tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat (a := R)
  have hpR : ψ p = R :=
    le_antisymm (le_of_tendsto_of_tendsto hlim hlim' (Filter.Eventually.of_forall fun n => (hq' n).le))
      (hR p hpF)
  refine ⟨p, hpF, fun v hv => le_of_sq_le_sq (hpR.trans_le (hR v hv)) (hφ v), ?_⟩
  intro v hv hle
  have hvR : ψ v ≤ R := by
    rw [← hpR]
    exact (sq_le_sq₀ (hφ v) (hφ p)).2 hle
  have hz : dist p v ^ 2 ≤ 0 := by linarith [hdist p hpF v hv, hpR, hvR]
  rw [dist_comm] at hz
  exact dist_eq_zero.mp (le_antisymm (le_of_sq_le_sq (by simpa using hz) (le_refl (0 : ℝ))) dist_nonneg)

section Geometry

variable {G B E : Type*} [Group G] [MetricSpace B] [MulAction G B]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℕ} (A : Geometry G B E r)

include A in
private lemma closest_fixed [TopologicalSpace G] [CompleteSpace B] [ContinuousSMul G B]
    (hi : ∀ g : G, Isometry (fun p : B => g • p))
    {x : G} (hx : compactElement x) (p : B) :
    ∃ q : B, x • q = q ∧ ∀ z : B, x • z = z → dist q p ≤ dist z p := by
  obtain ⟨H, hH, hxH⟩ := hx
  let S : Set B := (fun g : G => g • p) '' (H : Set G)
  have hne : S.Nonempty := ⟨p, 1, H.one_mem, one_smul G p⟩
  have hcomp : IsCompact S := hH.image (continuous_id.smul continuous_const)
  let φ : B → ℝ := fun q => sSup ((fun s => dist q s) '' S)
  have hmax : ∀ q, ∃ s ∈ S, φ q = dist q s ∧ ∀ t ∈ S, dist q t ≤ φ q := by
    intro q
    obtain ⟨s, hs, hsmax⟩ := hcomp.exists_isMaxOn hne
      (continuous_const.dist continuous_id : Continuous (fun t : B => dist q t)).continuousOn
    have hupper : ∀ d ∈ (fun t => dist q t) '' S, d ≤ dist q s := by
      rintro _ ⟨t, ht, rfl⟩
      exact hsmax ht
    have hle : ∀ t ∈ S, dist q t ≤ φ q :=
      fun t ht => le_csSup ⟨dist q s, hupper⟩ ⟨t, ht, rfl⟩
    exact ⟨s, hs, le_antisymm (csSup_le (hne.image _) hupper) (hle s hs), hle⟩
  have hφ : ∀ q, 0 ≤ φ q := by
    intro q
    obtain ⟨s, _, hs, _⟩ := hmax q
    rw [hs]
    exact dist_nonneg
  have hlip : ∀ q z, φ q ≤ φ z + dist q z := by
    intro q z
    obtain ⟨s, hs, hq, _⟩ := hmax q
    obtain ⟨_, _, _, hz⟩ := hmax z
    rw [hq]
    linarith [dist_triangle q z s, hz s hs]
  have hcn : ∀ a b z, mid a b z → φ z ^ 2 ≤ (φ a ^ 2 + φ b ^ 2) / 2 - dist a b ^ 2 / 4 := by
    intro a b z hm
    obtain ⟨s, hs, he, _⟩ := hmax z
    obtain ⟨_, _, _, ha⟩ := hmax a
    obtain ⟨_, _, _, hb⟩ := hmax b
    have has := (sq_le_sq₀ dist_nonneg (hφ a)).2 (ha s hs)
    have hbs := (sq_le_sq₀ dist_nonneg (hφ b)).2 (hb s hs)
    rw [he]
    linarith [A.cn a b z hm s]
  obtain ⟨c, _, _, huniq⟩ := minimize Set.univ ⟨p, Set.mem_univ _⟩ isClosed_univ
    (fun a _ b _ => by
      obtain ⟨z, hz⟩ := A.midpoint a b
      exact ⟨z, Set.mem_univ _, hz⟩) φ hφ hlip hcn
  have hc : x • c = c := by
    apply huniq (x • c) (Set.mem_univ _)
    obtain ⟨_, ⟨g, hg, rfl⟩, he, _⟩ := hmax (x • c)
    obtain ⟨_, _, _, hle⟩ := hmax c
    have hx' : x ∈ H := by simpa using hxH 1
    rw [he, ← (hi x⁻¹).dist_eq, inv_smul_smul, smul_smul]
    exact hle _ ⟨x⁻¹ * g, H.mul_mem (H.inv_mem hx') hg, rfl⟩
  let F : Set B := {q | x • q = q}
  have hF : IsClosed F := isClosed_eq (hi x).continuous continuous_id
  have hmF : ∀ a ∈ F, ∀ b ∈ F, ∃ z ∈ F, mid a b z := by
    intro a ha b hb
    change x • a = a at ha
    change x • b = b at hb
    obtain ⟨z, hz⟩ := A.midpoint a b
    refine ⟨z, ?_, hz⟩
    have hm : mid a b (x • z) := by
      constructor
      · simpa only [ha] using ((hi x).dist_eq a z).trans hz.1
      · simpa only [hb] using ((hi x).dist_eq b z).trans hz.2
    have hd := A.cn a b (x • z) hm z
    rw [hz.1, hz.2] at hd
    change x • z = z
    apply dist_eq_zero.mp
    nlinarith [dist_nonneg (x := x • z) (y := z)]
  obtain ⟨q, hq, hmin, _⟩ := minimize F ⟨c, hc⟩ hF hmF (fun z => dist z p)
    (fun _ => dist_nonneg) (fun a b => by linarith [dist_triangle a b p])
    (fun a b z hm => A.cn a b z hm p)
  exact ⟨q, hq, hmin⟩

private lemma root_sq (i : Fin r) : 2 ≤ ‖A.a i‖ ^ 2 := by
  have h := A.len i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h <;> linarith

private lemma orbit_difference (j : Fin r) {y : E} (hy : y ∈ A.orbit j) :
    ∃ M : Fin r → ℕ, A.b j - y = ∑ i, (M i : ℝ) • A.a i := by
  classical
  let S : Set E := {z ∈ A.orbit j | ∃ M : Fin r → ℕ, z - y = ∑ i, (M i : ℝ) • A.a i}
  have hne : S.Nonempty := ⟨y, hy, 0, by simp⟩
  have hfin : S.Finite := (A.finiteOrbit j).subset fun _ h => h.1
  let ρ := ∑ i, A.b i
  obtain ⟨z, hz, hmax⟩ := S.exists_max_image (fun z => ⟪ρ, z⟫) hfin hne
  obtain ⟨hzorb, M, hM⟩ := hz
  have hdom : ∀ i, 0 ≤ ⟪z, A.a i⟫ := by
    intro i
    by_contra! hneg
    obtain ⟨k, hk, hko⟩ := A.reflection j z hzorb i
    have ha : 0 < ‖A.a i‖ ^ 2 / 2 := by linarith [root_sq A i]
    have hk' : (k : ℝ) < 0 := by
      by_contra! h
      rw [hk] at hneg
      exact hneg.not_ge (mul_nonneg h ha.le)
    have hki : k < 0 := by exact_mod_cast hk'
    let m : ℕ := (-k).toNat
    have hm : (m : ℝ) = -(k : ℝ) := by
      have hh : (m : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      exact_mod_cast hh
    let z' := z + (m : ℝ) • A.a i
    have hz' : z' ∈ S := by
      refine ⟨?_, fun l => M l + if l = i then m else 0, ?_⟩
      · simpa only [z', hm, neg_smul, sub_eq_add_neg] using hko
      · calc
          z' - y = (z - y) + (m : ℝ) • A.a i := by dsimp [z']; abel
          _ = _ := by
            rw [hM]
            simp [Nat.cast_add, Nat.cast_ite, add_smul, Finset.sum_add_distrib, ite_smul]
    have hρ : ⟪ρ, A.a i⟫ = ‖A.a i‖ ^ 2 / 2 := by
      simp [ρ, sum_inner, A.dual]
    have hinc : ⟪ρ, z⟫ < ⟪ρ, z'⟫ := by
      rw [show z' = z + (m : ℝ) • A.a i by rfl, inner_add_right, real_inner_smul_right, hρ]
      linarith [mul_pos (by linarith : 0 < (m : ℝ)) ha]
    exact hinc.not_ge (hmax z' hz')
  exact ⟨M, A.dominant j z hzorb hdom ▸ hM⟩

private lemma angular (w : E ≃ₗᵢ[ℝ] E) (hw : ∀ i, w (A.b i) ∈ A.orbit i)
    (c : Fin r → ℝ) (hc : ∀ i, 0 ≤ c i)
    (v : E) (hv : v = ∑ i, c i • A.b i)
    (hp : ∀ i, w (A.b i) = A.b i → ⟪v, A.b i⟫ ≤ 0) :
    ‖v‖ ≤ weightConstant A.b * ‖v - w v‖ := by
  classical
  let J := Finset.univ.filter (fun i => w (A.b i) ≠ A.b i)
  let I := Finset.univ.filter (fun i => w (A.b i) = A.b i)
  let vJ : E := ∑ i ∈ J, c i • A.b i
  let vI : E := ∑ i ∈ I, c i • A.b i
  have hsplit : v = vI + vJ := by
    rw [hv]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i => w (A.b i) = A.b i) (fun i => c i • A.b i)).symm
  have hI : ⟪v, vI⟫ ≤ 0 := by
    simp only [vI, inner_sum, real_inner_smul_right]
    exact Finset.sum_nonpos fun i hi =>
      mul_nonpos_of_nonneg_of_nonpos (hc i) (hp i (Finset.mem_filter.mp hi).2)
  have hvJ : ‖v‖ ≤ ‖vJ‖ := by
    have hh : ‖v‖ ^ 2 ≤ ‖v‖ * ‖vJ‖ := by
      calc
        ‖v‖ ^ 2 = ⟪v, v⟫ := (real_inner_self_eq_norm_sq v).symm
        _ = ⟪v, vI⟫ + ⟪v, vJ⟫ := by rw [← inner_add_right, ← hsplit]
        _ ≤ _ := by linarith [real_inner_le_norm v vJ]
    by_contra! h
    have hh' := mul_lt_mul_of_pos_left h (lt_of_le_of_lt (norm_nonneg vJ) h)
    linarith
  have hJ_sq : ‖vJ‖ ^ 2 ≤ (∑ i ∈ J, c i ^ 2) * (∑ i ∈ J, ‖A.b i‖ ^ 2) := by
    have h : ‖vJ‖ ≤ ∑ i ∈ J, c i * ‖A.b i‖ := by
      calc
        ‖vJ‖ ≤ ∑ i ∈ J, ‖c i • A.b i‖ := norm_sum_le _ _
        _ = _ := by simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc _)]
    exact ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h)).2 h).trans
      (Finset.sum_mul_sq_le_sq_mul_sq J c (fun i => ‖A.b i‖))
  choose M hM using fun j => orbit_difference A j (hw j)
  let D : Fin r → Fin r → ℝ := fun i j => ⟪A.b i, A.b j - w (A.b j)⟫
  have hD : ∀ i j, D i j = (M j i : ℝ) * (‖A.a i‖ ^ 2 / 2) := by
    intro i j
    simp only [D, hM j, inner_sum, real_inner_smul_right, A.dual, mul_ite, mul_zero]
    simp
  have hD_nonneg : ∀ i j, 0 ≤ D i j := by
    intro i j
    rw [hD]
    positivity
  have hD_diag : ∀ i ∈ J, 1 ≤ D i i := by
    intro i hi
    have hne := (Finset.mem_filter.mp hi).2
    have hn : ‖w (A.b i)‖ = ‖A.b i‖ := w.norm_map _
    have hpos : 0 < D i i := by
      have he : ‖A.b i - w (A.b i)‖ ^ 2 = 2 * D i i := by
        dsimp [D]
        rw [norm_sub_sq_real, hn, inner_sub_right, real_inner_self_eq_norm_sq]
        ring
      have hnp : 0 < ‖A.b i - w (A.b i)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
      nlinarith
    have hn' : 1 ≤ M i i := by
      by_contra! hh
      have hz : M i i = 0 := by omega
      rw [hD, hz, Nat.cast_zero, zero_mul] at hpos
      linarith
    have hnR : (1 : ℝ) ≤ (M i i : ℝ) := by exact_mod_cast hn'
    rw [hD]
    calc
      1 = 1 * 1 := by ring
      _ ≤ _ := mul_le_mul hnR (by linarith [root_sq A i]) zero_le_one (by positivity)
  have hlinear : v - w v = ∑ j, c j • (A.b j - w (A.b j)) := by
    rw [hv, map_sum, ← Finset.sum_sub_distrib]
    simp only [map_smul, smul_sub]
  have hinner : ⟪v, v - w v⟫ = ∑ i, ∑ j, c i * c j * D i j := by
    rw [hlinear, hv, sum_inner]
    simp only [real_inner_smul_left, inner_sum, real_inner_smul_right, D, mul_assoc]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hcoeff : 2 * (∑ i ∈ J, c i ^ 2) ≤ ‖v - w v‖ ^ 2 := by
    have he : ‖v - w v‖ ^ 2 = 2 * ⟪v, v - w v⟫ := by
      rw [norm_sub_sq_real, w.norm_map, inner_sub_right, real_inner_self_eq_norm_sq]
      ring
    have hd : (∑ i ∈ J, c i ^ 2) ≤ ∑ i, ∑ j, c i * c j * D i j := by
      calc
        _ ≤ ∑ i ∈ J, c i * c i * D i i := Finset.sum_le_sum fun i hi => by
          simpa only [sq, mul_one] using
            mul_le_mul_of_nonneg_left (hD_diag i hi) (mul_nonneg (hc i) (hc i))
        _ ≤ ∑ i, c i * c i * D i i := Finset.sum_le_univ_sum_of_nonneg fun i =>
          mul_nonneg (mul_nonneg (hc i) (hc i)) (hD_nonneg i i)
        _ ≤ _ := Finset.sum_le_sum fun i _ =>
          Finset.single_le_sum (fun j _ => mul_nonneg (mul_nonneg (hc i) (hc j)) (hD_nonneg i j))
            (Finset.mem_univ i)
    rw [he, hinner]
    linarith
  have hweights : (∑ i ∈ J, ‖A.b i‖ ^ 2) ≤ 2 * weightConstant A.b ^ 2 := by
    have hh : (∑ i ∈ J, ‖A.b i‖ ^ 2) ≤ ∑ i, ‖A.b i‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    unfold weightConstant
    rw [Real.sq_sqrt (by positivity)]
    linarith
  apply hvJ.trans
  apply le_of_sq_le_sq _ (by unfold weightConstant; positivity)
  calc
    ‖vJ‖ ^ 2 ≤ (∑ i ∈ J, c i ^ 2) * (∑ i ∈ J, ‖A.b i‖ ^ 2) := hJ_sq
    _ ≤ (‖v - w v‖ ^ 2 / 2) * (2 * weightConstant A.b ^ 2) :=
      mul_le_mul (by linarith) hweights (by positivity) (by positivity)
    _ = _ := by ring

private lemma radial (f : E → B) (hf : Isometry f) (v : E) {t : ℝ} (ht : 0 ≤ t)
    (ht' : t ≤ 1) :
    dist (f 0) (f (t • v)) = t * dist (f 0) (f v) ∧
      dist (f (t • v)) (f v) = (1 - t) * dist (f 0) (f v) := by
  constructor
  · rw [hf.dist_eq, hf.dist_eq, dist_zero_left, dist_zero_left, norm_smul, Real.norm_of_nonneg ht]
  · have hs : t • v - v = (t - 1) • v := by rw [sub_smul, one_smul]
    rw [hf.dist_eq, hf.dist_eq, dist_zero_left, dist_eq_norm, hs, norm_smul,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ht')]
    ring

private lemma estimate [TopologicalSpace G] [CompleteSpace B] [ContinuousSMul G B]
    (hi : ∀ g : G, Isometry (fun p : B => g • p))
    {x : G} (hx : compactElement x) {p₁ p₂ : B} (hp : x • p₁ = p₂) :
    ∃ q : B, x • q = q ∧ dist p₁ p₂ / 2 ≤ dist q p₁ ∧
      dist q p₁ ≤ weightConstant A.b * dist p₁ p₂ := by
  obtain ⟨q, hq, hmin⟩ := closest_fixed A hi hx p₁
  have hqp : dist q p₂ = dist q p₁ := by
    simpa only [hq, hp] using (hi x).dist_eq q p₁
  refine ⟨q, hq, ?_, ?_⟩
  · linarith [dist_triangle p₁ q p₂, dist_comm p₁ q]
  obtain ⟨f, hf, hfq, c, hc, hfv⟩ := A.cover q p₁
  let v : E := ∑ i, c i • A.b i
  change f v = p₁ at hfv
  let h : E → B := fun z => x • f z
  have hh : h ∈ A.charts := A.act x f hf
  have hhq : h 0 = q := by simp [h, hfq, hq]
  have hhv : h v = p₂ := by simp [h, hfv, hp]
  obtain ⟨u, w, hu, hw, hg⟩ := A.germs f hf h hh (hfq.trans hhq.symm)
  have hfi := A.iso f hf
  have hhi := A.iso h hh
  have hv : dist q p₁ = ‖v‖ := by rw [← hfq, ← hfv, hfi.dist_eq, dist_zero_left]
  have hcompare : ‖v - w v‖ ≤ dist p₁ p₂ := by
    obtain ⟨δ, hδ, he⟩ := hg c hc
    let t := min δ 1
    have ht : 0 < t := lt_min hδ zero_lt_one
    have ht₁ : t ≤ 1 := min_le_right _ _
    obtain ⟨hft, hht⟩ := he t ht (min_le_left _ _)
    change f (t • v) = u (t • v) at hft
    change h (t • v) = u (w (t • v)) at hht
    have ⟨hf₁, hf₂⟩ := radial f hfi v ht.le ht₁
    have ⟨hh₁, hh₂⟩ := radial h hhi v ht.le ht₁
    rw [hfq, hfv] at hf₁ hf₂
    rw [hhq, hhv] at hh₁ hh₂
    have hle := A.comparison q p₁ p₂ (f (t • v)) (h (t • v)) t ht.le ht₁ hf₁ hf₂ hh₁ hh₂
    rw [hft, hht, hu.dist_eq, dist_eq_norm, map_smul, ← smul_sub, norm_smul,
      Real.norm_of_nonneg ht.le] at hle
    exact le_of_mul_le_mul_left hle ht
  have hproj : ∀ i, w (A.b i) = A.b i → ⟪v, A.b i⟫ ≤ 0 := by
    intro i hwi
    let ci : Fin r → ℝ := fun k => if k = i then 1 else 0
    have hci : ∀ k, 0 ≤ ci k := by intro k; dsimp [ci]; split_ifs <;> norm_num
    have hsum : ∑ k, ci k • A.b k = A.b i := by simp [ci, ite_smul]
    obtain ⟨δ, hδ, he⟩ := hg ci hci
    by_contra! hpos
    let t := min δ (⟪v, A.b i⟫ / (‖A.b i‖ ^ 2 + 1))
    have ht : 0 < t := lt_min hδ (div_pos hpos (by positivity))
    obtain ⟨hft, hht⟩ := he t ht (min_le_left _ _)
    rw [hsum] at hft hht
    have hfix : x • f (t • A.b i) = f (t • A.b i) := by
      change h (t • A.b i) = f (t • A.b i)
      rw [hft, hht, map_smul, hwi]
    have hn := hmin _ hfix
    rw [hv, ← hfv, hfi.dist_eq, dist_eq_norm] at hn
    have hn' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hn
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht.le, real_inner_smul_left,
      real_inner_comm v (A.b i)] at hn'
    have htle : t ≤ ⟪v, A.b i⟫ / (‖A.b i‖ ^ 2 + 1) := min_le_right _ _
    have htprod := (le_div_iff₀ (by positivity : 0 < ‖A.b i‖ ^ 2 + 1)).1 htle
    have hlt : t * ‖A.b i‖ ^ 2 < 2 * ⟪v, A.b i⟫ := by linarith
    have hpos' := mul_pos ht (sub_pos.mpr hlt)
    nlinarith
  rw [hv]
  exact (angular A w hw c hc v rfl hproj).trans
    (mul_le_mul_of_nonneg_left hcompare (Real.sqrt_nonneg _))

end Geometry

private lemma integral_unit_norm (u : ℤ_[2]ˣ) :
    ‖(algebraMap ℤ_[2] ℚ_[2]) (u : ℤ_[2])‖ = 1 := by
  change ‖((u : ℤ_[2]) : ℚ_[2])‖ = 1
  rw [← PadicInt.norm_def]
  have ha := PadicInt.norm_le_one (u : ℤ_[2])
  have hb := PadicInt.norm_le_one (↑(u⁻¹) : ℤ_[2])
  have he : ‖(u : ℤ_[2])‖ * ‖(↑(u⁻¹) : ℤ_[2])‖ = 1 := by
    rw [← norm_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, norm_one]
  have hle := mul_le_mul_of_nonneg_left hb (norm_nonneg (u : ℤ_[2]))
  linarith

private lemma padic_parity (a : ℚ_[2]ˣ) : ‖(-2 : ℚ_[2]) * (a : ℚ_[2]) ^ 2‖ ≠ 1 := by
  intro h
  have hn : ‖(-2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
    rw [norm_neg]
    simpa using (Padic.norm_p (p := 2))
  rw [norm_mul, norm_pow, hn, Padic.norm_eq_zpow_neg_valuation (Units.ne_zero a)] at h
  have he : (2 : ℝ) ^ (-1 + (-Padic.valuation (a : ℚ_[2])) * 2 : ℤ) = (2 : ℝ) ^ (0 : ℤ) := by
    rw [zpow_add₀ (by norm_num), _root_.zpow_neg_one, _root_.zpow_mul, _root_.zpow_two, zpow_zero]
    simpa only [Nat.cast_ofNat, pow_two] using h
  have hz := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective he
  omega

private lemma pgl_example :
    ∃ g x : P, (∃ k ∈ K, ∃ l ∈ K, x = k * g * l) ∧ compactElement x ∧
      ∀ y : P, y⁻¹ * x * y ∉ K := by
  let M : Matrix (Fin 2) (Fin 2) ℚ_[2] := !![0, 2; 1, 0]
  have hdet : M.det = -2 := by simp [M, Matrix.det_fin_two_of]
  let m : L := GeneralLinearGroup.mkOfDetNeZero M (by rw [hdet]; norm_num)
  refine ⟨πL m, πL m, ⟨1, K.one_mem, 1, K.one_mem, by simp⟩, ?_, ?_⟩
  · have hm : m ^ 2 ∈ Subgroup.center L := by
      apply GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr
      rw [pow_two]
      refine ⟨(2 : ℚ_[2]), ?_⟩
      change Matrix.scalar (Fin 2) (2 : ℚ_[2]) = M * M
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply]
    have hx : πL m ^ 2 = 1 := by
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).2 hm
    have ht : IsOfFinOrder (πL m) := isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hx⟩
    exact ⟨Subgroup.zpowers (πL m), ht.finite_zpowers.isCompact,
      Subgroup.zpow_mem_zpowers _⟩
  · intro y hy
    obtain ⟨Y, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center L) y
    obtain ⟨C, hC⟩ := hy
    let C' : L := GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) C
    have heq : πL (Y⁻¹ * m * Y) = πL C' := by
      simpa only [C', map_mul, map_inv, MonoidHom.comp_apply, πL] using hC.symm
    change QuotientGroup.mk' _ _ = QuotientGroup.mk' _ _ at heq
    obtain ⟨z, hz, he⟩ := (QuotientGroup.mk'_eq_mk' (Subgroup.center L)).1 heq
    rw [GeneralLinearGroup.center_eq_range_scalar] at hz
    obtain ⟨a, hz'⟩ := hz
    have hd : m.det * z.det = C'.det := by
      calc
        m.det * z.det = (Y.det⁻¹ * Y.det) * (m.det * z.det) := by simp
        _ = ((Y⁻¹ * m * Y) * z).det := by simp only [map_mul, map_inv]; ac_rfl
        _ = _ := congrArg GeneralLinearGroup.det he
    have hd' := congrArg (fun u : ℚ_[2]ˣ => ‖(u : ℚ_[2])‖) hd
    change ‖(m.det : ℚ_[2]) * (z.det : ℚ_[2])‖ = ‖(C'.det : ℚ_[2])‖ at hd'
    have hm : (m.det : ℚ_[2]) = -2 := hdet
    rw [hm, ← hz', GeneralLinearGroup.det_scalar] at hd'
    simp only [Fintype.card_fin, Units.val_pow_eq_pow_val] at hd'
    apply padic_parity a
    refine hd'.trans ?_
    dsimp [C']
    rw [GeneralLinearGroup.map_det, Units.coe_map]
    exact integral_unit_norm C.det

end OMA.Sol_mo_209527

theorem OMA.solution : type_of% @OMA.S_mo_209527.main := by
  refine ⟨?_, OMA.Sol_mo_209527.pgl_example⟩
  intro G B E _ _ _ _ _ _ _ _ r A hi
  refine ⟨OMA.Sol_mo_209527.weight_bound A.b, ?_⟩
  intro x hx p₁ p₂ hp
  exact OMA.Sol_mo_209527.estimate A hi hx hp
