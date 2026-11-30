import OMAStatements.S_mo_108189

open Finset
open OMA.S_mo_108189

namespace OMA.P_mo_108189

def flip {n : ℕ} (i : Fin n) (x : Vertex n) : Vertex n := Function.update x i (!x i)

lemma flip_apply {n : ℕ} (i j : Fin n) (x : Vertex n) :
    flip i x j = if j = i then !x i else x j := by
  unfold flip; rw [Function.update_apply]

lemma flip_flip {n : ℕ} (i : Fin n) (x : Vertex n) : flip i (flip i x) = x := by
  funext j
  rw [flip_apply, flip_apply, flip_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma flip_injective {n : ℕ} (x : Vertex n) : Function.Injective (fun i => flip i x) := by
  intro i j h
  by_contra hne
  have := congrFun h i
  simp only at this
  rw [flip_apply, flip_apply, if_pos rfl, if_neg hne] at this
  cases hx : x i <;> simp [hx] at this

lemma hamming_flip {n : ℕ} (i : Fin n) (x : Vertex n) : hamming x (flip i x) = 1 := by
  unfold hamming
  rw [Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_singleton, flip_apply]
  by_cases h : j = i
  · subst h; cases x j <;> simp
  · simp [h]

lemma hamming_one_iff {n : ℕ} (x y : Vertex n) : hamming x y = 1 ↔ ∃ i, y = flip i x := by
  constructor
  · intro h
    unfold hamming at h
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
    refine ⟨i, ?_⟩
    funext j
    rw [flip_apply]
    have hj := Finset.ext_iff.mp hi j
    simp only [mem_filter, mem_univ, true_and, mem_singleton] at hj
    by_cases h' : j = i
    · subst h'
      have : x j ≠ y j := hj.mpr rfl
      rw [if_pos rfl]
      cases hx : x j <;> cases hy : y j <;> simp_all
    · rw [if_neg h']
      by_contra hne
      exact h' (hj.mp (fun h => hne h.symm))
  · rintro ⟨i, rfl⟩; exact hamming_flip i x

lemma card_nbr {n : ℕ} (x : Vertex n) (T : Finset (Vertex n)) :
    (T.filter (fun y => hamming x y = 1)).card = (univ.filter (fun i => flip i x ∈ T)).card := by
  have : T.filter (fun y => hamming x y = 1) =
      (univ.filter (fun i => flip i x ∈ T)).image (fun i => flip i x) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_image, hamming_one_iff]
    constructor
    · rintro ⟨hp, ⟨i, rfl⟩⟩; exact ⟨i, hp, rfl⟩
    · rintro ⟨i, hp, rfl⟩; exact ⟨hp, ⟨i, rfl⟩⟩
  rw [this, card_image_of_injective _ (flip_injective x)]

lemma card_prod_filter {n : ℕ} (S T : Finset (Vertex n)) :
    ((S.product T).filter fun xy => hamming xy.1 xy.2 = 1).card =
      ∑ x ∈ S, (univ.filter fun i => flip i x ∈ T).card := by
  rw [card_filter, Finset.product_eq_sprod, sum_product]
  apply sum_congr rfl
  intro x _
  rw [← card_filter, card_nbr]

lemma vol_add_bd {n : ℕ} (S : Finset (Vertex n)) :
    inducedVolume S + boundaryEdges S = n * S.card := by
  unfold inducedVolume boundaryEdges
  rw [card_prod_filter, card_prod_filter, ← sum_add_distrib]
  rw [sum_congr rfl (g := fun _ => n), sum_const, smul_eq_mul, mul_comm]
  intro x _
  have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i => flip i x ∈ S)
  simp only [card_univ, Fintype.card_fin] at h2
  have e : (univ.filter fun i => flip i x ∈ univ \ S) = univ.filter fun i => ¬ flip i x ∈ S := by
    ext i; simp
  rw [e]; exact h2

lemma card_sphere {n : ℕ} (c : Vertex n) (r : ℕ) :
    (univ.filter fun x : Vertex n => hamming c x = r).card = n.choose r := by
  have : (univ.filter fun x : Vertex n => hamming c x = r).card =
      (powersetCard r (univ : Finset (Fin n))).card := by
    apply Finset.card_bij (fun x _ => univ.filter fun i => c i ≠ x i)
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      rw [mem_powersetCard]
      exact ⟨subset_univ _, hx⟩
    · intro x _ y _ h
      funext i
      have := Finset.ext_iff.mp h i
      simp only [mem_filter, mem_univ, true_and] at this
      cases hc : c i <;> cases hx : x i <;> cases hy : y i <;> simp_all
    · intro s hs
      rw [mem_powersetCard] at hs
      refine ⟨fun i => if i ∈ s then !c i else c i, ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        unfold hamming
        rw [← hs.2]
        congr 1
        ext i
        by_cases h : i ∈ s <;> cases hc : c i <;> simp [h, hc]
      · ext i
        by_cases h : i ∈ s <;> cases hc : c i <;> simp [h, hc]
  rw [this, card_powersetCard, card_univ, Fintype.card_fin]

lemma hamming_center_flip {n : ℕ} (c x : Vertex n) (i : Fin n) :
    hamming c (flip i x) = if x i = c i then hamming c x + 1 else hamming c x - 1 := by
  unfold hamming
  split_ifs with h
  · have : univ.filter (fun j => c j ≠ flip i x j) = insert i (univ.filter fun j => c j ≠ x j) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp only [flip_apply, if_true, mem_filter, mem_univ, true_and, mem_insert,
          true_or, iff_true]
        cases hc : c j <;> cases hx : x j <;> simp_all
      · simp [flip_apply, hj]
    rw [this, card_insert_of_notMem (by simp [h])]
  · have : univ.filter (fun j => c j ≠ x j) = insert i (univ.filter fun j => c j ≠ flip i x j) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp only [mem_filter, mem_univ, true_and, mem_insert, true_or, iff_true]
        exact fun h' => h h'.symm
      · simp [flip_apply, hj]
    rw [this, card_insert_of_notMem]
    · simp
    · simp only [mem_filter, mem_univ, true_and, flip_apply, if_true, not_not]
      cases hc : c i <;> cases hx : x i <;> simp_all

lemma bd_ball {n : ℕ} (c : Vertex n) (r : ℕ) :
    boundaryEdges (hammingBall c r) = n.choose r * (n - r) := by
  unfold boundaryEdges
  rw [card_prod_filter]
  have h1 : ∀ x ∈ hammingBall c r,
      (univ.filter fun i => flip i x ∈ univ \ hammingBall c r).card =
        if hamming c x = r then n - r else 0 := by
    intro x hx
    simp only [hammingBall, mem_filter, mem_univ, true_and] at hx
    split_ifs with hr
    · have : (univ.filter fun i => flip i x ∈ univ \ hammingBall c r) =
          univ.filter fun i => x i = c i := by
        ext i
        simp only [hammingBall, mem_sdiff, mem_filter, mem_univ, true_and, hamming_center_flip]
        split_ifs with h
        · simp only [h, iff_true]; omega
        · simp only [h, iff_false, not_not]; omega
      rw [this]
      have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (fun i => x i = c i)
      simp only [card_univ, Fintype.card_fin] at h2
      have h3 : (univ.filter fun i => ¬ x i = c i).card = hamming c x := by
        unfold hamming; congr 1; ext i; simp [eq_comm]
      omega
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro i _
      simp only [hammingBall, mem_sdiff, mem_filter, mem_univ, true_and, not_not,
        hamming_center_flip]
      split_ifs <;> omega
  rw [sum_congr rfl h1, ← sum_filter, sum_const, smul_eq_mul]
  congr 1
  rw [← card_sphere c r]
  congr 1
  ext x
  simp only [hammingBall, mem_filter, mem_univ, true_and]
  omega

lemma card_ball {n : ℕ} (c : Vertex n) (r : ℕ) :
    (hammingBall c r).card = ∑ j ∈ range (r + 1), n.choose j := by
  rw [card_eq_sum_card_fiberwise (f := fun x => hamming c x) (t := range (r + 1))]
  · apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [← card_sphere c j]
    congr 1
    ext x
    simp only [hammingBall, mem_filter, mem_univ, true_and]
    omega
  · intro x hx
    simp [hammingBall] at hx ⊢
    omega

lemma pascal_sum (N r : ℕ) :
    ∑ j ∈ range (r + 1), (N + 1).choose j =
      ∑ j ∈ range (r + 1), N.choose j + ∑ j ∈ range r, N.choose j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun j => N.choose j) (r + 1),
      sum_range_succ (fun j => N.choose j) r, Nat.choose_succ_succ']
    ring

/-- volume of a ball, in the cube of dimension N+1 -/
lemma vol_ball (N : ℕ) (c : Vertex (N + 1)) (r : ℕ) :
    inducedVolume (hammingBall c r) = 2 * (N + 1) * ∑ j ∈ range r, N.choose j := by
  have h := vol_add_bd (hammingBall c r)
  rw [bd_ball, card_ball, pascal_sum, sum_range_succ] at h
  have e : (N + 1).choose r * (N + 1 - r) = N.choose r * (N + 1) := (Nat.choose_mul_succ_eq N r).symm
  rw [e] at h
  apply Nat.add_right_cancel (m := N.choose r * (N + 1))
  rw [h]; ring

lemma bd_ball' (N : ℕ) (c : Vertex (N + 1)) (r : ℕ) :
    boundaryEdges (hammingBall c r) = N.choose r * (N + 1) := by
  rw [bd_ball]; exact (Nat.choose_mul_succ_eq N r).symm

lemma vol_univ (n : ℕ) : inducedVolume (Finset.univ : Finset (Vertex n)) = n * 2 ^ n := by
  have h := vol_add_bd (Finset.univ : Finset (Vertex n))
  have h0 : boundaryEdges (Finset.univ : Finset (Vertex n)) = 0 := by
    unfold boundaryEdges; simp
  rw [h0, add_zero] at h
  rw [h]; simp

/-! real arithmetic -/

noncomputable def w (N r : ℕ) : ℝ := ∑ j ∈ range r, (N.choose j : ℝ)
noncomputable def cf (N r : ℕ) : ℝ := (N.choose r : ℝ)

lemma cf_nonneg (N r : ℕ) : 0 ≤ cf N r := Nat.cast_nonneg _

lemma w_nonneg (N r : ℕ) : 0 ≤ w N r := sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma w_succ (N r : ℕ) : w N (r + 1) = w N r + cf N r := by
  unfold w cf; rw [sum_range_succ]

lemma w_pos (N r : ℕ) (hr : 1 ≤ r) : 0 < w N r := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  induction k with
  | zero => simp [w]
  | succ k ih => rw [w_succ]; have := cf_nonneg N (k + 1); linarith [ih (by omega)]

lemma w_mono (N : ℕ) {r s : ℕ} (h : r ≤ s) : w N r ≤ w N s := by
  unfold w
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.cast_nonneg _)

lemma choose_rec (N r : ℕ) : cf N (r + 1) * (r + 1) = cf N r * ((N : ℝ) - r) := by
  unfold cf
  by_cases h : r ≤ N
  · have := Nat.choose_succ_right_eq N r
    have h2 : ((N.choose (r + 1) * (r + 1) : ℕ) : ℝ) = ((N.choose r * (N - r) : ℕ) : ℝ) := by
      rw [this]
    push_cast [Nat.cast_sub h] at h2
    exact h2
  · push_neg at h
    rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma Pineq (N r : ℕ) : ((N : ℝ) - 2 * r - 1) * w N r ≤ (r + 1) * cf N r := by
  induction r with
  | zero => simp [w, cf]
  | succ r ih =>
    rw [w_succ]
    have hrec := choose_rec N r
    have hw := w_nonneg N r
    have hc := cf_nonneg N r
    have hc1 := cf_nonneg N (r + 1)
    push_cast
    -- multiply by (r+1)
    have key : ((r : ℝ) + 1) * (((N : ℝ) - 2 * (r + 1) - 1) * (w N r + cf N r)) ≤
        ((r : ℝ) + 1) * ((r + 1 + 1) * cf N (r + 1)) := by
      have e : ((r : ℝ) + 1) * ((r + 1 + 1) * cf N (r + 1)) = (r + 2) * (cf N r * ((N : ℝ) - r)) := by
        rw [← hrec]; ring
      rw [e]
      have h1 : ((r : ℝ) + 1) * (((N : ℝ) - 2 * (r + 1) - 1) * w N r) ≤ ((r : ℝ) + 1) * ((r + 1) * cf N r) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
      nlinarith
    exact le_of_mul_le_mul_left key (by positivity)

lemma step (N j : ℕ) (hj1 : 1 ≤ j) (hj : 2 * j + 1 ≤ N) :
    cf N (j + 1) / (2 * w N (j + 1)) ≤ cf N j / (2 * w N j) := by
  have hw := w_pos N j hj1
  have hw1 := w_pos N (j + 1) (by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity), w_succ]
  have hP := Pineq N j
  have hrec := choose_rec N j
  have hc := cf_nonneg N j
  have hc1 := cf_nonneg N (j + 1)
  have key : ((j : ℝ) + 1) * (cf N (j + 1) * (2 * w N j)) ≤
      ((j : ℝ) + 1) * (cf N j * (2 * (w N j + cf N j))) := by
    have e : ((j : ℝ) + 1) * (cf N (j + 1) * (2 * w N j)) = 2 * w N j * (cf N j * ((N : ℝ) - j)) := by
      rw [← hrec]; ring
    rw [e]
    nlinarith
  exact le_of_mul_le_mul_left key (by positivity)

lemma chain (N r k : ℕ) (hr : 1 ≤ r) (h : 2 * (r + k) ≤ N + 1) :
    cf N (r + k) / (2 * w N (r + k)) ≤ cf N r / (2 * w N r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := step N (r + k) (by omega) (by omega)
    rw [← add_assoc]
    exact this.trans (ih (by omega))

lemma half (N : ℕ) (hN : 1 ≤ N) :
    2 * w N ((N + 1) / 2) ≤ 2 ^ N ∧ (2 : ℝ) ^ N < 2 * w N ((N + 1) / 2 + 1) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' N
  · -- N = 2m, m ≥ 1
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hr : (2 * (k + 1) + 1) / 2 = k + 1 := by omega
    rw [hr]
    have hhalf := Nat.sum_range_choose_halfway k
    have hp := pascal_sum (2 * k + 1) k
    have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := Nat.choose_symm_half k
    have hcc : (2 * k + 2).choose (k + 1) = (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) :=
      Nat.choose_succ_succ' _ _
    have hpos : 0 < (2 * k + 1).choose k := Nat.choose_pos (by omega)
    -- w (2k+2) (k+1) = sum_{j<k+1} C(2k+2, j)
    have hw : w (2 * (k + 1)) (k + 1) = 2 * 4 ^ k - (2 * k + 1).choose k := by
      unfold w
      have : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
      rw [this]
      rw [← Nat.cast_sum, hp]
      have h2 : ∑ j ∈ range k, (2 * k + 1).choose j + (2 * k + 1).choose k = 4 ^ k := by
        rw [← sum_range_succ]; exact hhalf
      have h3 : ((∑ j ∈ range (k + 1), (2 * k + 1).choose j +
          ∑ j ∈ range k, (2 * k + 1).choose j : ℕ) : ℝ) =
          2 * 4 ^ k - (2 * k + 1).choose k := by
        have h4 : ((∑ j ∈ range k, (2 * k + 1).choose j : ℕ) : ℝ) = 4 ^ k - (2 * k + 1).choose k := by
          have := congrArg (fun t : ℕ => (t : ℝ)) h2
          push_cast at this ⊢
          linarith
        rw [Nat.cast_add, h4, hhalf]
        push_cast; ring
      exact h3
    have hw1 : w (2 * (k + 1)) (k + 1 + 1) = w (2 * (k + 1)) (k + 1) + (2 * (k + 1)).choose (k + 1) := by
      rw [w_succ]; rfl
    have hcc' : ((2 * (k + 1)).choose (k + 1) : ℝ) = 2 * (2 * k + 1).choose k := by
      have : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [this, hcc, hsym]; push_cast; ring
    have hpow : (2 : ℝ) ^ (2 * (k + 1)) = 4 * 4 ^ k := by
      rw [pow_mul]; norm_num; ring
    have hposr : (0 : ℝ) < (2 * k + 1).choose k := by exact_mod_cast hpos
    rw [hw1, hw, hcc', hpow]
    constructor <;> linarith
  · -- N = 2m+1
    have hr : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hr]
    have hhalf := Nat.sum_range_choose_halfway m
    have hw : w (2 * m + 1) (m + 1) = 4 ^ m := by
      unfold w; rw [← Nat.cast_sum, hhalf]; push_cast; ring
    have hpos : 0 < (2 * m + 1).choose (m + 1) := Nat.choose_pos (by omega)
    have hposr : (0 : ℝ) < (2 * m + 1).choose (m + 1) := by exact_mod_cast hpos
    have hpow : (2 : ℝ) ^ (2 * m + 1) = 2 * 4 ^ m := by
      rw [pow_succ, pow_mul]; norm_num; ring
    rw [hw, w_succ, hw, hpow]
    unfold cf
    constructor <;> linarith

lemma centralBinom_sq (n : ℕ) (hn : 1 ≤ n) : 16 ^ n ≤ 4 * n * (Nat.centralBinom n) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  induction k with
  | zero => simp [Nat.centralBinom, Nat.choose]
  | succ k ih =>
    have ih := ih (by omega)
    have hrec := Nat.succ_mul_centralBinom_succ (k + 1)
    set X := Nat.centralBinom (k + 1)
    set Y := Nat.centralBinom (k + 1 + 1)
    have key : (k + 2) * 16 ^ (k + 1 + 1) ≤ (k + 2) * (4 * (k + 1 + 1) * Y ^ 2) := by
      have e : (k + 2) * (4 * (k + 1 + 1) * Y ^ 2) = 4 * ((k + 1 + 1) * Y) ^ 2 := by ring
      rw [e, hrec, pow_succ]
      nlinarith
    exact Nat.le_of_mul_le_mul_left key (by omega)

/-- the ratio of a ball, for D = N+1 -/
lemma ratio_ball (N : ℕ) (c : Vertex (N + 1)) (r : ℕ) :
    expansionRatio (hammingBall c r) = cf N r / (2 * w N r) := by
  unfold expansionRatio
  rw [bd_ball', vol_ball]
  unfold cf w
  push_cast
  have : ((N : ℝ) + 1) ≠ 0 := by positivity
  rw [show ((N.choose r : ℝ) * ((N : ℝ) + 1)) = ((N : ℝ) + 1) * N.choose r by ring,
    show (2 * ((N : ℝ) + 1) * ∑ j ∈ range r, (N.choose j : ℝ)) =
      ((N : ℝ) + 1) * (2 * ∑ j ∈ range r, (N.choose j : ℝ)) by ring, mul_div_mul_left _ _ this]

lemma adm_ball (N : ℕ) (c : Vertex (N + 1)) (r : ℕ) :
    IsAdmissible (hammingBall c r) ↔ 0 < w N r ∧ 2 * w N r ≤ 2 ^ N := by
  unfold IsAdmissible
  rw [vol_ball, vol_univ]
  have e1 : (0 < 2 * (N + 1) * ∑ j ∈ range r, N.choose j) ↔ 0 < w N r := by
    unfold w
    rw [← Nat.cast_sum]
    constructor
    · intro h; exact_mod_cast (Nat.pos_of_mul_pos_left h)
    · intro h; have : 0 < ∑ j ∈ range r, N.choose j := by exact_mod_cast h
      positivity
  have e2 : (2 * (2 * (N + 1) * ∑ j ∈ range r, N.choose j) ≤ (N + 1) * 2 ^ (N + 1)) ↔
      2 * w N r ≤ 2 ^ N := by
    unfold w
    rw [← Nat.cast_sum]
    constructor
    · intro h
      have h' : (2 * (N + 1)) * (2 * ∑ j ∈ range r, N.choose j) ≤ (2 * (N + 1)) * 2 ^ N := by
        rw [pow_succ] at h; nlinarith
      have := Nat.le_of_mul_le_mul_left h' (by omega)
      exact_mod_cast this
    · intro h
      have h' : 2 * ∑ j ∈ range r, N.choose j ≤ 2 ^ N := by exact_mod_cast h
      rw [pow_succ]; nlinarith
  rw [e1, e2]

lemma min_ball (N : ℕ) (hN : 1 ≤ N) (c : Vertex (N + 1)) (r : ℕ)
    (h : IsAdmissible (hammingBall c r)) :
    expansionRatio (hammingBall c ((N + 1) / 2)) ≤ expansionRatio (hammingBall c r) := by
  rw [adm_ball] at h
  rw [ratio_ball, ratio_ball]
  have hr1 : 1 ≤ r := by
    by_contra h'; push_neg at h'
    interval_cases r; simp [w] at h
  have hr2 : r ≤ (N + 1) / 2 := by
    by_contra h'; push_neg at h'
    have := w_mono N (show (N + 1) / 2 + 1 ≤ r by omega)
    have := (half N hN).2
    linarith [h.2]
  have := chain N r ((N + 1) / 2 - r) hr1 (by omega)
  rwa [show r + ((N + 1) / 2 - r) = (N + 1) / 2 by omega] at this

lemma coord_counts (d : ℕ) :
    boundaryEdges (coordinateHalf d) = 2 ^ (d + 1) ∧
      inducedVolume (coordinateHalf d) = (d + 1) * 2 ^ (d + 1) := by
  have hcard : (coordinateHalf d).card = 2 ^ (d + 1) := by
    have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Vertex (d + 2))))
      (fun x => x 0 = false)
    have h3 : (univ.filter fun x : Vertex (d + 2) => x 0 = false).card =
        (univ.filter fun x : Vertex (d + 2) => ¬ x 0 = false).card := by
      apply Finset.card_nbij' (flip 0) (flip 0)
      · intro x hx; simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
        rw [flip_apply, if_pos rfl, hx]; simp
      · intro x hx; simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
        rw [flip_apply, if_pos rfl]; simpa using hx
      · intro x _; exact flip_flip 0 x
      · intro x _; exact flip_flip 0 x
    simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h2
    unfold coordinateHalf
    rw [pow_succ] at h2 ⊢
    omega
  have hbd : boundaryEdges (coordinateHalf d) = 2 ^ (d + 1) := by
    unfold boundaryEdges
    rw [card_prod_filter, ← hcard, card_eq_sum_ones]
    apply sum_congr rfl
    intro x hx
    simp only [coordinateHalf, mem_filter, mem_univ, true_and] at hx
    rw [card_eq_one]
    refine ⟨0, ?_⟩
    ext i
    simp only [coordinateHalf, mem_sdiff, mem_filter, mem_univ, true_and, mem_singleton, flip_apply]
    by_cases hi : (0 : Fin (d + 2)) = i
    · subst hi; simp [hx]
    · rw [if_neg hi]; simp [hx, Ne.symm hi]
  refine ⟨hbd, ?_⟩
  have h := vol_add_bd (coordinateHalf d)
  rw [hbd, hcard] at h
  have : (d + 2) * 2 ^ (d + 1) = (d + 1) * 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
  omega

end OMA.P_mo_108189

open OMA.P_mo_108189 in
theorem OMA.solution : type_of% @OMA.S_mo_108189.main := by
  have part1 : ∀ d : ℕ, IsAdmissible (coordinateHalf d) ∧
      expansionRatio (coordinateHalf d) = 1 / ((d : ℝ) + 1) := by
    intro d
    obtain ⟨hb, hv⟩ := coord_counts d
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hv]; positivity
    · rw [hv, vol_univ, pow_succ 2 (d + 1)]
      nlinarith [Nat.zero_le (2 ^ (d + 1))]
    · unfold expansionRatio
      rw [hb, hv]
      push_cast
      have : (2 : ℝ) ^ (d + 1) ≠ 0 := by positivity
      field_simp
  have part2 : ∀ (d : ℕ) (center : Vertex (d + 2)),
      let r₀ := (d + 2) / 2
      let B := hammingBall center r₀
      IsAdmissible B ∧
      expansionRatio B =
        ((d + 1).choose r₀ : ℝ) / (2 * (∑ j ∈ Finset.range r₀, ((d + 1).choose j : ℝ))) ∧
      (∀ r : ℕ, IsAdmissible (hammingBall center r) →
        expansionRatio B ≤ expansionRatio (hammingBall center r)) := by
    intro d center
    refine ⟨?_, ?_, ?_⟩
    · rw [adm_ball (d + 1)]
      exact ⟨w_pos _ _ (by omega), (half (d + 1) (by omega)).1⟩
    · rw [ratio_ball (d + 1)]; rfl
    · intro r hr
      exact min_ball (d + 1) (by omega) center r hr
  refine ⟨part1, part2, ?_⟩
  intro C hC
  obtain ⟨n, hn⟩ : ∃ n : ℕ, C ^ 2 < n ∧ 1 ≤ n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2)
    exact ⟨n + 1, by push_cast; linarith, by omega⟩
  refine ⟨2 * n - 1, ?_⟩
  intro center r hr
  have hd : 2 * n - 1 + 1 = 2 * n := by omega
  have hdR : ((2 * n - 1 : ℕ) : ℝ) + 1 = 2 * n := by
    have := congrArg (fun t : ℕ => (t : ℝ)) hd; push_cast at this ⊢; linarith
  rw [(part1 _).2, hdR]
  have hmin := (part2 (2 * n - 1) center).2.2 r hr
  refine lt_of_lt_of_le ?_ hmin
  have hr0 : (2 * n - 1 + 2) / 2 = n := by omega
  rw [hr0, ratio_ball (2 * n - 1 + 1)]
  have hhalf := (half (2 * n - 1 + 1) (by omega)).1
  rw [show (2 * n - 1 + 1 + 1) / 2 = n by omega] at hhalf
  have hwpos := w_pos (2 * n - 1 + 1) n hn.2
  have hcb : cf (2 * n - 1 + 1) n = (Nat.centralBinom n : ℝ) := by
    unfold cf; rw [hd, Nat.centralBinom_eq_two_mul_choose]
  have hpow : (2 : ℝ) ^ (2 * n - 1 + 1) = 4 ^ n := by
    rw [hd, pow_mul]; norm_num
  rw [hpow] at hhalf
  have hsq := centralBinom_sq n hn.2
  have hsqR : (16 : ℝ) ^ n ≤ 4 * n * (Nat.centralBinom n : ℝ) ^ 2 := by exact_mod_cast hsq
  have hlow : (Nat.centralBinom n : ℝ) / 4 ^ n ≤ cf (2 * n - 1 + 1) n / (2 * w (2 * n - 1 + 1) n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), hcb]
    have : (0 : ℝ) ≤ Nat.centralBinom n := Nat.cast_nonneg _
    nlinarith
  refine lt_of_lt_of_le ?_ hlow
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn.2
  set q := (Nat.centralBinom n : ℝ) / 4 ^ n with hq
  have hq0 : 0 ≤ q := by positivity
  have hq2 : 1 ≤ 4 * n * q ^ 2 := by
    rw [hq, div_pow, ← pow_mul, show (4 : ℝ) ^ (n * 2) = 16 ^ n by rw [mul_comm, pow_mul]; norm_num]
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith
  by_contra hcon
  push_neg at hcon
  have h1 : q ^ 2 ≤ (C * (1 / (2 * n))) ^ 2 := pow_le_pow_left₀ hq0 hcon 2
  have h2 : (C * (1 / (2 * (n : ℝ)))) ^ 2 = C ^ 2 / (4 * n ^ 2) := by field_simp; ring
  rw [h2] at h1
  have h3 : 4 * n * q ^ 2 ≤ 4 * n * (C ^ 2 / (4 * n ^ 2)) := by
    apply mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : 4 * (n : ℝ) * (C ^ 2 / (4 * n ^ 2)) = C ^ 2 / n := by field_simp
  rw [h4] at h3
  have h5 : C ^ 2 / (n : ℝ) < 1 := by rw [div_lt_one (by positivity)]; exact hn.1
  linarith
