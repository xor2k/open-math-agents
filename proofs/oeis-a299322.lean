import OMAStatements.S_oeis_a299322

namespace OMA.A299322

open OMA.S_oeis_a299322

private def seed : ℕ → List ℕ
  | 1 => [2]
  | 2 => [3]
  | 3 => [2, 2]
  | 4 => [2, 3]
  | 5 => [3, 2]
  | 6 => [2, 2, 2]
  | 7 => [3, 3]
  | 8 => [3, 2, 2]
  | 9 => [2, 2, 3]
  | 10 => [2, 3, 2]
  | 11 => [3, 2, 3]
  | 12 => [3, 3, 2]
  | _ => []

private def tower (n : ℕ) : List ℕ :=
  if n < 13 then seed n
  else (if n % 2 = 1 then 2 else 3) :: tower ((n - 1) / 2)
termination_by n
decreasing_by omega

private theorem tower_small {n : ℕ} (h : n < 13) : tower n = seed n := by
  rw [tower, if_pos h]

private theorem tower_large {n : ℕ} (h : 13 ≤ n) :
    tower n = (if n % 2 = 1 then 2 else 3) :: tower ((n - 1) / 2) := by
  rw [tower, if_neg (by omega)]

private theorem tower_two {m : ℕ} (h : 6 ≤ m) : tower (2 * m + 1) = 2 :: tower m := by
  rw [tower_large (by omega), if_pos (by omega), show (2 * m + 1 - 1) / 2 = m by omega]

private theorem tower_three {m : ℕ} (h : 6 ≤ m) : tower (2 * m + 2) = 3 :: tower m := by
  rw [tower_large (by omega), if_neg (by omega), show (2 * m + 2 - 1) / 2 = m by omega]

private theorem val_cons (x : ℕ) (t : List ℕ) : val (x :: t) = x ^ val t := by
  cases t <;> simp [val]

private theorem isTower_cons {x : ℕ} {t : List ℕ} (hx : x = 2 ∨ x = 3)
    (ht : IsTower t) : IsTower (x :: t) := by
  refine ⟨List.cons_ne_nil _ _, ?_⟩
  simp only [List.mem_cons]
  rintro y (rfl | hy)
  · exact hx
  · exact ht.2 y hy

private theorem tower_isTower {n : ℕ} (hn : 0 < n) : IsTower (tower n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 13
    · rw [tower_small h]
      interval_cases n <;> simp [seed, IsTower]
    · rw [tower_large (by omega)]
      exact isTower_cons (by split <;> simp) (ih _ (by omega) (by omega))

private theorem exists_tower {t : List ℕ} (ht : IsTower t) : ∃ n > 0, tower n = t := by
  induction t with
  | nil => exact (ht.1 rfl).elim
  | cons x t ih =>
    have hx := ht.2 x (by simp)
    by_cases ht' : t = []
    · subst t
      rcases hx with rfl | rfl
      · exact ⟨1, by decide, tower_small (by decide)⟩
      · exact ⟨2, by decide, tower_small (by decide)⟩
    obtain ⟨m, hm, rfl⟩ := ih ⟨ht', fun y hy => ht.2 y (by simp [hy])⟩
    by_cases h : 6 ≤ m
    · rcases hx with rfl | rfl
      · exact ⟨2 * m + 1, by omega, tower_two h⟩
      · exact ⟨2 * m + 2, by omega, tower_three h⟩
    · rw [tower_small (by omega : m < 13)]
      interval_cases m <;> rcases hx with rfl | rfl
      all_goals
        first
        | exact ⟨3, by decide, tower_small (by decide)⟩
        | exact ⟨4, by decide, tower_small (by decide)⟩
        | exact ⟨5, by decide, tower_small (by decide)⟩
        | exact ⟨6, by decide, tower_small (by decide)⟩
        | exact ⟨7, by decide, tower_small (by decide)⟩
        | exact ⟨8, by decide, tower_small (by decide)⟩
        | exact ⟨9, by decide, tower_small (by decide)⟩
        | exact ⟨10, by decide, tower_small (by decide)⟩
        | exact ⟨11, by decide, tower_small (by decide)⟩
        | exact ⟨12, by decide, tower_small (by decide)⟩

private theorem pow_gap {b c m k : ℕ} (hbc : b ≤ c) (hm : 2 * b ^ m ≤ c ^ m)
    (hk : m ≤ k) : 2 * b ^ k ≤ c ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [pow_add, ← mul_assoc]
  exact Nat.mul_le_mul hm (Nat.pow_le_pow_left hbc _)

private def v (n : ℕ) := val (tower n)

private theorem v_small {n : ℕ} (h : n < 13) : v n = val (seed n) := by
  rw [v, tower_small h]

private theorem v_two {m : ℕ} (h : 6 ≤ m) : v (2 * m + 1) = 2 ^ v m := by
  rw [v, tower_two h, val_cons, v]

private theorem v_three {m : ℕ} (h : 6 ≤ m) : v (2 * m + 2) = 3 ^ v m := by
  rw [v, tower_three h, val_cons, v]

/- Above the initial exceptions, consecutive values differ by at least a factor of two. -/
private theorem v_gap (n : ℕ) (hn : 7 ≤ n) : 3 ≤ v n ∧ 2 * v n ≤ v (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 15
    · have hv12 : v 12 = 19683 := by rw [v_small (by decide)]; rfl
      have hv13 : v 13 = 65536 := by
        rw [show 13 = 2 * 6 + 1 by decide, v_two (by decide), v_small (by decide)]
        rfl
      have hv14 : v 14 = 43046721 := by
        rw [show 14 = 2 * 6 + 2 by decide, v_three (by decide), v_small (by decide)]
        rfl
      have hv15 : v 15 = 134217728 := by
        rw [show 15 = 2 * 7 + 1 by decide, v_two (by decide), v_small (by decide)]
        rfl
      interval_cases n
      all_goals
        first
        | rw [v_small (by decide : _ < 13), v_small (by decide : _ + 1 < 13)]
          decide
        | change 3 ≤ v 12 ∧ 2 * v 12 ≤ v 13
          rw [hv12, hv13]
          decide
        | change 3 ≤ v 13 ∧ 2 * v 13 ≤ v 14
          rw [hv13, hv14]
          decide
        | change 3 ≤ v 14 ∧ 2 * v 14 ≤ v 15
          rw [hv14, hv15]
          decide
    · let m := (n - 1) / 2
      have hm : 7 ≤ m := by dsimp [m]; omega
      have hmn : m < n := by dsimp [m]; omega
      obtain ⟨hmin, hgap⟩ := ih m hmn hm
      rcases (show n = 2 * m + 1 ∨ n = 2 * m + 2 by dsimp [m]; omega) with he | he
      · rw [he, v_two (by omega), show 2 * m + 1 + 1 = 2 * m + 2 by omega,
          v_three (by omega)]
        exact ⟨(by decide : 3 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) hmin),
          pow_gap (by decide : 2 ≤ 3) (by decide : 2 * 2 ^ 2 ≤ 3 ^ 2) (by omega)⟩
      · rw [he, v_three (by omega), show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega,
          v_two (by omega)]
        refine ⟨(by decide : 3 ≤ 3 ^ 3).trans (Nat.pow_le_pow_right (by decide) hmin), ?_⟩
        calc
          2 * 3 ^ v m ≤ 4 ^ v m := pow_gap (by decide : 3 ≤ 4)
            (by decide : 2 * 3 ^ 3 ≤ 4 ^ 3) hmin
          _ = 2 ^ (2 * v m) := by rw [pow_mul]; rfl
          _ ≤ 2 ^ v (m + 1) := Nat.pow_le_pow_right (by decide) hgap

private theorem v_strictMono : StrictMono v := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases h : 7 ≤ n
  · obtain ⟨hmin, hgap⟩ := v_gap n h
    omega
  · interval_cases n
    all_goals
      rw [v_small (by decide : _ < 13), v_small (by decide : _ + 1 < 13)]
      decide

private theorem rank_tower (n : ℕ) : rank (tower n) = n := by
  have hinj : Function.Injective tower :=
    fun _ _ h => v_strictMono.injective (congrArg val h)
  have hset : {s : List ℕ | IsTower s ∧ val s ≤ val (tower n)} =
      tower '' Set.Ioc 0 n := by
    ext s
    constructor
    · intro hs
      obtain ⟨m, hm, rfl⟩ := exists_tower hs.1
      exact ⟨m, ⟨hm, v_strictMono.le_iff_le.mp hs.2⟩, rfl⟩
    · rintro ⟨m, ⟨hm, hmn⟩, rfl⟩
      exact ⟨tower_isTower hm, v_strictMono.monotone hmn⟩
  rw [rank, hset, Set.ncard_image_of_injective _ hinj, Set.ncard_Ioc_nat, Nat.sub_zero]

private theorem alt_single (x : ℕ) : Alternating [x] := by
  intro i hi
  simp at hi

private theorem alt_cons {x : ℕ} {t : List ℕ} (ht : t ≠ []) :
    Alternating (x :: t) ↔ x ≠ t.getD 0 0 ∧ Alternating t := by
  have hlen : 0 < t.length := List.length_pos_iff.mpr ht
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h 0 (by simp; omega)
      simpa using h0
    · intro i hi
      have hs := h (i + 1) (by simp; omega)
      simpa using hs
  · rintro ⟨h, h'⟩ i hi
    cases i with
    | zero => simpa using h
    | succ i =>
      have hs := h' i (by simp at hi; omega)
      simpa using hs

/- Each pair lists the two alternating towers of a fixed height, starting at height three. -/
private def pair : ℕ → ℕ × ℕ
  | 0 => (10, 11)
  | k + 1 => (2 * (pair k).1 + (2 - k % 2), 2 * (pair k).2 + (1 + k % 2))

private theorem pair_order (k : ℕ) :
    10 ≤ (pair k).1 ∧ (pair k).1 < (pair k).2 ∧ (pair k).2 < (pair (k + 1)).1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hl, hp, hsmall⟩ := ih
    constructor
    · rw [pair]
      dsimp
      omega
    constructor
    · rw [pair]
      dsimp
      omega
    · rw [show (pair (k + 1)).2 = 2 * (pair k).2 + (1 + k % 2) from rfl,
        show (pair (k + 2)).1 =
          2 * (pair (k + 1)).1 + (2 - (k + 1) % 2) from rfl]
      omega

private theorem pair_step (k : ℕ) :
    tower (pair (k + 1)).1 = (2 + (k + 1) % 2) :: tower (pair k).1 ∧
      tower (pair (k + 1)).2 = (3 - (k + 1) % 2) :: tower (pair k).2 := by
  have hl := (pair_order k).1
  have hr := (pair_order k).2.1
  have he : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases he with he | he
  · have he' : (k + 1) % 2 = 1 := by omega
    simp only [pair, he, he', Nat.sub_zero]
    exact ⟨tower_three (by omega), tower_two (by omega)⟩
  · have he' : (k + 1) % 2 = 0 := by omega
    simp only [pair, he, he', Nat.sub_zero]
    exact ⟨tower_two (by omega), tower_three (by omega)⟩

private theorem pair_alt (k : ℕ) :
    ((tower (pair k).1).getD 0 0 = 2 + k % 2 ∧ Alternating (tower (pair k).1)) ∧
      ((tower (pair k).2).getD 0 0 = 3 - k % 2 ∧ Alternating (tower (pair k).2)) := by
  induction k with
  | zero =>
    change ((tower 10).getD 0 0 = 2 ∧ Alternating (tower 10)) ∧
      ((tower 11).getD 0 0 = 3 ∧ Alternating (tower 11))
    rw [tower_small (by decide : 10 < 13), tower_small (by decide : 11 < 13)]
    change (([2, 3, 2] : List ℕ).getD 0 0 = 2 ∧ Alternating [2, 3, 2]) ∧
      (([3, 2, 3] : List ℕ).getD 0 0 = 3 ∧ Alternating [3, 2, 3])
    simp [alt_cons, alt_single]
  | succ k ih =>
    obtain ⟨⟨hl, hal⟩, ⟨hr, har⟩⟩ := ih
    obtain ⟨el, er⟩ := pair_step k
    have hp := pair_order k
    rw [el, er, alt_cons (tower_isTower (by omega : 0 < (pair k).1)).1,
      alt_cons (tower_isTower (by omega : 0 < (pair k).2)).1, hl, hr]
    refine ⟨⟨rfl, ?_, hal⟩, ⟨rfl, ?_, har⟩⟩ <;> omega

private theorem alternating_cases {t : List ℕ} (ht : IsTower t) (ha : Alternating t) :
    t = [2] ∨ t = [3] ∨ t = [2, 3] ∨ t = [3, 2] ∨
      ∃ k, t = tower (pair k).1 ∨ t = tower (pair k).2 := by
  induction t with
  | nil => exact (ht.1 rfl).elim
  | cons x t ih =>
    have hx := ht.2 x (by simp)
    by_cases hn : t = []
    · subst t
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    obtain ⟨hne, hat⟩ := (alt_cons hn).mp ha
    have htt : IsTower t := ⟨hn, fun y hy => ht.2 y (by simp [hy])⟩
    rcases ih htt hat with rfl | rfl | rfl | rfl | ⟨k, hk | hk⟩
    · have : x = 3 := by change x ≠ 2 at hne; omega
      subst x
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · have : x = 2 := by change x ≠ 3 at hne; omega
      subst x
      exact Or.inr (Or.inr (Or.inl rfl))
    · have : x = 3 := by change x ≠ 2 at hne; omega
      subst x
      right; right; right; right
      exact ⟨0, Or.inr (tower_small (by decide : 11 < 13)).symm⟩
    · have : x = 2 := by change x ≠ 3 at hne; omega
      subst x
      right; right; right; right
      exact ⟨0, Or.inl (tower_small (by decide : 10 < 13)).symm⟩
    · rw [hk, (pair_alt k).1.1] at hne
      have : x = 2 + (k + 1) % 2 := by omega
      rw [hk, this, ← (pair_step k).1]
      right; right; right; right
      exact ⟨k + 1, Or.inl rfl⟩
    · rw [hk, (pair_alt k).2.1] at hne
      have : x = 3 - (k + 1) % 2 := by omega
      rw [hk, this, ← (pair_step k).2]
      right; right; right; right
      exact ⟨k + 1, Or.inr rfl⟩

private def shortRank : ℕ → ℕ
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 5
  | _ => 0

private def r (n : ℕ) : ℕ :=
  if n < 5 then shortRank n
  else if n % 2 = 1 then (pair ((n - 5) / 2)).1 else (pair ((n - 5) / 2)).2

private theorem r_left (k : ℕ) : r (2 * k + 5) = (pair k).1 := by
  rw [r, if_neg (by omega), if_pos (by omega), show (2 * k + 5 - 5) / 2 = k by omega]

private theorem r_right (k : ℕ) : r (2 * k + 6) = (pair k).2 := by
  rw [r, if_neg (by omega), if_neg (by omega), show (2 * k + 6 - 5) / 2 = k by omega]

private theorem odd_or_even_index {n : ℕ} (hn : 5 ≤ n) :
    ∃ k, n = 2 * k + 5 ∨ n = 2 * k + 6 :=
  ⟨(n - 5) / 2, by omega⟩

private theorem r_mono : StrictMono r := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases hn : 5 ≤ n
  · obtain ⟨k, rfl | rfl⟩ := odd_or_even_index hn
    · rw [r_left, show 2 * k + 5 + 1 = 2 * k + 6 by omega, r_right]
      exact (pair_order k).2.1
    · rw [r_right, show 2 * k + 6 + 1 = 2 * (k + 1) + 5 by omega, r_left]
      exact (pair_order k).2.2
  · interval_cases n <;> decide

private theorem r_alt {n : ℕ} (hn : 0 < n) : Alternating (tower (r n)) := by
  by_cases hn' : 5 ≤ n
  · obtain ⟨k, rfl | rfl⟩ := odd_or_even_index hn'
    · rw [r_left]
      exact (pair_alt k).1.2
    · rw [r_right]
      exact (pair_alt k).2.2
  · interval_cases n
    all_goals
      rw [r, if_pos (by decide), tower_small (by decide)]
      simp [shortRank, seed, alt_cons, alt_single]

private def isAltRank (x : ℕ) : Prop :=
  ∃ t : List ℕ, IsTower t ∧ Alternating t ∧ rank t = x

private theorem r_range : Set.range (fun n : ℕ => r (n + 1)) = Set.ofPred isAltRank := by
  ext x
  constructor
  · rintro ⟨n, rfl⟩
    have h : 0 < r (n + 1) := r_mono (by omega : 0 < n + 1)
    exact ⟨tower (r (n + 1)), tower_isTower h, r_alt (by omega), rank_tower _⟩
  · rintro ⟨t, ht, halt, rfl⟩
    rcases alternating_cases ht halt with rfl | rfl | rfl | rfl | ⟨k, rfl | rfl⟩
    · refine ⟨0, ?_⟩
      change r 1 = rank [2]
      rw [show r 1 = 1 by rfl, ← show tower 1 = [2] from tower_small (by decide), rank_tower]
    · refine ⟨1, ?_⟩
      change r 2 = rank [3]
      rw [show r 2 = 2 by rfl, ← show tower 2 = [3] from tower_small (by decide), rank_tower]
    · refine ⟨2, ?_⟩
      change r 3 = rank [2, 3]
      rw [show r 3 = 4 by rfl, ← show tower 4 = [2, 3] from tower_small (by decide), rank_tower]
    · refine ⟨3, ?_⟩
      change r 4 = rank [3, 2]
      rw [show r 4 = 5 by rfl, ← show tower 5 = [3, 2] from tower_small (by decide), rank_tower]
    · refine ⟨2 * k + 4, ?_⟩
      change r (2 * k + 4 + 1) = rank (tower (pair k).1)
      rw [show 2 * k + 4 + 1 = 2 * k + 5 by omega, r_left, rank_tower]
    · refine ⟨2 * k + 5, ?_⟩
      change r (2 * k + 5 + 1) = rank (tower (pair k).2)
      rw [show 2 * k + 5 + 1 = 2 * k + 6 by omega, r_right, rank_tower]

private theorem a_eq_r {n : ℕ} (hn : 0 < n) : a n = r n := by
  have hmono : StrictMono (fun k : ℕ => r (k + 1)) :=
    fun _ _ h => r_mono (Nat.add_lt_add_right h 1)
  have hinf : (Set.ofPred isAltRank).Infinite :=
    r_range ▸ Set.infinite_range_of_injective hmono.injective
  have hdom : ∀ k : ℕ, ∀ hf : (Set.ofPred isAltRank).Finite, k < hf.toFinset.card :=
    fun _ hf => (hinf hf).elim
  have heq := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn
    (p := isAltRank) (fun k : ℕ => r (k + 1))
    (fun {_} hx => by
      obtain ⟨k, hk⟩ := r_range.symm ▸ hx
      exact ⟨k, hdom k, hk⟩)
    (fun k _ => r_range ▸ Set.mem_range_self k) (hmono.strictMonoOn _)
  have h := heq (hdom (n - 1))
  change Nat.nth isAltRank (n - 1) = r n
  simpa only [show n - 1 + 1 = n by omega] using h.symm

private theorem r_four {n : ℕ} (hn : 5 ≤ n) :
    r (n + 4) = r (n + 2) + 2 * r n + 3 := by
  obtain ⟨k, rfl | rfl⟩ := odd_or_even_index hn
  · rw [show 2 * k + 5 + 4 = 2 * (k + 2) + 5 by omega,
      show 2 * k + 5 + 2 = 2 * (k + 1) + 5 by omega, r_left, r_left, r_left]
    simp only [pair]
    omega
  · rw [show 2 * k + 6 + 4 = 2 * (k + 2) + 6 by omega,
      show 2 * k + 6 + 2 = 2 * (k + 1) + 6 by omega, r_right, r_right, r_right]
    simp only [pair]
    omega

private theorem r_rec (n : ℕ) (hn : 10 ≤ n) :
    (r n : ℤ) = r (n - 1) + r (n - 2) - r (n - 3) + 2 * r (n - 4) - 2 * r (n - 5) := by
  have h₁ := r_four (n := n - 4) (by omega)
  have h₂ := r_four (n := n - 5) (by omega)
  rw [show n - 4 + 4 = n by omega, show n - 4 + 2 = n - 2 by omega] at h₁
  rw [show n - 5 + 4 = n - 1 by omega, show n - 5 + 2 = n - 3 by omega] at h₂
  omega

private theorem a_rec (n : ℕ) (hn : 10 ≤ n) :
    (a n : ℤ) = a (n - 1) + a (n - 2) - a (n - 3) + 2 * a (n - 4) - 2 * a (n - 5) := by
  simpa only [a_eq_r (by omega : 0 < n), a_eq_r (by omega : 0 < n - 1),
    a_eq_r (by omega : 0 < n - 2), a_eq_r (by omega : 0 < n - 3),
    a_eq_r (by omega : 0 < n - 4), a_eq_r (by omega : 0 < n - 5)] using r_rec n hn

open PowerSeries in
/- adapted from `generating` in proofs/oeis-a241620.lean -/
private theorem generating :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
        ((1 - X) * (1 + X ^ 2) * (1 - 2 * X ^ 2)) =
      X * (1 + X + X ^ 2 + X ^ 4 - 2 * X ^ 5 + 2 * X ^ 6 - 2 * X ^ 7 + X ^ 8) := by
  let S := PowerSeries.mk (fun n => (r n : ℤ))
  have hS : (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) = S := by
    ext n
    simp only [S, coeff_mk]
    split_ifs with hn
    · subst n
      rfl
    · rw [a_eq_r (by omega)]
  rw [hS]
  have lhs : S * ((1 - X) * (1 + X ^ 2) * (1 - 2 * X ^ 2)) =
      S - S * X ^ 1 - S * X ^ 2 + S * X ^ 3 -
        (2 : ℕ) • (S * X ^ 4) + (2 : ℕ) • (S * X ^ 5) := by
    simp only [nsmul_eq_mul]
    ring
  have rhs : (X * (1 + X + X ^ 2 + X ^ 4 - 2 * X ^ 5 + 2 * X ^ 6 - 2 * X ^ 7 + X ^ 8) :
      PowerSeries ℤ) =
      X ^ 1 + X ^ 2 + X ^ 3 + X ^ 5 - (2 : ℕ) • X ^ 6 + (2 : ℕ) • X ^ 7 -
        (2 : ℕ) • X ^ 8 + X ^ 9 := by
    simp only [nsmul_eq_mul]
    ring
  rw [lhs, rhs]
  ext n
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, S, coeff_mk]
  by_cases hn : 10 ≤ n
  · have h := r_rec n hn
    simp (disch := omega) only [if_pos, if_neg, nsmul_eq_mul]
    omega
  · interval_cases n <;> decide

end OMA.A299322

theorem OMA.solution : type_of% @OMA.S_oeis_a299322.main := by
  constructor
  · exact OMA.A299322.generating
  · exact OMA.A299322.a_rec
