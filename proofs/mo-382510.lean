import OMAStatements.S_mo_382510

namespace OMA.P382510

open OMA.S_mo_382510
open Finset

private def color (l : Letter) : Bool := decide (l.1 = 0)

private lemma color_eq_iff (l m : Letter) :
    color l = color m ↔ (firstColor l ↔ firstColor m) := by
  simp [color, firstColor, decide_eq_decide]

private def active {n : ℕ} (u : Word n) (i : Fin n) : Prop :=
  if h : i.val + 1 < n then color (u i) = color (u ⟨i.val + 1, h⟩) else False

local instance {n : ℕ} (u : Word n) (i : Fin n) : Decidable (active u i) := by
  unfold active
  split <;> infer_instance

private def setBit {n : ℕ} (u : Word n) (i : Fin n) (b : Bool) : Word n :=
  Function.update u i ((u i).1, b)

@[simp] private lemma setBit_self {n : ℕ} (u : Word n) (i : Fin n) (b : Bool) :
    setBit u i b i = ((u i).1, b) := Function.update_self i _ u

private lemma setBit_other {n : ℕ} (u : Word n) {i j : Fin n} (b : Bool) (h : j ≠ i) :
    setBit u i b j = u j := Function.update_of_ne h _ _

@[simp] private lemma setBit_color {n : ℕ} (u : Word n) (i j : Fin n) (b : Bool) :
    color (setBit u i b j) = color (u j) := by
  by_cases h : j = i
  · subst j
    rw [setBit_self]
    rfl
  · rw [setBit_other u b h]

@[simp] private lemma active_setBit {n : ℕ} (u : Word n) (i j : Fin n) (b : Bool) :
    active (setBit u i b) j ↔ active u j := by
  unfold active
  split <;> simp

private lemma setBit_comm {n : ℕ} (u : Word n) {i j : Fin n} (h : i ≠ j) (b c : Bool) :
    setBit (setBit u i b) j c = setBit (setBit u j c) i b := by
  simp only [setBit, Function.update_of_ne h, Function.update_of_ne h.symm]
  exact Function.update_comm h _ _ _

private lemma prefix_setBit {n : ℕ} (u : Word n) (i j : Fin n) (hi : (u i).2 = false) :
    prefixDegree (setBit u i true) j = prefixDegree u j + if i < j then 1 else 0 := by
  unfold prefixDegree
  rw [← Fintype.sum_ite_eq' i (fun _ => if i < j then 1 else 0), ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases hk : k = i
  · subst k
    by_cases h : i < j <;> simp [degree, hi, h]
  · simp [setBit_other u true hk, hk]

private def eligible {n : ℕ} (u : Word n) (i : Fin n) : Prop :=
  active u i ∧ (u i).2 = false

local instance {n : ℕ} (u : Word n) (i : Fin n) : Decidable (eligible u i) := by
  unfold eligible
  infer_instance

@[simp] private lemma eligible_setBit_same {n : ℕ} (u : Word n) (i : Fin n) :
    ¬eligible (setBit u i true) i := by
  simp [eligible]

private lemma eligible_setBit_other {n : ℕ} (u : Word n) {i j : Fin n} (h : j ≠ i) :
    eligible (setBit u i true) j ↔ eligible u j := by
  simp [eligible, setBit_other u true h]

private def sign {n : ℕ} (u : Word n) (i : Fin n) : ℚ := (-1) ^ prefixDegree u i

private def step {n : ℕ} (i : Fin n) : Matrix (Word n) (Word n) ℚ :=
  Matrix.of fun v u =>
    if eligible u i then (if v = setBit u i true then sign u i else 0) else 0

private lemma differential_eq_sum (n : ℕ) : differential n = ∑ i : Fin n, step i := by
  classical
  apply Matrix.ext
  intro v u
  rw [Matrix.sum_apply, differential, Matrix.of_apply]
  apply sum_congr rfl
  intro i _
  by_cases h : i.val + 1 < n
  · simp only [Matrix.of_apply, dif_pos h, step, eligible, active, color_eq_iff, sign, setBit]
    by_cases hv : v = Function.update u i ((u i).1, true) <;> simp [hv, and_comm]
  · simp [Matrix.of_apply, step, eligible, active, h]

private lemma step_mul_apply {n : ℕ} (i j : Fin n) (v u : Word n) :
    (step j * step i) v u =
      if eligible u i then step j v (setBit u i true) * sign u i else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : eligible u i
  · simp only [step, Matrix.of_apply, hi, if_true, mul_ite, mul_zero,
      sum_ite_eq', mem_univ]
  · simp [step, hi]

private lemma step_anticomm_of_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    step j * step i = -(step i * step j) := by
  apply Matrix.ext
  intro v u
  rw [Matrix.neg_apply, step_mul_apply, step_mul_apply]
  have hji : ¬ j < i := not_lt_of_ge hij.le
  have hne := ne_of_lt hij
  by_cases hi : eligible u i <;> by_cases hj : eligible u j
  -- The earlier update changes the later prefix degree by one.
  · simp only [hi, hj, if_true, step, Matrix.of_apply, eligible_setBit_other u hne,
      eligible_setBit_other u hne.symm, setBit_comm u hne, sign, prefix_setBit u i j hi.2,
      prefix_setBit u j i hj.2, hij, hji, if_false, add_zero, pow_succ]
    split_ifs <;> ring
  all_goals
    simp [step, hi, hj, eligible_setBit_other u hne, eligible_setBit_other u hne.symm]

private lemma step_anticomm {n : ℕ} (i j : Fin n) : step j * step i = -(step i * step j) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact step_anticomm_of_lt hij
  · apply Matrix.ext
    intro v u
    simp only [Matrix.neg_apply, step_mul_apply]
    by_cases hi : eligible u i <;> simp [step, hi]
  · rw [step_anticomm_of_lt hji, neg_neg]

private theorem square_zero (n : ℕ) : differential n * differential n = 0 := by
  rw [differential_eq_sum, sum_mul]
  simp only [mul_sum]
  have h : (∑ i : Fin n, ∑ j : Fin n, step i * step j) =
      -(∑ i : Fin n, ∑ j : Fin n, step i * step j) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => step_anticomm i j
  apply Matrix.ext
  intro v u
  have hv := congrArg (fun M : Matrix (Word n) (Word n) ℚ => M v u) h
  simp only [Matrix.neg_apply] at hv
  rw [Matrix.zero_apply]
  linarith

private def activeIndices {n : ℕ} (u : Word n) : Finset (Fin n) :=
  univ.filter (active u)

@[simp] private lemma mem_activeIndices {n : ℕ} (u : Word n) (i : Fin n) :
    i ∈ activeIndices u ↔ active u i := by
  simp [activeIndices]

private def bad {n : ℕ} (u : Word n) : Prop := (activeIndices u).Nonempty

local instance {n : ℕ} (u : Word n) : Decidable (bad u) :=
  inferInstanceAs (Decidable (activeIndices u).Nonempty)

private abbrev Bad (n : ℕ) := {u : Word n // bad u}
private abbrev Good (n : ℕ) := {u : Word n // ¬bad u}

private lemma bad_iff {n : ℕ} (u : Word n) : bad u ↔ ∃ i, active u i := by
  simp [bad, Finset.Nonempty]

@[simp] private lemma bad_setBit {n : ℕ} (u : Word n) (i : Fin n) (b : Bool) :
    bad (setBit u i b) ↔ bad u := by
  simp [bad_iff]

private lemma differential_eq_zero {n : ℕ} {v u : Word n} (h : ¬bad v ∨ ¬bad u) :
    differential n v u = 0 := by
  rw [differential_eq_sum, Matrix.sum_apply]
  apply sum_eq_zero
  intro i _
  by_cases he : eligible u i
  · have hb := (bad_iff u).mpr ⟨i, he.1⟩
    have hv : v ≠ setBit u i true := by
      intro hv
      subst v
      exact (by simpa only [bad_setBit, or_self] using h : ¬bad u) hb
    simp [step, he, hv]
  · simp [step, he]

private def selectBad (n : ℕ) : Matrix (Bad n) (Word n) ℚ :=
  (1 : Matrix (Word n) (Word n) ℚ).submatrix Subtype.val id

-- A selector matrix restores the zero columns, as in mo-132242.
private lemma extend_columns {n : ℕ} {ι : Type} (M : Matrix ι (Word n) ℚ)
    (h : ∀ i j, ¬bad j → M i j = 0) :
    M.submatrix id (Subtype.val : Bad n → Word n) * selectBad n = M := by
  apply Matrix.ext
  intro i j
  change (∑ k : Bad n, M i k.val * selectBad n k j) = M i j
  by_cases hj : bad j
  · let j' : Bad n := ⟨j, hj⟩
    rw [sum_eq_single j']
    · change M i j * (1 : Matrix (Word n) (Word n) ℚ) j j = M i j
      simp
    · intro k _ hk
      have hkj : k.val ≠ j := fun hkj => hk (Subtype.ext hkj)
      simp [selectBad, hkj]
    · simp
  · rw [h i j hj]
    apply sum_eq_zero
    intro k _
    have hkj : k.val ≠ j := fun hkj => hj (hkj ▸ k.property)
    simp [selectBad, hkj]

private lemma rank_upper (n : ℕ) : 2 * (differential n).rank ≤ Fintype.card (Bad n) := by
  let D := differential n
  let B : Matrix (Word n) (Bad n) ℚ := D.submatrix id Subtype.val
  let C : Matrix (Bad n) (Word n) ℚ := D.submatrix Subtype.val id
  have hB : B * selectBad n = D :=
    extend_columns D fun _ _ h => differential_eq_zero (Or.inr h)
  have hC : selectBad n * D = C := by
    simpa [selectBad, C] using Matrix.one_submatrix_mul Subtype.val (Equiv.refl (Word n)) D
  have hBC : B * C = 0 := by
    rw [← hC, ← Matrix.mul_assoc, hB]
    exact square_zero n
  have hleB : D.rank ≤ B.rank := hB ▸ Matrix.rank_mul_le_left B (selectBad n)
  have hleC : D.rank ≤ C.rank := by
    have h := extend_columns D.transpose fun _ _ h => differential_eq_zero (Or.inl h)
    have hr := h ▸ Matrix.rank_mul_le_left (D.transpose.submatrix id Subtype.val) (selectBad n)
    change D.transpose.rank ≤ C.transpose.rank at hr
    simpa only [Matrix.rank_transpose] using hr
  have hsum := Matrix.rank_add_rank_le_card_of_mul_eq_zero hBC
  change 2 * D.rank ≤ _
  omega

private def pivot {n : ℕ} (u : Bad n) : Fin n := (activeIndices u.val).min' u.property

private lemma active_pivot {n : ℕ} (u : Bad n) : active u.val (pivot u) :=
  (mem_activeIndices _ _).mp (Finset.min'_mem _ _)

private lemma pivot_eq {n : ℕ} {u v : Bad n}
    (h : ∀ j, active u.val j ↔ active v.val j) : pivot u = pivot v := by
  apply le_antisymm
  · exact Finset.min'_le _ _ ((mem_activeIndices _ _).mpr ((h _).mpr (active_pivot v)))
  · exact Finset.min'_le _ _ ((mem_activeIndices _ _).mpr ((h _).mp (active_pivot u)))

private def withPivot {n : ℕ} (u : Bad n) (b : Bool) : Bad n :=
  ⟨setBit u.val (pivot u) b, (bad_setBit _ _ _).mpr u.property⟩

@[simp] private lemma withPivot_val {n : ℕ} (u : Bad n) (b : Bool) :
    (withPivot u b).val = setBit u.val (pivot u) b := rfl

@[simp] private lemma withPivot_pivot {n : ℕ} (u : Bad n) (b : Bool) :
    pivot (withPivot u b) = pivot u :=
  pivot_eq (active_setBit u.val (pivot u) · b)

@[simp] private lemma withPivot_bit {n : ℕ} (u : Bad n) (b : Bool) :
    ((withPivot u b).val (pivot (withPivot u b))).2 = b := by
  simp

private lemma withPivot_of_bit {n : ℕ} (u : Bad n) {b : Bool}
    (h : (u.val (pivot u)).2 = b) : withPivot u b = u := by
  apply Subtype.ext
  funext k
  by_cases hk : k = pivot u
  · subst k
    simp [← h]
  · simp [setBit_other u.val b hk]

private lemma withPivot_comp {n : ℕ} (u : Bad n) (b c : Bool) :
    withPivot (withPivot u b) c = withPivot u c := by
  apply Subtype.ext
  funext k
  by_cases hk : k = pivot u
  · subst k
    simp
  · simp [setBit_other _ _ hk]

private abbrev Lower (n : ℕ) := {u : Bad n // (u.val (pivot u)).2 = false}

private def badEquiv (n : ℕ) : Bad n ≃ Lower n × Bool where
  toFun u := (⟨withPivot u false, withPivot_bit u false⟩, (u.val (pivot u)).2)
  invFun x := withPivot x.1.val x.2
  left_inv u := by simp only [withPivot_comp, withPivot_of_bit u rfl]
  right_inv := by
    rintro ⟨⟨u, hu⟩, b⟩
    apply Prod.ext
    · exact Subtype.ext ((withPivot_comp u b false).trans (withPivot_of_bit u hu))
    · exact withPivot_bit u b

private lemma card_bad (n : ℕ) : Fintype.card (Bad n) = 2 * Fintype.card (Lower n) := by
  rw [Fintype.card_congr (badEquiv n), Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]

/-- Between these two sets of basis words, only a change at the first active position contributes. -/
private lemma entry_of_pivot_bits {n : ℕ} (v u : Bad n)
    (hv : (v.val (pivot v)).2 = true) (hu : (u.val (pivot u)).2 = false) :
    differential n v.val u.val =
      if v.val = setBit u.val (pivot u) true then sign u.val (pivot u) else 0 := by
  rw [differential_eq_sum, Matrix.sum_apply, sum_eq_single (pivot u)]
  · simp [step, eligible, active_pivot u, hu]
  · intro j _ hj
    have hne : v.val ≠ setBit u.val j true := by
      intro he
      have hp : pivot v = pivot u := pivot_eq fun k => by rw [he, active_setBit]
      have hv' : (v.val (pivot v)).2 = false := by
        rw [hp, he, setBit_other u.val true hj.symm, hu]
      simp [hv] at hv'
    simp [step, hne]
  · simp

private lemma upper_word_injective (n : ℕ) :
    Function.Injective (fun u : Lower n => (withPivot u.val true).val) := by
  intro u v h
  apply Subtype.ext
  have h' := congrArg (withPivot · false) (Subtype.ext h :
    withPivot u.val true = withPivot v.val true)
  simpa only [withPivot_comp, withPivot_of_bit u.val u.property,
    withPivot_of_bit v.val v.property] using h'

-- The diagonal minor gives the lower bound on rank by the diagonal-support count in mo-198407.
private lemma rank_lower (n : ℕ) : Fintype.card (Lower n) ≤ (differential n).rank := by
  let row := fun u : Lower n => (withPivot u.val true).val
  let col := fun u : Lower n => u.val.val
  let w := fun u : Lower n => sign u.val.val (pivot u.val)
  have hminor : (differential n).submatrix row col = Matrix.diagonal w := by
    apply Matrix.ext
    intro x y
    change differential n (withPivot x.val true).val y.val.val = _
    rw [entry_of_pivot_bits _ _ (withPivot_bit _ _) y.property, Matrix.diagonal_apply]
    have he : (withPivot x.val true).val = setBit y.val.val (pivot y.val) true ↔ x = y :=
      (upper_word_injective n).eq_iff
    by_cases hxy : x = y
    · subst y
      simp [w]
    · simp only [he, hxy, if_false]
  have h := Matrix.rank_submatrix_le (differential n) row col
  have hnz (u : Lower n) : w u ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hminor, Matrix.rank_diagonal, Fintype.card_subtype,
    filter_true_of_mem (fun u _ => hnz u)] at h
  exact h

private lemma dimension_eq_card_good (n : ℕ) : homologyDimension n = Fintype.card (Good n) := by
  have hu := rank_upper n
  have hl := rank_lower n
  have hc := card_bad n
  have hr : Fintype.card (Bad n) = 2 * (differential n).rank := by omega
  rw [homologyDimension, ← hr]
  exact (Fintype.card_subtype_compl bad).symm

private def pattern (c : Bool) (k : ℕ) : Bool := if k % 2 = 0 then c else !c

private lemma pattern_succ (c : Bool) (k : ℕ) : pattern c (k + 1) = !(pattern c k) := by
  have h : (k + 1) % 2 = 0 ↔ ¬k % 2 = 0 := by omega
  by_cases hk : k % 2 = 0 <;> simp [pattern, h, hk]

private lemma good_pattern {n : ℕ} (hn : 0 < n) (u : Good n) (i : Fin n) :
    color (u.val i) = pattern (color (u.val ⟨0, hn⟩)) i.val := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => simp [pattern]
  | succ k ih =>
    let j : Fin n := ⟨k, by omega⟩
    have hne : color (u.val j) ≠ color (u.val ⟨k + 1, hk⟩) := by
      intro he
      apply u.property
      refine (bad_iff _).mpr ⟨j, ?_⟩
      simpa [active, j, hk] using he
    change color (u.val ⟨k + 1, hk⟩) = pattern _ (k + 1)
    rw [pattern_succ, ← ih j.isLt]
    change color (u.val ⟨k + 1, hk⟩) = !(color (u.val j))
    cases h₁ : color (u.val j) <;> cases h₂ : color (u.val ⟨k + 1, hk⟩) <;>
      simp_all

private abbrev ColorLetters (c : Bool) := {l : Letter // color l = c}
private abbrev ColorPattern (n : ℕ) (c : Bool) := (i : Fin n) → ColorLetters (pattern c i.val)

private lemma colorPattern_good {n : ℕ} {c : Bool} (w : ColorPattern n c) :
    ¬bad (fun i => (w i).val) := by
  rw [bad_iff]
  rintro ⟨i, hi⟩
  by_cases h : i.val + 1 < n
  · simp only [active, dif_pos h, (w i).property, (w ⟨_, h⟩).property] at hi
    change pattern c i.val = pattern c (i.val + 1) at hi
    rw [pattern_succ] at hi
    cases hc : pattern c i.val <;> simp [hc] at hi
  · simp [active, h] at hi

private def goodColorEquiv (n : ℕ) (hn : 0 < n) (c : Bool) :
    {u : Good n // color (u.val ⟨0, hn⟩) = c} ≃ ColorPattern n c where
  toFun u i := ⟨u.val.val i, (good_pattern hn u.val i).trans (congrArg (pattern · i.val) u.property)⟩
  invFun w := ⟨⟨fun i => (w i).val, colorPattern_good w⟩,
    by simpa [pattern] using (w ⟨0, hn⟩).property⟩
  left_inv _ := rfl
  right_inv w := funext fun _ => Subtype.ext rfl

private lemma card_good_split (n : ℕ) (hn : 0 < n) : Fintype.card (Good n) =
    Fintype.card (ColorPattern n true) + Fintype.card (ColorPattern n false) := by
  let e := (Equiv.sigmaFiberEquiv (fun u : Good n => color (u.val ⟨0, hn⟩))).symm.trans
    (Equiv.sigmaCongrRight (goodColorEquiv n hn))
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp [Fintype.univ_bool, Nat.add_comm]

private lemma card_color_true : Fintype.card (ColorLetters true) = 2 := by decide

private lemma card_color_false : Fintype.card (ColorLetters false) = 4 := by decide

private lemma card_pattern_succ (n : ℕ) (c : Bool) : Fintype.card (ColorPattern (n + 1) c) =
    Fintype.card (ColorPattern n c) * Fintype.card (ColorLetters (pattern c n)) := by
  simp only [Fintype.card_pi, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]

private lemma card_pattern_add_two (n : ℕ) (c : Bool) :
    Fintype.card (ColorPattern (n + 2) c) = 8 * Fintype.card (ColorPattern n c) := by
  rw [card_pattern_succ, card_pattern_succ, pattern_succ]
  cases pattern c n <;> simp [card_color_true, card_color_false] <;> ring

private lemma card_pattern_even (k : ℕ) (c : Bool) :
    Fintype.card (ColorPattern (2 * k) c) = 8 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [show 2 * (k + 1) = 2 * k + 2 by omega,
      card_pattern_add_two, ih, pow_succ, Nat.mul_comm]

private theorem dimension (n : ℕ) (hn : 0 < n) :
    homologyDimension n = if n % 2 = 0 then 2 * 8 ^ (n / 2) else 6 * 8 ^ (n / 2) := by
  rw [dimension_eq_card_good, card_good_split n hn]
  split_ifs with h
  · have hn' : 2 * (n / 2) = n := by omega
    have hc (c : Bool) : Fintype.card (ColorPattern n c) = 8 ^ (n / 2) := by
      conv_lhs => rw [← hn']
      exact card_pattern_even _ _
    rw [hc, hc, two_mul]
  · have hn' : 2 * (n / 2) + 1 = n := by omega
    have hc (c : Bool) : Fintype.card (ColorPattern n c) =
        8 ^ (n / 2) * Fintype.card (ColorLetters c) := by
      conv_lhs => rw [← hn']
      rw [card_pattern_succ, card_pattern_even]
      simp [pattern]
    rw [hc, hc, card_color_true, card_color_false]
    ring

open Filter Topology

private noncomputable def successiveRatio (n : ℕ) : ℝ :=
  (homologyDimension (n + 1) : ℝ) / (homologyDimension n : ℝ)

private lemma successiveRatio_formula (n : ℕ) (hn : 0 < n) :
    successiveRatio n = if n % 2 = 0 then 3 else 8 / 3 := by
  unfold successiveRatio
  rw [dimension n hn, dimension (n + 1) (by omega)]
  have hp : (8 : ℝ) ^ (n / 2) ≠ 0 := by positivity
  by_cases h : n % 2 = 0
  · have hs : (n + 1) % 2 ≠ 0 := by omega
    have hd : (n + 1) / 2 = n / 2 := by omega
    simp only [h, hs, if_true, if_false, hd, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [hp]
    ring
  · have hs : (n + 1) % 2 = 0 := by omega
    have hd : (n + 1) / 2 = n / 2 + 1 := by omega
    simp only [h, hs, if_true, if_false, hd, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      pow_succ]
    field_simp [hp]
    ring

private lemma tendsto_ratio_of_equivalent {C a : ℝ} {b : ℤ} (hC : 0 < C) (ha : 0 < a)
    (h : Asymptotics.IsEquivalent atTop (fun n : ℕ => (homologyDimension n : ℝ))
      (fun n : ℕ => C * a ^ n * (n : ℝ) ^ b)) :
    Tendsto successiveRatio atTop (𝓝 a) := by
  obtain ⟨φ, hφ, hEq⟩ := h.exists_eq_mul
  have hsucc := tendsto_add_atTop_nat 1
  have hφratio : Tendsto (fun n : ℕ => φ (n + 1) / φ n) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Pi.div_def, div_one] using (hφ.comp hsucc).div hφ one_ne_zero
  have hbase : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hpow : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ b) atTop (𝓝 1) := by
    simpa only [one_zpow] using hbase.zpow₀ b (Or.inl one_ne_zero)
  have hprod : Tendsto (fun n : ℕ => (φ (n + 1) / φ n) * (a * (1 + 1 / (n : ℝ)) ^ b))
      atTop (𝓝 a) := by
    simpa only [one_mul, mul_one] using hφratio.mul (hpow.const_mul a)
  refine hprod.congr' ?_
  filter_upwards [hEq, hsucc.eventually hEq, eventually_gt_atTop (0 : ℕ),
    hφ.eventually (eventually_ne_nhds one_ne_zero)] with n hn hnext hpos hφn
  change (homologyDimension n : ℝ) = φ n * (C * a ^ n * (n : ℝ) ^ b) at hn
  change (homologyDimension (n + 1) : ℝ) =
    φ (n + 1) * (C * a ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ b) at hnext
  unfold successiveRatio
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hrewrite : 1 + 1 / (n : ℝ) = ((n : ℝ) + 1) / (n : ℝ) := by
    field_simp
  rw [hn, hnext, hrewrite, div_zpow, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp [hφn, hC.ne', ha.ne', hnR, zpow_ne_zero b hnR]

private theorem no_asymptotic :
    ¬ ∃ (C a : ℝ) (b : ℤ), 0 < C ∧ 0 < a ∧ IsAlgebraic ℚ a ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ => (homologyDimension n : ℝ))
        (fun n : ℕ => C * a ^ n * (n : ℝ) ^ b) := by
  rintro ⟨C, a, b, hC, ha, _, h⟩
  have hratio := tendsto_ratio_of_equivalent hC ha h
  have he : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k ≤ 2 * k; omega) tendsto_id
  have ho : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp he
  have h3 : Tendsto (successiveRatio ∘ fun k : ℕ => 2 * k) atTop (𝓝 3) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    simp [successiveRatio_formula (2 * k) (by omega)]
  have h83 : Tendsto (successiveRatio ∘ fun k : ℕ => 2 * k + 1) atTop (𝓝 (8 / 3)) := by
    refine tendsto_const_nhds.congr' ?_
    apply Eventually.of_forall
    intro k
    simp [successiveRatio_formula (2 * k + 1) (by omega)]
  have h₁ := tendsto_nhds_unique (hratio.comp he) h3
  have h₂ := tendsto_nhds_unique (hratio.comp ho) h83
  norm_num [h₁] at h₂

end OMA.P382510

theorem OMA.solution : type_of% @OMA.S_mo_382510.main :=
  ⟨OMA.P382510.square_zero, OMA.P382510.dimension, OMA.P382510.no_asymptotic⟩
