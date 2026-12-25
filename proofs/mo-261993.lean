import OMAStatements.S_mo_261993

open OMA.S_mo_261993

namespace OMA.P261993

open Finset

section general
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {P : Matrix Ω Ω ℝ}

theorem reach_succ (T : ℕ) (x : Ω) (L : Finset Ω) : reach P (T + 1) x L = ∑ y, P x y * reach P T y L := by
  unfold reach
  rw [pow_succ']
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm

theorem reach_zero (x : Ω) (L : Finset Ω) : reach P 0 x L = if x ∈ L then 1 else 0 := by
  unfold reach
  rw [pow_zero]
  simp only [Matrix.one_apply]
  exact Finset.sum_ite_eq L x _

theorem reach_nonneg (hP : IsStochastic P) (L : Finset Ω) (T : ℕ) : ∀ x, 0 ≤ reach P T x L := by
  induction T with
  | zero => intro x; rw [reach_zero]; split_ifs <;> norm_num
  | succ T ih =>
    intro x
    rw [reach_succ]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hP.1 x y) (ih y)

theorem reach_le_one (hP : IsStochastic P) (L : Finset Ω) (T : ℕ) : ∀ x, reach P T x L ≤ 1 := by
  induction T with
  | zero => intro x; rw [reach_zero]; split_ifs <;> norm_num
  | succ T ih =>
    intro x
    rw [reach_succ, ← hP.2 x]
    exact Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (hP.1 x y) (ih y)

/-- success probability of the ideal chain with `j` stages to go -/
noncomputable def G (p : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | t + 1, j + 1 => p * G p t j + (1 - p) * G p t (j + 1)

theorem G_zero (p : ℝ) (t : ℕ) : G p t 0 = 1 := by cases t <;> rfl

theorem G_succ (p : ℝ) (t j : ℕ) : G p (t + 1) (j + 1) = p * G p t j + (1 - p) * G p t (j + 1) := rfl

variable {p : ℝ}

theorem G_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) (t : ℕ) : ∀ j, 0 ≤ G p t j := by
  induction t with
  | zero => intro j; cases j <;> simp [G]
  | succ t ih =>
    intro j
    cases j with
    | zero => rw [G_zero]; norm_num
    | succ j =>
      rw [G_succ]
      exact add_nonneg (mul_nonneg h0 (ih j)) (mul_nonneg (by linarith) (ih _))

theorem G_anti (h0 : 0 ≤ p) (h1 : p ≤ 1) (t : ℕ) : ∀ j, G p t (j + 1) ≤ G p t j := by
  induction t with
  | zero => intro j; cases j <;> simp [G]
  | succ t ih =>
    intro j
    have hle : G p (t + 1) (j + 1) ≤ G p t j := by
      rw [G_succ]
      nlinarith [ih j]
    cases j with
    | zero => rw [G_zero] at hle ⊢; exact hle
    | succ j =>
      rw [G_succ p t (j + 1), G_succ p t j]
      have h2 := mul_le_mul_of_nonneg_left (ih j) h0
      have h3 := mul_le_mul_of_nonneg_left (ih (j + 1)) (by linarith : (0 : ℝ) ≤ 1 - p)
      linarith

theorem G_mono (h0 : 0 ≤ p) (h1 : p ≤ 1) (t j : ℕ) : G p t j ≤ G p (t + 1) j := by
  cases j with
  | zero => rw [G_zero, G_zero]
  | succ j =>
    rw [G_succ]
    nlinarith [G_anti h0 h1 t j]

theorem G_mono' (h0 : 0 ≤ p) (h1 : p ≤ 1) (t m j : ℕ) : G p t j ≤ G p (t + m) j := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact ih.trans (G_mono h0 h1 (t + m) j)

theorem G_block (h0 : 0 ≤ p) (h1 : p ≤ 1) (t j m : ℕ) :
    (1 - (1 - p) ^ m) * G p t j ≤ G p (t + m) (j + 1) := by
  induction m with
  | zero => simpa using G_nonneg h0 h1 t (j + 1)
  | succ m ih =>
    rw [← add_assoc, G_succ]
    have h2 := mul_le_mul_of_nonneg_left (G_mono' h0 h1 t m j) h0
    have h3 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ 1 - p)
    calc _ = p * G p t j + (1 - p) * ((1 - (1 - p) ^ m) * G p t j) := by ring
      _ ≤ _ := add_le_add h2 h3

theorem G_bound (h0 : 0 ≤ p) (h1 : p ≤ 1) (m j : ℕ) : (1 - (1 - p) ^ m) ^ j ≤ G p (j * m) j := by
  induction j with
  | zero => rw [G_zero, pow_zero]
  | succ j ih =>
    have h2 : (0 : ℝ) ≤ 1 - (1 - p) ^ m := by
      have := pow_le_one₀ (n := m) (by linarith : (0 : ℝ) ≤ 1 - p) (by linarith)
      linarith
    rw [Nat.succ_mul, pow_succ, mul_comm]
    exact (mul_le_mul_of_nonneg_left ih h2).trans (G_block h0 h1 _ _ _)

theorem ladder (hP : IsStochastic P) (n : ℕ) (S : ℕ → Finset Ω) (e : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (he : 0 ≤ e)
    (hS : IsLadder P n S p e) (t : ℕ) : ∀ k j, k + j = n → ∀ x ∈ S k, G p t j - t * e ≤ reach P t x (S n) := by
  induction t with
  | zero =>
    intro k j hkj x hx
    cases j with
    | zero =>
      have : k = n := by omega
      subst this
      rw [reach_zero, if_pos hx, G_zero]
      simp
    | succ j =>
      have := reach_nonneg hP (S n) 0 x
      simpa [G] using this
  | succ t ih =>
    intro k j hkj x hx
    have hr := reach_nonneg hP (S n) t
    have hte : (0 : ℝ) ≤ t * e := by positivity
    have hl := hS.longevity k (by omega) x hx
    rw [reach_succ]
    have key : ∀ h : Ω → ℝ, (∀ y, h y - t * e ≤ reach P t y (S n)) →
        (∑ y, P x y * h y) - t * e ≤ ∑ y, P x y * reach P t y (S n) := by
      intro h hh
      calc (∑ y, P x y * h y) - t * e = ∑ y, P x y * (h y - t * e) := by
            simp only [mul_sub, Finset.sum_sub_distrib]
            rw [← Finset.sum_mul, hP.2 x, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hh y) (hP.1 x y)
    have hsum : ∀ (A : Finset Ω) (c : ℝ), ∑ y, P x y * (if y ∈ A then c else 0) = (∑ y ∈ A, P x y) * c := by
      intro A c
      simp only [mul_ite, mul_zero]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_mul]
    push_cast
    cases j with
    | zero =>
      have : k = n := by omega
      subst this
      have h2 := key (fun y => if y ∈ S k then 1 else 0) (by
        intro y
        by_cases hy : y ∈ S k
        · have := ih k 0 rfl y hy
          rw [G_zero] at this
          simpa only [if_pos hy] using this
        · simp only [if_neg hy]
          linarith [hr y])
      rw [hsum] at h2
      rw [G_zero]
      linarith
    | succ j =>
      have hk : k < n := by omega
      have ha := hS.advance k hk x hx
      have hG := G_anti h0 h1 t j
      have hG0 := G_nonneg h0 h1 t (j + 1)
      have hG1 : G p t (j + 1) ≤ 1 := by
        have : ∀ i, G p t i ≤ 1 := by
          intro i
          induction i with
          | zero => rw [G_zero]
          | succ i ih => exact (G_anti h0 h1 t i).trans ih
        exact this _
      have h2 := key (fun y => (if y ∈ S k then G p t (j + 1) else 0) +
          (if y ∈ S (k + 1) then G p t j - G p t (j + 1) else 0)) (by
        intro y
        by_cases hy : y ∈ S (k + 1)
        · have := ih (k + 1) j (by omega) y hy
          simp only [if_pos hy, if_pos (hS.decreasing k hk hy)]
          linarith
        · simp only [if_neg hy, add_zero]
          by_cases hy' : y ∈ S k
          · simp only [if_pos hy']
            exact ih k (j + 1) hkj y hy'
          · simp only [if_neg hy']
            linarith [hr y])
      simp only [mul_add, Finset.sum_add_distrib] at h2
      rw [hsum, hsum] at h2
      rw [G_succ]
      have h3 := mul_le_mul_of_nonneg_right ha (sub_nonneg.2 hG)
      have h4 := mul_le_mul_of_nonneg_right hl hG0
      have h5 := mul_le_mul_of_nonneg_left hG1 he
      linarith

theorem direct (hP : IsStochastic P) (L : Finset Ω) (q : ℝ) (hq : 0 ≤ q) (h : ∀ x ∉ L, ∑ y ∈ L, P x y ≤ q)
    (T : ℕ) : ∀ A ∉ L, reach P T A L ≤ T * q := by
  induction T with
  | zero => intro A hA; rw [reach_zero, if_neg hA]; simp
  | succ T ih =>
    intro A hA
    have hTq : (0 : ℝ) ≤ T * q := by positivity
    rw [reach_succ]
    calc ∑ y, P A y * reach P T y L ≤ ∑ y, ((if y ∈ L then P A y else 0) + P A y * (T * q)) := by
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases hy : y ∈ L
          · rw [if_pos hy]
            have h1 := mul_le_mul_of_nonneg_left (reach_le_one hP L T y) (hP.1 A y)
            have h2 := mul_nonneg (hP.1 A y) hTq
            linarith
          · rw [if_neg hy, zero_add]
            exact mul_le_mul_of_nonneg_left (ih y hy) (hP.1 A y)
      _ = ∑ y ∈ L, P A y + T * q := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_mul, hP.2 A, one_mul]
      _ ≤ _ := by
          push_cast
          linarith [h A hA]

end general

section parts
variable {n : ℕ} {p : ℝ}

theorem weight_sum : ∑ R : Finset (Fin n), p ^ R.card * (1 - p) ^ (n - R.card) = 1 := by
  rw [Fin.sum_pow_mul_eq_add_pow]
  simp

theorem weight_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) (R : Finset (Fin n)) : 0 ≤ p ^ R.card * (1 - p) ^ (n - R.card) :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

theorem parts_sum (keep : Prop) [Decidable keep] (X : Finset (Fin n)) (A : Finset (Finset (Fin n))) :
    ∑ Y ∈ A, parts n p keep X Y = ∑ R : Finset (Fin n), p ^ R.card * (1 - p) ^ (n - R.card) *
      (if (if X = Finset.univ ∨ keep then X ∪ R else R) ∈ A then 1 else 0) := by
  unfold parts
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [← Finset.mul_sum, Finset.sum_ite_eq]

theorem parts_stoch (h0 : 0 ≤ p) (h1 : p ≤ 1) (keep : Prop) [Decidable keep] : IsStochastic (parts n p keep) := by
  constructor
  · intro X Y
    refine Finset.sum_nonneg fun R _ => mul_nonneg (weight_nonneg h0 h1 R) ?_
    split_ifs <;> norm_num
  · intro X
    rw [parts_sum]
    simp only [Finset.mem_univ, if_true, mul_one]
    exact weight_sum

theorem weight_avoid (i : Fin n) :
    ∑ R ∈ (Finset.univ.erase i).powerset, p ^ R.card * (1 - p) ^ (n - R.card) = 1 - p := by
  have hn : 0 < n := i.pos
  have hc : (Finset.univ.erase i : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have h := Finset.sum_pow_mul_eq_add_pow p (1 - p) (Finset.univ.erase i : Finset (Fin n))
  rw [hc, add_sub_cancel, one_pow] at h
  calc _ = ∑ R ∈ (Finset.univ.erase i).powerset, (1 - p) * (p ^ R.card * (1 - p) ^ (n - 1 - R.card)) := by
        refine Finset.sum_congr rfl fun R hR => ?_
        have h2 := Finset.card_le_card (Finset.mem_powerset.1 hR)
        rw [hc] at h2
        rw [show n - R.card = (n - 1 - R.card) + 1 by omega, pow_succ]
        ring
    _ = _ := by rw [← Finset.mul_sum, h, mul_one]

theorem weight_hit (i : Fin n) :
    ∑ R : Finset (Fin n), p ^ R.card * (1 - p) ^ (n - R.card) * (if i ∈ R then 1 else 0) = p := by
  have h1 := weight_sum (n := n) (p := p)
  have h2 := weight_avoid (p := p) i
  have h3 : ∑ R : Finset (Fin n), p ^ R.card * (1 - p) ^ (n - R.card) * (if i ∈ R then (0 : ℝ) else 1) = 1 - p := by
    refine Eq.trans ?_ h2
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext R
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset, Finset.subset_erase,
      Finset.subset_univ]
  have h4 : ∑ R : Finset (Fin n), p ^ R.card * (1 - p) ^ (n - R.card) * (if i ∈ R then 1 else 0) +
      ∑ R : Finset (Fin n), p ^ R.card * (1 - p) ^ (n - R.card) * (if i ∈ R then (0 : ℝ) else 1) = 1 := by
    rw [← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun R _ => ?_) h1
    split_ifs <;> ring
  linarith

theorem parts_ladder (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsLadder (parts n p True) n (fun k => Finset.univ.filter fun X : Finset (Fin n) => k ≤ X.card) p 0 := by
  have hall : ∀ k (X : Finset (Fin n)), k ≤ X.card →
      ∑ Y ∈ Finset.univ.filter (fun X : Finset (Fin n) => k ≤ X.card), parts n p True X Y = 1 := by
    intro k X hX
    rw [parts_sum]
    refine Eq.trans (Finset.sum_congr rfl fun R _ => ?_) (weight_sum (n := n) (p := p))
    rw [if_pos (Or.inr trivial), if_pos, mul_one]
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hX.trans (Finset.card_le_card Finset.subset_union_left)⟩
  constructor
  · intro k _ X hX
    rw [Finset.mem_filter] at hX ⊢
    exact ⟨hX.1, by omega⟩
  · intro k hk X hX
    rw [Finset.mem_filter] at hX
    by_cases hc : k + 1 ≤ X.card
    · rw [hall _ X hc]
      exact h1
    · have hne : X ≠ Finset.univ := by
        rintro rfl
        rw [Finset.card_univ, Fintype.card_fin] at hc
        omega
      obtain ⟨i, hi⟩ : ∃ i, i ∉ X := by
        by_contra hcon
        push Not at hcon
        exact hne (Finset.eq_univ_iff_forall.2 hcon)
      rw [parts_sum]
      calc p = _ := (weight_hit (p := p) i).symm
        _ ≤ _ := by
          refine Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg h0 h1 R)
          rw [if_pos (Or.inr trivial)]
          by_cases hR : i ∈ R
          · rw [if_pos hR, if_pos]
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have h2 : insert i X ⊆ X ∪ R := by
              intro z hz
              rw [Finset.mem_insert] at hz
              rw [Finset.mem_union]
              rcases hz with rfl | hz
              · exact Or.inr hR
              · exact Or.inl hz
            have h3 := Finset.card_le_card h2
            rw [Finset.card_insert_of_notMem hi] at h3
            omega
          · rw [if_neg hR]
            split_ifs <;> norm_num
  · intro k _ X hX
    rw [Finset.mem_filter] at hX
    rw [hall k X hX.2]
    norm_num

theorem parts_direct (X : Finset (Fin n)) (hX : X ∉ ({Finset.univ} : Finset (Finset (Fin n)))) :
    ∑ Y ∈ ({Finset.univ} : Finset (Finset (Fin n))), parts n p False X Y ≤ p ^ n := by
  rw [Finset.mem_singleton] at hX
  have hX' : ¬ (X = Finset.univ ∨ False) := by
    rintro (h | h)
    · exact hX h
    · exact h
  rw [parts_sum]
  apply le_of_eq
  rw [Finset.sum_eq_single Finset.univ]
  · rw [if_neg hX', if_pos (Finset.mem_singleton_self _), Finset.card_univ, Fintype.card_fin,
      Nat.sub_self, pow_zero, mul_one, mul_one]
  · intro R _ hR
    rw [if_neg hX', if_neg (fun h => hR (Finset.mem_singleton.1 h)), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem filter_top : (Finset.univ.filter fun X : Finset (Fin n) => n ≤ X.card) = {Finset.univ} := by
  ext X
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    apply Finset.eq_univ_of_card
    rw [Fintype.card_fin]
    exact le_antisymm (by simpa using Finset.card_le_univ X) h
  · rintro rfl
    exact ⟨Finset.mem_univ _, by simp⟩

end parts

theorem gap (n : ℕ) (hn : 1 < n) (d : ℝ) (hd : 0 < d) : ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧
      IsStochastic (parts n p True) ∧ IsStochastic (parts n p False) ∧ ∃ T : ℕ,
        1 - d ≤ reach (parts n p True) T ∅ {Finset.univ} ∧ reach (parts n p False) T ∅ {Finset.univ} ≤ d := by
  obtain ⟨c, hc⟩ := exists_nat_ge ((n : ℝ) / d)
  obtain ⟨N0, hN0⟩ := exists_nat_ge ((n : ℝ) * c / d)
  let N : ℕ := N0 + 1
  have hN : (0 : ℝ) < N := by positivity
  have hN1 : (1 : ℝ) ≤ N := by simp [N]
  let p : ℝ := 1 / N
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one hN]
    exact hN1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine ⟨p, hp0, hp1, parts_stoch hp0.le hp1 _, parts_stoch hp0.le hp1 _, n * (N * c), ?_, ?_⟩
  · have h1 := ladder (parts_stoch hp0.le hp1 True) n _ 0 hp0.le hp1 le_rfl (parts_ladder hp0.le hp1) (n * (N * c)) 0 n
      (zero_add n) ∅ (by simp)
    rw [filter_top, mul_zero, sub_zero] at h1
    refine le_trans ?_ ((G_bound hp0.le hp1 (N * c) n).trans h1)
    have h2 : (1 - p) ^ (N * c) ≤ 1 / (c + 1) := by
      have h3 : 1 - p ≤ Real.exp (-p) := Real.one_sub_le_exp_neg p
      calc (1 - p) ^ (N * c) ≤ Real.exp (-p) ^ (N * c) := pow_le_pow_left₀ (by linarith) h3 _
        _ = Real.exp (-c) := by
            rw [← Real.exp_nat_mul]
            congr 1
            push_cast
            simp only [p]
            field_simp
        _ ≤ _ := by
            rw [Real.exp_neg, ← one_div]
            exact one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp _)
    have h4 : (n : ℝ) * (1 / (c + 1)) ≤ d := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hd] at hc
      nlinarith
    have h5 : (0 : ℝ) ≤ (1 - p) ^ (N * c) := pow_nonneg (by linarith) _
    have h6 : (1 - p) ^ (N * c) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h7 := one_add_mul_le_pow (a := -(1 - p) ^ (N * c)) (by linarith) n
    have h8 := mul_le_mul_of_nonneg_left h2 hn0.le
    calc 1 - d ≤ 1 + n * -(1 - p) ^ (N * c) := by linarith
      _ ≤ _ := h7
      _ = _ := by rw [← sub_eq_add_neg]
  · have h1 := direct (parts_stoch hp0.le hp1 False) {Finset.univ} (p ^ n) (by positivity) parts_direct (n * (N * c)) ∅ (by
      rw [Finset.mem_singleton]
      intro h
      have := congrArg Finset.card h
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_empty] at this
      omega)
    refine h1.trans ?_
    have h2 : p ^ n ≤ p ^ 2 := pow_le_pow_of_le_one hp0.le hp1 hn
    have h3 : (n : ℝ) * c ≤ d * N := by
      rw [div_le_iff₀ hd] at hN0
      have : (N : ℝ) = N0 + 1 := by simp [N]
      rw [this]
      nlinarith
    have h4 : ((n * (N * c) : ℕ) : ℝ) * p ^ 2 = n * c / N := by
      push_cast
      simp only [p]
      field_simp
    calc ((n * (N * c) : ℕ) : ℝ) * p ^ n ≤ ((n * (N * c) : ℕ) : ℝ) * p ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = n * c / N := h4
      _ ≤ d := by rw [div_le_iff₀ hN]; exact h3

end OMA.P261993

theorem OMA.solution : type_of% @OMA.S_mo_261993.main := by
  refine ⟨?_, ?_, OMA.P261993.gap⟩
  · intro Ω _ _ P hP n S p e h0 h1 he hS m A hA
    have h2 := OMA.P261993.ladder hP n S e h0 h1 he hS (n * m) 0 n (zero_add n) A hA
    have h3 := OMA.P261993.G_bound h0 h1 m n
    linarith
  · intro Ω _ _ P hP L q hq h T A hA
    exact OMA.P261993.direct hP L q hq h T A hA
