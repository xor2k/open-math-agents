import OMAStatements.S_arxiv_2307_01356

open Finset
open scoped BigOperators
open OMA.S_arxiv_2307_01356

private noncomputable def blockWeight {k : ℕ} (p : ℝ) (s : Finset (Fin k)) : ℝ :=
  p ^ s.card * (1 - p) ^ (k - s.card)

/-- The weight of a nonempty block is split equally among its elements. -/
private noncomputable def splitWeight {k : ℕ} (p : ℝ) (a : Fin k)
    (s : Finset (Fin k)) : ℝ :=
  if a ∈ s then blockWeight p s / (s.card : ℝ) else 0

private lemma splitWeight_nonneg {k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (a : Fin k) (s : Finset (Fin k)) : 0 ≤ splitWeight p a s := by
  unfold splitWeight blockWeight
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp'
  split <;> positivity

private lemma sum_splitWeight {k : ℕ} (p : ℝ) (s : Finset (Fin k)) :
    (∑ a : Fin k, splitWeight p a s) = if s ≠ ∅ then blockWeight p s else 0 := by
  classical
  by_cases hs : s = ∅
  · simp [hs, splitWeight]
  have hc : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
  rw [if_pos hs]
  simp only [splitWeight, ← Finset.sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, nsmul_eq_mul]
  rw [mul_comm, div_mul_cancel₀ _ hc]

-- adapted from `sum_bernoulli_weight` in proofs/Erdos1036.erdos_1036.variants.alon_hajnal.lean
private lemma sum_blockWeight (k : ℕ) (p : ℝ) :
    (∑ s : Finset (Fin k), blockWeight p s) = 1 := by
  simpa [blockWeight] using Fintype.sum_pow_mul_eq_add_pow (Fin k) p (1 - p)

private lemma sum_nonempty_blockWeight (k : ℕ) (p : ℝ) :
    (∑ s : Finset (Fin k), if s ≠ ∅ then blockWeight p s else 0) = 1 - (1 - p) ^ k := by
  classical
  have h := Finset.sum_erase_add (univ : Finset (Finset (Fin k))) (blockWeight p)
    (mem_univ (∅ : Finset (Fin k)))
  rw [sum_blockWeight] at h
  rw [← Finset.sum_filter]
  simp only [Finset.filter_ne', blockWeight, card_empty, pow_zero, Nat.sub_zero,
    one_mul] at h ⊢
  exact eq_sub_of_add_eq h

/-- Relabeling a block by a transposition preserves its weight. -/
private lemma sum_splitWeight_eq {k : ℕ} (p : ℝ) (a b : Fin k) :
    (∑ s : Finset (Fin k), splitWeight p a s) =
      ∑ s : Finset (Fin k), splitWeight p b s := by
  classical
  let e := Equiv.swap a b
  have he : e.symm b = a := e.symm_apply_eq.mpr (Equiv.swap_apply_left a b).symm
  apply Fintype.sum_equiv e.finsetCongr
  intro s
  simp [splitWeight, blockWeight, Equiv.finsetCongr_apply, Finset.mem_map_equiv, he]

private lemma splitWeight_marginal {k : ℕ} (p : ℝ) (a : Fin k) :
    (∑ s : Finset (Fin k), splitWeight p a s) =
      (1 - (1 - p) ^ k) / (k : ℝ) := by
  have hk : (k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_of_lt a.isLt).ne'
  apply (eq_div_iff hk).mpr
  calc
    (∑ s : Finset (Fin k), splitWeight p a s) * (k : ℝ) =
        ∑ b : Fin k, ∑ s : Finset (Fin k), splitWeight p b s := by
      simp_rw [sum_splitWeight_eq p _ a]
      rw [Finset.sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, mul_comm]
    _ = 1 - (1 - p) ^ k := by
      rw [Finset.sum_comm]
      simp_rw [sum_splitWeight]
      exact sum_nonempty_blockWeight k p

private lemma prod_blockWeight {n k : ℕ} (p : ℝ) (x : Fin n → Finset (Fin k)) :
    (∏ i, blockWeight p (x i)) =
      p ^ (∑ i, (x i).card) * (1 - p) ^ (n * k - ∑ i, (x i).card) := by
  have hcard : ∀ i ∈ (univ : Finset (Fin n)), (x i).card ≤ k := by
    intro i _
    simpa using Finset.card_le_univ (x i)
  unfold blockWeight
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    Finset.sum_tsub_distrib _ hcard]
  simp

private lemma mem_upClosure_embed {n k : ℕ} (A : Finset (Fin n → Fin k))
    (x : Fin n → Finset (Fin k)) :
    x ∈ upClosure (embed A) ↔ ∃ z ∈ A, ∀ i, z i ∈ x i := by
  classical
  simp only [upClosure, embed, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, hsub⟩
    exact ⟨z, hz, fun i => singleton_subset_iff.mp (hsub i)⟩
  · rintro ⟨z, hz, hx⟩
    exact ⟨_, ⟨z, hz, rfl⟩, fun i => singleton_subset_iff.mpr (hx i)⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_01356.main := by
  classical
  intro k n p hp hp' A
  let q := 1 - (1 - p) ^ k
  let B := upClosure (embed A)
  change (A.card : ℝ) / (k : ℝ) ^ n ≤ muP n k p B / q ^ n
  by_cases hzero : k = 0 ∧ n ≠ 0
  · obtain ⟨rfl, hn⟩ := hzero
    simp [q, zero_pow hn]
  have hden : 0 < (k : ℝ) ^ n ∧ 0 < q ^ n := by
    by_cases hn : n = 0
    · simp [hn]
    have hk : 0 < k := Nat.pos_of_ne_zero (fun hk => hzero ⟨hk, hn⟩)
    have hq : 0 < q := sub_pos.mpr
      (pow_lt_one₀ (sub_nonneg.mpr hp') (by linarith) hk.ne')
    exact ⟨pow_pos (by exact_mod_cast hk) _, pow_pos hq _⟩
  let joint (z : Fin n → Fin k) (x : Fin n → Finset (Fin k)) : ℝ :=
    ∏ i, splitWeight p (z i) (x i)
  -- A word in A can receive weight only from its up-closure.
  have hword (z : Fin n → Fin k) (hz : z ∈ A) :
      (∑ x ∈ B, joint z x) = (q / (k : ℝ)) ^ n := by
    have hsupport (x : Fin n → Finset (Fin k)) (hx : x ∉ B) : joint z x = 0 := by
      have h : ¬ ∀ i, z i ∈ x i :=
        fun h => hx ((mem_upClosure_embed A x).mpr ⟨z, hz, h⟩)
      obtain ⟨i, hi⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (mem_univ i) (by simp [splitWeight, hi])
    rw [Finset.sum_subset (subset_univ B) (fun x _ hx => hsupport x hx)]
    change (∑ x : Fin n → Finset (Fin k), ∏ i, splitWeight p (z i) (x i)) = _
    rw [← Fintype.prod_sum]
    simp [splitWeight_marginal, q, div_pow]
  -- Every block in B is nonempty, so summing over all words recovers its weight.
  have hblock (x : Fin n → Finset (Fin k)) (hx : x ∈ B) :
      (∑ z : Fin n → Fin k, joint z x) = ∏ i, blockWeight p (x i) := by
    obtain ⟨z, _, hz⟩ := (mem_upClosure_embed A x).mp hx
    change (∑ z : Fin n → Fin k, ∏ i, splitWeight p (z i) (x i)) = _
    rw [← Fintype.prod_sum (fun i a => splitWeight p a (x i))]
    apply Finset.prod_congr rfl
    intro i _
    rw [sum_splitWeight, if_pos (Finset.ne_empty_of_mem (hz i))]
  have hmass : (A.card : ℝ) * (q / (k : ℝ)) ^ n ≤ muP n k p B := by
    calc
      (A.card : ℝ) * (q / (k : ℝ)) ^ n = ∑ z ∈ A, ∑ x ∈ B, joint z x := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun z hz => (hword z hz).symm
      _ = ∑ x ∈ B, ∑ z ∈ A, joint z x := Finset.sum_comm
      _ ≤ ∑ x ∈ B, ∑ z : Fin n → Fin k, joint z x := by
        refine Finset.sum_le_sum fun x _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ A) fun z _ _ => ?_
        exact Finset.prod_nonneg fun i _ => splitWeight_nonneg hp.le hp' (z i) (x i)
      _ = muP n k p B := by
        exact Finset.sum_congr rfl fun x hx => (hblock x hx).trans (prod_blockWeight p x)
  rw [div_pow, ← mul_div_assoc] at hmass
  exact (div_le_div_iff₀ hden.1 hden.2).mpr ((div_le_iff₀ hden.1).mp hmass)
