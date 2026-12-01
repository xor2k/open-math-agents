import OMAStatements.S_mo_82892

namespace OMA.P_mo_82892

open Finset OMA.S_mo_82892

-- Each term of the determinant expansion uses at most one variable per column.
-- On restricting the assignment to a set, only terms supported within that set survive.
private theorem sparse_restriction {n : ℕ} {K : Type*} [CommRing K]
    (A : Index n → Fin n → Fin n → K) (x : Index n → K)
    (hx : (pencil A x).det ≠ 0) :
    ∃ s : Finset (Index n), s.card ≤ n ∧
      (pencil A (fun i => if i ∈ s then x i else 0)).det ≠ 0 := by
  classical
  let indices (f : Fin n → Index n) : Finset (Index n) := univ.image f
  let term (σ : Equiv.Perm (Fin n)) (f : Fin n → Index n) : K :=
    (Equiv.Perm.sign σ : ℤ) * ∏ j, x (f j) * A (f j) (σ j) j
  let coeff (s : Finset (Index n)) : K :=
    ∑ σ : Equiv.Perm (Fin n), ∑ f ∈ univ with indices f = s, term σ f
  have expand (s : Finset (Index n)) :
      (pencil A (fun i => if i ∈ s then x i else 0)).det = ∑ t ∈ s.powerset, coeff t := by
    calc
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ f ∈ univ with indices f ∈ s.powerset, term σ f := by
        rw [Matrix.det_apply']
        refine sum_congr rfl fun σ _ => ?_
        simp only [pencil, Fintype.prod_sum, mul_sum, sum_filter, mem_powerset, term]
        refine sum_congr rfl fun f _ => ?_
        by_cases hf : indices f ⊆ s
        · rw [if_pos hf]
          congr 1
          refine prod_congr rfl fun j _ => ?_
          rw [if_pos (hf (mem_image_of_mem f (mem_univ j)))]
        · rw [if_neg hf]
          obtain ⟨i, hi, his⟩ := not_subset.mp hf
          obtain ⟨j, _, rfl⟩ := mem_image.mp hi
          exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) (by simp [his]))
      _ = _ := by
        change _ = ∑ t ∈ s.powerset, ∑ σ : Equiv.Perm (Fin n),
          ∑ f ∈ univ with indices f = t, term σ f
        rw [sum_comm (s := s.powerset)]
        exact sum_congr rfl fun σ _ =>
          (sum_fiberwise_eq_sum_filter univ s.powerset indices (term σ)).symm
  let nonzero := (univ : Finset (Index n)).powerset.filter (fun s => coeff s ≠ 0)
  have hnonempty : nonzero.Nonempty := by
    by_contra h
    apply hx
    have hu := expand (univ : Finset (Index n))
    simp only [mem_univ, if_true] at hu
    rw [hu]
    exact sum_eq_zero fun t ht => by
      by_contra hc
      exact h ⟨t, mem_filter.mpr ⟨ht, hc⟩⟩
  -- A smallest set with nonzero coefficient has zero coefficients on all proper subsets.
  obtain ⟨s, hs, hmin⟩ := exists_min_image nonzero Finset.card hnonempty
  have hcoeff : coeff s ≠ 0 := (mem_filter.mp hs).2
  have hcard : s.card ≤ n := by
    by_contra! h
    apply hcoeff
    apply sum_eq_zero
    intro σ _
    apply sum_eq_zero
    intro f hf
    have he : indices f = s := (mem_filter.mp hf).2
    have hc : (indices f).card ≤ n := by
      simpa only [Fintype.card_fin, card_univ] using
        (card_image_le (s := (univ : Finset (Fin n))) (f := f))
    exact (h.not_ge (he ▸ hc)).elim
  refine ⟨s, hcard, ?_⟩
  rw [expand s, sum_eq_single s]
  · exact hcoeff
  · intro t ht hts
    by_contra hc
    have ht' : t ∈ nonzero := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ t), hc⟩
    have hproper : t ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ht, hts⟩
    exact (card_lt_card hproper).not_ge (hmin t ht')
  · simp

private theorem encode_restriction {n : ℕ} {K : Type*} [AddCommMonoid K]
    (x : Index n → K) (s : Finset (Index n)) (hs : s.card ≤ n) :
    ∃ w : Code n K, decode w = fun i => if i ∈ s then x i else 0 := by
  classical
  obtain ⟨e⟩ : Nonempty (s ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe, Fintype.card_fin])
  let encode (a : s) : Option (Index n × K) := some (a, x a)
  let w : Code n K := Function.extend e encode (fun _ => none)
  refine ⟨w, funext fun i => ?_⟩
  let value (o : Option (Index n × K)) : K :=
    match o with
    | none => 0
    | some (t, a) => if t = i then a else 0
  change (∑ j, value (w j)) = _
  calc
    _ = ∑ j ∈ univ.image e, value (w j) := by
      symm
      refine sum_subset (subset_univ _) fun j _ hj => ?_
      have he : ¬∃ a, e a = j := by simpa using hj
      change value (Function.extend e encode (fun _ => none) j) = 0
      rw [Function.extend_apply' _ _ _ he]
    _ = ∑ a : s, if (a : Index n) = i then x a else 0 := by
      rw [sum_image e.injective.injOn]
      simp only [w, e.injective.extend_apply, encode, value]
    _ = _ := by
      rw [← sum_subtype s (fun _ => Iff.rfl) (fun a => if a = i then x a else 0), sum_ite_eq']

private theorem count_bound {n q a : ℕ} (hq : 2 ≤ q) (ha : n < q ^ a) :
    (n * n * q + 1) ^ n ≤ q ^ ((2 * a + 1) * n) := by
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have hsq : n * n < q ^ a * q ^ a :=
    (Nat.mul_le_mul_right n ha.le).trans_lt
      (Nat.mul_lt_mul_of_pos_left ha (by positivity))
  have hmul := Nat.mul_lt_mul_of_pos_right hsq (show 0 < q by omega)
  rw [← pow_add, ← two_mul, ← pow_succ] at hmul
  exact hmul

end OMA.P_mo_82892

open OMA.S_mo_82892 OMA.P_mo_82892 in
theorem OMA.solution : type_of% @OMA.S_mo_82892.main := by
  intro n K _ _
  have hcard : Fintype.card (Code n K) = (n * n * Fintype.card K + 1) ^ n := by
    simp [Code, Index]
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  refine ⟨?_, hcard, ?_, ?_⟩
  · intro A
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨s, hs, hdet⟩ := sparse_restriction A x hx
      obtain ⟨w, hw⟩ := encode_restriction x s hs
      exact ⟨w, hw ▸ hdet⟩
    · rintro ⟨w, hw⟩
      exact ⟨decode w, hw⟩
  · rw [hcard, show 2 * n.log2 + 3 = 2 * (n.log2 + 1) + 1 by omega]
    apply count_bound hq
    have hn : n < 2 ^ (n.log2 + 1) := by
      rw [Nat.log2_eq_log_two]
      exact Nat.lt_pow_succ_log_self (by decide) n
    exact hn.trans_le (Nat.pow_le_pow_left hq _)
  · rw [hcard, show 4 * n.sqrt + 5 = 2 * (2 * (n.sqrt + 1)) + 1 by omega]
    apply count_bound hq
    have hs : n.sqrt + 1 ≤ Fintype.card K ^ (n.sqrt + 1) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hq _)
    rw [two_mul, pow_add]
    exact (Nat.lt_succ_sqrt n).trans_le (Nat.mul_le_mul hs hs)
