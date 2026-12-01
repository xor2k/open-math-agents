import OMAStatements.S_mo_136499

open scoped BigOperators
open OMA.S_mo_136499
open Equiv Equiv.Perm Finset

/-!
Following Vidit Nanda's subpartition criterion, group the permutation pairs by their two
cycle partitions and weight each pair of partitions by its probability.
-/

private lemma submultiset_of_map {ι κ : Type*} (f : ι → κ) {a : Multiset κ}
    {b : Multiset ι} (h : a ≤ b.map f) : ∃ c ≤ b, c.map f = a := by
  induction a using Multiset.induction_on generalizing b with
  | empty => exact ⟨0, Multiset.zero_le _, rfl⟩
  | cons x a ih =>
    have hx : x ∈ b.map f := Multiset.mem_of_le h (Multiset.mem_cons_self _ _)
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨b', rfl⟩ := Multiset.exists_cons_of_mem hy
    rw [Multiset.map_cons, Multiset.cons_le_cons_iff] at h
    obtain ⟨c, hc, rfl⟩ := ih h
    exact ⟨y ::ₘ c, Multiset.cons_le_cons _ hc, Multiset.map_cons _ _ _⟩

section Cycles

variable {α : Type*} [Fintype α] [DecidableEq α]

private abbrev CycleIndex (σ : Perm α) := Function.fixedPoints σ ⊕ σ.cycleFactorsFinset

-- The cycle labels and their same-cycle criterion are adapted from `cycleLabel` and `label_eq` in arxiv-2505.03665.lean.
private def cycleLabel (σ : Perm α) (x : α) : CycleIndex σ :=
  if h : σ x = x then .inl ⟨x, h⟩
  else .inr ⟨σ.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr h)⟩

private lemma cycleLabel_eq_iff (σ : Perm α) (x y : α) :
    cycleLabel σ x = cycleLabel σ y ↔ σ.SameCycle x y := by
  by_cases hx : σ x = x <;> by_cases hy : σ y = y
  · simp [cycleLabel, hx, hy]
    exact ⟨fun h => (congrArg Subtype.val h).sameCycle σ,
      fun h => Subtype.ext (h.eq_of_left hx)⟩
  · simp [cycleLabel, hx, hy]
    exact fun h => hy (h.apply_eq_self_iff.mp hx)
  · simp [cycleLabel, hx, hy]
    exact fun h => hx (h.apply_eq_self_iff.mpr hy)
  · simpa [cycleLabel, hx, hy] using
      (sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.mpr hx) (mem_support.mpr hy)).symm

private def cycleLength (σ : Perm α) : CycleIndex σ → ℕ
  | .inl _ => 1
  | .inr c => c.val.support.card

private lemma card_cycleLabel_fiber (σ : Perm α) (c : CycleIndex σ) :
    (univ.filter fun x => cycleLabel σ x = c).card = cycleLength σ c := by
  classical
  cases c with
  | inl a =>
    have ha : σ a.val = a.val := a.property
    have h : (univ.filter fun x => cycleLabel σ x = Sum.inl a) = {a.val} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      have hlabel : cycleLabel σ a.val = Sum.inl a := by simp [cycleLabel, ha]
      rw [← hlabel, cycleLabel_eq_iff]
      exact ⟨fun h => h.eq_of_right ha, fun h => h.sameCycle σ⟩
    simp [h, cycleLength]
  | inr c =>
    have h : (univ.filter fun x => cycleLabel σ x = Sum.inr c) = c.val.support := by
      ext x
      simp only [mem_filter, mem_univ, true_and]
      have hcycle := σ.eq_cycleOf_of_mem_cycleFactorsFinset_iff c.val c.property x
      by_cases hx : σ x = x
      · have hn : x ∉ c.val.support :=
          fun h => (mem_support.mp (mem_cycleFactorsFinset_support_le c.property h)) hx
        simp only [cycleLabel, dif_pos hx, reduceCtorEq, hn]
      · simp only [cycleLabel, dif_neg hx, Sum.inr.injEq, Subtype.ext_iff]
        exact eq_comm.trans hcycle
    simp [h, cycleLength]

private lemma cycleLengths_eq_parts (σ : Perm α) :
    (univ : Finset (CycleIndex σ)).val.map (cycleLength σ) = σ.partition.parts := by
  rw [parts_partition, ← sum_cycleType, ← card_fixedPoints,
    ← univ_disjSum_univ, val_disjSum, Multiset.map_disjSum, cycleType_def]
  simp only [cycleLength, Multiset.map_const', ← card_univ]
  rw [add_comm]
  congr 1
  rw [univ_eq_attach, attach_val]
  exact Multiset.attach_map_val' _ (card ∘ support)

private lemma card_cycle_union (σ : Perm α) (t : Finset (CycleIndex σ)) :
    (univ.filter fun x => cycleLabel σ x ∈ t).card = (t.val.map (cycleLength σ)).sum := by
  rw [← sum_card_fiberwise_eq_card_filter (univ : Finset α) t (cycleLabel σ)]
  simp only [card_cycleLabel_fiber, sum_eq_multiset_sum]

omit [Fintype α] in
private lemma image_eq_self_iff (σ : Perm α) (s : Finset α) :
    s.image σ = s ↔ ∀ x, σ x ∈ s ↔ x ∈ s := by
  have hmem (x : α) : σ x ∈ s.image σ ↔ x ∈ s := by
    simp [mem_image, σ.injective.eq_iff]
  constructor
  · intro h x
    simpa only [h] using hmem x
  · intro h
    ext x
    obtain ⟨y, rfl⟩ := σ.surjective x
    exact (hmem y).trans (h y).symm

-- A set preserved by a permutation is a union of its cycles, including singleton cycles.
private lemma invariant_card_iff (σ : Perm α) (k : ℕ) :
    (∃ s : Finset α, s.image σ = s ∧ s.card = k) ↔
      ∃ m : Multiset ℕ, m ≤ σ.partition.parts ∧ m.sum = k := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    let t := s.image (cycleLabel σ)
    have ht : (univ.filter fun x => cycleLabel σ x ∈ t) = s := by
      ext x
      simp only [mem_filter, mem_univ, true_and, t, mem_image, cycleLabel_eq_iff]
      constructor
      · rintro ⟨y, hy, h⟩
        obtain ⟨j, hj⟩ := h.exists_nat_pow_eq
        have hpow (i : ℕ) : (σ ^ i) y ∈ s := by
          induction i with
          | zero => simpa using hy
          | succ i ih =>
            rw [pow_succ', mul_apply]
            exact ((image_eq_self_iff σ s).mp hs _).mpr ih
        exact hj ▸ hpow j
      · exact fun hx => ⟨x, hx, SameCycle.rfl⟩
    refine ⟨t.val.map (cycleLength σ), ?_, ?_⟩
    · rw [← cycleLengths_eq_parts]
      exact Multiset.map_le_map (val_le_iff.mpr (subset_univ t))
    · rw [← card_cycle_union σ t, ht]
  · rintro ⟨m, hm, rfl⟩
    rw [← cycleLengths_eq_parts] at hm
    obtain ⟨u, hu, rfl⟩ := submultiset_of_map (cycleLength σ) hm
    let t : Finset (CycleIndex σ) := ⟨u, Multiset.nodup_of_le hu univ.nodup⟩
    let s := univ.filter fun x => cycleLabel σ x ∈ t
    refine ⟨s, (image_eq_self_iff σ s).2 ?_, card_cycle_union σ t⟩
    intro x
    have hx : cycleLabel σ (σ x) = cycleLabel σ x :=
      (cycleLabel_eq_iff σ _ _).2 SameCycle.rfl.apply_left
    simp [s, hx]

end Cycles

private def permPartition {n : ℕ} (σ : Perm (Fin n)) : Nat.Partition n where
  parts := σ.partition.parts
  parts_pos := σ.partition.parts_pos
  parts_sum := σ.partition.parts_sum.trans (Fintype.card_fin n)

private lemma shareFixedSize_iff {n : ℕ} (σ τ : Perm (Fin n)) :
    ShareFixedSize σ τ ↔ ShareSubsum (permPartition σ) (permPartition τ) := by
  constructor
  · rintro ⟨s, t, hs, ht, hpos, hlt, heq⟩
    obtain ⟨a, ha, has⟩ := (invariant_card_iff σ s.card).mp ⟨s, hs, rfl⟩
    obtain ⟨b, hb, hbt⟩ := (invariant_card_iff τ t.card).mp ⟨t, ht, rfl⟩
    exact ⟨a, b, ha, hb, has.symm ▸ hpos, has.symm ▸ hlt, has.trans (heq.trans hbt.symm)⟩
  · rintro ⟨a, b, ha, hb, hpos, hlt, heq⟩
    obtain ⟨s, hs, hsa⟩ := (invariant_card_iff σ a.sum).mpr ⟨a, ha, rfl⟩
    obtain ⟨t, ht, htb⟩ := (invariant_card_iff τ b.sum).mpr ⟨b, hb, rfl⟩
    exact ⟨s, t, hs, ht, hsa.symm ▸ hpos, hsa.symm ▸ hlt, hsa.trans (heq.trans htb.symm)⟩

private def nontrivialParts {n : ℕ} (p : Nat.Partition n) : Multiset ℕ :=
  p.parts.filter (fun k => 2 ≤ k)

private lemma parts_split {n : ℕ} (p : Nat.Partition n) :
    nontrivialParts p + Multiset.replicate (n - (nontrivialParts p).sum) 1 = p.parts := by
  let ones := p.parts.filter (fun k => ¬ 2 ≤ k)
  have hs : nontrivialParts p + ones = p.parts := Multiset.filter_add_not _ _
  have hr : ones = Multiset.replicate ones.card 1 := by
    apply Multiset.eq_replicate_card.mpr
    intro k hk
    obtain ⟨hp, hlt⟩ := Multiset.mem_filter.mp hk
    have := p.parts_pos hp
    omega
  have hsum : (nontrivialParts p).sum + ones.card = n := by
    have h := congrArg Multiset.sum hs
    rw [Multiset.sum_add, p.parts_sum] at h
    have hones : ones.sum = ones.card := by
      rw [hr]
      simp
    rwa [hones] at h
  rw [show n - (nontrivialParts p).sum = ones.card by omega, ← hr, hs]

private lemma partition_denominator (m : Multiset ℕ) (r : ℕ) (hm : 1 ∉ m) :
    (∏ k ∈ (m + Multiset.replicate r 1).toFinset,
      k ^ (m + Multiset.replicate r 1).count k * ((m + Multiset.replicate r 1).count k).factorial) =
      r.factorial * m.prod * (∏ k ∈ m.toFinset, (m.count k).factorial) := by
  rw [prod_mul_distrib, ← prod_multiset_count, Multiset.prod_add, Multiset.prod_replicate,
    one_pow, mul_one]
  cases r with
  | zero => simp
  | succ r =>
    have h1 : 1 ∉ m.toFinset := fun h => hm (Multiset.mem_toFinset.mp h)
    rw [Multiset.toFinset_add, Multiset.toFinset_replicate, if_neg (Nat.succ_ne_zero r),
      union_singleton, prod_insert h1, Multiset.count_add, Multiset.count_replicate_self,
      Multiset.count_eq_zero_of_notMem hm, zero_add]
    have hprod : (∏ k ∈ m.toFinset, ((m + Multiset.replicate (r + 1) 1).count k).factorial) =
        (∏ k ∈ m.toFinset, (m.count k).factorial) := by
      apply prod_congr rfl
      intro k hk
      have hk1 : 1 ≠ k := fun h => h1 (h ▸ hk)
      simp only [Multiset.count_add, Multiset.count_replicate, if_neg hk1, add_zero]
    rw [hprod]
    ac_rfl

-- The size of a conjugacy class gives the probability of its full cycle partition.
private lemma weight_eq_card_div {n : ℕ} (p : Nat.Partition n) :
    cycleTypeWeight p =
      ((univ.filter fun σ : Perm (Fin n) => permPartition σ = p).card : ℚ) / (n.factorial : ℚ) := by
  classical
  let m := nontrivialParts p
  have hparts : m + Multiset.replicate (n - m.sum) 1 = p.parts := parts_split p
  have hm (k : ℕ) (hk : k ∈ m) : 2 ≤ k := (Multiset.mem_filter.mp hk).2
  have hmSum : m.sum ≤ n := by
    have h := congrArg Multiset.sum hparts
    rw [Multiset.sum_add, p.parts_sum] at h
    omega
  have hf : (univ.filter fun σ : Perm (Fin n) => permPartition σ = p) =
      (univ.filter fun σ : Perm (Fin n) => σ.cycleType = m) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h
      have he := congrArg nontrivialParts h
      rw [show nontrivialParts (permPartition σ) = σ.cycleType from
        filter_parts_partition_eq_cycleType] at he
      exact he
    · intro h
      apply Nat.Partition.ext
      change σ.partition.parts = p.parts
      rw [parts_partition, ← sum_cycleType, Fintype.card_fin, h, hparts]
  have hcount := card_of_cycleType_mul_eq (Fin n) m
  rw [Fintype.card_fin, if_pos ⟨hmSum, hm⟩] at hcount
  let z := (n - m.sum).factorial * m.prod * (∏ k ∈ m.toFinset, (m.count k).factorial)
  have hz : z ≠ 0 := by
    intro hz0
    change (univ.filter fun σ : Perm (Fin n) => σ.cycleType = m).card * z = n.factorial at hcount
    rw [hz0, mul_zero] at hcount
    exact Nat.factorial_ne_zero n hcount.symm
  unfold cycleTypeWeight
  rw [hf, ← hparts, partition_denominator m (n - m.sum) (fun h => by have := hm 1 h; omega)]
  apply (div_eq_div_iff (by exact_mod_cast hz) (by positivity)).2
  have hcast : (((univ.filter fun σ : Perm (Fin n) => σ.cycleType = m).card : ℕ) : ℚ) *
      (z : ℚ) = (n.factorial : ℚ) := by exact_mod_cast hcount
  simpa only [one_mul] using hcast.symm

private lemma average_by_partition {n : ℕ} (f : Nat.Partition n → ℚ) :
    (∑ σ : Perm (Fin n), f (permPartition σ)) / (n.factorial : ℚ) =
      ∑ p : Nat.Partition n, cycleTypeWeight p * f p := by
  classical
  rw [← Finset.sum_fiberwise' univ permPartition f, Finset.sum_div]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_const, nsmul_eq_mul, weight_eq_card_div]
  simp only [div_eq_mul_inv]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_136499.main := by
  classical
  intro n _
  let f : Nat.Partition n → Nat.Partition n → ℚ := fun p q => if ShareSubsum p q then 0 else 1
  have hcount : (Nat.card {pair : Perm (Fin n) × Perm (Fin n) //
      ¬ ShareFixedSize pair.1 pair.2} : ℚ) =
      ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n), f (permPartition σ) (permPartition τ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum,
      ← Finset.univ_product_univ, Finset.sum_product]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
    by_cases h : ShareSubsum (permPartition σ) (permPartition τ)
    · simp [f, h, (shareFixedSize_iff σ τ).mpr h]
    · simp [f, h, show ¬ ShareFixedSize σ τ from fun hs => h ((shareFixedSize_iff σ τ).mp hs)]
  rw [hcount, pow_two, ← div_div, Finset.sum_div]
  have hinner (σ : Perm (Fin n)) :
      (∑ τ : Perm (Fin n), f (permPartition σ) (permPartition τ)) / (n.factorial : ℚ) =
        ∑ q : Nat.Partition n, cycleTypeWeight q * f (permPartition σ) q :=
    average_by_partition (f (permPartition σ))
  simp_rw [hinner]
  rw [average_by_partition (fun p => ∑ q : Nat.Partition n, cycleTypeWeight q * f p q)]
  unfold partitionProbability
  refine sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : ShareSubsum p q <;> simp [f, h]
