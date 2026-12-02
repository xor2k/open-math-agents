import OMAReductions.R_mo_315828_R1
import Mathlib

private def boundedPartitions (k n : ℕ) : Finset (Nat.Partition n) :=
  Nat.Partition.restricted n (· ≤ k)

private theorem mem_boundedPartitions {k n : ℕ} {p : Nat.Partition n} :
    p ∈ boundedPartitions k n ↔ ∀ i ∈ p.parts, i ≤ k := by
  simp [boundedPartitions, Nat.Partition.restricted]

private theorem boundedPartitions_zero (n : ℕ) :
    (boundedPartitions 0 n).card = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    have h : boundedPartitions 0 0 = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro p
      simp [mem_boundedPartitions]
    rw [h, Finset.card_univ, Fintype.card_unique, if_pos rfl]
  · have h : boundedPartitions 0 n = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hparts : p.parts = 0 := Multiset.eq_zero_of_forall_notMem <| by
        intro i hi
        have hle := (mem_boundedPartitions.mp hp) i hi
        have hpos := p.parts_pos hi
        omega
      exact hn (by simpa [hparts] using p.parts_sum.symm)
    simp [h, hn]

/-- Removing one copy of the largest allowed part gives the second term of the recurrence. -/
private theorem boundedPartitions_succ (k n : ℕ) :
    (boundedPartitions (k + 1) n).card = (boundedPartitions k n).card +
      (if k + 1 ≤ n then (boundedPartitions (k + 1) (n - (k + 1))).card else 0) := by
  let s := boundedPartitions (k + 1) n
  let hasPart := fun (p : Nat.Partition n) => k + 1 ∈ p.parts
  classical
  have habsent : s.filter (fun p => ¬ hasPart p) = boundedPartitions k n := by
    ext p
    simp only [Finset.mem_filter, s, hasPart, mem_boundedPartitions]
    constructor
    · rintro ⟨hb, ha⟩ i hi
      have hle := hb i hi
      by_contra h
      apply ha
      rwa [show k + 1 = i by omega]
    · intro h
      exact ⟨fun i hi => Nat.le_succ_of_le (h i hi), fun hp => by have := h _ hp; omega⟩
  change s.card = _
  rw [← s.card_filter_add_card_filter_not hasPart, habsent, add_comm]
  congr 1
  by_cases h : k + 1 ≤ n
  · rw [if_pos h]
    let e := Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) h
    refine Finset.card_bij' (fun p hp => e ⟨p, (Finset.mem_filter.mp hp).2⟩)
      (fun q _ => (e.symm q).val) ?_ ?_ ?_ ?_
    · intro p hp
      apply mem_boundedPartitions.mpr
      intro i hi
      rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hi
      exact (mem_boundedPartitions.mp (Finset.mem_filter.mp hp).1) i
        (Multiset.erase_subset _ _ hi)
    · intro q hq
      refine Finset.mem_filter.mpr ⟨mem_boundedPartitions.mpr ?_, (e.symm q).property⟩
      intro i hi
      rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts, Multiset.mem_cons] at hi
      exact hi.elim (fun he => he.le) (mem_boundedPartitions.mp hq i)
    · intro p hp
      exact congrArg Subtype.val (e.symm_apply_apply ⟨p, (Finset.mem_filter.mp hp).2⟩)
    · intro q _
      exact e.apply_symm_apply q
  · rw [if_neg h]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact h (Nat.Partition.le_of_mem_parts (Finset.mem_filter.mp hp).2)

/-- Each recursive call decreases the sum of the part bound and the integer being partitioned. -/
private def countBounded : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, 0, n => if n = 0 then 1 else 0
  | fuel + 1, k + 1, n =>
    countBounded fuel k n +
      (if k + 1 ≤ n then countBounded fuel (k + 1) (n - (k + 1)) else 0)

private theorem countBounded_eq (fuel k n : ℕ) (h : k + n < fuel) :
    countBounded fuel k n = (boundedPartitions k n).card := by
  induction fuel generalizing k n with
  | zero => omega
  | succ fuel ih =>
    cases k with
    | zero => simpa only [countBounded] using (boundedPartitions_zero n).symm
    | succ k =>
      rw [countBounded, boundedPartitions_succ, ih k n (by omega)]
      split_ifs with hkn
      · rw [ih (k + 1) (n - (k + 1)) (by omega)]
      · rfl

private theorem countPartition_eq (n : ℕ) :
    countBounded (n + n + 1) n n = Fintype.card (Nat.Partition n) := by
  have hall : boundedPartitions n n = Finset.univ := by
    exact Finset.eq_univ_of_forall fun p =>
      mem_boundedPartitions.mpr fun _ hi => Nat.Partition.le_of_mem_parts hi
  rw [countBounded_eq _ _ _ (by omega), hall, Finset.card_univ]

private def partitionValues : List ℕ :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490,
    627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604]

private theorem partitionValues_eq :
    (List.range 31).map (fun n => countBounded (n + n + 1) n n) = partitionValues := by
  decide +kernel

/-- Every value other than one has a prime factor of multiplicity one. -/
private theorem partitionValues_checked :
    ∀ v ∈ partitionValues, v = 1 ∨
      ∃ p ∈ ([2, 3, 5, 7, 11, 101] : List ℕ), p.Prime ∧ p ∣ v ∧ ¬ p ^ 2 ∣ v := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_315828_R1.H1 := by
  intro n b e hn hb he
  have hv : Fintype.card (Nat.Partition n) ∈ partitionValues := by
    rw [← countPartition_eq n, ← partitionValues_eq]
    exact List.mem_map.mpr ⟨n, List.mem_range.mpr (by omega), rfl⟩
  intro hpow
  rcases partitionValues_checked _ hv with hone | ⟨p, _, hp, hdvd, hsq⟩
  · have hlt : 1 < b ^ e := Nat.one_lt_pow (by omega) (by omega)
    exact (ne_of_lt hlt) (hone.symm.trans hpow)
  · have hpb : p ∣ b := hp.dvd_of_dvd_pow (hpow ▸ hdvd)
    exact hsq (hpow.symm ▸ pow_dvd_pow_of_dvd_of_le hpb he)
