import OMAStatements.S_oeis_a363875

namespace OMA.OeisA363875Proof

open OMA.S_oeis_a363875

private theorem aliquot_ne (n k : ℕ) (hk : k = 2 ∨ k = 5) : aliquot n ≠ k := by
  intro h
  have hkpos : 0 < k := by omega
  have hkle : k ≤ 5 := by omega
  have hn : 1 < n := by
    by_contra! hle
    interval_cases n <;> simp [aliquot, Nat.properDivisors_zero, Nat.properDivisors_one] at h <;> omega
  have h1 : 1 ∈ n.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr hn
  have bound {d : ℕ} (hd : d ∈ n.properDivisors) : d ≤ 5 := by
    calc
      d ≤ n.properDivisors.sum id := Finset.single_le_sum (fun i _ => Nat.zero_le i) hd
      _ = k := h
      _ ≤ 5 := hkle
  have pairBound {a b : ℕ} (hab : a ≠ b)
      (ha : a ∈ n.properDivisors) (hb : b ∈ n.properDivisors) : a + b ≤ 5 := by
    have hs : ({a, b} : Finset ℕ) ⊆ n.properDivisors := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact ha
      · exact hb
    calc
      a + b = ({a, b} : Finset ℕ).sum id := by simp [hab]
      _ ≤ n.properDivisors.sum id :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => Nat.zero_le i)
      _ = k := h
      _ ≤ 5 := hkle
  have h4 : 4 ∉ n.properDivisors := by
    intro hd
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
    have h2 : 2 ∈ n.properDivisors :=
      Nat.mem_properDivisors.mpr ⟨dvd_trans (by decide : 2 ∣ 4) hdvd, by omega⟩
    have := pairBound (by decide : 2 ≠ 4) h2 hd
    omega
  have h5 : 5 ∉ n.properDivisors := by
    intro hd
    have := pairBound (by decide : 1 ≠ 5) h1 hd
    omega
  have hs : n.properDivisors ⊆ ({1, 2, 3} : Finset ℕ) := by
    intro d hd
    have hle := bound hd
    have hzero : d ≠ 0 := by
      intro he
      subst d
      have hz := (Nat.mem_properDivisors.mp hd).1
      simp at hz
      omega
    interval_cases d <;> simp_all
  have small : ∀ s ∈ ({1, 2, 3} : Finset ℕ).powerset,
      1 ∈ s → s.sum id ≠ 2 ∧ s.sum id ≠ 5 := by decide
  obtain ⟨h2, h5⟩ := small _ (Finset.mem_powerset.mpr hs) h1
  rcases hk with rfl | rfl
  · exact h2 h
  · exact h5 h

private theorem starts_five : starts 5 = {5} := by
  ext n
  change (Odd n ∧ ∃ t : ℕ, aliquot^[t] n = 5) ↔ n ∈ ({5} : Set ℕ)
  constructor
  · rintro ⟨_, t, ht⟩
    cases t with
    | zero => simpa using ht
    | succ t =>
      rw [Function.iterate_succ_apply'] at ht
      exact (aliquot_ne _ _ (Or.inr rfl) ht).elim
  · intro hn
    simp only [Set.mem_singleton_iff] at hn
    subst n
    exact ⟨by decide, 0, rfl⟩

private theorem starts_two : starts 2 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro n
  rintro ⟨hn, t, ht⟩
  cases t with
  | zero =>
    change n = 2 at ht
    subst n
    exact (by decide : ¬ Odd (2 : ℕ)) hn
  | succ t =>
    rw [Function.iterate_succ_apply'] at ht
    exact aliquot_ne _ _ (Or.inl rfl) ht

end OMA.OeisA363875Proof

open OMA.S_oeis_a363875 in
theorem OMA.solution : type_of% @OMA.S_oeis_a363875.main := by
  intro _
  have hs := OMA.OeisA363875Proof.starts_five
  have hm : ¬ member 5 := by simp [member, hs]
  have hi : ¬ (starts 5).Infinite := by
    rw [hs, Set.not_infinite]
    exact Set.finite_singleton 5
  refine ⟨hs, ?_, ?_⟩
  · intro h
    have hs2 := OMA.OeisA363875Proof.starts_two
    have hm2 : member 2 := ⟨by decide, hs2⟩
    have hi2 := (h 2 (by decide)).mp hm2
    rw [hs2] at hi2
    exact Set.finite_empty.not_infinite hi2
  · intro h
    exact (h 5 (by decide)).elim hm hi
