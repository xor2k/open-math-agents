import OMAStatements.S_oeis_a237628

open OMA.S_oeis_a237628

namespace GoldbachCover

lemma minimal_factors {n m : ℕ} (hm : leastProduct n m) :
    Squarefree m ∧ ∀ p ∈ m.primeFactors, p ≤ 2 * n := by
  let s := m.primeFactors.filter (fun p => p ≤ 2 * n)
  have hs : ∀ p ∈ s, Nat.Prime p := fun _ h =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  have hd : (∏ p ∈ s, p) ∣ m :=
    (Finset.prod_dvd_prod_of_subset s m.primeFactors (fun p => p)
      (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd m)
  have hc : covers n (∏ p ∈ s, p) := by
    intro k hk hkn
    obtain ⟨p, q, hp, hq, hpm, hqm, he⟩ := hm.2.1 k hk hkn
    have hps : p ∈ s := Finset.mem_filter.mpr ⟨hp.mem_primeFactors hpm hm.1.ne', by omega⟩
    have hqs : q ∈ s := Finset.mem_filter.mpr ⟨hq.mem_primeFactors hqm hm.1.ne', by omega⟩
    exact ⟨p, q, hp, hq, Finset.dvd_prod_of_mem (fun i => i) hps,
      Finset.dvd_prod_of_mem (fun i => i) hqs, he⟩
  have heq : m = ∏ p ∈ s, p :=
    le_antisymm (hm.2.2 _ (Nat.pos_of_dvd_of_pos hd hm.1) hc) (Nat.le_of_dvd hm.1 hd)
  have hf : m.primeFactors = s := (congrArg Nat.primeFactors heq).trans (Nat.primeFactors_prod hs)
  constructor
  · have hr : UniqueFactorizationMonoid.radical m = m := by
      rw [Nat.radical_eq_prod_primeFactors, hf]
      exact heq.symm
    rw [← hr]
    exact UniqueFactorizationMonoid.squarefree_radical (a := m)
  · intro p hp
    exact (Finset.mem_filter.mp (hf ▸ hp : p ∈ s)).2

lemma count_pairs {n m : ℕ} (hm : leastProduct n m) :
    n - 2 ≤ m.primeFactors.card * (m.primeFactors.card + 1) / 2 := by
  let avg : Sym2 ℕ → ℕ := fun x => Sym2.lift ⟨(· + ·), Nat.add_comm⟩ x / 2
  have hsub : Finset.Icc 3 n ⊆ m.primeFactors.sym2.image avg := by
    intro k hk
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hk
    obtain ⟨p, q, hp, hq, hpm, hqm, he⟩ := hm.2.1 k h₁ h₂
    refine Finset.mem_image.mpr ⟨s(p, q), Finset.mk_mem_sym2_iff.mpr
      ⟨hp.mem_primeFactors hpm hm.1.ne', hq.mem_primeFactors hqm hm.1.ne'⟩, ?_⟩
    change (p + q) / 2 = k
    omega
  calc
    n - 2 = (Finset.Icc 3 n).card := by rw [Nat.card_Icc]; omega
    _ ≤ (m.primeFactors.sym2.image avg).card := Finset.card_le_card hsub
    _ ≤ m.primeFactors.sym2.card := Finset.card_image_le
    _ = _ := by rw [Finset.card_sym2, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]

end GoldbachCover

theorem OMA.solution : type_of% @OMA.S_oeis_a237628.main := by
  classical
  intro n _
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨m, hm⟩ k hk hkn
    obtain ⟨p, q, hp, hq, _, _, he⟩ := hm.2.1 k hk hkn
    exact ⟨p, q, hp, hq, he⟩
  · intro h
    have hex : ∃ m : ℕ, 0 < m ∧ covers n m := by
      refine ⟨(2 * n).factorial, Nat.factorial_pos _, ?_⟩
      intro k hk hkn
      obtain ⟨p, q, hp, hq, he⟩ := h k hk hkn
      exact ⟨p, q, hp, hq, hp.dvd_factorial.mpr (by omega),
        hq.dvd_factorial.mpr (by omega), he⟩
    exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
      fun z hz hc => Nat.find_min' hex ⟨hz, hc⟩⟩
  · intro m hm
    obtain ⟨hs, hb⟩ := GoldbachCover.minimal_factors hm
    exact ⟨hs, hb, GoldbachCover.count_pairs hm⟩
