import OMAReductions.R_Erdos145_erdos_145_R3_H2_R1

/-!
Dyadic packing of non-large-witnessed squarefree gaps into smoothly-covered intervals.
-/

-- Credit: @GusEllerm

namespace Erdos145R3H2R1H2

open Finset Erdos145

lemma exists_prime_sq_dvd_of_not_squarefree {a : ℕ} (ha : a ≠ 0) (hns : ¬ Squarefree a) :
    ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ a := by
  rw [Squarefree] at hns
  push Not at hns
  obtain ⟨d, hd, hnu⟩ := hns
  have hd0 : d ≠ 0 := by
    intro h0
    subst h0
    simp at hd
    exact ha hd
  have hd1 : d ≠ 1 := fun h1 => hnu (h1 ▸ isUnit_one)
  have hp : d.minFac.Prime := Nat.minFac_prime hd1
  have hpd : d.minFac ∣ d := Nat.minFac_dvd d
  refine ⟨d.minFac, hp, ?_⟩
  rw [sq]
  exact (mul_dvd_mul hpd hpd).trans hd

lemma next_le_two_mul_floor {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : n ∈ A x) :
    s (n + 1) ≤ 2 * ⌊x⌋₊ := by
  have hfloor : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).2 hx
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊x⌋₊ (by omega)
  have hleft : s n ≤ ⌊x⌋₊ := (mem_Icc.mp (mem_preimage.mp hn)).2
  have hnext : s (n + 1) ≤ p := by
    by_contra h
    push Not at h
    have hback : p ≤ s n := Nat.le_nth_of_lt_nth_succ h hp.squarefree
    omega
  exact hnext.trans hle

end Erdos145R3H2R1H2

theorem OMA.solution : OMA.R_Erdos145_erdos_145_R3_H2_R1.H2 := by
  open Finset Erdos145 Erdos145R3H2R1H2 Classical in
  intro m _hm x hx k
  dsimp only
  let large (n : ℕ) : Prop :=
    ∃ p q : ℕ, p.Prime ∧ s n < p ^ 2 * q ∧ p ^ 2 * q < s (n + 1) ∧
      (s (n + 1) - s n) ^ m * (Nat.log 2 p + 1) ≤ p
  let smoothBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
    ∀ j ∈ Ioo 0 (2 ^ k / 2),
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)
  let S := (A x).filter (fun n => ¬ large n ∧ Nat.log 2 (s (n + 1) - s n) = k)
  change 2 ^ k * S.card ≤ 2 * smoothBad.card
  by_cases hk0 : k = 0
  · subst hk0
    have hsb : smoothBad = range (2 * ⌊x⌋₊ + 5) := by
      ext v
      simp [smoothBad]
    have hsb_card : smoothBad.card = 2 * ⌊x⌋₊ + 5 := by
      rw [hsb, card_range]
    have hS_le : S.card ≤ (A x).card := card_le_card (filter_subset _ _)
    have hA_le : (A x).card ≤ ⌊x⌋₊ + 1 := by
      have hinj : Set.InjOn s ((A x : Set ℕ)) :=
        (Nat.nth_injective Nat.squarefree_infinite).injOn
      have himg : (A x).image s ⊆ Icc 0 ⌊x⌋₊ := by
        intro y hy
        rcases mem_image.mp hy with ⟨n, hn, rfl⟩
        exact mem_preimage.mp hn
      have hcard := card_le_card himg
      rw [card_image_of_injOn hinj, Nat.card_Icc] at hcard
      omega
    rw [hsb_card]
    simp only [pow_zero, one_mul]
    omega
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    let L := 2 ^ (k' + 1) / 2
    have hL_eq : L = 2 ^ k' := by
      dsimp [L]
      rw [pow_succ]
      omega
    have h2L : 2 * L = 2 ^ (k' + 1) := by
      rw [hL_eq, pow_succ]
      ring
    have hL_pos : 0 < L := by
      rw [hL_eq]
      exact pow_pos (by norm_num) k'
    let I (n : ℕ) : Finset ℕ := Ico (s n) (s n + L)
    have hmono : StrictMono s := Nat.nth_strictMono Nat.squarefree_infinite
    have hgap_ge : ∀ n ∈ S, 2 ^ (k' + 1) ≤ s (n + 1) - s n := by
      intro n hn
      have hlt : s n < s (n + 1) := hmono (Nat.lt_succ_self n)
      have hlog : Nat.log 2 (s (n + 1) - s n) = k' + 1 := (mem_filter.mp hn).2.2
      rw [← hlog]
      exact Nat.pow_log_le_self 2 (by omega)
    have hgap_lt : ∀ n ∈ S, s (n + 1) - s n < 2 ^ (k' + 1 + 1) := by
      intro n hn
      have hlog : Nat.log 2 (s (n + 1) - s n) = k' + 1 := (mem_filter.mp hn).2.2
      rw [← hlog]
      exact Nat.lt_pow_succ_log_self (by norm_num) _
    have hdisj : (S : Set ℕ).PairwiseDisjoint I := by
      intro n₁ hn₁ n₂ hn₂ hne
      rw [Function.onFun, disjoint_left]
      intro v hv1 hv2
      have h1 := mem_Ico.mp hv1
      have h2 := mem_Ico.mp hv2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hstep : s (n₁ + 1) ≤ s n₂ := hmono.monotone hlt
        have hg := hgap_ge n₁ hn₁
        omega
      · have hstep : s (n₂ + 1) ≤ s n₁ := hmono.monotone hgt
        have hg := hgap_ge n₂ hn₂
        omega
    have hsub : S.biUnion I ⊆ smoothBad := by
      intro v hv
      rcases mem_biUnion.mp hv with ⟨n, hnS, hvI⟩
      have hv_bounds := mem_Ico.mp hvI
      have hnA : n ∈ A x := (mem_filter.mp hnS).1
      have hnotL : ¬ large n := (mem_filter.mp hnS).2.1
      have hge := hgap_ge n hnS
      have hlt := hgap_lt n hnS
      have hnext := next_le_two_mul_floor hx hnA
      simp only [smoothBad, mem_filter, mem_range]
      refine ⟨by omega, ?_⟩
      intro j hj
      have hj_bounds := mem_Ioo.mp hj
      have hvj_gt : s n < v + j := by omega
      have hvj_lt : v + j < s (n + 1) := by omega
      have hnsq : ¬ Squarefree (v + j) := by
        intro hsq
        have hback : v + j ≤ s n := Nat.le_nth_of_lt_nth_succ hvj_lt hsq
        omega
      obtain ⟨p, hp, hpdvd⟩ := exists_prime_sq_dvd_of_not_squarefree (by omega) hnsq
      obtain ⟨q, hq⟩ := hpdvd
      have hplt : p < (s (n + 1) - s n) ^ m * (Nat.log 2 p + 1) := by
        by_contra hle
        push Not at hle
        exact hnotL ⟨p, q, hp, by omega, by omega, hle⟩
      have hpow : (s (n + 1) - s n) ^ m ≤ (2 ^ (k' + 1 + 1)) ^ m :=
        Nat.pow_le_pow_left (le_of_lt hlt) m
      refine ⟨p, hp, ⟨q, hq⟩, lt_of_lt_of_le hplt ?_⟩
      exact Nat.mul_le_mul_right _ hpow
    have hcard_le := card_le_card hsub
    rw [card_biUnion hdisj] at hcard_le
    have hIcard : ∀ n ∈ S, (I n).card = L := fun n _ => by
      dsimp [I]
      rw [Nat.card_Ico]
      omega
    rw [sum_congr rfl hIcard, sum_const, smul_eq_mul] at hcard_le
    rw [show 2 ^ k'.succ = 2 * L from h2L.symm]
    nlinarith
