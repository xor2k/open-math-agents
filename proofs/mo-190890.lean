import OMAStatements.S_mo_190890
import Mathlib

namespace OMA.S_mo_190890.Aux
open OMA.S_mo_190890

lemma inj_aux {i j k l : ℕ} (hi : i.Prime) (hj : j.Prime) (hk : k.Prime) (hl : l.Prime)
    (h1 : i ≤ j) (h2 : k ≤ l) (h : i * j = k * l) : i = k ∧ j = l := by
  have hik : i = k ∨ i = l := by
    have : i ∣ k * l := ⟨j, h.symm⟩
    rcases (Nat.Prime.dvd_mul hi).1 this with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hi hk).1 h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hi hl).1 h)
  have hkj : k = i ∨ k = j := by
    have : k ∣ i * j := ⟨l, h⟩
    rcases (Nat.Prime.dvd_mul hk).1 this with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hk hi).1 h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hk hj).1 h)
  have hi0 := hi.pos
  have hk0 := hk.pos
  rcases hik with h3 | h3
  · subst h3
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hi0 h⟩
  · rw [← h3] at h h2 ⊢
    rcases hkj with h4 | h4
    · rw [h4] at h
      have : j = i := Nat.eq_of_mul_eq_mul_left hi0 h
      omega
    · omega

lemma mem_semi (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (q : ℕ) :
    q ∈ semiprimesOver S ↔ ∃ i ∈ S, ∃ j ∈ S, i ≤ j ∧ q = i * j := by
  unfold semiprimesOver
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hlen, hsub⟩
    have hq : q ≠ 0 := by
      rintro rfl; simp at hlen
    match hl : q.primeFactorsList, hlen with
    | [a, b], _ =>
      have hprod := Nat.prod_primeFactorsList hq
      rw [hl] at hprod
      have ha : a ∈ q.primeFactorsList := by rw [hl]; simp
      have hb : b ∈ q.primeFactorsList := by rw [hl]; simp
      have hs := Nat.primeFactorsList_sorted q
      rw [hl] at hs
      have hab : a ≤ b := by simpa [List.sortedLE_iff_pairwise] using hs
      refine ⟨a, hsub (Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactorsList ha, Nat.dvd_of_mem_primeFactorsList ha, hq⟩), b, hsub (Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactorsList hb, Nat.dvd_of_mem_primeFactorsList hb, hq⟩), hab, ?_⟩
      simpa using hprod.symm
  · rintro ⟨i, hi, j, hj, hij, rfl⟩
    have hip := hS i hi
    have hjp := hS j hj
    refine ⟨?_, ?_, ?_⟩
    · have h1 : i ≤ S.sup id := Finset.le_sup (f := id) hi
      have h2 : j ≤ S.sup id := Finset.le_sup (f := id) hj
      nlinarith
    · have := Nat.perm_primeFactorsList_mul hip.ne_zero hjp.ne_zero
      rw [this.length_eq, List.length_append, Nat.primeFactorsList_prime hip,
        Nat.primeFactorsList_prime hjp]; rfl
    · rw [Nat.primeFactors_mul hip.ne_zero hjp.ne_zero, hip.primeFactors, hjp.primeFactors]
      intro x hx
      simp at hx
      rcases hx with rfl | rfl <;> assumption

lemma eul_pos (s : ℝ) (hs : 1 < s) {n : ℕ} (hn : 2 ≤ n) : 0 < eulerFactor s n := by
  unfold eulerFactor
  apply inv_pos.2
  have h1 : (1:ℝ) < n := by exact_mod_cast hn
  have : (n:ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)
  linarith


lemma main_aux : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∀ s : ℝ, 1 < s →
    ∏ q ∈ semiprimesOver S, eulerFactor s q =
      (∏ i ∈ S, ∏ j ∈ S, eulerFactor s (i * j)) ^ (1 / 2 : ℝ) *
        (∏ i ∈ S, eulerFactor s (i * i)) ^ (1 / 2 : ℝ) := by
  intro S hS s hs
  set g : ℕ × ℕ → ℝ := fun p => eulerFactor s (p.1 * p.2) with hg
  have gpos : ∀ p ∈ S ×ˢ S, 0 < g p := by
    intro p hp
    rw [Finset.mem_product] at hp
    have h1 := (hS _ hp.1).two_le
    have h2 := (hS _ hp.2).two_le
    exact eul_pos s hs (by nlinarith)
  set P := ∏ p ∈ (S ×ˢ S).filter (fun p => p.1 ≤ p.2), g p with hP
  set Q := ∏ p ∈ (S ×ˢ S).filter (fun p => p.1 < p.2), g p with hQ
  set D := ∏ i ∈ S, eulerFactor s (i * i) with hD
  set A := ∏ i ∈ S, ∏ j ∈ S, eulerFactor s (i * j) with hA
  have step1 : ∏ q ∈ semiprimesOver S, eulerFactor s q = P := by
    symm
    apply Finset.prod_bij (fun p _ => p.1 * p.2)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      rw [mem_semi S hS]
      exact ⟨p.1, hp.1.1, p.2, hp.1.2, hp.2, rfl⟩
    · intro p hp p' hp' h
      simp only [Finset.mem_filter, Finset.mem_product] at hp hp'
      have := inj_aux (hS _ hp.1.1) (hS _ hp.1.2) (hS _ hp'.1.1) (hS _ hp'.1.2) hp.2 hp'.2 h
      exact Prod.ext this.1 this.2
    · intro q hq
      rw [mem_semi S hS] at hq
      obtain ⟨i, hi, j, hj, hij, rfl⟩ := hq
      exact ⟨(i, j), by simp [Finset.mem_filter, Finset.mem_product, hi, hj, hij], rfl⟩
    · intro p hp; rfl
  have hAeq : A = ∏ p ∈ S ×ˢ S, g p := by
    rw [Finset.prod_product]
  have step2 : A = P * Q := by
    rw [hAeq, ← Finset.prod_filter_mul_prod_filter_not (S ×ˢ S) (fun p => p.1 ≤ p.2)]
    congr 1
    apply Finset.prod_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, by omega⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, by omega⟩
    · intro p hp; rfl
    · intro p hp; rfl
    · intro p hp
      simp only [hg, mul_comm]
  have step3 : P = Q * D := by
    rw [hP, ← Finset.prod_filter_mul_prod_filter_not ((S ×ˢ S).filter (fun p => p.1 ≤ p.2)) (fun p => p.1 < p.2)]
    rw [Finset.filter_filter, Finset.filter_filter]
    congr 1
    · congr 1
      ext p; simp only [Finset.mem_filter]; constructor
      · rintro ⟨h, _, h2⟩; exact ⟨h, h2⟩
      · rintro ⟨h, h2⟩; exact ⟨h, h2.le, h2⟩
    · rw [hD]
      apply Finset.prod_nbij' (fun p => p.1) (fun i => (i, i))
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        exact hp.1.1
      · intro i hi
        simp [Finset.mem_filter, Finset.mem_product, hi]
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        ext <;> simp <;> omega
      · intro i hi; rfl
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        have : p.1 = p.2 := by omega
        simp only [hg, this]
  have Apos : 0 ≤ A := by
    rw [hAeq]; exact Finset.prod_nonneg (fun p hp => (gpos p hp).le)
  have Dpos : 0 ≤ D := by
    apply Finset.prod_nonneg
    intro i hi
    have := (hS i hi).two_le
    exact (eul_pos s hs (by nlinarith)).le
  have key : A * D = P ^ 2 := by
    rw [step2, step3]; ring
  have Ppos : 0 ≤ P := by
    apply Finset.prod_nonneg
    intro p hp
    exact (gpos p (Finset.mem_filter.1 hp).1).le
  rw [step1, ← Real.mul_rpow Apos Dpos, key, ← Real.rpow_natCast, ← Real.rpow_mul Ppos]
  norm_num

end OMA.S_mo_190890.Aux

theorem OMA.solution : type_of% @OMA.S_mo_190890.main := by
  intro S hS s hs
  have := OMA.S_mo_190890.Aux.main_aux S hS s hs
  simpa [sq] using this
