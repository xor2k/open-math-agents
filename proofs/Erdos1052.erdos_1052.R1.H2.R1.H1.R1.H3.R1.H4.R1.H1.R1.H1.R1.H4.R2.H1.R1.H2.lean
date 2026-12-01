import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R2_H1_R1
import Mathlib

/-! An exponent of 5 congruent to 32 modulo 64 forces at least five repeated odd primes
in the branch containing 5, 41, and 641. -/

namespace OMA.Erdos1052ExponentFive32

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (cop2 dvd_two_mul_of_src fact_pos)

/-- Lucas' criterion using the factorization of `n - 1`, as in
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H4.R2. -/
private theorem lucas_certificate {n g : ℕ} (f : List (ℕ × ℕ))
    (prod : (f.map fun z => z.1 ^ z.2).prod = n - 1)
    (prime : ∀ z ∈ f, z.1.Prime) (full : (g : ZMod n) ^ (n - 1) = 1)
    (proper : ∀ z ∈ f, (g : ZMod n) ^ ((n - 1) / z.1) ≠ 1) : n.Prime := by
  apply lucas_primality n (g : ZMod n) full
  intro r hr hd
  rw [← prod] at hd
  obtain ⟨v, hv, hdv⟩ := hr.prime.dvd_prod_iff.mp hd
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
  have eq := (Nat.prime_dvd_prime_iff_eq hr (prime z hz)).mp (hr.dvd_of_dvd_pow hdv)
  exact eq ▸ proper z hz

private theorem prime_1172953 : Nat.Prime 1172953 := by
  refine lucas_certificate (g := 5) [(2, 3), (3, 2), (11, 1), (1481, 1)]
    (by decide) ?_ (by reduce_mod_char) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl | rfl) <;> norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl | rfl) <;> reduce_mod_char <;> decide

private theorem prime_1102111 : Nat.Prime 1102111 := by
  refine lucas_certificate (g := 6) [(2, 1), (3, 1), (5, 1), (17, 1), (2161, 1)]
    (by decide) ?_ (by reduce_mod_char) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl | rfl | rfl) <;> norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl | rfl | rfl) <;> reduce_mod_char <;> decide

private theorem prime_182617 : Nat.Prime 182617 := by
  refine lucas_certificate (g := 5) [(2, 3), (3, 1), (7, 1), (1087, 1)]
    (by decide) ?_ (by reduce_mod_char) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl | rfl) <;> norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl | rfl) <;> reduce_mod_char <;> decide

private theorem prime_75068993 : Nat.Prime 75068993 := by
  refine lucas_certificate (g := 3) [(2, 6), (1172953, 1)]
    (by decide) ?_ (by reduce_mod_char) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl)
    · norm_num
    · exact prime_1172953
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl) <;> reduce_mod_char <;> decide

private theorem prime_72739327 : Nat.Prime 72739327 := by
  refine lucas_certificate (g := 3) [(2, 1), (3, 1), (11, 1), (1102111, 1)]
    (by decide) ?_ (by reduce_mod_char) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl | rfl) <;> first | exact prime_1102111 | norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl | rfl) <;> reduce_mod_char <;> decide

private theorem prime_241931001601 : Nat.Prime 241931001601 := by
  refine lucas_certificate (g := 34) [(2, 8), (3, 2), (5, 2), (23, 1), (182617, 1)]
    (by decide) ?_ (by reduce_mod_char) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl | rfl | rfl) <;> first | exact prime_182617 | norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl | rfl | rfl) <;> reduce_mod_char <;> decide

/-- The factor `1 + 5^32` forces `75068993` and `241931001601`.
If `241931001601` occurs only once, it forces `72739327`.
If `72739327` also occurs only once, it forces `17` with exponent at least two. -/
private theorem five_le_card {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1)
    (h5 : 5 ∈ S) (h41 : 41 ∈ S) (h641 : 641 ∈ S)
    (hExp : n.factorization 5 % 64 = 32) : 5 ≤ S.card := by
  obtain ⟨p5, _, sq5⟩ := (hS 5).mp h5
  have f5 : 5 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨p5, (by decide : 5 ∣ 5 ^ 2).trans sq5, hn.2.ne'⟩
  have component : 1 + (5 : ℕ) ^ 32 ∣ 1 + 5 ^ n.factorization 5 :=
    one_add_pow_dvd_of_odd_mul hExp
  have from_component {p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
      (hd : q ∣ 1 + p ^ n.factorization p) : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr
      ⟨hq, (cop2 hq hq2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn hp hd), hn.2.ne'⟩
  have repeated {q : ℕ} (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2)
      (he : n.factorization q ≠ 1) : q ∈ S := by
    have pq := Nat.prime_of_mem_primeFactors hq
    have pos := fact_pos hq
    exact (hS q).mpr ⟨pq, hq2, (pq.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
  have repeated_mod_three {q : ℕ} (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2)
      (hq3 : q % 3 = 2) : q ∈ S := by
    apply repeated hq hq2
    intro he
    have := hsimple q hq hq2 he
    omega
  have f75068993 : 75068993 ∈ n.primeFactors :=
    from_component f5 prime_75068993 (by decide)
      ((by decide : 75068993 ∣ 1 + (5 : ℕ) ^ 32).trans component)
  have h75068993 : 75068993 ∈ S := repeated_mod_three f75068993 (by decide) (by decide)
  have add_fifth {q : ℕ} (hq : q ∈ S) (hnew : q ∉ ({5, 41, 641, 75068993} : Finset ℕ)) :
      5 ≤ S.card := by
    let T : Finset ℕ := {5, 41, 641, 75068993}
    have hT : T ⊆ S := by
      intro r hr
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact h5
      · exact h41
      · exact h641
      · exact h75068993
    have hsub : insert q T ⊆ S :=
      Finset.insert_subset_iff.mpr ⟨hq, hT⟩
    have hcard : (insert q T).card = 5 := by
      rw [Finset.card_insert_of_notMem hnew]
      decide
    rw [← hcard]
    exact Finset.card_le_card hsub
  have f241931001601 : 241931001601 ∈ n.primeFactors :=
    from_component f5 prime_241931001601 (by decide)
      ((by decide : 241931001601 ∣ 1 + (5 : ℕ) ^ 32).trans component)
  by_cases e241931001601 : n.factorization 241931001601 = 1
  · have f72739327 : 72739327 ∈ n.primeFactors :=
      from_component f241931001601 prime_72739327 (by decide) (by rw [e241931001601]; decide)
    by_cases e72739327 : n.factorization 72739327 = 1
    · have f17 : 17 ∈ n.primeFactors :=
        from_component f72739327 (by decide) (by decide) (by rw [e72739327]; decide)
      exact add_fifth (repeated_mod_three f17 (by decide) (by decide)) (by decide)
    · exact add_fifth (repeated f72739327 (by decide) e72739327) (by decide)
  · exact add_fifth (repeated f241931001601 (by decide) e241931001601) (by decide)

end OMA.Erdos1052ExponentFive32

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R2_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn S hS _ _ _ _ hsimple _ _ _ _ _ h5 h41 _ _ hcard _ hExp h641
  have hfive := Erdos1052ExponentFive32.five_le_card hn hS hsimple h5 h41 h641 hExp
  omega
