import OMAStatements.S_mo_105477
import Mathlib.Data.Nat.Prime.Basic

private lemma prod_pos_of_pos (s : Finset ℕ) (hs : ∀ p ∈ s, 0 < p) :
    0 < ∏ p ∈ s, p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    exact Nat.mul_pos (hs p (Finset.mem_insert_self p s))
      (ih fun q hq => hs q (Finset.mem_insert_of_mem hq))

private lemma dvd_prod_of_mem_nat {p : ℕ} {s : Finset ℕ} (hp : p ∈ s) :
    p ∣ ∏ q ∈ s, q := by
  induction s using Finset.induction_on with
  | empty => simp at hp
  | @insert q s hq ih =>
    rw [Finset.prod_insert hq]
    rcases Finset.mem_insert.mp hp with rfl | hps
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih hps) _

private lemma coprime_prod_right_nat (p : ℕ) (s : Finset ℕ)
    (hs : ∀ q ∈ s, Nat.Coprime p q) :
    Nat.Coprime p (∏ q ∈ s, q) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    rw [Finset.prod_insert hq]
    exact (hs q (Finset.mem_insert_self q s)).mul_right
      (ih fun r hr => hs r (Finset.mem_insert_of_mem hr))

private lemma exists_mod_eq_zero_add (s : Finset ℕ) (a : ℕ → ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    ∃ m : ℕ, ∀ p ∈ s, p ∣ m + a p := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p s hp ih =>
    have hp_prime : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    obtain ⟨m₀, hm₀⟩ := ih hs_prime
    set P := ∏ q ∈ s, q
    have hcop : Nat.Coprime p P := by
      apply coprime_prod_right_nat
      intro q hq
      have hq_prime : q.Prime := hs_prime q hq
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact (Nat.coprime_primes hp_prime hq_prime).mpr hne
    obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop (p - a p % p) m₀
    refine ⟨k, fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hq_s
    · have hmod : (k + a q) % q = 0 := by
        have hlt : a q % q < q := Nat.mod_lt _ hp_prime.pos
        have hk1' : k % q = (q - a q % q) % q := hk1
        calc (k + a q) % q
            = (k % q + a q % q) % q := Nat.add_mod k (a q) q
          _ = ((q - a q % q) % q + a q % q) % q := by rw [hk1']
          _ = (q - a q % q + a q % q) % q := by rw [Nat.mod_add_mod]
          _ = q % q := by rw [Nat.sub_add_cancel hlt.le]
          _ = 0 := Nat.mod_self q
      exact Nat.dvd_of_mod_eq_zero hmod
    · have hq_dvd_P : q ∣ P := dvd_prod_of_mem_nat hq_s
      have hkq : k % q = m₀ % q := Nat.ModEq.of_dvd hq_dvd_P hk2
      have hmod : (k + a q) % q = 0 := by
        calc (k + a q) % q
            = (k % q + a q % q) % q := Nat.add_mod k (a q) q
          _ = (m₀ % q + a q % q) % q := by rw [hkq]
          _ = (m₀ + a q) % q := (Nat.add_mod m₀ (a q) q).symm
          _ = 0 := Nat.mod_eq_zero_of_dvd (hm₀ q hq_s)
      exact Nat.dvd_of_mod_eq_zero hmod

theorem OMA.solution : type_of% @OMA.S_mo_105477.main := by
  intro z y a hz hcov
  set s := (Finset.range z).filter Nat.Prime
  set P := ∏ p ∈ s, p
  have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hP_pos : 0 < P := prod_pos_of_pos s fun p hp => (hs_prime p hp).pos
  obtain ⟨m, hm⟩ := exists_mod_eq_zero_add s a hs_prime
  set q := (z + P - m % P) / P
  set d := (z + P - m % P) % P
  set n := P * q + m % P
  have hm_lt : m % P < P := Nat.mod_lt m hP_pos
  have hd_lt : d < P := Nat.mod_lt _ hP_pos
  have hnd : n + d = z + P := by
    have hdiv : P * q + d = z + P - m % P := Nat.div_add_mod (z + P - m % P) P
    omega
  have hn_gt : z < n := by omega
  have hn_le : n ≤ z + P := by omega
  have hn_dvd : ∀ p, p.Prime → p < z → p ∣ n + a p := by
    intro p hp_prime hp_lt
    have hp_mem : p ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, hp_prime⟩
    have hp_dvd_P : p ∣ P := dvd_prod_of_mem_nat hp_mem
    have hp_dvd_m : p ∣ m + a p := hm p hp_mem
    have hm_eq : m + a p = P * (m / P) + (m % P + a p) := by
      have := Nat.div_add_mod m P
      omega
    have hp_dvd_rem : p ∣ m % P + a p := by
      have h1 : p ∣ P * (m / P) := Nat.dvd_mul_right_of_dvd hp_dvd_P (m / P)
      rw [hm_eq] at hp_dvd_m
      exact (Nat.dvd_add_right h1).mp hp_dvd_m
    have hn_eq : n + a p = P * q + (m % P + a p) := by omega
    rw [hn_eq]
    exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd hp_dvd_P q) hp_dvd_rem
  refine ⟨n, hn_gt, hn_le, hn_dvd, ?_⟩
  intro k hk1 hky hprime
  obtain ⟨p, hp_prime, hp_lt, hmod⟩ := hcov k hk1 hky
  have hp_dvd_na : p ∣ n + a p := hn_dvd p hp_prime hp_lt
  have hp_dvd_nk : p ∣ n + k := by
    have h1 : (n + k) % p = (n + a p) % p := by
      calc (n + k) % p
          = (n % p + k % p) % p := Nat.add_mod n k p
        _ = (n % p + a p % p) % p := by rw [hmod]
        _ = (n + a p) % p := (Nat.add_mod n (a p) p).symm
    exact Nat.dvd_of_mod_eq_zero (h1.trans (Nat.mod_eq_zero_of_dvd hp_dvd_na))
  have hlt_nk : p < n + k := by omega
  rcases hprime.eq_one_or_self_of_dvd p hp_dvd_nk with h1 | hself
  · exact hp_prime.ne_one h1
  · omega
