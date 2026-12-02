import OMAStatements.S_oeis_a252594

open Finset Filter Topology
open OMA.S_oeis_a252594

namespace OMA.P_oeis_a252594

private lemma root_modEq {n k : ℕ} (hn : 1 < n) (hk : k ^ n % n = 1) :
    k ^ n ≡ 1 [MOD n] := by
  change k ^ n % n = 1 % n
  rw [hk, Nat.mod_eq_of_lt hn]

private lemma root_odd {n k : ℕ} (hn : 1 < n) (he : 2 ∣ n) (hk : k ^ n % n = 1) :
    Odd k := by
  by_contra h
  have hd : 2 ∣ k := by rw [Nat.odd_iff] at h; omega
  have hzero : k ^ n ≡ 0 [MOD 2] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_pow hd (by omega))
  have hcontra := hzero.symm.trans ((root_modEq hn hk).of_dvd he)
  norm_num [Nat.ModEq] at hcontra

private lemma roots_not_complements {n x y : ℕ} (hn : 2 < n) (ho : Odd n)
    (hx : x ^ n % n = 1) (hy : y ^ n % n = 1) (hxy : x + y = n) : False := by
  have hx' : (x : ZMod n) ^ n = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (root_modEq (by omega) hx)
  have hy' : (y : ZMod n) ^ n = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (root_modEq (by omega) hy)
  have hsum : (x : ZMod n) + (y : ZMod n) = 0 := by
    rw [← Nat.cast_add, hxy, ZMod.natCast_self]
  have hneg : (y : ZMod n) = -(x : ZMod n) := eq_neg_of_add_eq_zero_right hsum
  rw [hneg, ho.neg_pow, hx'] at hy'
  have htwo : ((2 : ℕ) : ZMod n) = 0 := by
    change (2 : ZMod n) = 0
    calc
      (2 : ZMod n) = 1 + 1 := by norm_num
      _ = -1 + 1 := congrArg (fun z : ZMod n => z + 1) hy'.symm
      _ = 0 := neg_add_cancel _
  exact (not_le_of_gt hn) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 n).mp htwo))

/-- Among the residues modulo an even number all roots are odd, and modulo an odd
number at most one of each pair of opposite nonzero residues is a root. -/
private lemma twice_countRoots_le (n : ℕ) : 2 * countRoots n ≤ n := by
  by_cases hn : 2 < n
  · let s := (range n).filter (fun k => 0 < k ∧ k ^ n % n = 1)
    change 2 * s.card ≤ n
    have hs (k : ℕ) (hk : k ∈ s) : k < n ∧ 0 < k ∧ k ^ n % n = 1 := by
      simpa [s] using hk
    by_cases he : 2 ∣ n
    · have hodd (k : ℕ) (hk : k ∈ s) : k % 2 = 1 :=
        Nat.odd_iff.mp (root_odd (by omega) he (hs k hk).2.2)
      have hc : s.card ≤ (range (n / 2)).card := by
        apply card_le_card_of_injOn (fun k : ℕ => k / 2)
        · intro k hk
          have hklt := (hs k hk).1
          have hkodd := hodd k hk
          change k / 2 ∈ range (n / 2)
          rw [mem_range]
          omega
        · intro x hx y hy h
          have hxodd := hodd x hx
          have hyodd := hodd y hy
          change x / 2 = y / 2 at h
          omega
      rw [card_range] at hc
      omega
    · let t := s.image (fun k => n - k)
      have ho : Odd n := by rw [Nat.odd_iff]; omega
      have hdisj : Disjoint s t := by
        refine disjoint_left.mpr ?_
        intro x hx hxt
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hxt
        exact roots_not_complements hn ho (hs _ hx).2.2 (hs _ hy).2.2
          (Nat.sub_add_cancel (hs _ hy).1.le)
      have ht : t.card = s.card := by
        apply card_image_of_injOn
        intro x hx y hy h
        have hxlt := (hs x hx).1
        have hylt := (hs y hy).1
        change n - x = n - y at h
        omega
      have hsub : s ∪ t ⊆ range n := by
        intro x hx
        rw [mem_union] at hx
        rcases hx with hx | hx
        · exact mem_range.mpr (hs x hx).1
        · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
          exact mem_range.mpr (by have := (hs y hy).2.1; omega)
      have hc := card_le_card hsub
      rw [card_union_of_disjoint hdisj, ht, card_range] at hc
      omega
  · interval_cases n <;> decide

-- adapted from `shift` in oeis-a306570.lean
private lemma odd_root_two_pow (j k : ℕ) (hk : Odd k) :
    k ^ (2 ^ (j + 1)) % (2 ^ (j + 1)) = 1 := by
  have hc : Nat.Coprime k (2 ^ (j + 1)) :=
    (Nat.coprime_two_right.mpr hk).pow_right _
  have ht : k ^ (2 ^ j) ≡ 1 [MOD 2 ^ (j + 1)] := by
    simpa [Nat.totient_prime_pow_succ Nat.prime_two] using Nat.ModEq.pow_totient hc
  have hmod : k ^ (2 ^ (j + 1)) ≡ 1 [MOD 2 ^ (j + 1)] := by
    simpa only [← pow_mul, ← pow_succ, one_pow] using ht.pow 2
  have hn : 1 < (2 : ℕ) ^ (j + 1) := by
    rw [pow_succ]
    have : 0 < (2 : ℕ) ^ j := by positivity
    omega
  change k ^ (2 ^ (j + 1)) % (2 ^ (j + 1)) = 1 % (2 ^ (j + 1)) at hmod
  exact hmod.trans (Nat.mod_eq_of_lt hn)

private lemma countRoots_two_pow (j : ℕ) : countRoots (2 ^ (j + 1)) = 2 ^ j := by
  unfold countRoots
  apply card_eq_of_bijective (fun i _ => 2 * i + 1)
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    have hn : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
    have hp : 0 < (2 : ℕ) ^ j := by positivity
    have ho := Nat.odd_iff.mp
      (root_odd (by omega : 1 < (2 : ℕ) ^ (j + 1)) (by rw [hn]; exact dvd_mul_right _ _) hk.2.2)
    refine ⟨k / 2, by omega, by omega⟩
  · intro i hi
    simp only [mem_filter, mem_range]
    rw [pow_succ' (2 : ℕ) j] at *
    refine ⟨by omega, by omega, ?_⟩
    rw [← pow_succ' (2 : ℕ) j]
    exact odd_root_two_pow j _ (Nat.odd_iff.mpr (by omega))
  · intro i j hi hj h
    omega

private lemma record_two_pow (j : ℕ) : IsRecord (2 ^ (j + 1)) := by
  refine ⟨by positivity, ?_⟩
  intro m _ hm
  have hb := twice_countRoots_le m
  rw [countRoots_two_pow, pow_succ'] at *
  omega

end OMA.P_oeis_a252594

open OMA.P_oeis_a252594

/-- The normalized root count is one half at arbitrarily large record positions. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a252594.main) := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_inf_principal.mp
    (Metric.tendsto_nhds.mp h (1 / 24 : ℝ) (by norm_num)))
  have hd := hN (2 ^ (N + 1)) (by
    have := Nat.lt_pow_self (n := N + 1) (by decide : 1 < 2)
    omega) (record_two_pow N)
  rw [countRoots_two_pow] at hd
  have hr : ((2 ^ N : ℕ) : ℝ) / ((2 ^ (N + 1) : ℕ) : ℝ) = 1 / 2 := by
    push_cast
    rw [pow_succ]
    field_simp
  rw [hr, Real.dist_eq] at hd
  norm_num at hd
