-- Credit: @GusEllerm
import OMAReductions.R_Erdos821_erdos_821_variants_lichtman_R3
import Mathlib

open Nat Finset
open scoped BigOperators

namespace OMA.P_Erdos821_erdos_821_variants_lichtman_R3_H2

/-- For every odd positive integer `m`, `m ≤ (totient m) ^ 2`. -/
private lemma le_totient_sq_of_odd : ∀ m : ℕ, 0 < m → Odd m → m ≤ (totient m) ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hodd
    by_cases hm1 : m = 1
    · subst hm1; norm_num
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      have hp_odd : Odd p := hodd.of_dvd_nat hp_dvd
      have hp3 : 3 ≤ p := by
        have h2 := hp.two_le
        obtain ⟨k, hk⟩ := hp_odd
        omega
      let a := m.factorization p
      have ha : 1 ≤ a := by
        have hpos : 0 < m.factorization p :=
          hp.factorization_pos_of_dvd hm.ne' hp_dvd
        exact hpos
      have hpa_dvd : p ^ a ∣ m := Nat.ordProj_dvd m p
      let r := m / p ^ a
      have hm_eq : m = p ^ a * r := (Nat.mul_div_cancel' hpa_dvd).symm
      have hr_pos : 0 < r := by
        by_contra h
        have hr0 : r = 0 := Nat.eq_zero_of_not_pos h
        rw [hr0, mul_zero] at hm_eq
        omega
      have hr_odd : Odd r := hodd.of_dvd_nat ⟨p ^ a, by rw [mul_comm]; exact hm_eq⟩
      have hcop : Nat.Coprime (p ^ a) r := by
        refine Nat.Coprime.pow_left a ?_
        rw [hp.coprime_iff_not_dvd]
        intro hdvd
        have hmul_dvd : p ^ (a + 1) ∣ m := by
          rw [pow_succ, hm_eq]
          exact Nat.mul_dvd_mul_left (p ^ a) hdvd
        have hle : a + 1 ≤ m.factorization p :=
          (hp.pow_dvd_iff_le_factorization hm.ne').mp hmul_dvd
        omega
      have hr_lt : r < m := by
        have hpa_gt : 1 < p ^ a := one_lt_pow₀ hp.one_lt (by omega)
        calc r = 1 * r := (one_mul r).symm
          _ < p ^ a * r := Nat.mul_lt_mul_of_pos_right hpa_gt hr_pos
          _ = m := hm_eq.symm
      have ihr : r ≤ (totient r) ^ 2 := ih r hr_lt hr_pos hr_odd
      have hpa_le : p ^ a ≤ (totient (p ^ a)) ^ 2 := by
        rw [Nat.totient_prime_pow hp (by omega)]
        have hpow_le : p ^ (a - 1) ≤ (p ^ (a - 1)) ^ 2 := by
          have h1 : 1 ≤ p ^ (a - 1) := Nat.one_le_pow _ _ hp.pos
          nlinarith
        have hp_sq : p ≤ (p - 1) ^ 2 := by
          have : (p - 1) * (p - 1) = (p - 1) ^ 2 := (sq (p - 1)).symm
          zify [show 1 ≤ p by omega]
          nlinarith
        calc p ^ a = p ^ (a - 1) * p := by
              rw [← pow_succ, Nat.sub_add_cancel ha]
          _ ≤ (p ^ (a - 1)) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul hpow_le hp_sq
          _ = (p ^ (a - 1) * (p - 1)) ^ 2 := (mul_pow ..).symm
      calc m = p ^ a * r := hm_eq
        _ ≤ (totient (p ^ a)) ^ 2 * (totient r) ^ 2 := Nat.mul_le_mul hpa_le ihr
        _ = (totient (p ^ a) * totient r) ^ 2 := (mul_pow ..).symm
        _ = (totient m) ^ 2 := by rw [← Nat.totient_mul hcop, ← hm_eq]

/-- For every positive integer `m`, `m ≤ 2 * (totient m) ^ 2`. -/
private lemma le_two_mul_totient_sq (m : ℕ) (hm : 0 < m) : m ≤ 2 * (totient m) ^ 2 := by
  let a := m.factorization 2
  have h2a_dvd : 2 ^ a ∣ m := Nat.ordProj_dvd m 2
  let r := m / 2 ^ a
  have hm_eq : m = 2 ^ a * r := (Nat.mul_div_cancel' h2a_dvd).symm
  have hr_pos : 0 < r := by
    by_contra h
    have hr0 : r = 0 := Nat.eq_zero_of_not_pos h
    rw [hr0, mul_zero] at hm_eq
    omega
  have hr_not_even : ¬ 2 ∣ r := by
    intro hdvd
    have hmul_dvd : 2 ^ (a + 1) ∣ m := by
      rw [pow_succ, hm_eq]
      exact Nat.mul_dvd_mul_left (2 ^ a) hdvd
    have hle : a + 1 ≤ m.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').mp hmul_dvd
    omega
  have hr_odd : Odd r := Nat.odd_iff.mpr (by omega)
  have hcop : Nat.Coprime (2 ^ a) r := by
    refine Nat.Coprime.pow_left a ?_
    exact Nat.prime_two.coprime_iff_not_dvd.mpr hr_not_even
  have ihr : r ≤ (totient r) ^ 2 := le_totient_sq_of_odd r hr_pos hr_odd
  have h2a_le : 2 ^ a ≤ 2 * (totient (2 ^ a)) ^ 2 := by
    rcases Nat.eq_zero_or_pos a with ha0 | ha_pos
    · simp [ha0]
    · rw [Nat.totient_prime_pow Nat.prime_two ha_pos]
      have h1 : 1 ≤ 2 ^ (a - 1) := Nat.one_le_pow _ _ (by decide)
      have hsq : 2 ^ (a - 1) ≤ (2 ^ (a - 1)) ^ 2 := by nlinarith
      calc 2 ^ a = 2 * 2 ^ (a - 1) := by
            rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ha_pos]
        _ ≤ 2 * (2 ^ (a - 1) * (2 - 1)) ^ 2 := by simpa using Nat.mul_le_mul_left 2 hsq
  calc m = 2 ^ a * r := hm_eq
    _ ≤ (2 * (totient (2 ^ a)) ^ 2) * (totient r) ^ 2 := Nat.mul_le_mul h2a_le ihr
    _ = 2 * (totient (2 ^ a) * totient r) ^ 2 := by ring
    _ = 2 * (totient m) ^ 2 := by rw [← Nat.totient_mul hcop, ← hm_eq]

/-- Every positive totient fiber `{m | totient m = n}` is finite. -/
private lemma finite_totient_fiber {n : ℕ} (hn : 0 < n) :
    {m : ℕ | totient m = n}.Finite := by
  refine (Set.finite_le_nat (2 * n ^ 2)).subset ?_
  intro m (hm : totient m = n)
  have hm_pos : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    rw [hm0, Nat.totient_zero] at hm
    omega
  have := le_two_mul_totient_sq m hm_pos
  rw [hm] at this
  exact this

/-- Totient of a product of distinct primes equals the product of `p - 1`. -/
private lemma totient_prod_primes (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    totient (∏ p ∈ t, p) = ∏ p ∈ t, (p - 1) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := ht p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => ht q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs q hq)).mpr fun h => hps (h ▸ hq)
    rw [prod_insert hps, prod_insert hps, Nat.totient_mul hcop, Nat.totient_prime hp, ih hs]

/-- Products of distinct primes uniquely determine the finite set of primes. -/
private lemma prod_primes_inj {t₁ t₂ : Finset ℕ}
    (h₁ : ∀ p ∈ t₁, p.Prime) (h₂ : ∀ p ∈ t₂, p.Prime)
    (heq : ∏ p ∈ t₁, p = ∏ p ∈ t₂, p) : t₁ = t₂ := by
  have hsub : ∀ {a b : Finset ℕ}, (∀ p ∈ a, p.Prime) → (∀ p ∈ b, p.Prime) →
      ∏ p ∈ a, p = ∏ p ∈ b, p → a ⊆ b := by
    intro a b ha hb hprod p hp
    have hprime : p.Prime := ha p hp
    have hdvd : p ∣ ∏ q ∈ b, q := hprod ▸ dvd_prod_of_mem _ hp
    obtain ⟨q, hqb, hpq⟩ := hprime.prime.dvd_finsetProd_iff _ |>.mp hdvd
    have hEq : p = q := (Nat.prime_dvd_prime_iff_eq hprime (hb q hqb)).mp hpq
    rwa [hEq]
  exact Subset.antisymm (hsub h₁ h₂ heq) (hsub h₂ h₁ heq.symm)

private theorem h2_proof : OMA.R_Erdos821_erdos_821_variants_lichtman_R3.H2 := by
  classical
  intro s x y k hk hs
  let P : Finset (Finset ℕ) := s.powersetCard k
  have hP_card : P.card = s.card.choose k := Finset.card_powersetCard k s
  have hP_pos : 0 < P.card := by
    rw [hP_card]
    exact Nat.choose_pos hk
  have hP_ne : P.Nonempty := Finset.card_pos.mp hP_pos
  let phiVal : Finset ℕ → ℕ := fun t => ∏ p ∈ t, (p - 1)
  let prodVal : Finset ℕ → ℕ := fun t => ∏ p ∈ t, p
  have ht_props : ∀ t ∈ P, (∀ p ∈ t, p.Prime ∧ 3 ≤ p ∧ p ≤ x ∧
      ∀ q ∈ (p - 1).primeFactors, q ≤ y) ∧ t.card = k := by
    intro t ht
    rw [Finset.mem_powersetCard] at ht
    exact ⟨fun p hp => hs p (ht.1 hp), ht.2⟩
  have hphi_bounds : ∀ t ∈ P, 2 ^ k ≤ phiVal t ∧ phiVal t ≤ x ^ k := by
    intro t ht
    obtain ⟨htp, htcard⟩ := ht_props t ht
    constructor
    · calc 2 ^ k = ∏ _p ∈ t, 2 := by rw [Finset.prod_const, htcard]
        _ ≤ ∏ p ∈ t, (p - 1) := Finset.prod_le_prod' fun p hp => by have := (htp p hp).2.1; omega
    · calc ∏ p ∈ t, (p - 1) ≤ ∏ _p ∈ t, x :=
            Finset.prod_le_prod' fun p hp => by have := (htp p hp).2.2.1; omega
        _ = x ^ k := by rw [Finset.prod_const, htcard]
  have hphi_pos : ∀ t ∈ P, 0 < phiVal t := fun t ht =>
    lt_of_lt_of_le (pow_pos (by decide : 0 < 2) k) (hphi_bounds t ht).1
  have hphi_pf : ∀ t ∈ P, ∀ q ∈ (phiVal t).primeFactors, q ≤ y := by
    intro t ht q hq
    obtain ⟨htp, _⟩ := ht_props t ht
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ ∏ p ∈ t, (p - 1) := Nat.dvd_of_mem_primeFactors hq
    obtain ⟨p, hpt, hqp⟩ := (hq_prime.prime.dvd_finsetProd_iff _).mp hq_dvd
    have hp_ne : p - 1 ≠ 0 := by have := (htp p hpt).2.1; omega
    exact (htp p hpt).2.2.2 q (Nat.mem_primeFactors.mpr ⟨hq_prime, hqp, hp_ne⟩)
  have hphi_fac_lt : ∀ t ∈ P, ∀ q : ℕ, (phiVal t).factorization q < k * x + 1 := by
    intro t ht q
    obtain ⟨htp, htcard⟩ := ht_props t ht
    have hnz : ∀ p ∈ t, p - 1 ≠ 0 := fun p hp => by have := (htp p hp).2.1; omega
    have hfac_eq : (phiVal t).factorization q = ∑ p ∈ t, (p - 1).factorization q := by
      dsimp [phiVal]
      rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply]
    rw [hfac_eq]
    have hterm : ∀ p ∈ t, (p - 1).factorization q ≤ x := by
      intro p hp
      have hpx : p ≤ x := (htp p hp).2.2.1
      have hp_pos : 0 < p - 1 := by have := (htp p hp).2.1; omega
      by_cases hq : q.Prime
      · have hdvd : q ^ ((p - 1).factorization q) ∣ p - 1 := Nat.ordProj_dvd (p - 1) q
        have hle1 : q ^ ((p - 1).factorization q) ≤ p - 1 := Nat.le_of_dvd hp_pos hdvd
        have hle2 : (p - 1).factorization q < 2 ^ ((p - 1).factorization q) :=
          Nat.lt_two_pow_self
        have hle3 : 2 ^ ((p - 1).factorization q) ≤ q ^ ((p - 1).factorization q) :=
          Nat.pow_le_pow_left hq.two_le _
        omega
      · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
        exact Nat.zero_le x
    have hsum_le : ∑ p ∈ t, (p - 1).factorization q ≤ k * x := by
      calc ∑ p ∈ t, (p - 1).factorization q ≤ ∑ _p ∈ t, x := Finset.sum_le_sum hterm
        _ = t.card * x := by simp
        _ = k * x := by rw [htcard]
    omega
  -- Image `V = P.image phiVal` has cardinality `≤ (k * x + 1) ^ (y + 1)`
  let V : Finset ℕ := P.image phiVal
  have hV_ne : V.Nonempty := hP_ne.image phiVal
  have hV_card : V.card ≤ (k * x + 1) ^ (y + 1) := by
    let enc : ℕ → (Fin (y + 1) → Fin (k * x + 1)) := fun n i =>
      if h : n.factorization i.val < k * x + 1 then ⟨n.factorization i.val, h⟩
      else ⟨0, Nat.succ_pos _⟩
    have hinj : Set.InjOn enc (V : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hn₁
      obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hn₂
      refine Nat.eq_of_factorization_eq (hphi_pos t₁ ht₁).ne' (hphi_pos t₂ ht₂).ne' fun q => ?_
      by_cases hqy : q ≤ y
      · let iq : Fin (y + 1) := ⟨q, by omega⟩
        have hval := congrArg (fun f : Fin (y + 1) → Fin (k * x + 1) => (f iq).val) heq
        simp only [enc, iq, hphi_fac_lt t₁ ht₁ q, hphi_fac_lt t₂ ht₂ q, ↓reduceDIte] at hval
        exact hval
      · have h1 : q ∉ (phiVal t₁).factorization.support := by
          rw [Nat.support_factorization]; exact fun h => hqy (hphi_pf t₁ ht₁ q h)
        have h2 : q ∉ (phiVal t₂).factorization.support := by
          rw [Nat.support_factorization]; exact fun h => hqy (hphi_pf t₂ ht₂ q h)
        rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]
    have hcard_img : V.card = (V.image enc).card := (Finset.card_image_of_injOn hinj).symm
    rw [hcard_img]
    calc (V.image enc).card ≤ Fintype.card (Fin (y + 1) → Fin (k * x + 1)) :=
          Finset.card_le_univ _
      _ = (k * x + 1) ^ (y + 1) := by simp
  -- Pick `n ∈ V` maximizing fiber cardinality
  obtain ⟨n, hnV, hmax⟩ := Finset.exists_max_image V (fun n => (P.filter fun t => phiVal t = n).card) hV_ne
  obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp hnV
  set n := phiVal t₀
  have hP_le : P.card ≤ V.card * (P.filter fun t => phiVal t = n).card := by
    have hsum : ∑ m ∈ V, (P.filter fun t => phiVal t = m).card = P.card := by
      have h := Finset.sum_card_fiberwise_eq_card_filter P V phiVal
      have hfilt : P.filter (fun t => phiVal t ∈ V) = P :=
        Finset.filter_true_of_mem fun t ht => Finset.mem_image_of_mem phiVal ht
      rw [hfilt] at h
      exact h
    calc P.card = ∑ m ∈ V, (P.filter fun t => phiVal t = m).card := hsum.symm
      _ ≤ ∑ _m ∈ V, (P.filter fun t => phiVal t = n).card :=
          Finset.sum_le_sum fun m hm => hmax m hm
      _ = V.card * (P.filter fun t => phiVal t = n).card := by simp
  -- Fiber cardinality is `≤ Erdos821.g n`
  let F : Finset (Finset ℕ) := P.filter fun t => phiVal t = n
  have hF_inj : Set.InjOn prodVal (F : Set (Finset ℕ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 := (Finset.mem_filter.mp ht₁).1
    have h2 := (Finset.mem_filter.mp ht₂).1
    exact prod_primes_inj (fun p hp => (ht_props t₁ h1).1 p hp |>.1)
      (fun p hp => (ht_props t₂ h2).1 p hp |>.1) heq
  have hF_sub : ((F.image prodVal : Finset ℕ) : Set ℕ) ⊆ {m : ℕ | totient m = n} := by
    intro m hm
    rw [Finset.mem_coe, Finset.mem_image] at hm
    obtain ⟨t, htF, rfl⟩ := hm
    have htP : t ∈ P := (Finset.mem_filter.mp htF).1
    have htphi : phiVal t = n := (Finset.mem_filter.mp htF).2
    show totient (prodVal t) = n
    rw [← htphi]
    exact totient_prod_primes t (fun p hp => (ht_props t htP).1 p hp |>.1)
  have hF_le_g : F.card ≤ Erdos821.g n := by
    dsimp [Erdos821.g]
    have h1 : F.card = (F.image prodVal).card := (Finset.card_image_of_injOn hF_inj).symm
    rw [h1, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hF_sub (finite_totient_fiber (hphi_pos t₀ ht₀))
  refine ⟨n, (hphi_bounds t₀ ht₀).1, (hphi_bounds t₀ ht₀).2, ?_⟩
  rw [← hP_card]
  calc P.card ≤ V.card * F.card := hP_le
    _ ≤ (k * x + 1) ^ (y + 1) * Erdos821.g n := Nat.mul_le_mul hV_card hF_le_g

end OMA.P_Erdos821_erdos_821_variants_lichtman_R3_H2

theorem OMA.solution : OMA.R_Erdos821_erdos_821_variants_lichtman_R3.H2 :=
  OMA.P_Erdos821_erdos_821_variants_lichtman_R3_H2.h2_proof
