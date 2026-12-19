import OMAStatements.S_mo_419943
import Mathlib

namespace OMA_Helpers
open Finset OMA.S_mo_419943

lemma factors_of_const (A B : Finset ℕ) (n : ℕ) (w : ℕ → ℕ → ℚ)
    (hw : ∀ i ∈ A, ∀ j ∈ B, w i j = 1 / ((A.card : ℚ) * B.card)) : factors A B n w := by
  intro x y
  rw [← mul_pow]
  congr 1
  unfold joint tail
  have : ∑ i ∈ above A x, ∑ j ∈ above B y, w i j
      = ∑ i ∈ above A x, ∑ j ∈ above B y, 1 / ((A.card : ℚ) * B.card) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact hw i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1
  rw [this]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

lemma supp_facts (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    next p ∈ support (primorial p) ∧
    ∀ x ∈ support (primorial p), next p ≤ x ∧ x ≤ primorial p := by
  have hs := Nat.find_spec (Nat.exists_infinite_primes (p+1))
  have hq : (next p).Prime := hs.2
  have hpq : p + 1 ≤ next p := hs.1
  refine ⟨?_, ?_⟩
  · simp only [support, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hq.one_lt, ?_⟩
    · obtain ⟨r, hr, hpr, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul p (by omega)
      have h1 : next p ≤ r := Nat.find_min' _ ⟨hpr, hr⟩
      have h2 : 2 * p ∣ primorial p := by
        apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
        · exact (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
        · exact Finset.dvd_prod_of_mem _ (by simp [Finset.mem_filter, Nat.prime_two]; omega)
        · exact Finset.dvd_prod_of_mem _ (by simp [Finset.mem_filter, hp])
      have := Nat.le_of_dvd (primorial_pos p) h2
      omega
    · unfold primorial
      apply Nat.Coprime.prod_right
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      exact (Nat.coprime_primes hq hi.2).2 (by omega)
  · intro x hx
    simp only [support, Finset.mem_filter, Finset.mem_range] at hx
    refine ⟨?_, by omega⟩
    have hmp : x.minFac.Prime := Nat.minFac_prime (by omega)
    have hle : x.minFac ≤ x := Nat.minFac_le (by omega)
    have hlt : p < x.minFac := by
      by_contra hc
      have hd : x.minFac ∣ primorial p :=
        Finset.dvd_prod_of_mem _ (by simp [Finset.mem_filter, hmp]; omega)
      have := Nat.dvd_one.1 ((Nat.dvd_gcd (Nat.minFac_dvd x) hd).trans
        (by rw [hx.2.2]))
      exact hmp.one_lt.ne' this
    have : next p ≤ x.minFac := Nat.find_min' _ ⟨hlt, hmp⟩
    omega

lemma mean_bounds (N q m : ℕ) (hq : q ∈ support N)
    (hS : ∀ x ∈ support N, q ≤ x ∧ x ≤ N) :
    (q:ℚ) ≤ mean N m ∧ mean N m ≤ q + tolerance N m := by
  set S := support N with hSdef
  have hc0 : 0 < S.card := Finset.card_pos.2 ⟨q, hq⟩
  have hc : (0:ℚ) < (S.card:ℚ)^(m+1) := by positivity
  have hcard : (draws S m).card = S.card^(m+1) := by
    simp [draws, Fintype.card_piFinset]
  have hcard' : (draws (S.erase q) m).card = (S.card - 1)^(m+1) := by
    simp [draws, Fintype.card_piFinset, Finset.card_erase_of_mem hq]
  have hlow : ∀ f ∈ draws S m, q ≤ low f ∧ ∀ i, low f ≤ f i := by
    intro f hf
    simp only [draws, Fintype.mem_piFinset] at hf
    refine ⟨Finset.le_inf' _ _ (fun i _ => (hS _ (hf i)).1), fun i => Finset.inf'_le _ (by simp)⟩
  unfold mean tolerance
  rw [← hSdef]
  constructor
  · rw [le_div_iff₀ hc]
    have : ∑ f ∈ draws S m, (q:ℚ) ≤ ∑ f ∈ draws S m, (low f : ℚ) :=
      Finset.sum_le_sum (fun f hf => by exact_mod_cast (hlow f hf).1)
    simp only [Finset.sum_const, nsmul_eq_mul, hcard] at this
    push_cast at this
    linarith
  · rw [div_le_iff₀ hc]
    have key : ∀ f ∈ draws S m, (low f : ℚ) ≤
        q + N * (if f ∈ draws (S.erase q) m then 1 else 0) := by
      intro f hf
      have hf' := hf
      simp only [draws, Fintype.mem_piFinset] at hf'
      split_ifs with h
      · have h1 := (hlow f hf).2 0
        have h2 := (hS _ (hf' 0)).2
        have : (low f : ℚ) ≤ N := by exact_mod_cast h1.trans h2
        have : (0:ℚ) ≤ q := by positivity
        linarith
      · simp only [draws, Fintype.mem_piFinset, not_forall] at h
        obtain ⟨i, hi⟩ := h
        have : f i = q := by
          by_contra hne
          exact hi (Finset.mem_erase.2 ⟨hne, hf' i⟩)
        have h1 := (hlow f hf).2 i
        rw [this] at h1
        have : (low f : ℚ) ≤ q := by exact_mod_cast h1
        linarith
    have h2 := Finset.sum_le_sum key
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at h2
    have hsub : draws (S.erase q) m ⊆ draws S m := by
      intro f hf
      simp only [draws, Fintype.mem_piFinset] at hf ⊢
      exact fun i => Finset.mem_of_mem_erase (hf i)
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub, hcard'] at h2
    simp only [Finset.sum_const, nsmul_eq_mul, hcard] at h2
    have hc1 : 1 ≤ S.card := hc0
    have hne : (S.card : ℚ) ≠ 0 := by positivity
    rw [div_pow, add_mul, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hne)]
    push_cast [hc1] at h2 ⊢
    linarith

lemma two_lt (A : Finset ℕ) (h : 2 ≤ A.card) : ∃ a1 ∈ A, ∃ a2 ∈ A, a1 < a2 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, ha, b, hb, h⟩
  · exact ⟨b, hb, a, ha, h⟩

end OMA_Helpers

open OMA_Helpers OMA.S_mo_419943 in
theorem OMA.solution : type_of% @OMA.S_mo_419943.main := by
  refine ⟨?_, ?_⟩
  · intro p q hp hq hp3 hq3 _ m A B
    have hA : 1 ≤ A.card := Finset.card_pos.2 ⟨_, (supp_facts p hp hp3).1⟩
    have hB : 1 ≤ B.card := Finset.card_pos.2 ⟨_, (supp_facts q hq hq3).1⟩
    have hAq : (A.card : ℚ) ≠ 0 := by positivity
    have hBq : (B.card : ℚ) ≠ 0 := by positivity
    refine ⟨⟨fun _ _ => 1 / ((A.card : ℚ) * B.card), ⟨?_, ?_, ?_⟩,
      factors_of_const A B _ _ (fun _ _ _ _ => rfl)⟩, ?_⟩
    · intro i _ j _; positivity
    · intro i _
      rw [Finset.sum_const, nsmul_eq_mul]; field_simp
    · intro j _
      rw [Finset.sum_const, nsmul_eq_mul]; field_simp
    constructor
    · rintro ⟨w, ⟨hw0, hrow, hcol⟩, hf⟩
      by_contra hcon
      apply hf
      apply factors_of_const
      rcases Nat.lt_or_ge A.card 2 with h | h
      · obtain ⟨a0, ha0⟩ := Finset.card_eq_one.1 (show A.card = 1 by omega)
        intro i hi j hj
        have := hcol j hj
        rw [ha0, Finset.sum_singleton] at this
        rw [ha0, Finset.mem_singleton] at hi
        subst hi
        rw [this, ha0]; simp
      · have h' : B.card = 1 := by omega
        obtain ⟨b0, hb0⟩ := Finset.card_eq_one.1 h'
        intro i hi j hj
        have := hrow i hi
        rw [hb0, Finset.sum_singleton] at this
        rw [hb0, Finset.mem_singleton] at hj
        subst hj
        rw [this, hb0]; simp
    · rintro ⟨ha2, hb2⟩
      obtain ⟨a1, ha1, a2, ha2', hlta⟩ := two_lt A ha2
      obtain ⟨b1, hb1, b2, hb2', hltb⟩ := two_lt B hb2
      set c : ℚ := 1 / ((A.card : ℚ) * B.card) with hcdef
      have hcpos : 0 < c := by positivity
      set s : ℕ → ℚ := fun i => (if i = a2 then (1:ℚ) else 0) - (if i = a1 then 1 else 0) with hsdef
      set t : ℕ → ℚ := fun i => (if i = b2 then (1:ℚ) else 0) - (if i = b1 then 1 else 0) with htdef
      have hs : ∀ T : Finset ℕ, ∑ i ∈ T, s i = (if a2 ∈ T then 1 else 0) - (if a1 ∈ T then 1 else 0) := by
        intro T; simp [hsdef, Finset.sum_sub_distrib]
      have ht : ∀ T : Finset ℕ, ∑ i ∈ T, t i = (if b2 ∈ T then 1 else 0) - (if b1 ∈ T then 1 else 0) := by
        intro T; simp [htdef, Finset.sum_sub_distrib]
      have hsb : ∀ i, -1 ≤ s i ∧ s i ≤ 1 := by
        intro i; simp only [hsdef]; split_ifs <;> norm_num
      have htb : ∀ i, -1 ≤ t i ∧ t i ≤ 1 := by
        intro i; simp only [htdef]; split_ifs <;> norm_num
      have hsA : ∑ i ∈ A, s i = 0 := by rw [hs]; simp [ha1, ha2']
      have htB : ∑ i ∈ B, t i = 0 := by rw [ht]; simp [hb1, hb2']
      have hdouble : ∀ T U : Finset ℕ, ∑ i ∈ T, ∑ j ∈ U, (c + c * (s i * t j)) =
          T.card * U.card * c + c * ((∑ i ∈ T, s i) * (∑ j ∈ U, t j)) := by
        intro T U
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
          Finset.sum_mul_sum]
        ring
      refine ⟨fun i j => c + c * (s i * t j), ⟨?_, ?_, ?_⟩, ?_⟩
      · intro i _ j _
        obtain ⟨h1, h2⟩ := hsb i
        obtain ⟨h3, h4⟩ := htb j
        have : -1 ≤ s i * t j := by nlinarith
        dsimp only
        nlinarith
      · intro i _
        dsimp only
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, htB]
        rw [hcdef]; field_simp; ring
      · intro j _
        dsimp only
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
          ← Finset.sum_mul, hsA]
        rw [hcdef]; field_simp; ring
      · intro hf
        have := hf a1 b1
        rw [← mul_pow] at this
        unfold joint tail at this
        rw [hdouble, hs, ht] at this
        have e1 : a2 ∈ above A a1 := Finset.mem_filter.2 ⟨ha2', hlta⟩
        have e2 : a1 ∉ above A a1 := fun h => lt_irrefl _ (Finset.mem_filter.1 h).2
        have e3 : b2 ∈ above B b1 := Finset.mem_filter.2 ⟨hb2', hltb⟩
        have e4 : b1 ∉ above B b1 := fun h => lt_irrefl _ (Finset.mem_filter.1 h).2
        simp only [e1, e2, e3, e4, if_true, if_false, sub_zero, mul_one] at this
        have hP : ((above A a1).card : ℚ) / A.card * ((above B b1).card / B.card)
            = (above A a1).card * (above B b1).card * c := by
          rw [hcdef]; field_simp
        rw [hP] at this
        rw [pow_left_inj₀ (by positivity) (by positivity) (by omega)] at this
        linarith
  · intro p hp hp3 m q r N M delta
    have hs := Nat.find_spec (Nat.exists_infinite_primes (p+1))
    have hq : q.Prime := hs.2
    have hpq : p + 1 ≤ q := hs.1
    obtain ⟨h1, h2⟩ := supp_facts p hp hp3
    obtain ⟨h3, h4⟩ := supp_facts q hq (by omega)
    obtain ⟨b1, b2⟩ := mean_bounds N q m h1 h2
    obtain ⟨b3, b4⟩ := mean_bounds M r m h3 h4
    constructor
    · show mean M m - mean N m - tolerance M m ≤ r - q
      linarith
    · show (r : ℚ) - q ≤ mean M m - mean N m + tolerance N m
      linarith
