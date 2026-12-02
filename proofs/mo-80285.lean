import OMAStatements.S_mo_80285
import Mathlib

open Finset
open scoped Classical
open Finset
open scoped Classical

namespace OMA.S_mo_80285.Aux
open OMA.S_mo_80285

theorem solpre (p a : ℕ) (hp : p.Prime) :
    (((Ioc (p ^ (a - 1)) (p ^ a - 1)).filter fun x => x.Coprime (2 * p) ∧
      ∀ b d : ℕ, 1 < b → b < a - 1 → d ∣ x → d < p ^ b → p ^ (a - b) < x / d).card : ℤ) =
      (((p ^ a - 1) - p ^ (a - 1) : ℕ) : ℤ) -
      ∑ T : (exclusions p a).powerset.filter (·.Nonempty),
        (-1 : ℤ) ^ (T.1.card + 1) *
          ((((T.1.inf' (mem_filter.mp T.2).2 (fun t => min (p ^ a - 1) t.2)) / (T.1.lcm Prod.fst)
            - (p ^ (a - 1)) / (T.1.lcm Prod.fst) : ℕ)) : ℤ) := by
  set L := p ^ (a - 1) with hL
  set U := p ^ a - 1 with hU
  set E := exclusions p a with hE
  have hLpos : 0 < L := pow_pos hp.pos _
  let S : ℕ × ℕ → Finset ℕ := fun t => (Ioc L U).filter (fun x => t.1 ∣ x ∧ x ≤ t.2)
  have hpos : ∀ t ∈ E, 0 < t.1 := by
    intro t ht
    simp only [hE, exclusions, mem_insert, mem_biUnion, mem_Ioo, mem_image] at ht
    rcases ht with rfl | rfl | ⟨b, hb, d, hd, rfl⟩
    · norm_num
    · exact hp.pos
    · exact hd.1
  have hsub : E.biUnion S ⊆ Ioc L U := by
    intro x hx
    simp only [mem_biUnion, S, mem_filter] at hx
    obtain ⟨t, _, h, _⟩ := hx
    exact h
  have hfilt : ((Ioc L U).filter fun x => x.Coprime (2 * p) ∧
      ∀ b d : ℕ, 1 < b → b < a - 1 → d ∣ x → d < p ^ b → p ^ (a - b) < x / d) =
      Ioc L U \ E.biUnion S := by
    ext x
    simp only [mem_filter, mem_sdiff, mem_biUnion, S, not_exists, not_and]
    constructor
    · rintro ⟨hx, hc, hb⟩
      refine ⟨hx, fun t ht hx' h1 h2 => ?_⟩
      have hxpos : 0 < x := lt_of_lt_of_le hLpos (le_of_lt (mem_Ioc.mp hx).1)
      simp only [hE, exclusions, mem_insert, mem_biUnion, mem_Ioo, mem_image] at ht
      rcases ht with rfl | rfl | ⟨b, hb', d, hd, rfl⟩
      · have : 2 ∣ Nat.gcd x (2 * p) := Nat.dvd_gcd h1 (dvd_mul_right _ _)
        rw [hc] at this; omega
      · have : p ∣ Nat.gcd x (2 * p) := Nat.dvd_gcd h1 (dvd_mul_left _ _)
        rw [hc] at this; have := hp.one_lt; have := Nat.le_of_dvd one_pos ‹p ∣ 1›; omega
      · have := hb b d hb'.1 hb'.2 h1 hd.2
        obtain ⟨k, hk⟩ := h1
        have hdpos := hd.1
        subst hk
        rw [Nat.mul_div_cancel_left _ hdpos] at this
        have : k ≤ p ^ (a - b) := Nat.le_of_mul_le_mul_left h2 hdpos
        omega
    · rintro ⟨hx, hn⟩
      have hxpos : 0 < x := lt_of_lt_of_le hLpos (le_of_lt (mem_Ioc.mp hx).1)
      have hxU := (mem_Ioc.mp hx).2
      refine ⟨hx, ?_, ?_⟩
      · apply Nat.Coprime.mul_right
        · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
          intro h2
          refine hn (2, U) ?_ hx h2 hxU
          simp only [hE, exclusions, mem_insert]
          exact Or.inl rfl
        · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
          intro h2
          refine hn (p, U) ?_ hx h2 hxU
          simp only [hE, exclusions, mem_insert]
          exact Or.inr (Or.inl rfl)
      · intro b d hb1 hb2 hdx hdb
        by_contra hcon
        push Not at hcon
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdx hxpos
        refine hn (d, d * p ^ (a - b)) ?_ hx hdx ?_
        · simp only [hE, exclusions, mem_insert, mem_biUnion, mem_Ioo, mem_image]
          exact Or.inr (Or.inr ⟨b, ⟨hb1, hb2⟩, d, ⟨hdpos, hdb⟩, rfl⟩)
        · calc x = d * (x / d) := (Nat.mul_div_cancel' hdx).symm
            _ ≤ d * p ^ (a - b) := Nat.mul_le_mul_left _ hcon
  have hcardU : (Ioc L U \ E.biUnion S).card = (U - L) - (E.biUnion S).card := by
    rw [card_sdiff_of_subset hsub, Nat.card_Ioc]
  have hle : (E.biUnion S).card ≤ U - L := by
    have := card_le_card hsub
    rwa [Nat.card_Ioc] at this
  have hie := inclusion_exclusion_card_biUnion E S
  rw [hfilt, hcardU, Nat.cast_sub hle, hie]
  congr 1
  refine sum_congr rfl fun T _ => ?_
  congr 1
  have hTpos : ∀ t ∈ T.1, 0 < t.1 := fun t ht =>
    hpos t (mem_powerset.mp (mem_filter.mp T.2).1 ht)
  have hmpos : 0 < T.1.lcm Prod.fst := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨t, ht, h⟩ := h0
    have := hTpos t ht
    omega
  set m := T.1.lcm Prod.fst with hm
  set H := T.1.inf' (mem_filter.mp T.2).2 (fun t => min U t.2) with hH
  have hset : T.1.inf' (mem_filter.mp T.2).2 S = (Ioc L H).filter (fun x => m ∣ x) := by
    ext x
    simp only [S, mem_inf', mem_filter, mem_Ioc, hm, hH, Finset.le_inf'_iff]
    constructor
    · intro h
      obtain ⟨t0, ht0⟩ := (mem_filter.mp T.2).2
      exact ⟨⟨(h t0 ht0).1.1, fun b hb => le_min (h b hb).1.2 (h b hb).2.2⟩,
        Finset.lcm_dvd (fun b hb => (h b hb).2.1)⟩
    · rintro ⟨⟨hL', hx⟩, hd⟩ i hi
      exact ⟨⟨hL', (le_min_iff.mp (hx i hi)).1⟩, (Finset.dvd_lcm hi).trans hd,
        (le_min_iff.mp (hx i hi)).2⟩
  rw [hset]
  congr 1
  rcases le_total L H with hLH | hHL
  · have h1 : (Ioc L H).filter (fun x => m ∣ x) =
        (Ioc 0 H).filter (fun x => m ∣ x) \ (Ioc 0 L).filter (fun x => m ∣ x) := by
      ext x
      simp only [mem_filter, mem_Ioc, mem_sdiff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨⟨by omega, h2⟩, h3⟩, fun ⟨⟨_, h4⟩, _⟩ => by omega⟩
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        refine ⟨⟨?_, h2⟩, h3⟩
        by_contra h5
        exact h4 ⟨⟨h1, by omega⟩, h3⟩
    have h2 : (Ioc 0 L).filter (fun x => m ∣ x) ⊆ (Ioc 0 H).filter (fun x => m ∣ x) := by
      intro x
      simp only [mem_filter, mem_Ioc]
      rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
    rw [h1, card_sdiff_of_subset h2, Nat.Ioc_filter_dvd_card_eq_div,
      Nat.Ioc_filter_dvd_card_eq_div]
  · have h1 : (Ioc L H).filter (fun x => m ∣ x) = ∅ := by
      ext x
      simp only [mem_filter, mem_Ioc, notMem_empty, iff_false]
      omega
    rw [h1, card_empty]
    exact (Nat.sub_eq_zero_of_le (Nat.div_le_div_right hHL)).symm
end OMA.S_mo_80285.Aux
theorem OMA.solution : type_of% @OMA.S_mo_80285.main := by
  intro p a hp
  exact OMA.S_mo_80285.Aux.solpre p a hp
