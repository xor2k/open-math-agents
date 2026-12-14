import OMAStatements.S_mo_262598
import Mathlib.GroupTheory.Sylow

namespace PrimeProduct

open Subgroup

private theorem normal {p q : ℕ} [hp : Fact p.Prime] (hq : q.Prime)
    (hne : p ≠ q) (hnd : ¬ p ∣ q - 1)
    {G : Type} [Group G] [Finite G] (hg : Nat.card G = p * q)
    (H : Subgroup G) (hh : Nat.card H = p) : H.Normal := by
  have hi : H.index = q := by
    apply Nat.eq_of_mul_eq_mul_left hp.out.pos
    rw [← hh, H.card_mul_index, hg, hh]
  let P : Sylow p G := Sylow.ofCard H (by
    rw [hh, hg, Nat.factorization_mul hp.out.ne_zero hq.ne_zero,
      Finsupp.add_apply, hp.out.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd ((Nat.prime_dvd_prime_iff_eq hp.out hq).not.mpr hne),
      add_zero, pow_one])
  have hd : Nat.card (Sylow p G) ∣ q := by
    rw [← hi]
    exact P.card_dvd_index
  have hc : Nat.card (Sylow p G) = 1 := by
    rcases (Nat.dvd_prime hq).mp hd with h | h
    · exact h
    · have he := card_sylow_modEq_one p G
      rw [h] at he
      exact False.elim (hnd ((Nat.modEq_iff_dvd' hq.one_le).mp he.symm))
  letI : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp hc.le
  exact P.normal_of_subsingleton

private theorem cyclic {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hnd : ¬ p ∣ q - 1) (G : Type) [Group G] (hg : Nat.card G = p * q) :
    IsCyclic G := by
  letI : Finite G := Nat.finite_of_card_ne_zero (hg ▸ mul_ne_zero hp.ne_zero hq.ne_zero)
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p (by rw [hg]; exact dvd_mul_right _ _)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) q (by rw [hg]; exact dvd_mul_left _ _)
  have nx := normal hq hlt.ne hnd hg (zpowers x) ((Nat.card_zpowers x).trans hx)
  have ny := normal hp hlt.ne' (Nat.not_dvd_of_pos_of_lt (by have := hp.one_lt; omega)
    (by omega)) (hg.trans (Nat.mul_comm _ _)) (zpowers y) ((Nat.card_zpowers y).trans hy)
  have cop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hlt.ne
  have dis : Disjoint (zpowers x) (zpowers y) := by
    apply Subgroup.disjoint_of_coprime_natCard
    rwa [Nat.card_zpowers, Nat.card_zpowers, hx, hy]
  have comm : Commute x y := Subgroup.commute_of_normal_of_disjoint _ _ nx ny dis
    x y (mem_zpowers x) (mem_zpowers y)
  apply isCyclic_of_card_le_orderOf (x * y)
  rw [comm.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [hx, hy]), hx, hy, hg]

end PrimeProduct

theorem OMA.solution : type_of% @OMA.S_mo_262598.main := by
  have general : ∀ (p q : ℕ), p.Prime → q.Prime → p < q → ¬ (p ∣ q - 1) →
      (∀ (G : Type) [Group G], Nat.card G = p * q → IsCyclic G) ∧
      (∀ (G H : Type) [Group G] [Group H],
        Nat.card G = p * q → Nat.card H = p * q → Nonempty (G ≃* H)) := by
    intro p q hp hq hlt hnd
    have hc := PrimeProduct.cyclic hp hq hlt hnd
    refine ⟨hc, ?_⟩
    intro G H _ _ hg hh
    letI := hc G hg
    letI := hc H hh
    exact ⟨mulEquivOfCyclicCardEq (hg.trans hh.symm)⟩
  exact ⟨general, by decide, (general 3 5 (by decide) (by decide) (by decide) (by decide)).2⟩
