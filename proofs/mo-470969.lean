import OMAStatements.S_mo_470969
import Mathlib

/-! If a polynomial `P` agreed with the point count at every prime, then at primes `p = 3 mod 4`
(where `-1` is not a square, so only the origin solves the equations) the count is `1`; there are
infinitely many such primes, so `P = 1`. But the count at `p = 5` is `9`. -/

namespace OMA.P470969

lemma count_five : @OMA.S_mo_470969.count 5 ⟨by norm_num⟩ = 9 := by
  unfold OMA.S_mo_470969.count
  decide +kernel

lemma count_three_mod_four (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    OMA.S_mo_470969.count p = 1 := by
  unfold OMA.S_mo_470969.count
  rw [Finset.card_eq_one]
  refine ⟨(0, 0, 0), ?_⟩
  ext ⟨x, y, z⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hy : y = 0 := by
      by_contra hy
      have hsq : IsSquare (-1 : ZMod p) := ⟨x / y, by
        field_simp
        linear_combination (-1 : ZMod p) * h1⟩
      have := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
      omega
    subst hy
    simp at h1 h3
    exact ⟨h1, rfl, h3⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp

end OMA.P470969

theorem OMA.solution : type_of% @OMA.S_mo_470969.main := by
  intro P
  by_contra hcon
  push_neg at hcon
  have hP : P = 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hT : {p : ℕ | p.Prime ∧ p % 4 = 3}.Infinite := by
      apply Set.infinite_of_forall_exists_gt
      intro n
      obtain ⟨p, hpn, hpp, hpm⟩ := Nat.forall_exists_prime_gt_and_eq_mod
        (q := 4) (a := 3) (by decide) n
      refine ⟨p, ⟨hpp, ?_⟩, hpn⟩
      have := (ZMod.natCast_eq_natCast_iff' p 3 4).mp (by simpa using hpm)
      simpa using this
    refine Set.Infinite.mono ?_ (hT.image Nat.cast_injective.injOn)
    rintro _ ⟨p, ⟨hpp, hpm⟩, rfl⟩
    haveI : Fact p.Prime := ⟨hpp⟩
    simp only [Set.mem_setOf_eq, Polynomial.eval_one]
    rw [hcon p hpp]
    have := OMA.P470969.count_three_mod_four p hpm
    simp [this]
  have h5 := hcon 5 (by norm_num)
  rw [hP, OMA.P470969.count_five] at h5
  norm_num at h5
