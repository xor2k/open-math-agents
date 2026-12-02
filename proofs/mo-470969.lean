import OMAStatements.S_mo_470969
import Mathlib

namespace OMA.S_mo_470969

lemma count_three (p : ℕ) [hp : Fact p.Prime] (h3 : p % 4 = 3) : count p = 1 := by
  have hns : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have key : ∀ x y : ZMod p, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by
    intro x y h
    by_cases hy : y = 0
    · subst hy; simp at h; exact ⟨h, rfl⟩
    · exfalso; apply hns
      refine ⟨x / y, ?_⟩
      have : x ^ 2 = -y ^ 2 := by linear_combination h
      field_simp
      linear_combination -this
  unfold count
  rw [Finset.card_eq_one]
  refine ⟨(0, 0, 0), ?_⟩
  ext ⟨x, y, z⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, -, h3⟩
    obtain ⟨hx, hy⟩ := key _ _ h1
    obtain ⟨-, hz⟩ := key _ _ h3
    exact ⟨hx, hy, hz⟩
  · rintro ⟨rfl, rfl, rfl⟩; simp

lemma count_five : @count 5 ⟨by norm_num⟩ = 9 := by
  unfold count
  decide +kernel

end OMA.S_mo_470969

theorem OMA.solution : type_of% @OMA.S_mo_470969.main := by
  intro P
  by_contra hcon
  push_neg at hcon
  have hinf : {p : ℕ | p.Prime ∧ (p : ZMod 4) = 3}.Infinite :=
    Nat.infinite_setOfPred_prime_and_eq_mod (q := 4) (a := 3) (by decide)
  have hP : P = 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    have himg : ((fun p : ℕ => (p : ℚ)) '' {p : ℕ | p.Prime ∧ (p : ZMod 4) = 3}).Infinite :=
      hinf.image (fun a _ b _ h => by exact_mod_cast h)
    refine himg.mono ?_
    rintro _ ⟨p, ⟨hp, h4⟩, rfl⟩
    have h3 : p % 4 = 3 := by
      have := (ZMod.natCast_eq_natCast_iff' p 3 4).mp (by simpa using h4)
      simpa using this
    have hc := hcon p hp
    have hpf : Fact p.Prime := ⟨hp⟩
    show P.eval (p : ℚ) = (1 : Polynomial ℚ).eval (p : ℚ)
    rw [hc, Polynomial.eval_one, OMA.S_mo_470969.count_three p h3]; simp
  have := hcon 5 (by norm_num)
  rw [hP, Polynomial.eval_one] at this
  have h9 := OMA.S_mo_470969.count_five
  have h9' : ((@OMA.S_mo_470969.count 5 ⟨by norm_num⟩ : ℕ) : ℚ) = 9 := by
    exact_mod_cast h9
  rw [h9'] at this
  norm_num at this
