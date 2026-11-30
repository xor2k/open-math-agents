import OMAStatements.S_mo_335655
import Mathlib

namespace OMA.S_mo_335655

theorem dis_aux : ¬ (∀ (r : ℕ) (n : ℤ) (lam mu : ℂ) (A B : Expansion),
      0 < r → n ≠ 0 → lam ≠ 0 → mu ≠ 0 →
      below r A n → below r B (-n) →
      (∃ c : ℂ, c ≠ 0 ∧
        jac r (Finsupp.single (n + (r : ℤ), 1) lam + A)
          (Finsupp.single (-n, 0) mu + B) = Finsupp.single (0, 0) c) →
      (∀ (i : ℤ) (j : ℕ), 0 < j → A (i, j) = 0) ∧ B = 0) := by
  intro h
  have key := h 1 (-1) 1 1 0 (Finsupp.single (0,1) 1) (by omega) (by omega) one_ne_zero one_ne_zero
    (by intro i j h; simp at h)
    (by
      intro i j hij
      by_cases h0 : (i, j) = (0, 1)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0; norm_num
      · rw [Finsupp.single_apply, if_neg (Ne.symm h0)] at hij; exact absurd rfl hij)
    ⟨-1, by norm_num, by
      simp only [jac, add_zero]
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_add_index' (by simp) (by intros; simp [mul_add, Finsupp.single_add]),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      norm_num⟩
  have := key.2
  have h2 := congrArg (fun f : Expansion => f (0,1)) this
  simp at h2
end OMA.S_mo_335655

theorem OMA.solution : type_of% @OMA.S_mo_335655.main :=
  OMA.S_mo_335655.dis_aux
