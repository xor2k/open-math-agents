import OMAStatements.S_mo_72255
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_72255.main := by
  intro s hs
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  have hG : Real.Gamma ((n + 1 : ℕ) : ℝ) = (n.factorial : ℝ) := by
    rw [Nat.cast_add_one, Real.Gamma_nat_eq_factorial]
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold OMA.S_mo_72255.P
  rw [hG, Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have h1 : ((n.factorial : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) * (2 * k + 1) := by
      field_simp at hk ⊢
      nlinarith [Real.pi_pos]
    have h2 : ((n.factorial : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) * (2 * k + 1) := by
      exact_mod_cast h1
    have h3 : ((n + 1 : ℕ) : ℤ) ∣ ((n.factorial : ℤ) + 1) := ⟨_, h2⟩
    have h4 : (n + 1) ∣ n.factorial + 1 := by exact_mod_cast h3
    by_cases hn : n = 0
    · subst hn
      simp at h2
      omega
    · apply (Nat.prime_iff_fac_equiv_neg_one (by omega)).2
      have : ((n + 1 - 1).factorial : ZMod (n + 1)) = -1 := by
        simp only [Nat.add_sub_cancel]
        have := (ZMod.natCast_eq_zero_iff _ _).2 h4
        push_cast at this
        exact eq_neg_of_add_eq_zero_left this
      exact this
  · intro hp
    by_cases h2 : n + 1 = 2
    · have : n = 1 := by omega
      subst this
      exact ⟨0, by norm_num⟩
    · have hodd : Odd (n + 1) := hp.odd_of_ne_two h2
      have hev : Even n.factorial := by
        apply (Nat.even_iff.2 _)
        have : 2 ∣ n.factorial := Nat.dvd_factorial (by norm_num) (by
          have := hp.two_le; have : n + 1 ≠ 2 := h2; omega)
        omega
      haveI := Fact.mk hp
      have hw := ZMod.wilsons_lemma (p := n + 1)
      simp only [Nat.add_sub_cancel] at hw
      have hd : (n + 1) ∣ n.factorial + 1 := by
        apply (ZMod.natCast_eq_zero_iff _ _).1
        push_cast; rw [hw]; ring
      obtain ⟨m, hm⟩ := hd
      have hmodd : Odd m := by
        have : Odd (n.factorial + 1) := hev.add_one
        rw [hm] at this
        exact (Nat.odd_mul.1 this).2
      obtain ⟨j, hj⟩ := hmodd
      refine ⟨j, ?_⟩
      have hm' : (n.factorial : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) * m := by exact_mod_cast hm
      rw [hm', hj]
      push_cast
      field_simp
