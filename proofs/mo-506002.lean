import OMAStatements.S_mo_506002
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_506002.main := by
  intro p hp
  dsimp only
  set Γ : ℕ → ℤ := fun n ↦ (-1 : ℤ) ^ n * ∏ k ∈ (Finset.Ico 1 n).filter (fun k ↦ ¬ p ∣ k), (k : ℤ)
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hins : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hins, Finset.filter_insert]
    have hnot : n ∉ (Finset.Ico 1 n).filter (fun k ↦ ¬ p ∣ k) := by
      simp [Finset.mem_filter, Finset.mem_Ico]
    by_cases hpd : p ∣ n
    · simp only [hpd, not_true_eq_false, ↓reduceIte, pow_succ]; ring
    · simp only [hpd, not_false_eq_true, ↓reduceIte, Finset.prod_insert hnot, pow_succ]; ring
  · intro n hdvd
    have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpr.dvd_or_dvd hdvd with hneg | hprod
    · have hunit : IsUnit ((-1 : ℤ) ^ n) := isUnit_one.neg.pow n
      have h1 : (p : ℤ) ∣ 1 := by
        rcases Int.isUnit_iff.mp hunit with h | h <;> rw [h] at hneg
        · exact hneg
        · simpa using hneg
      exact hp.ne_one (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1)
    · rw [Prime.dvd_finsetProd_iff hpr] at hprod
      obtain ⟨k, hk, hpk⟩ := hprod
      simp only [Finset.mem_filter] at hk
      exact hk.2 (by exact_mod_cast hpk)
  · have hfilt : (Finset.Ico 1 p).filter (fun k ↦ ¬ p ∣ k) = Finset.Ico 1 p := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Ico, and_iff_left_iff_imp]
      intro ⟨hk1, hkp⟩ hpd
      exact absurd (Nat.le_of_dvd (by omega) hpd) (by omega)
    change (((-1 : ℤ) ^ p * ∏ k ∈ (Finset.Ico 1 p).filter (fun k ↦ ¬ p ∣ k), (k : ℤ) : ℤ) : ZMod p) = 1
    rw [hfilt]
    have hfact : ∏ k ∈ Finset.Ico 1 p, k = (p - 1).factorial := by
      have hgen : ∀ q : ℕ, ∏ k ∈ Finset.Ico 1 (q + 1), k = q.factorial := by
        intro q; induction q with
        | zero => simp
        | succ m ih =>
          have hins : Finset.Ico 1 (m + 1 + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
            ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hins, Finset.prod_insert (by simp [Finset.mem_Ico]), ih, Nat.factorial_succ]
      have := hgen (p - 1)
      rwa [Nat.sub_add_cancel hp.pos] at this
    have hcast : (∏ k ∈ Finset.Ico 1 p, (k : ZMod p)) = ((p - 1).factorial : ZMod p) := by
      rw [← hfact]; push_cast; rfl
    push_cast
    rw [hcast]
    let : Fact p.Prime := ⟨hp⟩
    rw [ZMod.wilsons_lemma p]
    rcases hp.eq_two_or_odd with rfl | hodd
    · norm_num; linear_combination -(CharP.cast_eq_zero (ZMod 2) 2)
    · have ho : Odd p := Nat.odd_iff.mpr hodd
      rw [ho.neg_one_pow]
      ring
