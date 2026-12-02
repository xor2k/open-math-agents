import OMAReductions.R_oeis_a296615_R1
import Mathlib

namespace OMA.R_oeis_a296615_R1.Aux
open OMA.S_oeis_a296615

noncomputable def b (k : ℕ) : ℕ := (terms k).headD 0

theorem terms_succ (k : ℕ) : terms (k + 1) = next (terms k) :: terms k := rfl

theorem b_succ (k : ℕ) : b (k + 1) = next (terms k) := by
  simp [b, terms_succ]

theorem b_zero : b 0 = 1 := by simp [b, terms]

theorem terms_ne (k : ℕ) : terms k ≠ [] := by
  cases k <;> simp [terms]

theorem terms_len (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => simp [terms]
  | succ k ih => simp [terms_succ, ih]

theorem nonempty (l : List ℕ) : ∃ m : ℕ, m ∈ {m : ℕ | 0 < m ∧ m ∉ l ∧ ∃ j : ℕ, (l.headD 0) ^^^ m = j ^ 3} := by
  set h := l.headD 0 with hh
  set s := h + l.sum + 1 with hs
  have h1 : h < 2 ^ s := by
    have := Nat.lt_two_pow_self (n := s)
    omega
  have h2 : l.sum < 2 ^ s := by
    have := Nat.lt_two_pow_self (n := s)
    omega
  have hj : 2 ^ s ≤ (2 ^ s) ^ 3 := Nat.le_self_pow (by norm_num) _
  refine ⟨h ^^^ (2 ^ s) ^ 3, ?_⟩
  have hbig : 2 ^ s ≤ h ^^^ (2 ^ s) ^ 3 := by
    by_contra hlt
    push_neg at hlt
    have := Nat.xor_lt_two_pow h1 hlt
    rw [Nat.xor_xor_cancel_left] at this
    omega
  refine ⟨by omega, ?_, 2 ^ s, by rw [Nat.xor_xor_cancel_left]⟩
  intro hmem
  have := List.le_sum_of_mem hmem
  omega

theorem b_pos (k : ℕ) : 1 ≤ b k := by
  cases k with
  | zero => simp [b_zero]
  | succ k =>
    rw [b_succ]
    unfold next
    have := Nat.sInf_mem (nonempty (terms k))
    exact this.1

theorem b_mem (k : ℕ) : ∀ x ∈ terms k, ∃ i ≤ k, x = b i := by
  induction k with
  | zero => intro x hx; simp [terms] at hx; exact ⟨0, le_rfl, by simp [b_zero, hx]⟩
  | succ k ih =>
    intro x hx
    rw [terms_succ] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨k+1, le_rfl, by rw [b_succ]⟩
    · obtain ⟨i, hi, rfl⟩ := ih x hx
      exact ⟨i, by omega, rfl⟩

theorem b_in (k : ℕ) : ∀ i ≤ k, b i ∈ terms k := by
  induction k with
  | zero => intro i hi; have : i = 0 := by omega
            subst this; simp [b_zero, terms]
  | succ k ih =>
    intro i hi
    rw [terms_succ]
    rcases Nat.lt_or_ge i (k+1) with h | h
    · exact List.mem_cons_of_mem _ (ih i (by omega))
    · have : i = k + 1 := by omega
      subst this; rw [b_succ]; exact List.mem_cons_self

theorem b_notin (k : ℕ) : b (k + 1) ∉ terms k := by
  rw [b_succ]
  unfold next
  exact (Nat.sInf_mem (nonempty (terms k))).2.1

theorem a_eq (n : ℕ) (hn : 1 ≤ n) : a n = b (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [a, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  rw [terms_succ]
  obtain ⟨x, xs, hx⟩ : ∃ x xs, terms k = x :: xs := by
    cases h : terms k with
    | nil => exact absurd h (terms_ne k)
    | cons x xs => exact ⟨x, xs, rfl⟩
  have hl : xs.length = k := by have := terms_len k; rw [hx] at this; simpa using this
  rw [hx]
  simp only [List.reverse_cons]
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp [hl])]
  rw [List.getElem?_append_right (by simp [hl])]
  simp [hl, b, hx]

theorem inj_aux (n m : ℕ) (hn : 1 ≤ n) (hlt : n < m) : a n ≠ a m := by
  rw [a_eq n hn, a_eq m (by omega)]
  obtain ⟨m', hm'⟩ : ∃ m', m - 1 = m' + 1 := ⟨m - 2, by omega⟩
  rw [hm']
  intro h
  exact b_notin m' (h ▸ b_in m' (n - 1) (by omega))

theorem H1_proof : H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    simp only [Set.mem_setOf_eq] at *
    rw [a_eq n hn]; exact b_pos _
  · intro n hn m hm h
    simp only [Set.mem_setOf_eq] at hn hm
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact inj_aux n m hn hlt h
    · exact inj_aux m n hm hlt h.symm
  · intro n m hn hm hmr ⟨j, hj⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [a_eq (k + 1 + 1) (by omega), Nat.add_sub_cancel, b_succ]
    unfold next
    apply Nat.sInf_le
    refine ⟨by omega, ?_, j, ?_⟩
    · intro hmem
      obtain ⟨i, hi, hmi⟩ := b_mem k m hmem
      apply hmr
      refine ⟨i + 1, ?_⟩
      rw [a_eq (i + 1) (by omega), Nat.add_sub_cancel, hmi]
    · rw [a_eq (k + 1) (by omega), Nat.add_sub_cancel] at hj
      simpa [b] using hj

end OMA.R_oeis_a296615_R1.Aux

theorem OMA.solution : OMA.R_oeis_a296615_R1.H1 := by
  exact OMA.R_oeis_a296615_R1.Aux.H1_proof
