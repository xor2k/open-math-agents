import OMAStatements.S_mo_288894
import Mathlib

namespace OMA.P288894
open OMA.S_mo_288894

lemma digits_pos (a : ℕ) : 1 ≤ digits a := by simp [digits]

lemma sum_toFinset_le (l : List ℕ) :
    ∑ a ∈ l.toFinset, digits a ≤ (l.map digits).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases hx : x ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem hx]; omega
    · rw [Finset.sum_insert hx]; omega

lemma digits_le_lt (a T : ℕ) (h : digits a ≤ T) : a < 2 ^ T := by
  unfold digits at h
  exact Nat.lt_pow_of_log_lt (by norm_num) (by omega)

lemma sum_digits_lower (S : Finset ℕ) (T : ℕ) :
    (S.card - 2 ^ T) * (T + 1) ≤ ∑ a ∈ S, digits a := by
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun a => digits a ≤ T) digits
  have h1 : (S.filter (fun a => digits a ≤ T)).card ≤ 2 ^ T := by
    calc (S.filter (fun a => digits a ≤ T)).card ≤ (Finset.range (2 ^ T)).card := by
          apply Finset.card_le_card
          intro a ha
          rw [Finset.mem_filter] at ha
          exact Finset.mem_range.2 (digits_le_lt a T ha.2)
      _ = 2 ^ T := Finset.card_range _
  have h2 : (S.filter (fun a => ¬ digits a ≤ T)).card * (T + 1) ≤
      ∑ a ∈ S.filter (fun a => ¬ digits a ≤ T), digits a := by
    have := Finset.card_nsmul_le_sum (S.filter (fun a => ¬ digits a ≤ T)) digits (T + 1)
      (by intro a ha; rw [Finset.mem_filter] at ha; omega)
    simpa [mul_comm] using this
  have hc := Finset.card_filter_add_card_filter_not (s := S) (fun a => digits a ≤ T)
  have h3 : S.card - 2 ^ T ≤ (S.filter (fun a => ¬ digits a ≤ T)).card := by omega
  calc (S.card - 2 ^ T) * (T + 1) ≤ (S.filter (fun a => ¬ digits a ≤ T)).card * (T + 1) :=
        Nat.mul_le_mul_right _ h3
    _ ≤ _ := h2
    _ ≤ _ := by omega

end OMA.P288894

theorem OMA.solution : type_of% @OMA.S_mo_288894.main := by
  intro rate hrate
  rintro ⟨C, D, B, N, h⟩
  set T := C * D * B with hT
  obtain ⟨n, hn, hr⟩ := hrate (D * B * (2 ^ T * (T + 1))) N
  obtain ⟨out, h1, h2, h3⟩ := h n hn
  set m := (OMA.S_mo_288894.primes out).card with hm
  have h4 : rate n ≤ D * B * m := by
    calc rate n ≤ D * out.length := h2
      _ ≤ D * (B * m) := Nat.mul_le_mul_left _ h3
      _ = D * B * m := by ring
  have h5 : 2 ^ T * (T + 1) < m := by
    have : D * B * (2 ^ T * (T + 1)) < D * B * m := lt_of_lt_of_le hr h4
    exact Nat.lt_of_mul_lt_mul_left this
  have h6 : OMA.S_mo_288894.bits out ≤ T * m := by
    calc OMA.S_mo_288894.bits out ≤ C * rate n := h1
      _ ≤ C * (D * B * m) := Nat.mul_le_mul_left _ h4
      _ = T * m := by rw [hT]; ring
  have h7 : ∑ a ∈ OMA.S_mo_288894.primes out, OMA.S_mo_288894.digits a ≤ OMA.S_mo_288894.bits out := by
    refine le_trans ?_ (OMA.P288894.sum_toFinset_le out)
    apply Finset.sum_le_sum_of_subset
    exact Finset.filter_subset _ _
  have h8 := OMA.P288894.sum_digits_lower (OMA.S_mo_288894.primes out) T
  rw [← hm] at h8
  have h9 : (m - 2 ^ T) * (T + 1) ≤ T * m := by omega
  have he : 2 ^ T ≤ m := by
    have : 2 ^ T ≤ 2 ^ T * (T + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨q, hq⟩ : ∃ q, m = 2 ^ T + q := ⟨m - 2 ^ T, by omega⟩
  rw [hq, Nat.add_sub_cancel_left] at h9
  rw [hq] at h5
  nlinarith
