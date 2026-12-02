import OMAStatements.S_mo_50831
import Mathlib

open OMA.S_mo_50831

namespace Aux50831
def C (m : ℕ) : Prop := 2 ∉ Nat.digits 3 m

lemma c3 (q d : ℕ) (hd : d < 3) : C (3 * q + d) ↔ d ≠ 2 ∧ C q := by
  rcases Nat.eq_zero_or_pos (3 * q + d) with h | h
  · have hq : q = 0 := by omega
    have hd0 : d = 0 := by omega
    subst hq; subst hd0; simp [C]
  · unfold C
    rw [Nat.digits_def' (by norm_num) h]
    have h1 : (3 * q + d) % 3 = d := by omega
    have h2 : (3 * q + d) / 3 = q := by omega
    rw [h1, h2]
    simp [List.mem_cons]
    tauto

lemma C_div (a : ℕ) (h : C a) : C (a / 3) ∧ a % 3 ≠ 2 := by
  have := c3 (a / 3) (a % 3) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at this
  exact ⟨((this.1 h).2), (this.1 h).1⟩

lemma key1 : ∀ s a b m : ℕ, a + m = s → C a → C b → C m → a + m = 2 * b → a = m := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a b m hs ha hb hm hab
    by_cases h0 : a + m = 0
    · omega
    obtain ⟨ha1, ha2⟩ := C_div a ha
    obtain ⟨hb1, hb2⟩ := C_div b hb
    obtain ⟨hm1, hm2⟩ := C_div m hm
    have := ih (a / 3 + m / 3) (by omega) (a / 3) (b / 3) (m / 3) rfl ha1 hb1 hm1 (by omega)
    omega

lemma key2 : ∀ m : ℕ, ¬ C m → ∃ a b, C a ∧ C b ∧ a + m = 2 * b ∧ a < m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hm0 : m ≠ 0 := by rintro rfl; exact hm (by simp [C])
    set q := m / 3 with hq
    set d := m % 3 with hd
    have hmq : m = 3 * q + d := by omega
    have hd3 : d < 3 := Nat.mod_lt _ (by norm_num)
    by_cases hd2 : d = 2
    · by_cases hCq : C q
      · refine ⟨3 * q + 0, 3 * q + 1, ?_, ?_, by omega, by omega⟩
        · rw [c3 _ _ (by norm_num)]; exact ⟨by norm_num, hCq⟩
        · rw [c3 _ _ (by norm_num)]; exact ⟨by norm_num, hCq⟩
      · obtain ⟨a0, b0, ha, hb, hab, hlt⟩ := ih q (by omega) hCq
        refine ⟨3 * a0 + 0, 3 * b0 + 1, ?_, ?_, by omega, by omega⟩
        · rw [c3 _ _ (by norm_num)]; exact ⟨by norm_num, ha⟩
        · rw [c3 _ _ (by norm_num)]; exact ⟨by norm_num, hb⟩
    · have hCq : ¬ C q := by
        intro h
        apply hm
        rw [hmq, c3 _ _ hd3]
        exact ⟨hd2, h⟩
      obtain ⟨a0, b0, ha, hb, hab, hlt⟩ := ih q (by omega) hCq
      refine ⟨3 * a0 + d, 3 * b0 + d, ?_, ?_, by omega, by omega⟩
      · rw [c3 _ _ hd3]; exact ⟨hd2, ha⟩
      · rw [c3 _ _ hd3]; exact ⟨hd2, hb⟩

lemma cond_iff (n : ℕ) : (∃ a ∈ (List.range' 1 n).filter cantor, ∃ b ∈ (List.range' 1 n).filter cantor,
    a + (n + 1) = 2 * b) ↔ ¬ C n := by
  have mem : ∀ x, x ∈ (List.range' 1 n).filter cantor ↔ 1 ≤ x ∧ x ≤ n ∧ C (x - 1) := by
    intro x
    simp [List.mem_range', cantor, C]
    have e : (∃ i < n, x = 1 + i) ↔ 1 ≤ x ∧ x ≤ n := by
      constructor
      · rintro ⟨i, hi, rfl⟩; omega
      · intro h; exact ⟨x - 1, by omega, by omega⟩
    rw [e, and_assoc]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩ hC
    rw [mem] at ha hb
    have := key1 _ (a - 1) (b - 1) n rfl ha.2.2 hb.2.2 hC (by omega)
    omega
  · intro h
    obtain ⟨a, b, ha, hb, hab, hlt⟩ := key2 n h
    refine ⟨a + 1, (mem _).2 ⟨by omega, by omega, by simpa using ha⟩, b + 1, (mem _).2 ⟨by omega, by omega, by simpa using hb⟩, by omega⟩

end Aux50831

theorem OMA.solution : type_of% @OMA.S_mo_50831.main := by
  intro n
  induction n with
  | zero => simp [greedyList]
  | succ n ih =>
    rw [greedyList, ih, List.range'_concat, List.filter_append]
    simp only [Nat.zero_add, Nat.one_mul, add_comm 1 n]
    have hc := Aux50831.cond_iff n
    by_cases h : ¬ Aux50831.C n
    · rw [if_pos (hc.2 h)]
      have : cantor (n + 1) = false := by simpa [cantor, Aux50831.C] using h
      simp [this]
    · rw [if_neg (fun h' => h (hc.1 h'))]
      have : cantor (n + 1) = true := by simpa [cantor, Aux50831.C] using h
      simp [this]
