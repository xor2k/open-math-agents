import OMAReductions.R_oeis_a103674_R1
import Mathlib

namespace A103674H

def ok (m : ℕ) : ℕ → Bool
  | 0 => false
  | f + 1 => m % 1024 == 720 || ok (m / 2) f

lemma ok_spec (f : ℕ) : ∀ m, ok m f = true → ∃ k, m / 2 ^ k % 1024 = 720 := by
  induction f with
  | zero => intro m h; simp [ok] at h
  | succ f ih =>
    intro m h
    simp only [ok, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, by simpa using h⟩
    · obtain ⟨k, hk⟩ := ih _ h
      refine ⟨k + 1, ?_⟩
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact hk

lemma key (m k : ℕ) (h : m / 2 ^ k % 1024 = 720) :
    (Nat.digits 2 720) <:+: (Nat.digits 2 m) := by
  set A := m % 2 ^ k
  set R := m / 2 ^ k
  have hA : (Nat.digits 2 A).length ≤ k :=
    (Nat.digits_length_le_iff (by norm_num) A).2 (Nat.mod_lt _ (by positivity))
  have hR : R = 720 + 2 ^ (Nat.digits 2 720).length * (R / 1024) := by
    have : (Nat.digits 2 720).length = 10 := by norm_num
    rw [this]; have := Nat.mod_add_div R 1024; omega
  have hRpos : 0 < R := by omega
  have hm : m = A + 2 ^ ((Nat.digits 2 A).length + (k - (Nat.digits 2 A).length)) * R := by
    rw [Nat.add_sub_cancel' hA]; exact (Nat.mod_add_div m (2 ^ k)).symm
  rw [hm, ← Nat.digits_append_zeroes_append_digits (by norm_num) hRpos, hR,
    ← Nat.digits_append_digits (by norm_num)]
  exact ⟨Nat.digits 2 A ++ List.replicate (k - (Nat.digits 2 A).length) 0, Nat.digits 2 (R / 1024), by simp⟩

def allOk (a : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => ok (Nat.factorial a) 20000 && allOk (a + 1) c

lemma allOk_spec (c : ℕ) : ∀ a, allOk a c = true → ∀ n, a ≤ n → n < a + c → ok (Nat.factorial n) 20000 = true := by
  induction c with
  | zero => intro a _ n h1 h2; omega
  | succ c ih =>
    intro a h n h1 h2
    simp only [allOk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact h.1
    · exact ih (a + 1) h.2 n h1 (by omega)

theorem c0 : allOk 803 25 = true := by decide +kernel
theorem c1 : allOk 828 25 = true := by decide +kernel
theorem c2 : allOk 853 25 = true := by decide +kernel
theorem c3 : allOk 878 25 = true := by decide +kernel
theorem c4 : allOk 903 25 = true := by decide +kernel
theorem c5 : allOk 928 25 = true := by decide +kernel
theorem c6 : allOk 953 25 = true := by decide +kernel
theorem c7 : allOk 978 25 = true := by decide +kernel
theorem c8 : allOk 1003 25 = true := by decide +kernel
theorem c9 : allOk 1028 25 = true := by decide +kernel
theorem c10 : allOk 1053 25 = true := by decide +kernel
theorem c11 : allOk 1078 25 = true := by decide +kernel
theorem c12 : allOk 1103 25 = true := by decide +kernel
theorem c13 : allOk 1128 25 = true := by decide +kernel
theorem c14 : allOk 1153 25 = true := by decide +kernel
theorem c15 : allOk 1178 25 = true := by decide +kernel
theorem c16 : allOk 1203 25 = true := by decide +kernel
theorem c17 : allOk 1228 25 = true := by decide +kernel
theorem c18 : allOk 1253 25 = true := by decide +kernel
theorem c19 : allOk 1278 25 = true := by decide +kernel
theorem c20 : allOk 1303 25 = true := by decide +kernel
theorem c21 : allOk 1328 25 = true := by decide +kernel
theorem c22 : allOk 1353 25 = true := by decide +kernel
theorem c23 : allOk 1378 25 = true := by decide +kernel
theorem c24 : allOk 1403 25 = true := by decide +kernel
theorem c25 : allOk 1428 25 = true := by decide +kernel
theorem c26 : allOk 1453 25 = true := by decide +kernel
theorem c27 : allOk 1478 23 = true := by decide +kernel

end A103674H

open A103674H in
theorem OMA.solution : OMA.R_oeis_a103674_R1.H1 := by
  intro n h1 h2
  have hok : ok (Nat.factorial n) 20000 = true := by
    by_cases h0 : n < 828
    · exact allOk_spec _ _ c0 n (by omega) (by omega)
    by_cases h1 : n < 853
    · exact allOk_spec _ _ c1 n (by omega) (by omega)
    by_cases h2 : n < 878
    · exact allOk_spec _ _ c2 n (by omega) (by omega)
    by_cases h3 : n < 903
    · exact allOk_spec _ _ c3 n (by omega) (by omega)
    by_cases h4 : n < 928
    · exact allOk_spec _ _ c4 n (by omega) (by omega)
    by_cases h5 : n < 953
    · exact allOk_spec _ _ c5 n (by omega) (by omega)
    by_cases h6 : n < 978
    · exact allOk_spec _ _ c6 n (by omega) (by omega)
    by_cases h7 : n < 1003
    · exact allOk_spec _ _ c7 n (by omega) (by omega)
    by_cases h8 : n < 1028
    · exact allOk_spec _ _ c8 n (by omega) (by omega)
    by_cases h9 : n < 1053
    · exact allOk_spec _ _ c9 n (by omega) (by omega)
    by_cases h10 : n < 1078
    · exact allOk_spec _ _ c10 n (by omega) (by omega)
    by_cases h11 : n < 1103
    · exact allOk_spec _ _ c11 n (by omega) (by omega)
    by_cases h12 : n < 1128
    · exact allOk_spec _ _ c12 n (by omega) (by omega)
    by_cases h13 : n < 1153
    · exact allOk_spec _ _ c13 n (by omega) (by omega)
    by_cases h14 : n < 1178
    · exact allOk_spec _ _ c14 n (by omega) (by omega)
    by_cases h15 : n < 1203
    · exact allOk_spec _ _ c15 n (by omega) (by omega)
    by_cases h16 : n < 1228
    · exact allOk_spec _ _ c16 n (by omega) (by omega)
    by_cases h17 : n < 1253
    · exact allOk_spec _ _ c17 n (by omega) (by omega)
    by_cases h18 : n < 1278
    · exact allOk_spec _ _ c18 n (by omega) (by omega)
    by_cases h19 : n < 1303
    · exact allOk_spec _ _ c19 n (by omega) (by omega)
    by_cases h20 : n < 1328
    · exact allOk_spec _ _ c20 n (by omega) (by omega)
    by_cases h21 : n < 1353
    · exact allOk_spec _ _ c21 n (by omega) (by omega)
    by_cases h22 : n < 1378
    · exact allOk_spec _ _ c22 n (by omega) (by omega)
    by_cases h23 : n < 1403
    · exact allOk_spec _ _ c23 n (by omega) (by omega)
    by_cases h24 : n < 1428
    · exact allOk_spec _ _ c24 n (by omega) (by omega)
    by_cases h25 : n < 1453
    · exact allOk_spec _ _ c25 n (by omega) (by omega)
    by_cases h26 : n < 1478
    · exact allOk_spec _ _ c26 n (by omega) (by omega)
    by_cases h27 : n < 1501
    · exact allOk_spec _ _ c27 n (by omega) (by omega)
    omega
  obtain ⟨k, hk⟩ := ok_spec _ _ hok
  exact (key _ _ hk).reverse
