import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
# Proof of `mo-235576.R3.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2`

Proves `OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2` (`ω(m) = 4`).
-/

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma zmul_step {q a b c : ℕ} (h : (a * b) % q = c) :
    (a : ZMod q) * (b : ZMod q) = (c : ZMod q) := by
  calc ((a : ZMod q) * (b : ZMod q)) = (((a * b : ℕ) : ZMod q)) := by push_cast; rfl
    _ = (((((a * b) % q : ℕ) : ZMod q))) := (ZMod.natCast_mod (a * b) q).symm
    _ = (c : ZMod q) := by rw [h]

private lemma not_dvd_sigma_euler27 {m : ℕ} (q : ℕ) (hq : q.Prime) (_hq3 : 3 < q)
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hbad : (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1) : ¬ q ∣ sigma 1 (m ^ 2) := by
  intro ⟨k, hk⟩
  have : Fact q.Prime := ⟨hq⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
  have h27 : 27 * m ^ 2 = 1 + q * (26 * k) := by
    rw [hk] at heq hsig_ge
    zify [hm1, hsig_ge, h27m] at heq ⊢
    linarith only [heq]
  have hz' : 3 * (3 * (m : ZMod q)) ^ 2 = 1 := by
    have hz := congrArg (Nat.cast : ℕ → ZMod q) h27
    push_cast at hz
    simp only [ZMod.natCast_self, zero_mul, add_zero] at hz
    linear_combination hz
  have hne : (3 * (m : ZMod q)) ≠ 0 := by
    intro h0
    rw [h0] at hz'
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hz'
    exact zero_ne_one hz'
  have hflt : (3 * (m : ZMod q)) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne
  have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hpow2 : 2 * ((q - 1) / 2) = q - 1 := by omega
  have hpow := congrArg (fun x : ZMod q => x ^ ((q - 1) / 2)) hz'
  rw [mul_pow, ← pow_mul, hpow2, hflt, mul_one, one_pow] at hpow
  exact hbad hpow

private lemma euler_bad_79 : (3 : ZMod 79) ^ ((79 - 1) / 2) ≠ 1 := by
  have : NeZero 79 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 79) ^ 2 = (9 : ZMod 79) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 79 = 9)
  have p_4 : (3 : ZMod 79) ^ 4 = (2 : ZMod 79) := by
    have hs : (3 : ZMod 79) ^ 4 = (3 : ZMod 79) ^ 2 * (3 : ZMod 79) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 79 = 2)
  have p_8 : (3 : ZMod 79) ^ 8 = (4 : ZMod 79) := by
    have hs : (3 : ZMod 79) ^ 8 = (3 : ZMod 79) ^ 4 * (3 : ZMod 79) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (2 * 2) % 79 = 4)
  have p_16 : (3 : ZMod 79) ^ 16 = (16 : ZMod 79) := by
    have hs : (3 : ZMod 79) ^ 16 = (3 : ZMod 79) ^ 8 * (3 : ZMod 79) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (4 * 4) % 79 = 16)
  have p_32 : (3 : ZMod 79) ^ 32 = (19 : ZMod 79) := by
    have hs : (3 : ZMod 79) ^ 32 = (3 : ZMod 79) ^ 16 * (3 : ZMod 79) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (16 * 16) % 79 = 19)
  have hval : (3 : ZMod 79) ^ ((79 - 1) / 2) = (78 : ZMod 79) := by
    have hexp : (79 - 1) / 2 = 1 + 2 + 4 + 32 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 79) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_4]
    rw [p_32]
    rw [show (3 : ZMod 79) * (9 : ZMod 79) = (27 : ZMod 79) from zmul_step (by norm_num : (3 * 9) % 79 = 27)]
    rw [show (27 : ZMod 79) * (2 : ZMod 79) = (54 : ZMod 79) from zmul_step (by norm_num : (27 * 2) % 79 = 54)]
    exact zmul_step (by norm_num : (54 * 19) % 79 = 78)
  intro h; rw [hval] at h
  change ((78 : ℕ) : ZMod 79) = ((1 : ℕ) : ZMod 79) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_89 : (3 : ZMod 89) ^ ((89 - 1) / 2) ≠ 1 := by
  have : NeZero 89 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 89) ^ 2 = (9 : ZMod 89) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 89 = 9)
  have p_4 : (3 : ZMod 89) ^ 4 = (81 : ZMod 89) := by
    have hs : (3 : ZMod 89) ^ 4 = (3 : ZMod 89) ^ 2 * (3 : ZMod 89) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 89 = 81)
  have p_8 : (3 : ZMod 89) ^ 8 = (64 : ZMod 89) := by
    have hs : (3 : ZMod 89) ^ 8 = (3 : ZMod 89) ^ 4 * (3 : ZMod 89) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 89 = 64)
  have p_16 : (3 : ZMod 89) ^ 16 = (2 : ZMod 89) := by
    have hs : (3 : ZMod 89) ^ 16 = (3 : ZMod 89) ^ 8 * (3 : ZMod 89) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (64 * 64) % 89 = 2)
  have p_32 : (3 : ZMod 89) ^ 32 = (4 : ZMod 89) := by
    have hs : (3 : ZMod 89) ^ 32 = (3 : ZMod 89) ^ 16 * (3 : ZMod 89) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (2 * 2) % 89 = 4)
  have hval : (3 : ZMod 89) ^ ((89 - 1) / 2) = (88 : ZMod 89) := by
    have hexp : (89 - 1) / 2 = 4 + 8 + 32 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 89) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [p_4]
    rw [p_8]
    rw [p_32]
    rw [show (81 : ZMod 89) * (64 : ZMod 89) = (22 : ZMod 89) from zmul_step (by norm_num : (81 * 64) % 89 = 22)]
    exact zmul_step (by norm_num : (22 * 4) % 89 = 88)
  intro h; rw [hval] at h
  change ((88 : ℕ) : ZMod 89) = ((1 : ℕ) : ZMod 89) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_101 : (3 : ZMod 101) ^ ((101 - 1) / 2) ≠ 1 := by
  have : NeZero 101 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 101) ^ 2 = (9 : ZMod 101) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 101 = 9)
  have p_4 : (3 : ZMod 101) ^ 4 = (81 : ZMod 101) := by
    have hs : (3 : ZMod 101) ^ 4 = (3 : ZMod 101) ^ 2 * (3 : ZMod 101) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 101 = 81)
  have p_8 : (3 : ZMod 101) ^ 8 = (97 : ZMod 101) := by
    have hs : (3 : ZMod 101) ^ 8 = (3 : ZMod 101) ^ 4 * (3 : ZMod 101) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 101 = 97)
  have p_16 : (3 : ZMod 101) ^ 16 = (16 : ZMod 101) := by
    have hs : (3 : ZMod 101) ^ 16 = (3 : ZMod 101) ^ 8 * (3 : ZMod 101) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (97 * 97) % 101 = 16)
  have p_32 : (3 : ZMod 101) ^ 32 = (54 : ZMod 101) := by
    have hs : (3 : ZMod 101) ^ 32 = (3 : ZMod 101) ^ 16 * (3 : ZMod 101) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (16 * 16) % 101 = 54)
  have hval : (3 : ZMod 101) ^ ((101 - 1) / 2) = (100 : ZMod 101) := by
    have hexp : (101 - 1) / 2 = 2 + 16 + 32 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 101) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [p_2]
    rw [p_16]
    rw [p_32]
    rw [show (9 : ZMod 101) * (16 : ZMod 101) = (43 : ZMod 101) from zmul_step (by norm_num : (9 * 16) % 101 = 43)]
    exact zmul_step (by norm_num : (43 * 54) % 101 = 100)
  intro h; rw [hval] at h
  change ((100 : ℕ) : ZMod 101) = ((1 : ℕ) : ZMod 101) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_103 : (3 : ZMod 103) ^ ((103 - 1) / 2) ≠ 1 := by
  have : NeZero 103 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 103) ^ 2 = (9 : ZMod 103) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 103 = 9)
  have p_4 : (3 : ZMod 103) ^ 4 = (81 : ZMod 103) := by
    have hs : (3 : ZMod 103) ^ 4 = (3 : ZMod 103) ^ 2 * (3 : ZMod 103) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 103 = 81)
  have p_8 : (3 : ZMod 103) ^ 8 = (72 : ZMod 103) := by
    have hs : (3 : ZMod 103) ^ 8 = (3 : ZMod 103) ^ 4 * (3 : ZMod 103) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 103 = 72)
  have p_16 : (3 : ZMod 103) ^ 16 = (34 : ZMod 103) := by
    have hs : (3 : ZMod 103) ^ 16 = (3 : ZMod 103) ^ 8 * (3 : ZMod 103) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (72 * 72) % 103 = 34)
  have p_32 : (3 : ZMod 103) ^ 32 = (23 : ZMod 103) := by
    have hs : (3 : ZMod 103) ^ 32 = (3 : ZMod 103) ^ 16 * (3 : ZMod 103) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (34 * 34) % 103 = 23)
  have hval : (3 : ZMod 103) ^ ((103 - 1) / 2) = (102 : ZMod 103) := by
    have hexp : (103 - 1) / 2 = 1 + 2 + 16 + 32 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 103) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_16]
    rw [p_32]
    rw [show (3 : ZMod 103) * (9 : ZMod 103) = (27 : ZMod 103) from zmul_step (by norm_num : (3 * 9) % 103 = 27)]
    rw [show (27 : ZMod 103) * (34 : ZMod 103) = (94 : ZMod 103) from zmul_step (by norm_num : (27 * 34) % 103 = 94)]
    exact zmul_step (by norm_num : (94 * 23) % 103 = 102)
  intro h; rw [hval] at h
  change ((102 : ℕ) : ZMod 103) = ((1 : ℕ) : ZMod 103) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_113 : (3 : ZMod 113) ^ ((113 - 1) / 2) ≠ 1 := by
  have : NeZero 113 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 113) ^ 2 = (9 : ZMod 113) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 113 = 9)
  have p_4 : (3 : ZMod 113) ^ 4 = (81 : ZMod 113) := by
    have hs : (3 : ZMod 113) ^ 4 = (3 : ZMod 113) ^ 2 * (3 : ZMod 113) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 113 = 81)
  have p_8 : (3 : ZMod 113) ^ 8 = (7 : ZMod 113) := by
    have hs : (3 : ZMod 113) ^ 8 = (3 : ZMod 113) ^ 4 * (3 : ZMod 113) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 113 = 7)
  have p_16 : (3 : ZMod 113) ^ 16 = (49 : ZMod 113) := by
    have hs : (3 : ZMod 113) ^ 16 = (3 : ZMod 113) ^ 8 * (3 : ZMod 113) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (7 * 7) % 113 = 49)
  have p_32 : (3 : ZMod 113) ^ 32 = (28 : ZMod 113) := by
    have hs : (3 : ZMod 113) ^ 32 = (3 : ZMod 113) ^ 16 * (3 : ZMod 113) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (49 * 49) % 113 = 28)
  have hval : (3 : ZMod 113) ^ ((113 - 1) / 2) = (112 : ZMod 113) := by
    have hexp : (113 - 1) / 2 = 8 + 16 + 32 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 113) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [p_8]
    rw [p_16]
    rw [p_32]
    rw [show (7 : ZMod 113) * (49 : ZMod 113) = (4 : ZMod 113) from zmul_step (by norm_num : (7 * 49) % 113 = 4)]
    exact zmul_step (by norm_num : (4 * 28) % 113 = 112)
  intro h; rw [hval] at h
  change ((112 : ℕ) : ZMod 113) = ((1 : ℕ) : ZMod 113) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_127 : (3 : ZMod 127) ^ ((127 - 1) / 2) ≠ 1 := by
  have : NeZero 127 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 127) ^ 2 = (9 : ZMod 127) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 127 = 9)
  have p_4 : (3 : ZMod 127) ^ 4 = (81 : ZMod 127) := by
    have hs : (3 : ZMod 127) ^ 4 = (3 : ZMod 127) ^ 2 * (3 : ZMod 127) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 127 = 81)
  have p_8 : (3 : ZMod 127) ^ 8 = (84 : ZMod 127) := by
    have hs : (3 : ZMod 127) ^ 8 = (3 : ZMod 127) ^ 4 * (3 : ZMod 127) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 127 = 84)
  have p_16 : (3 : ZMod 127) ^ 16 = (71 : ZMod 127) := by
    have hs : (3 : ZMod 127) ^ 16 = (3 : ZMod 127) ^ 8 * (3 : ZMod 127) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (84 * 84) % 127 = 71)
  have p_32 : (3 : ZMod 127) ^ 32 = (88 : ZMod 127) := by
    have hs : (3 : ZMod 127) ^ 32 = (3 : ZMod 127) ^ 16 * (3 : ZMod 127) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (71 * 71) % 127 = 88)
  have hval : (3 : ZMod 127) ^ ((127 - 1) / 2) = (126 : ZMod 127) := by
    have hexp : (127 - 1) / 2 = 1 + 2 + 4 + 8 + 16 + 32 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 127) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_4]
    rw [p_8]
    rw [p_16]
    rw [p_32]
    rw [show (3 : ZMod 127) * (9 : ZMod 127) = (27 : ZMod 127) from zmul_step (by norm_num : (3 * 9) % 127 = 27)]
    rw [show (27 : ZMod 127) * (81 : ZMod 127) = (28 : ZMod 127) from zmul_step (by norm_num : (27 * 81) % 127 = 28)]
    rw [show (28 : ZMod 127) * (84 : ZMod 127) = (66 : ZMod 127) from zmul_step (by norm_num : (28 * 84) % 127 = 66)]
    rw [show (66 : ZMod 127) * (71 : ZMod 127) = (114 : ZMod 127) from zmul_step (by norm_num : (66 * 71) % 127 = 114)]
    exact zmul_step (by norm_num : (114 * 88) % 127 = 126)
  intro h; rw [hval] at h
  change ((126 : ℕ) : ZMod 127) = ((1 : ℕ) : ZMod 127) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_151 : (3 : ZMod 151) ^ ((151 - 1) / 2) ≠ 1 := by
  have : NeZero 151 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 151) ^ 2 = (9 : ZMod 151) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 151 = 9)
  have p_4 : (3 : ZMod 151) ^ 4 = (81 : ZMod 151) := by
    have hs : (3 : ZMod 151) ^ 4 = (3 : ZMod 151) ^ 2 * (3 : ZMod 151) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 151 = 81)
  have p_8 : (3 : ZMod 151) ^ 8 = (68 : ZMod 151) := by
    have hs : (3 : ZMod 151) ^ 8 = (3 : ZMod 151) ^ 4 * (3 : ZMod 151) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 151 = 68)
  have p_16 : (3 : ZMod 151) ^ 16 = (94 : ZMod 151) := by
    have hs : (3 : ZMod 151) ^ 16 = (3 : ZMod 151) ^ 8 * (3 : ZMod 151) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (68 * 68) % 151 = 94)
  have p_32 : (3 : ZMod 151) ^ 32 = (78 : ZMod 151) := by
    have hs : (3 : ZMod 151) ^ 32 = (3 : ZMod 151) ^ 16 * (3 : ZMod 151) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (94 * 94) % 151 = 78)
  have p_64 : (3 : ZMod 151) ^ 64 = (44 : ZMod 151) := by
    have hs : (3 : ZMod 151) ^ 64 = (3 : ZMod 151) ^ 32 * (3 : ZMod 151) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (78 * 78) % 151 = 44)
  have hval : (3 : ZMod 151) ^ ((151 - 1) / 2) = (150 : ZMod 151) := by
    have hexp : (151 - 1) / 2 = 1 + 2 + 8 + 64 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 151) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_8]
    rw [p_64]
    rw [show (3 : ZMod 151) * (9 : ZMod 151) = (27 : ZMod 151) from zmul_step (by norm_num : (3 * 9) % 151 = 27)]
    rw [show (27 : ZMod 151) * (68 : ZMod 151) = (24 : ZMod 151) from zmul_step (by norm_num : (27 * 68) % 151 = 24)]
    exact zmul_step (by norm_num : (24 * 44) % 151 = 150)
  intro h; rw [hval] at h
  change ((150 : ℕ) : ZMod 151) = ((1 : ℕ) : ZMod 151) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_163 : (3 : ZMod 163) ^ ((163 - 1) / 2) ≠ 1 := by
  have : NeZero 163 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 163) ^ 2 = (9 : ZMod 163) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 163 = 9)
  have p_4 : (3 : ZMod 163) ^ 4 = (81 : ZMod 163) := by
    have hs : (3 : ZMod 163) ^ 4 = (3 : ZMod 163) ^ 2 * (3 : ZMod 163) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 163 = 81)
  have p_8 : (3 : ZMod 163) ^ 8 = (41 : ZMod 163) := by
    have hs : (3 : ZMod 163) ^ 8 = (3 : ZMod 163) ^ 4 * (3 : ZMod 163) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 163 = 41)
  have p_16 : (3 : ZMod 163) ^ 16 = (51 : ZMod 163) := by
    have hs : (3 : ZMod 163) ^ 16 = (3 : ZMod 163) ^ 8 * (3 : ZMod 163) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (41 * 41) % 163 = 51)
  have p_32 : (3 : ZMod 163) ^ 32 = (156 : ZMod 163) := by
    have hs : (3 : ZMod 163) ^ 32 = (3 : ZMod 163) ^ 16 * (3 : ZMod 163) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (51 * 51) % 163 = 156)
  have p_64 : (3 : ZMod 163) ^ 64 = (49 : ZMod 163) := by
    have hs : (3 : ZMod 163) ^ 64 = (3 : ZMod 163) ^ 32 * (3 : ZMod 163) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (156 * 156) % 163 = 49)
  have hval : (3 : ZMod 163) ^ ((163 - 1) / 2) = (162 : ZMod 163) := by
    have hexp : (163 - 1) / 2 = 1 + 16 + 64 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 163) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_16]
    rw [p_64]
    rw [show (3 : ZMod 163) * (51 : ZMod 163) = (153 : ZMod 163) from zmul_step (by norm_num : (3 * 51) % 163 = 153)]
    exact zmul_step (by norm_num : (153 * 49) % 163 = 162)
  intro h; rw [hval] at h
  change ((162 : ℕ) : ZMod 163) = ((1 : ℕ) : ZMod 163) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_197 : (3 : ZMod 197) ^ ((197 - 1) / 2) ≠ 1 := by
  have : NeZero 197 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 197) ^ 2 = (9 : ZMod 197) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 197 = 9)
  have p_4 : (3 : ZMod 197) ^ 4 = (81 : ZMod 197) := by
    have hs : (3 : ZMod 197) ^ 4 = (3 : ZMod 197) ^ 2 * (3 : ZMod 197) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 197 = 81)
  have p_8 : (3 : ZMod 197) ^ 8 = (60 : ZMod 197) := by
    have hs : (3 : ZMod 197) ^ 8 = (3 : ZMod 197) ^ 4 * (3 : ZMod 197) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 197 = 60)
  have p_16 : (3 : ZMod 197) ^ 16 = (54 : ZMod 197) := by
    have hs : (3 : ZMod 197) ^ 16 = (3 : ZMod 197) ^ 8 * (3 : ZMod 197) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (60 * 60) % 197 = 54)
  have p_32 : (3 : ZMod 197) ^ 32 = (158 : ZMod 197) := by
    have hs : (3 : ZMod 197) ^ 32 = (3 : ZMod 197) ^ 16 * (3 : ZMod 197) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (54 * 54) % 197 = 158)
  have p_64 : (3 : ZMod 197) ^ 64 = (142 : ZMod 197) := by
    have hs : (3 : ZMod 197) ^ 64 = (3 : ZMod 197) ^ 32 * (3 : ZMod 197) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (158 * 158) % 197 = 142)
  have hval : (3 : ZMod 197) ^ ((197 - 1) / 2) = (196 : ZMod 197) := by
    have hexp : (197 - 1) / 2 = 2 + 32 + 64 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 197) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [p_2]
    rw [p_32]
    rw [p_64]
    rw [show (9 : ZMod 197) * (158 : ZMod 197) = (43 : ZMod 197) from zmul_step (by norm_num : (9 * 158) % 197 = 43)]
    exact zmul_step (by norm_num : (43 * 142) % 197 = 196)
  intro h; rw [hval] at h
  change ((196 : ℕ) : ZMod 197) = ((1 : ℕ) : ZMod 197) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_199 : (3 : ZMod 199) ^ ((199 - 1) / 2) ≠ 1 := by
  have : NeZero 199 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 199) ^ 2 = (9 : ZMod 199) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 199 = 9)
  have p_4 : (3 : ZMod 199) ^ 4 = (81 : ZMod 199) := by
    have hs : (3 : ZMod 199) ^ 4 = (3 : ZMod 199) ^ 2 * (3 : ZMod 199) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 199 = 81)
  have p_8 : (3 : ZMod 199) ^ 8 = (193 : ZMod 199) := by
    have hs : (3 : ZMod 199) ^ 8 = (3 : ZMod 199) ^ 4 * (3 : ZMod 199) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 199 = 193)
  have p_16 : (3 : ZMod 199) ^ 16 = (36 : ZMod 199) := by
    have hs : (3 : ZMod 199) ^ 16 = (3 : ZMod 199) ^ 8 * (3 : ZMod 199) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (193 * 193) % 199 = 36)
  have p_32 : (3 : ZMod 199) ^ 32 = (102 : ZMod 199) := by
    have hs : (3 : ZMod 199) ^ 32 = (3 : ZMod 199) ^ 16 * (3 : ZMod 199) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (36 * 36) % 199 = 102)
  have p_64 : (3 : ZMod 199) ^ 64 = (56 : ZMod 199) := by
    have hs : (3 : ZMod 199) ^ 64 = (3 : ZMod 199) ^ 32 * (3 : ZMod 199) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (102 * 102) % 199 = 56)
  have hval : (3 : ZMod 199) ^ ((199 - 1) / 2) = (198 : ZMod 199) := by
    have hexp : (199 - 1) / 2 = 1 + 2 + 32 + 64 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 199) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_32]
    rw [p_64]
    rw [show (3 : ZMod 199) * (9 : ZMod 199) = (27 : ZMod 199) from zmul_step (by norm_num : (3 * 9) % 199 = 27)]
    rw [show (27 : ZMod 199) * (102 : ZMod 199) = (167 : ZMod 199) from zmul_step (by norm_num : (27 * 102) % 199 = 167)]
    exact zmul_step (by norm_num : (167 * 56) % 199 = 198)
  intro h; rw [hval] at h
  change ((198 : ℕ) : ZMod 199) = ((1 : ℕ) : ZMod 199) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_211 : (3 : ZMod 211) ^ ((211 - 1) / 2) ≠ 1 := by
  have : NeZero 211 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 211) ^ 2 = (9 : ZMod 211) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 211 = 9)
  have p_4 : (3 : ZMod 211) ^ 4 = (81 : ZMod 211) := by
    have hs : (3 : ZMod 211) ^ 4 = (3 : ZMod 211) ^ 2 * (3 : ZMod 211) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 211 = 81)
  have p_8 : (3 : ZMod 211) ^ 8 = (20 : ZMod 211) := by
    have hs : (3 : ZMod 211) ^ 8 = (3 : ZMod 211) ^ 4 * (3 : ZMod 211) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 211 = 20)
  have p_16 : (3 : ZMod 211) ^ 16 = (189 : ZMod 211) := by
    have hs : (3 : ZMod 211) ^ 16 = (3 : ZMod 211) ^ 8 * (3 : ZMod 211) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (20 * 20) % 211 = 189)
  have p_32 : (3 : ZMod 211) ^ 32 = (62 : ZMod 211) := by
    have hs : (3 : ZMod 211) ^ 32 = (3 : ZMod 211) ^ 16 * (3 : ZMod 211) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (189 * 189) % 211 = 62)
  have p_64 : (3 : ZMod 211) ^ 64 = (46 : ZMod 211) := by
    have hs : (3 : ZMod 211) ^ 64 = (3 : ZMod 211) ^ 32 * (3 : ZMod 211) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (62 * 62) % 211 = 46)
  have hval : (3 : ZMod 211) ^ ((211 - 1) / 2) = (210 : ZMod 211) := by
    have hexp : (211 - 1) / 2 = 1 + 8 + 32 + 64 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 211) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_8]
    rw [p_32]
    rw [p_64]
    rw [show (3 : ZMod 211) * (20 : ZMod 211) = (60 : ZMod 211) from zmul_step (by norm_num : (3 * 20) % 211 = 60)]
    rw [show (60 : ZMod 211) * (62 : ZMod 211) = (133 : ZMod 211) from zmul_step (by norm_num : (60 * 62) % 211 = 133)]
    exact zmul_step (by norm_num : (133 * 46) % 211 = 210)
  intro h; rw [hval] at h
  change ((210 : ℕ) : ZMod 211) = ((1 : ℕ) : ZMod 211) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_271 : (3 : ZMod 271) ^ ((271 - 1) / 2) ≠ 1 := by
  have : NeZero 271 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 271) ^ 2 = (9 : ZMod 271) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 271 = 9)
  have p_4 : (3 : ZMod 271) ^ 4 = (81 : ZMod 271) := by
    have hs : (3 : ZMod 271) ^ 4 = (3 : ZMod 271) ^ 2 * (3 : ZMod 271) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 271 = 81)
  have p_8 : (3 : ZMod 271) ^ 8 = (57 : ZMod 271) := by
    have hs : (3 : ZMod 271) ^ 8 = (3 : ZMod 271) ^ 4 * (3 : ZMod 271) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 271 = 57)
  have p_16 : (3 : ZMod 271) ^ 16 = (268 : ZMod 271) := by
    have hs : (3 : ZMod 271) ^ 16 = (3 : ZMod 271) ^ 8 * (3 : ZMod 271) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (57 * 57) % 271 = 268)
  have p_32 : (3 : ZMod 271) ^ 32 = (9 : ZMod 271) := by
    have hs : (3 : ZMod 271) ^ 32 = (3 : ZMod 271) ^ 16 * (3 : ZMod 271) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (268 * 268) % 271 = 9)
  have p_64 : (3 : ZMod 271) ^ 64 = (81 : ZMod 271) := by
    have hs : (3 : ZMod 271) ^ 64 = (3 : ZMod 271) ^ 32 * (3 : ZMod 271) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (9 * 9) % 271 = 81)
  have p_128 : (3 : ZMod 271) ^ 128 = (57 : ZMod 271) := by
    have hs : (3 : ZMod 271) ^ 128 = (3 : ZMod 271) ^ 64 * (3 : ZMod 271) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (81 * 81) % 271 = 57)
  have hval : (3 : ZMod 271) ^ ((271 - 1) / 2) = (270 : ZMod 271) := by
    have hexp : (271 - 1) / 2 = 1 + 2 + 4 + 128 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 271) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_4]
    rw [p_128]
    rw [show (3 : ZMod 271) * (9 : ZMod 271) = (27 : ZMod 271) from zmul_step (by norm_num : (3 * 9) % 271 = 27)]
    rw [show (27 : ZMod 271) * (81 : ZMod 271) = (19 : ZMod 271) from zmul_step (by norm_num : (27 * 81) % 271 = 19)]
    exact zmul_step (by norm_num : (19 * 57) % 271 = 270)
  intro h; rw [hval] at h
  change ((270 : ℕ) : ZMod 271) = ((1 : ℕ) : ZMod 271) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_281 : (3 : ZMod 281) ^ ((281 - 1) / 2) ≠ 1 := by
  have : NeZero 281 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 281) ^ 2 = (9 : ZMod 281) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 281 = 9)
  have p_4 : (3 : ZMod 281) ^ 4 = (81 : ZMod 281) := by
    have hs : (3 : ZMod 281) ^ 4 = (3 : ZMod 281) ^ 2 * (3 : ZMod 281) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 281 = 81)
  have p_8 : (3 : ZMod 281) ^ 8 = (98 : ZMod 281) := by
    have hs : (3 : ZMod 281) ^ 8 = (3 : ZMod 281) ^ 4 * (3 : ZMod 281) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 281 = 98)
  have p_16 : (3 : ZMod 281) ^ 16 = (50 : ZMod 281) := by
    have hs : (3 : ZMod 281) ^ 16 = (3 : ZMod 281) ^ 8 * (3 : ZMod 281) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (98 * 98) % 281 = 50)
  have p_32 : (3 : ZMod 281) ^ 32 = (252 : ZMod 281) := by
    have hs : (3 : ZMod 281) ^ 32 = (3 : ZMod 281) ^ 16 * (3 : ZMod 281) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (50 * 50) % 281 = 252)
  have p_64 : (3 : ZMod 281) ^ 64 = (279 : ZMod 281) := by
    have hs : (3 : ZMod 281) ^ 64 = (3 : ZMod 281) ^ 32 * (3 : ZMod 281) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (252 * 252) % 281 = 279)
  have p_128 : (3 : ZMod 281) ^ 128 = (4 : ZMod 281) := by
    have hs : (3 : ZMod 281) ^ 128 = (3 : ZMod 281) ^ 64 * (3 : ZMod 281) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (279 * 279) % 281 = 4)
  have hval : (3 : ZMod 281) ^ ((281 - 1) / 2) = (280 : ZMod 281) := by
    have hexp : (281 - 1) / 2 = 4 + 8 + 128 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 281) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [p_4]
    rw [p_8]
    rw [p_128]
    rw [show (81 : ZMod 281) * (98 : ZMod 281) = (70 : ZMod 281) from zmul_step (by norm_num : (81 * 98) % 281 = 70)]
    exact zmul_step (by norm_num : (70 * 4) % 281 = 280)
  intro h; rw [hval] at h
  change ((280 : ℕ) : ZMod 281) = ((1 : ℕ) : ZMod 281) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_379 : (3 : ZMod 379) ^ ((379 - 1) / 2) ≠ 1 := by
  have : NeZero 379 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 379) ^ 2 = (9 : ZMod 379) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 379 = 9)
  have p_4 : (3 : ZMod 379) ^ 4 = (81 : ZMod 379) := by
    have hs : (3 : ZMod 379) ^ 4 = (3 : ZMod 379) ^ 2 * (3 : ZMod 379) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 379 = 81)
  have p_8 : (3 : ZMod 379) ^ 8 = (118 : ZMod 379) := by
    have hs : (3 : ZMod 379) ^ 8 = (3 : ZMod 379) ^ 4 * (3 : ZMod 379) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 379 = 118)
  have p_16 : (3 : ZMod 379) ^ 16 = (280 : ZMod 379) := by
    have hs : (3 : ZMod 379) ^ 16 = (3 : ZMod 379) ^ 8 * (3 : ZMod 379) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (118 * 118) % 379 = 280)
  have p_32 : (3 : ZMod 379) ^ 32 = (326 : ZMod 379) := by
    have hs : (3 : ZMod 379) ^ 32 = (3 : ZMod 379) ^ 16 * (3 : ZMod 379) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (280 * 280) % 379 = 326)
  have p_64 : (3 : ZMod 379) ^ 64 = (156 : ZMod 379) := by
    have hs : (3 : ZMod 379) ^ 64 = (3 : ZMod 379) ^ 32 * (3 : ZMod 379) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (326 * 326) % 379 = 156)
  have p_128 : (3 : ZMod 379) ^ 128 = (80 : ZMod 379) := by
    have hs : (3 : ZMod 379) ^ 128 = (3 : ZMod 379) ^ 64 * (3 : ZMod 379) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (156 * 156) % 379 = 80)
  have hval : (3 : ZMod 379) ^ ((379 - 1) / 2) = (378 : ZMod 379) := by
    have hexp : (379 - 1) / 2 = 1 + 4 + 8 + 16 + 32 + 128 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 379) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_4]
    rw [p_8]
    rw [p_16]
    rw [p_32]
    rw [p_128]
    rw [show (3 : ZMod 379) * (81 : ZMod 379) = (243 : ZMod 379) from zmul_step (by norm_num : (3 * 81) % 379 = 243)]
    rw [show (243 : ZMod 379) * (118 : ZMod 379) = (249 : ZMod 379) from zmul_step (by norm_num : (243 * 118) % 379 = 249)]
    rw [show (249 : ZMod 379) * (280 : ZMod 379) = (363 : ZMod 379) from zmul_step (by norm_num : (249 * 280) % 379 = 363)]
    rw [show (363 : ZMod 379) * (326 : ZMod 379) = (90 : ZMod 379) from zmul_step (by norm_num : (363 * 326) % 379 = 90)]
    exact zmul_step (by norm_num : (90 * 80) % 379 = 378)
  intro h; rw [hval] at h
  change ((378 : ℕ) : ZMod 379) = ((1 : ℕ) : ZMod 379) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_401 : (3 : ZMod 401) ^ ((401 - 1) / 2) ≠ 1 := by
  have : NeZero 401 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 401) ^ 2 = (9 : ZMod 401) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 401 = 9)
  have p_4 : (3 : ZMod 401) ^ 4 = (81 : ZMod 401) := by
    have hs : (3 : ZMod 401) ^ 4 = (3 : ZMod 401) ^ 2 * (3 : ZMod 401) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 401 = 81)
  have p_8 : (3 : ZMod 401) ^ 8 = (145 : ZMod 401) := by
    have hs : (3 : ZMod 401) ^ 8 = (3 : ZMod 401) ^ 4 * (3 : ZMod 401) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 401 = 145)
  have p_16 : (3 : ZMod 401) ^ 16 = (173 : ZMod 401) := by
    have hs : (3 : ZMod 401) ^ 16 = (3 : ZMod 401) ^ 8 * (3 : ZMod 401) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (145 * 145) % 401 = 173)
  have p_32 : (3 : ZMod 401) ^ 32 = (255 : ZMod 401) := by
    have hs : (3 : ZMod 401) ^ 32 = (3 : ZMod 401) ^ 16 * (3 : ZMod 401) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (173 * 173) % 401 = 255)
  have p_64 : (3 : ZMod 401) ^ 64 = (63 : ZMod 401) := by
    have hs : (3 : ZMod 401) ^ 64 = (3 : ZMod 401) ^ 32 * (3 : ZMod 401) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (255 * 255) % 401 = 63)
  have p_128 : (3 : ZMod 401) ^ 128 = (360 : ZMod 401) := by
    have hs : (3 : ZMod 401) ^ 128 = (3 : ZMod 401) ^ 64 * (3 : ZMod 401) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (63 * 63) % 401 = 360)
  have hval : (3 : ZMod 401) ^ ((401 - 1) / 2) = (400 : ZMod 401) := by
    have hexp : (401 - 1) / 2 = 8 + 64 + 128 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 401) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [p_8]
    rw [p_64]
    rw [p_128]
    rw [show (145 : ZMod 401) * (63 : ZMod 401) = (313 : ZMod 401) from zmul_step (by norm_num : (145 * 63) % 401 = 313)]
    exact zmul_step (by norm_num : (313 * 360) % 401 = 400)
  intro h; rw [hval] at h
  change ((400 : ℕ) : ZMod 401) = ((1 : ℕ) : ZMod 401) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_439 : (3 : ZMod 439) ^ ((439 - 1) / 2) ≠ 1 := by
  have : NeZero 439 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 439) ^ 2 = (9 : ZMod 439) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 439 = 9)
  have p_4 : (3 : ZMod 439) ^ 4 = (81 : ZMod 439) := by
    have hs : (3 : ZMod 439) ^ 4 = (3 : ZMod 439) ^ 2 * (3 : ZMod 439) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 439 = 81)
  have p_8 : (3 : ZMod 439) ^ 8 = (415 : ZMod 439) := by
    have hs : (3 : ZMod 439) ^ 8 = (3 : ZMod 439) ^ 4 * (3 : ZMod 439) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 439 = 415)
  have p_16 : (3 : ZMod 439) ^ 16 = (137 : ZMod 439) := by
    have hs : (3 : ZMod 439) ^ 16 = (3 : ZMod 439) ^ 8 * (3 : ZMod 439) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (415 * 415) % 439 = 137)
  have p_32 : (3 : ZMod 439) ^ 32 = (331 : ZMod 439) := by
    have hs : (3 : ZMod 439) ^ 32 = (3 : ZMod 439) ^ 16 * (3 : ZMod 439) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (137 * 137) % 439 = 331)
  have p_64 : (3 : ZMod 439) ^ 64 = (250 : ZMod 439) := by
    have hs : (3 : ZMod 439) ^ 64 = (3 : ZMod 439) ^ 32 * (3 : ZMod 439) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (331 * 331) % 439 = 250)
  have p_128 : (3 : ZMod 439) ^ 128 = (162 : ZMod 439) := by
    have hs : (3 : ZMod 439) ^ 128 = (3 : ZMod 439) ^ 64 * (3 : ZMod 439) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (250 * 250) % 439 = 162)
  have hval : (3 : ZMod 439) ^ ((439 - 1) / 2) = (438 : ZMod 439) := by
    have hexp : (439 - 1) / 2 = 1 + 2 + 8 + 16 + 64 + 128 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 439) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_8]
    rw [p_16]
    rw [p_64]
    rw [p_128]
    rw [show (3 : ZMod 439) * (9 : ZMod 439) = (27 : ZMod 439) from zmul_step (by norm_num : (3 * 9) % 439 = 27)]
    rw [show (27 : ZMod 439) * (415 : ZMod 439) = (230 : ZMod 439) from zmul_step (by norm_num : (27 * 415) % 439 = 230)]
    rw [show (230 : ZMod 439) * (137 : ZMod 439) = (341 : ZMod 439) from zmul_step (by norm_num : (230 * 137) % 439 = 341)]
    rw [show (341 : ZMod 439) * (250 : ZMod 439) = (84 : ZMod 439) from zmul_step (by norm_num : (341 * 250) % 439 = 84)]
    exact zmul_step (by norm_num : (84 * 162) % 439 = 438)
  intro h; rw [hval] at h
  change ((438 : ℕ) : ZMod 439) = ((1 : ℕ) : ZMod 439) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_449 : (3 : ZMod 449) ^ ((449 - 1) / 2) ≠ 1 := by
  have : NeZero 449 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 449) ^ 2 = (9 : ZMod 449) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 449 = 9)
  have p_4 : (3 : ZMod 449) ^ 4 = (81 : ZMod 449) := by
    have hs : (3 : ZMod 449) ^ 4 = (3 : ZMod 449) ^ 2 * (3 : ZMod 449) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 449 = 81)
  have p_8 : (3 : ZMod 449) ^ 8 = (275 : ZMod 449) := by
    have hs : (3 : ZMod 449) ^ 8 = (3 : ZMod 449) ^ 4 * (3 : ZMod 449) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 449 = 275)
  have p_16 : (3 : ZMod 449) ^ 16 = (193 : ZMod 449) := by
    have hs : (3 : ZMod 449) ^ 16 = (3 : ZMod 449) ^ 8 * (3 : ZMod 449) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (275 * 275) % 449 = 193)
  have p_32 : (3 : ZMod 449) ^ 32 = (431 : ZMod 449) := by
    have hs : (3 : ZMod 449) ^ 32 = (3 : ZMod 449) ^ 16 * (3 : ZMod 449) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (193 * 193) % 449 = 431)
  have p_64 : (3 : ZMod 449) ^ 64 = (324 : ZMod 449) := by
    have hs : (3 : ZMod 449) ^ 64 = (3 : ZMod 449) ^ 32 * (3 : ZMod 449) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (431 * 431) % 449 = 324)
  have p_128 : (3 : ZMod 449) ^ 128 = (359 : ZMod 449) := by
    have hs : (3 : ZMod 449) ^ 128 = (3 : ZMod 449) ^ 64 * (3 : ZMod 449) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (324 * 324) % 449 = 359)
  have hval : (3 : ZMod 449) ^ ((449 - 1) / 2) = (448 : ZMod 449) := by
    have hexp : (449 - 1) / 2 = 32 + 64 + 128 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 449) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [p_32]
    rw [p_64]
    rw [p_128]
    rw [show (431 : ZMod 449) * (324 : ZMod 449) = (5 : ZMod 449) from zmul_step (by norm_num : (431 * 324) % 449 = 5)]
    exact zmul_step (by norm_num : (5 * 359) % 449 = 448)
  intro h; rw [hval] at h
  change ((448 : ℕ) : ZMod 449) = ((1 : ℕ) : ZMod 449) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_461 : (3 : ZMod 461) ^ ((461 - 1) / 2) ≠ 1 := by
  have : NeZero 461 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 461) ^ 2 = (9 : ZMod 461) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 461 = 9)
  have p_4 : (3 : ZMod 461) ^ 4 = (81 : ZMod 461) := by
    have hs : (3 : ZMod 461) ^ 4 = (3 : ZMod 461) ^ 2 * (3 : ZMod 461) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 461 = 81)
  have p_8 : (3 : ZMod 461) ^ 8 = (107 : ZMod 461) := by
    have hs : (3 : ZMod 461) ^ 8 = (3 : ZMod 461) ^ 4 * (3 : ZMod 461) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 461 = 107)
  have p_16 : (3 : ZMod 461) ^ 16 = (385 : ZMod 461) := by
    have hs : (3 : ZMod 461) ^ 16 = (3 : ZMod 461) ^ 8 * (3 : ZMod 461) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (107 * 107) % 461 = 385)
  have p_32 : (3 : ZMod 461) ^ 32 = (244 : ZMod 461) := by
    have hs : (3 : ZMod 461) ^ 32 = (3 : ZMod 461) ^ 16 * (3 : ZMod 461) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (385 * 385) % 461 = 244)
  have p_64 : (3 : ZMod 461) ^ 64 = (67 : ZMod 461) := by
    have hs : (3 : ZMod 461) ^ 64 = (3 : ZMod 461) ^ 32 * (3 : ZMod 461) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (244 * 244) % 461 = 67)
  have p_128 : (3 : ZMod 461) ^ 128 = (340 : ZMod 461) := by
    have hs : (3 : ZMod 461) ^ 128 = (3 : ZMod 461) ^ 64 * (3 : ZMod 461) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (67 * 67) % 461 = 340)
  have hval : (3 : ZMod 461) ^ ((461 - 1) / 2) = (460 : ZMod 461) := by
    have hexp : (461 - 1) / 2 = 2 + 4 + 32 + 64 + 128 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 461) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [p_2]
    rw [p_4]
    rw [p_32]
    rw [p_64]
    rw [p_128]
    rw [show (9 : ZMod 461) * (81 : ZMod 461) = (268 : ZMod 461) from zmul_step (by norm_num : (9 * 81) % 461 = 268)]
    rw [show (268 : ZMod 461) * (244 : ZMod 461) = (391 : ZMod 461) from zmul_step (by norm_num : (268 * 244) % 461 = 391)]
    rw [show (391 : ZMod 461) * (67 : ZMod 461) = (381 : ZMod 461) from zmul_step (by norm_num : (391 * 67) % 461 = 381)]
    exact zmul_step (by norm_num : (381 * 340) % 461 = 460)
  intro h; rw [hval] at h
  change ((460 : ℕ) : ZMod 461) = ((1 : ℕ) : ZMod 461) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_463 : (3 : ZMod 463) ^ ((463 - 1) / 2) ≠ 1 := by
  have : NeZero 463 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 463) ^ 2 = (9 : ZMod 463) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 463 = 9)
  have p_4 : (3 : ZMod 463) ^ 4 = (81 : ZMod 463) := by
    have hs : (3 : ZMod 463) ^ 4 = (3 : ZMod 463) ^ 2 * (3 : ZMod 463) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 463 = 81)
  have p_8 : (3 : ZMod 463) ^ 8 = (79 : ZMod 463) := by
    have hs : (3 : ZMod 463) ^ 8 = (3 : ZMod 463) ^ 4 * (3 : ZMod 463) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 463 = 79)
  have p_16 : (3 : ZMod 463) ^ 16 = (222 : ZMod 463) := by
    have hs : (3 : ZMod 463) ^ 16 = (3 : ZMod 463) ^ 8 * (3 : ZMod 463) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (79 * 79) % 463 = 222)
  have p_32 : (3 : ZMod 463) ^ 32 = (206 : ZMod 463) := by
    have hs : (3 : ZMod 463) ^ 32 = (3 : ZMod 463) ^ 16 * (3 : ZMod 463) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (222 * 222) % 463 = 206)
  have p_64 : (3 : ZMod 463) ^ 64 = (303 : ZMod 463) := by
    have hs : (3 : ZMod 463) ^ 64 = (3 : ZMod 463) ^ 32 * (3 : ZMod 463) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (206 * 206) % 463 = 303)
  have p_128 : (3 : ZMod 463) ^ 128 = (135 : ZMod 463) := by
    have hs : (3 : ZMod 463) ^ 128 = (3 : ZMod 463) ^ 64 * (3 : ZMod 463) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (303 * 303) % 463 = 135)
  have hval : (3 : ZMod 463) ^ ((463 - 1) / 2) = (462 : ZMod 463) := by
    have hexp : (463 - 1) / 2 = 1 + 2 + 4 + 32 + 64 + 128 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 463) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_4]
    rw [p_32]
    rw [p_64]
    rw [p_128]
    rw [show (3 : ZMod 463) * (9 : ZMod 463) = (27 : ZMod 463) from zmul_step (by norm_num : (3 * 9) % 463 = 27)]
    rw [show (27 : ZMod 463) * (81 : ZMod 463) = (335 : ZMod 463) from zmul_step (by norm_num : (27 * 81) % 463 = 335)]
    rw [show (335 : ZMod 463) * (206 : ZMod 463) = (23 : ZMod 463) from zmul_step (by norm_num : (335 * 206) % 463 = 23)]
    rw [show (23 : ZMod 463) * (303 : ZMod 463) = (24 : ZMod 463) from zmul_step (by norm_num : (23 * 303) % 463 = 24)]
    exact zmul_step (by norm_num : (24 * 135) % 463 = 462)
  intro h; rw [hval] at h
  change ((462 : ℕ) : ZMod 463) = ((1 : ℕ) : ZMod 463) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_487 : (3 : ZMod 487) ^ ((487 - 1) / 2) ≠ 1 := by
  have : NeZero 487 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 487) ^ 2 = (9 : ZMod 487) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 487 = 9)
  have p_4 : (3 : ZMod 487) ^ 4 = (81 : ZMod 487) := by
    have hs : (3 : ZMod 487) ^ 4 = (3 : ZMod 487) ^ 2 * (3 : ZMod 487) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 487 = 81)
  have p_8 : (3 : ZMod 487) ^ 8 = (230 : ZMod 487) := by
    have hs : (3 : ZMod 487) ^ 8 = (3 : ZMod 487) ^ 4 * (3 : ZMod 487) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 487 = 230)
  have p_16 : (3 : ZMod 487) ^ 16 = (304 : ZMod 487) := by
    have hs : (3 : ZMod 487) ^ 16 = (3 : ZMod 487) ^ 8 * (3 : ZMod 487) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (230 * 230) % 487 = 304)
  have p_32 : (3 : ZMod 487) ^ 32 = (373 : ZMod 487) := by
    have hs : (3 : ZMod 487) ^ 32 = (3 : ZMod 487) ^ 16 * (3 : ZMod 487) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (304 * 304) % 487 = 373)
  have p_64 : (3 : ZMod 487) ^ 64 = (334 : ZMod 487) := by
    have hs : (3 : ZMod 487) ^ 64 = (3 : ZMod 487) ^ 32 * (3 : ZMod 487) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (373 * 373) % 487 = 334)
  have p_128 : (3 : ZMod 487) ^ 128 = (33 : ZMod 487) := by
    have hs : (3 : ZMod 487) ^ 128 = (3 : ZMod 487) ^ 64 * (3 : ZMod 487) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (334 * 334) % 487 = 33)
  have hval : (3 : ZMod 487) ^ ((487 - 1) / 2) = (486 : ZMod 487) := by
    have hexp : (487 - 1) / 2 = 1 + 2 + 16 + 32 + 64 + 128 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 487) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_16]
    rw [p_32]
    rw [p_64]
    rw [p_128]
    rw [show (3 : ZMod 487) * (9 : ZMod 487) = (27 : ZMod 487) from zmul_step (by norm_num : (3 * 9) % 487 = 27)]
    rw [show (27 : ZMod 487) * (304 : ZMod 487) = (416 : ZMod 487) from zmul_step (by norm_num : (27 * 304) % 487 = 416)]
    rw [show (416 : ZMod 487) * (373 : ZMod 487) = (302 : ZMod 487) from zmul_step (by norm_num : (416 * 373) % 487 = 302)]
    rw [show (302 : ZMod 487) * (334 : ZMod 487) = (59 : ZMod 487) from zmul_step (by norm_num : (302 * 334) % 487 = 59)]
    exact zmul_step (by norm_num : (59 * 33) % 487 = 486)
  intro h; rw [hval] at h
  change ((486 : ℕ) : ZMod 487) = ((1 : ℕ) : ZMod 487) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma dvd_sigma_of_factorization_eq {m p q k : ℕ} (hm0 : m ≠ 0) (hp : p.Prime)
    (hfa : m.factorization p = k) (hq : q ∣ sigma 1 (p ^ (2 * k))) : q ∣ sigma 1 (m ^ 2) := by
  let r := m / p ^ k
  have hmr : m = p ^ k * r := by
    dsimp [r]; rw [← hfa]; exact (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
  have hpnd : ¬ p ∣ r := by simpa [r, hfa] using Nat.not_dvd_ordCompl hp hm0
  have hcop2 : Nat.Coprime (p ^ (2 * k)) (r ^ 2) := by
    convert (Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr hpnd)).pow 2 2 using 1; ring
  have hmsq : m ^ 2 = p ^ (2 * k) * r ^ 2 := by rw [hmr]; ring
  rw [hmsq, isMultiplicative_sigma.map_mul_of_coprime hcop2]
  exact dvd_mul_of_dvd_left hq _

private lemma sigma_p2e_lower {p e k : ℕ} (hp : p.Prime) (hek : k ≤ e) :
    (∑ i ∈ Finset.range (2 * k + 1), p ^ i) * p ^ (2 * e) ≤
      p ^ (2 * k) * sigma 1 (p ^ (2 * e)) := by
  rw [sigma_one_apply_prime_pow hp]
  let f : ℕ → ℕ := fun i => p ^ i
  have h2k : 2 * k ≤ 2 * e := by omega
  have hsplit : ∑ i ∈ Finset.range (2 * e + 1), f i =
      (∑ i ∈ Finset.range (2 * e - 2 * k), f i) +
      ∑ j ∈ Finset.range (2 * k + 1), f ((2 * e - 2 * k) + j) := by
    rw [← Finset.sum_range_add f (2 * e - 2 * k) (2 * k + 1),
      show (2 * e - 2 * k) + (2 * k + 1) = 2 * e + 1 by omega]
  change (∑ i ∈ Finset.range (2 * k + 1), f i) * p ^ (2 * e) ≤
    p ^ (2 * k) * ∑ i ∈ Finset.range (2 * e + 1), f i
  rw [hsplit, Finset.sum_mul, mul_add]
  refine le_trans ?_ (Nat.le_add_left _ _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hle : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  dsimp [f]
  have hp1 : p ^ j * p ^ (2 * e) = p ^ (2 * k) * p ^ ((2 * e - 2 * k) + j) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  exact hp1.le

private lemma lo_mono {p e N : ℕ} (hp : p.Prime) (he1 : 1 ≤ e) (hpN : p ≤ N) :
    (N ^ 2 + N + 1) * p ^ (2 * e) ≤ N ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_p2e_lower hp he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  have hpow : (1 + p + p ^ 2) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
    simpa [Nat.zero_add, pow_zero, pow_one, add_assoc] using h
  have hineq : (N ^ 2 + N + 1) * p ^ 2 ≤ N ^ 2 * (1 + p + p ^ 2) := by
    have a1 : N * p ^ 2 ≤ N ^ 2 * p := by
      calc N * p ^ 2 = (N * p) * p := by ring
        _ ≤ (N * N) * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_left N hpN)
        _ = N ^ 2 * p := by ring
    have a2 : p ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hpN 2
    linarith only [a1, a2]
  have hmul : (N ^ 2 + N + 1) * p ^ (2 * e) * p ^ 2 ≤ N ^ 2 * sigma 1 (p ^ (2 * e)) * p ^ 2 := by
    calc (N ^ 2 + N + 1) * p ^ (2 * e) * p ^ 2
        = ((N ^ 2 + N + 1) * p ^ 2) * p ^ (2 * e) := by ring
      _ ≤ (N ^ 2 * (1 + p + p ^ 2)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hineq
      _ = N ^ 2 * ((1 + p + p ^ 2) * p ^ (2 * e)) := by ring
      _ ≤ N ^ 2 * (p ^ 2 * sigma 1 (p ^ (2 * e))) := Nat.mul_le_mul_left _ hpow
      _ = N ^ 2 * sigma 1 (p ^ (2 * e)) * p ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos 2)

private lemma geom_sum_step {p : ℕ} (hp : 1 ≤ p) :
    ∀ k : ℕ, (p - 1) * (∑ i ∈ Finset.range k, p ^ i) + 1 = p ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, add_assoc, add_comm ((p - 1) * p ^ k) 1, ← add_assoc, ih]
    rw [pow_succ']; zify [hp]; ring

private lemma sigma_p2e_upper {p e : ℕ} (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ (2 * e)) ≤ p * p ^ (2 * e) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_sum_step hp.one_le (2 * e + 1)
  rw [pow_succ'] at h
  omega

private lemma up_mono {p e M : ℕ} (hp : p.Prime) (hM1 : 1 < M) (hMp : M ≤ p) :
    (M - 1) * sigma 1 (p ^ (2 * e)) ≤ M * p ^ (2 * e) := by
  have hsub : (M - 1) * p ≤ M * (p - 1) := by
    zify [le_of_lt hM1, le_of_lt (lt_of_lt_of_le hM1 hMp)]; linarith
  have hsig := sigma_p2e_upper (e := e) hp
  have hMpos : 0 < p - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le hM1 hMp)
  have hmul : (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1) ≤ M * p ^ (2 * e) * (p - 1) := by
    calc (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1)
        = (M - 1) * ((p - 1) * sigma 1 (p ^ (2 * e))) := by ring
      _ ≤ (M - 1) * (p * p ^ (2 * e)) := Nat.mul_le_mul_left _ hsig
      _ = ((M - 1) * p) * p ^ (2 * e) := by ring
      _ ≤ (M * (p - 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hsub
      _ = M * p ^ (2 * e) * (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hMpos

private lemma lo_step {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : N0 * B0 ≤ D0 * S0) (h1 : num * B1 ≤ den * S1) :
    (N0 * num) * (B0 * B1) ≤ (D0 * den) * (S0 * S1) := by
  calc (N0 * num) * (B0 * B1) = (N0 * B0) * (num * B1) := by ring
    _ ≤ (D0 * S0) * (den * S1) := Nat.mul_le_mul h0 h1
    _ = (D0 * den) * (S0 * S1) := by ring

private lemma up_step {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : D0 * S0 ≤ N0 * B0) (h1 : den * S1 ≤ num * B1) :
    (D0 * den) * (S0 * S1) ≤ (N0 * num) * (B0 * B1) := by
  calc (D0 * den) * (S0 * S1) = (D0 * S0) * (den * S1) := by ring
    _ ≤ (N0 * B0) * (num * B1) := Nat.mul_le_mul h0 h1
    _ = (N0 * num) * (B0 * B1) := by ring

private lemma factor_m4 {m p1 p2 p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4}) :
    m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) ∧
    sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) := by
  have hm_eq : m = p1 ^ m.factorization p1 * p2 ^ m.factorization p2 *
      p3 ^ m.factorization p3 * p4 ^ m.factorization p4 := by
    have hfac : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      (Nat.prod_factorization_pow_eq_self hm0).symm
    have hn1 : p1 ∉ ({p2, p3, p4} : Finset ℕ) := by simp; omega
    have hn2 : p2 ∉ ({p3, p4} : Finset ℕ) := by simp; omega
    have hn3 : p3 ∉ ({p4} : Finset ℕ) := by simp; omega
    rw [hpf, Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3, Finset.prod_singleton] at hfac
    simpa [mul_assoc] using hfac
  have hmsq : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) := by
    conv_lhs => rw [hm_eq]
    simp only [mul_pow, ← pow_mul, mul_comm _ 2]
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ x y, Nat.Coprime (a ^ x) (b ^ y) :=
    fun ha hb hlt x y => ((ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow x y)
  have h13 : p1 < p3 := h12.trans h23
  have h14 : p1 < p4 := h13.trans h34
  have h24 : p2 < p4 := h23.trans h34
  have c1 : Nat.Coprime (p1 ^ (2 * m.factorization p1))
      (p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 h13 _ _)) (hcop hp1 hp4 h14 _ _)
  have c2 : Nat.Coprime (p2 ^ (2 * m.factorization p2))
      (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4)) :=
    Nat.Coprime.mul_right (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 h24 _ _)
  have c3 : Nat.Coprime (p3 ^ (2 * m.factorization p3)) (p4 ^ (2 * m.factorization p4)) :=
    hcop hp3 hp4 h34 _ _
  refine ⟨hmsq, ?_⟩
  rw [hmsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime c3]

private lemma prod_toFinset_of_nodup {L : List ℕ} (hnd : L.Nodup) (f : ℕ → ℕ) :
    ∏ x ∈ L.toFinset, f x = (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∉ t.toFinset := by simp [hnd.1]
    rw [List.toFinset_cons, Finset.prod_insert ha, ih hnd.2, List.map_cons, List.prod_cons]

private lemma omega4_decompose {m : ℕ} (hm0 : m ≠ 0) (hcard : m.primeFactors.card = 4) :
    ∃ p1 p2 p3 p4 : ℕ,
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧
      p1 ∣ m ∧ p2 ∣ m ∧ p3 ∣ m ∧ p4 ∣ m ∧
      m.primeFactors = ({p1, p2, p3, p4} : Finset ℕ) ∧
      (∏ p ∈ m.primeFactors, p) = p1 * p2 * p3 * p4 ∧
      (∏ p ∈ m.primeFactors, (p - 1)) = (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) := by
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 4 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, t⟩⟩⟩⟩
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · have ht : t = [] := by
      rw [hL] at hlen; simp only [List.length_cons] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    subst ht
    rw [hL] at hnd0 hsorted
    have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p2 (by simp))
      (fun h => (List.nodup_cons.mp hnd0).1 (by simp [h]))
    have h23 : p2 < p3 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p3 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (by simp [h]))
    have h34 : p3 < p4 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p4 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).1 (by simp [h]))
    have hmem : ∀ q, q ∈ ({p1, p2, p3, p4} : Finset ℕ) ↔ q ∈ m.primeFactors := by
      intro q
      have hs : q ∈ m.primeFactors ↔ q ∈ [p1, p2, p3, p4] := by
        rw [← hL, Finset.mem_sort (r := (· ≤ ·))]
      rw [hs]; simp [Finset.mem_insert, eq_comm]
    have hpf_eq : m.primeFactors = ({p1, p2, p3, p4} : Finset ℕ) :=
      Finset.ext fun q => (hmem q).symm
    have hpr : ∀ q ∈ ({p1, p2, p3, p4} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq =>
      ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq),
       Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
    have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp)
    have h3 := hpr p3 (by simp); have h4 := hpr p4 (by simp)
    have hto : ([p1, p2, p3, p4] : List ℕ).toFinset = m.primeFactors := by
      rw [← hL]; exact m.primeFactors.sort_toFinset (· ≤ ·)
    have hP := prod_toFinset_of_nodup hnd0 id; rw [hto] at hP
    have hQ := prod_toFinset_of_nodup hnd0 (fun q => q - 1); rw [hto] at hQ
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, id_eq] at hP hQ
    refine ⟨p1, p2, p3, p4, h12, h23, h34,
      h1.1, h2.1, h3.1, h4.1, h1.2, h2.2, h3.2, h4.2, hpf_eq, ?_, ?_⟩
    · rw [hP]; ring
    · rw [hQ]; ring

private lemma elim_lower27 {m N D : ℕ} (hD : 0 < D) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm0 : m ≠ 0) (hL : N * m ^ 2 ≤ D * sigma 1 (m ^ 2)) (hND : 27 * D ≤ 26 * N) : False := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
  have h27 : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, hsig_ge, h27m] at heq ⊢; linarith only [heq]
  have hlt : 26 * sigma 1 (m ^ 2) < 27 * m ^ 2 := by
    zify [h27m] at h27 ⊢; linarith only [h27]
  have h1 : 26 * N * m ^ 2 ≤ D * (26 * sigma 1 (m ^ 2)) := by linarith only [hL]
  have h2 : D * (26 * sigma 1 (m ^ 2)) < D * (27 * m ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hD
  have h3 : 27 * D * m ^ 2 ≤ 26 * N * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  linarith only [h1, h2, h3]

private lemma elim_upper27 {m N D : ℕ} (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm0 : m ≠ 0) (hDm : D < m ^ 2)
    (hU : D * sigma 1 (m ^ 2) ≤ N * m ^ 2) (hND : 26 * N < 27 * D) : False := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
  have h27 : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, hsig_ge, h27m] at heq ⊢; linarith only [heq]
  have h1 : D * (26 * sigma 1 (m ^ 2)) ≤ 26 * N * m ^ 2 := by linarith only [hU]
  have h2 : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * D * m ^ 2 := by
    calc 26 * N * m ^ 2 + m ^ 2 = (26 * N + 1) * m ^ 2 := by ring
      _ ≤ 27 * D * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  have h3 : D * (26 * sigma 1 (m ^ 2)) + D = 27 * D * m ^ 2 := by
    rw [h27]; zify [h27m]; ring
  linarith only [h1, h2, h3, hDm]

private lemma elim_upper_m4 {m p1 p2 p3 p4 q1 q2 q3 q4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4})
    (hq1 : 1 < q1) (hq2 : 1 < q2) (hq3 : 1 < q3) (hq4 : 1 < q4)
    (hle1 : q1 ≤ p1) (hle2 : q2 ≤ p2) (hle3 : q3 ≤ p3) (hle4 : q4 ≤ p4)
    (hrat : 26 * (q1 * q2 * q3 * q4) < 27 * ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1))) :
    False := by
  obtain ⟨hmsq, hs0⟩ := factor_m4 hm0 hp1 hp2 hp3 hp4 h12 h23 h34 hpf
  have hm_ge : ∀ {p : ℕ}, p.Prime → p ∈ m.primeFactors → 1 ≤ m.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he1 : 1 ≤ m.factorization p1 := hm_ge hp1 (by rw [hpf]; simp)
  have he2 : 1 ≤ m.factorization p2 := hm_ge hp2 (by rw [hpf]; simp)
  have he3 : 1 ≤ m.factorization p3 := hm_ge hp3 (by rw [hpf]; simp)
  have he4 : 1 ≤ m.factorization p4 := hm_ge hp4 (by rw [hpf]; simp)
  have hu1 := up_mono (e := m.factorization p1) hp1 hq1 hle1
  have hu2 := up_mono (e := m.factorization p2) hp2 hq2 hle2
  have hu3 := up_mono (e := m.factorization p3) hp3 hq3 hle3
  have hu4 := up_mono (e := m.factorization p4) hp4 hq4 hle4
  have hU := up_step (up_step (up_step hu1 hu2) hu3) hu4
  rw [← hmsq, ← hs0] at hU
  have h1p : q1 - 1 < p1 ^ (2 * m.factorization p1) :=
    lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one)
      (le_trans hle1 (Nat.le_self_pow (by linarith only [he1]) p1))
  have h2p : q2 - 1 ≤ p2 ^ (2 * m.factorization p2) :=
    le_trans (Nat.sub_le q2 1) (le_trans hle2 (Nat.le_self_pow (by linarith only [he2]) p2))
  have h3p : q3 - 1 ≤ p3 ^ (2 * m.factorization p3) :=
    le_trans (Nat.sub_le q3 1) (le_trans hle3 (Nat.le_self_pow (by linarith only [he3]) p3))
  have h4p : q4 - 1 ≤ p4 ^ (2 * m.factorization p4) :=
    le_trans (Nat.sub_le q4 1) (le_trans hle4 (Nat.le_self_pow (by linarith only [he4]) p4))
  have hDm : (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) < m ^ 2 := by
    rw [hmsq]
    exact Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le h1p h2p (pow_pos hp2.pos _))
        h3p (pow_pos hp3.pos _))
      h4p (pow_pos hp4.pos _)
  exact elim_upper27 heq hm0 hDm hU hrat

private lemma close_lo3 {m p1 p2 p3 p4 n1 d1 n2 d2 n3 d3 : ℕ}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4})
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hr_lo : 27 * (d1 * d2 * d3 * 1) ≤ 26 * (n1 * n2 * n3 * 1)) :
    False := by
  obtain ⟨hmsq, hs0⟩ := factor_m4 hm0 hp1 hp2 hp3 hp4 h12 h23 h34 hpf
  have hl4 : 1 * p4 ^ (2 * m.factorization p4) ≤ 1 * sigma 1 (p4 ^ (2 * m.factorization p4)) := by
    simpa only [one_mul] using self_le_sigma_one (pow_ne_zero _ hp4.ne_zero)
  have hL := lo_step (lo_step (lo_step hl1 hl2) hl3) hl4
  rw [← hmsq, ← hs0] at hL
  exact elim_lower27 (by positivity) heq hm0 hL hr_lo

private lemma close_mono4 {m p1 p2 p3 p4 n1 d1 n2 d2 n3 d3 : ℕ}
    (Nlo Mup : ℕ)
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4})
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (hp1_1 : 1 < p1) (hp2_1 : 1 < p2) (hp3_1 : 1 < p3) (hM1 : 1 < Mup)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hsplit : p4 ≤ Nlo ∨ Mup ≤ p4)
    (hr_lo : 27 * (d1 * d2 * d3 * Nlo ^ 2) ≤ 26 * (n1 * n2 * n3 * (Nlo ^ 2 + Nlo + 1)))
    (hr_up : 26 * (p1 * p2 * p3 * Mup) < 27 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (Mup - 1))) :
    False := by
  obtain ⟨hmsq, hs0⟩ := factor_m4 hm0 hp1 hp2 hp3 hp4 h12 h23 h34 hpf
  have hm_ge : ∀ {p : ℕ}, p.Prime → p ∈ m.primeFactors → 1 ≤ m.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he4 : 1 ≤ m.factorization p4 := hm_ge hp4 (by rw [hpf]; simp)
  rcases hsplit with hlo | hup
  · have hl4 := lo_mono hp4 he4 hlo
    have hL := lo_step (lo_step (lo_step hl1 hl2) hl3) hl4
    rw [← hmsq, ← hs0] at hL
    have hNlo : 0 < Nlo := lt_of_lt_of_le hp4.pos hlo
    exact elim_lower27 (by positivity) heq hm0 hL hr_lo
  · exact elim_upper_m4 hm0 heq hp1 hp2 hp3 hp4 h12 h23 h34 hpf hp1_1 hp2_1 hp3_1 hM1
      le_rfl le_rfl le_rfl hup hr_up

private lemma odd_ge_of_gt {a b : ℕ} (h : a < b) (ha : a % 2 = 1) (hb : b % 2 = 1) : a + 2 ≤ b := by
  omega

private lemma odd_step {p q : ℕ} (hodd_p : p % 2 = 1) (hodd_q : q % 2 = 1) (hlt : p < q) :
    p + 2 ≤ q := by omega

private lemma exact1_lo_up {m p : ℕ} (hp : p.Prime) (he1 : m.factorization p = 1) :
    (p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 2 * sigma 1 (p ^ (2 * m.factorization p)) ∧
    p ^ 2 * sigma 1 (p ^ (2 * m.factorization p)) ≤ (p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ∧
    p ^ 2 ≤ p ^ (2 * m.factorization p) := by
  rw [he1, mul_one, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  exact ⟨le_of_eq (by ring), le_of_eq (by ring), le_rfl⟩

private lemma up_std {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hd : p ∣ m) :
    (p - 1) * sigma 1 (p ^ (2 * m.factorization p)) ≤ p * p ^ (2 * m.factorization p) ∧
    p - 1 ≤ p ^ (2 * m.factorization p) := by
  have he1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hd
  exact ⟨up_mono hp hp.one_lt le_rfl,
    le_trans (Nat.sub_le p 1) (Nat.le_self_pow (by linarith only [he1]) p)⟩

private lemma close_mono4_u {m p1 p2 p3 p4 n1 d1 n2 d2 n3 d3 un1 ud1 un2 ud2 un3 ud3 : ℕ}
    (Nlo Mup : ℕ)
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4})
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (hM1 : 1 < Mup)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hu1 : ud1 * sigma 1 (p1 ^ (2 * m.factorization p1)) ≤ un1 * p1 ^ (2 * m.factorization p1))
    (hu2 : ud2 * sigma 1 (p2 ^ (2 * m.factorization p2)) ≤ un2 * p2 ^ (2 * m.factorization p2))
    (hu3 : ud3 * sigma 1 (p3 ^ (2 * m.factorization p3)) ≤ un3 * p3 ^ (2 * m.factorization p3))
    (hd1_le : ud1 ≤ p1 ^ (2 * m.factorization p1))
    (hd2_le : ud2 ≤ p2 ^ (2 * m.factorization p2))
    (hd3_le : ud3 ≤ p3 ^ (2 * m.factorization p3))
    (hsplit : p4 ≤ Nlo ∨ Mup ≤ p4)
    (hr_lo : 27 * (d1 * d2 * d3 * Nlo ^ 2) ≤ 26 * (n1 * n2 * n3 * (Nlo ^ 2 + Nlo + 1)))
    (hr_up : 26 * (un1 * un2 * un3 * Mup) < 27 * (ud1 * ud2 * ud3 * (Mup - 1))) :
    False := by
  obtain ⟨hmsq, hs0⟩ := factor_m4 hm0 hp1 hp2 hp3 hp4 h12 h23 h34 hpf
  have hm_ge : ∀ {p : ℕ}, p.Prime → p ∈ m.primeFactors → 1 ≤ m.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he4 : 1 ≤ m.factorization p4 := hm_ge hp4 (by rw [hpf]; simp)
  rcases hsplit with hlo | hup
  · have hl4 := lo_mono hp4 he4 hlo
    have hL := lo_step (lo_step (lo_step hl1 hl2) hl3) hl4
    rw [← hmsq, ← hs0] at hL
    have hNlo : 0 < Nlo := lt_of_lt_of_le hp4.pos hlo
    exact elim_lower27 (by positivity) heq hm0 hL hr_lo
  · have hu4 := up_mono (e := m.factorization p4) hp4 hM1 hup
    have hU := up_step (up_step (up_step hu1 hu2) hu3) hu4
    rw [← hmsq, ← hs0] at hU
    have h4p : Mup - 1 < p4 ^ (2 * m.factorization p4) :=
      lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one)
        (le_trans hup (Nat.le_self_pow (by linarith only [he4]) p4))
    have h123 : ud1 * ud2 * ud3 ≤
        p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) :=
      Nat.mul_le_mul (Nat.mul_le_mul hd1_le hd2_le) hd3_le
    have hDm : ud1 * ud2 * ud3 * (Mup - 1) < m ^ 2 := by
      rw [hmsq]
      calc ud1 * ud2 * ud3 * (Mup - 1)
          ≤ p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * (Mup - 1) :=
            Nat.mul_le_mul_right (Mup - 1) h123
        _ < p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) :=
            Nat.mul_lt_mul_of_pos_left h4p
              (mul_pos (mul_pos (pow_pos hp1.pos _) (pow_pos hp2.pos _)) (pow_pos hp3.pos _))
    exact elim_upper27 heq hm0 hDm hU hr_up

private lemma close_lo2 {m p1 p2 p3 p4 n1 d1 n2 d2 : ℕ}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4})
    (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hr_lo : 27 * (d1 * d2 * 1 * 1) ≤ 26 * (n1 * n2 * 1 * 1)) :
    False := by
  obtain ⟨hmsq, hs0⟩ := factor_m4 hm0 hp1 hp2 hp3 hp4 h12 h23 h34 hpf
  have hl3 : 1 * p3 ^ (2 * m.factorization p3) ≤ 1 * sigma 1 (p3 ^ (2 * m.factorization p3)) := by
    simpa only [one_mul] using self_le_sigma_one (pow_ne_zero _ hp3.ne_zero)
  have hl4 : 1 * p4 ^ (2 * m.factorization p4) ≤ 1 * sigma 1 (p4 ^ (2 * m.factorization p4)) := by
    simpa only [one_mul] using self_le_sigma_one (pow_ne_zero _ hp4.ne_zero)
  have hL := lo_step (lo_step (lo_step hl1 hl2) hl3) hl4
  rw [← hmsq, ← hs0] at hL
  exact elim_lower27 (by positivity) heq hm0 hL hr_lo

private abbrev HBads (m : ℕ) : Prop :=
  ¬ 3 ∣ sigma 1 (m ^ 2) ∧ ¬ 5 ∣ sigma 1 (m ^ 2) ∧ ¬ 7 ∣ sigma 1 (m ^ 2) ∧ ¬ 17 ∣ sigma 1 (m ^ 2) ∧ ¬ 19 ∣ sigma 1 (m ^ 2) ∧ ¬ 29 ∣ sigma 1 (m ^ 2) ∧ ¬ 31 ∣ sigma 1 (m ^ 2) ∧ ¬ 41 ∣ sigma 1 (m ^ 2) ∧ ¬ 43 ∣ sigma 1 (m ^ 2) ∧ ¬ 53 ∣ sigma 1 (m ^ 2) ∧ ¬ 67 ∣ sigma 1 (m ^ 2)

private structure Ctx (m : ℕ) : Prop where
  hm0 : m ≠ 0
  hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m
  hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m
  heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1
  hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)
  hb : HBads m

private abbrev L (m p n d : ℕ) : Prop :=
  n * p ^ (2 * m.factorization p) ≤ d * sigma 1 (p ^ (2 * m.factorization p))

private structure K2 (m p1 p2 p3 p4 n1 d1 n2 d2 : ℕ) : Prop where
  hx : Ctx m
  hp4 : p4.Prime
  h34 : p3 < p4
  hpf : m.primeFactors = {p1, p2, p3, p4}
  hl1 : L m p1 n1 d1
  hl2 : L m p2 n2 d2

private lemma lb1 {m p : ℕ} (hx : Ctx m) (hp : p.Prime) (hd : p ∣ m) :
    (p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 2 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have he1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hx.hm0).mp hd
  simpa only [add_assoc, add_comm 1 p] using lo_mono hp he1 (le_refl p)

private lemma ls2m3 {m p : ℕ} (hx : Ctx m) (hp : p.Prime) (hd : p ∣ m) (hp3 : p % 3 = 1) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 4 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have he2 : 2 ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization hx.hm0).mp (hx.hm3 p hp hd hp3)
  have h := sigma_p2e_lower hp he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma ls2m7 {m p : ℕ} (hx : Ctx m) (hp : p.Prime) (hd : p ∣ m) (hp7 : p % 7 = 2 ∨ p % 7 = 4) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 4 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have he2 : 2 ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization hx.hm0).mp (hx.hm7 p hp hd hp7)
  have h := sigma_p2e_lower hp he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma ge_of_le_ne {a k : ℕ} (h1 : k ≤ a) (h2 : a ≠ k) : k + 1 ≤ a := by omega
private lemma g1 {m p : ℕ} (hx : Ctx m) (hd : p ∣ m) (hp : p.Prime) : 1 ≤ m.factorization p :=
  (hp.dvd_iff_one_le_factorization hx.hm0).mp hd
private lemma g3 {m p : ℕ} (hx : Ctx m) (hd : p ∣ m) (hp : p.Prime) (h : p % 3 = 1) : 2 ≤ m.factorization p :=
  (hp.pow_dvd_iff_le_factorization hx.hm0).mp (hx.hm3 p hp hd h)
private lemma g7 {m p : ℕ} (hx : Ctx m) (hd : p ∣ m) (hp : p.Prime) (h : p % 7 = 2 ∨ p % 7 = 4) : 2 ≤ m.factorization p :=
  (hp.pow_dvd_iff_le_factorization hx.hm0).mp (hx.hm7 p hp hd h)

private lemma sb {m p k q : ℕ} (hx : Ctx m) (hp : p.Prime) (hk : k ≤ m.factorization p)
    (hq : ¬ q ∣ sigma 1 (m ^ 2)) (hd : q ∣ sigma 1 (p ^ (2 * k))) : k + 1 ≤ m.factorization p := by
  by_contra hlt
  exact hq (dvd_sigma_of_factorization_eq hx.hm0 hp (Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) hk) hd)

private lemma se {m p k q : ℕ} (hx : Ctx m) (hp : p.Prime) (hk : k ≤ m.factorization p)
    (hq : q.Prime) (hq3 : 3 < q) (heb : (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1) (hd : q ∣ sigma 1 (p ^ (2 * k))) :
    k + 1 ≤ m.factorization p :=
  sb hx hp hk (hx.hs_e q hq hq3 heb) hd

private lemma ud {m p : ℕ} (hx : Ctx m) (hp : p.Prime) (hd : p ∣ m) :
    (p - 1) * sigma 1 (p ^ (2 * m.factorization p)) ≤ p * p ^ (2 * m.factorization p) ∧
    p - 1 ≤ p ^ (2 * m.factorization p) :=
  up_std hx.hm0 hp hd

private lemma lo_gt1 {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hd : p ∣ m) (hne : m.factorization p ≠ 1) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ≤
      p ^ 4 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have he1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization p := by omega
  have h := sigma_p2e_lower hp he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma c3k {m p1 p2 p3 p4 n1 d1 n2 d2 n3 d3 : ℕ}
    (k : K2 m p1 p2 p3 p4 n1 d1 n2 d2)
    (hl3 : L m p3 n3 d3)
    (hchk : p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p1 < p2 ∧ p2 < p3 ∧
      0 < d1 ∧ 0 < d2 ∧ 0 < d3 ∧
      27 * (d1 * d2 * d3 * 1) ≤ 26 * (n1 * n2 * n3 * 1)) : False :=
  close_lo3 k.hx.hm0 k.hx.heq hchk.1 hchk.2.1 hchk.2.2.1 k.hp4 hchk.2.2.2.1 hchk.2.2.2.2.1 k.h34 k.hpf
    hchk.2.2.2.2.2.1 hchk.2.2.2.2.2.2.1 hchk.2.2.2.2.2.2.2.1 k.hl1 k.hl2 hl3 hchk.2.2.2.2.2.2.2.2

private lemma c_lo4 {m p1 p2 p3 p4 n1 d1 n2 d2 n3 d3 n4 d4 : ℕ}
    (hx : Ctx m) (hpf : m.primeFactors = {p1, p2, p3, p4})
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) (hd4 : 0 < d4)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hl4 : n4 * p4 ^ (2 * m.factorization p4) ≤ d4 * sigma 1 (p4 ^ (2 * m.factorization p4)))
    (hchk : p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧
      27 * (d1 * d2 * d3 * d4) ≤ 26 * (n1 * n2 * n3 * n4)) : False := by
  rcases hchk with ⟨hp1, hp2, hp3, hp4, h12, h23, h34, hr_lo⟩
  obtain ⟨hmsq, hs0⟩ := factor_m4 hx.hm0 hp1 hp2 hp3 hp4 h12 h23 h34 hpf
  have hL := lo_step (lo_step (lo_step hl1 hl2) hl3) hl4
  rw [← hmsq, ← hs0] at hL
  exact elim_lower27 (by positivity) hx.heq hx.hm0 hL hr_lo

private lemma cm4k {m p1 p2 p3 p4 n1 d1 n2 d2 n3 d3 Nlo Mup : ℕ}
    (k : K2 m p1 p2 p3 p4 n1 d1 n2 d2)
    (hl3 : L m p3 n3 d3)
    (hsplit : p4 ≤ Nlo ∨ Mup ≤ p4)
    (hchk : p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p1 < p2 ∧ p2 < p3 ∧
      0 < d1 ∧ 0 < d2 ∧ 0 < d3 ∧ 1 < p1 ∧ 1 < p2 ∧ 1 < p3 ∧ 1 < Mup ∧
      27 * (d1 * d2 * d3 * Nlo ^ 2) ≤ 26 * (n1 * n2 * n3 * (Nlo ^ 2 + Nlo + 1)) ∧
      26 * (p1 * p2 * p3 * Mup) < 27 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (Mup - 1))) : False := by
  rcases hchk with ⟨hp1, hp2, hp3, h12, h23, hd1, hd2, hd3, h1_1, h2_1, h3_1, hM1, hr_lo, hr_up⟩
  exact close_mono4 Nlo Mup k.hx.hm0 k.hx.heq hp1 hp2 hp3 k.hp4 h12 h23 k.h34 k.hpf
    hd1 hd2 hd3 h1_1 h2_1 h3_1 hM1 k.hl1 k.hl2 hl3 hsplit hr_lo hr_up

private lemma c41 {m p1 p2 p3 p4 n1 d1 n2 d2 Nlo Mup : ℕ}
    (k : K2 m p1 p2 p3 p4 n1 d1 n2 d2) (hd : p3 ∣ m)
    (hsplit : p4 ≤ Nlo ∨ Mup ≤ p4)
    (hchk : p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p1 < p2 ∧ p2 < p3 ∧
      0 < d1 ∧ 0 < d2 ∧ 0 < p3 ^ 2 ∧ 1 < p1 ∧ 1 < p2 ∧ 1 < p3 ∧ 1 < Mup ∧
      27 * (d1 * d2 * p3 ^ 2 * Nlo ^ 2) ≤ 26 * (n1 * n2 * (p3 ^ 2 + p3 + 1) * (Nlo ^ 2 + Nlo + 1)) ∧
      26 * (p1 * p2 * p3 * Mup) < 27 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (Mup - 1))) : False :=
  cm4k k (lb1 k.hx hchk.2.2.1 hd) hsplit hchk

private lemma c43 {m p1 p2 p3 p4 n1 d1 n2 d2 Nlo Mup : ℕ}
    (k : K2 m p1 p2 p3 p4 n1 d1 n2 d2) (hd : p3 ∣ m)
    (hsplit : p4 ≤ Nlo ∨ Mup ≤ p4)
    (hchk : p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p1 < p2 ∧ p2 < p3 ∧
      0 < d1 ∧ 0 < d2 ∧ 0 < p3 ^ 4 ∧ 1 < p1 ∧ 1 < p2 ∧ 1 < p3 ∧ 1 < Mup ∧
      p3 % 3 = 1 ∧
      27 * (d1 * d2 * p3 ^ 4 * Nlo ^ 2) ≤ 26 * (n1 * n2 * (p3 ^ 4 + p3 ^ 3 + p3 ^ 2 + p3 + 1) * (Nlo ^ 2 + Nlo + 1)) ∧
      26 * (p1 * p2 * p3 * Mup) < 27 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (Mup - 1))) : False :=
  cm4k k (ls2m3 k.hx hchk.2.2.1 hd hchk.2.2.2.2.2.2.2.2.2.2.2.2.1) hsplit
    ⟨hchk.1, hchk.2.1, hchk.2.2.1, hchk.2.2.2.1, hchk.2.2.2.2.1,
     hchk.2.2.2.2.2.1, hchk.2.2.2.2.2.2.1, hchk.2.2.2.2.2.2.2.1,
     hchk.2.2.2.2.2.2.2.2.1, hchk.2.2.2.2.2.2.2.2.2.1, hchk.2.2.2.2.2.2.2.2.2.2.1, hchk.2.2.2.2.2.2.2.2.2.2.2.1,
     hchk.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hchk.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private lemma c47 {m p1 p2 p3 p4 n1 d1 n2 d2 Nlo Mup : ℕ}
    (k : K2 m p1 p2 p3 p4 n1 d1 n2 d2) (hd : p3 ∣ m)
    (hsplit : p4 ≤ Nlo ∨ Mup ≤ p4)
    (hchk : p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p1 < p2 ∧ p2 < p3 ∧
      0 < d1 ∧ 0 < d2 ∧ 0 < p3 ^ 4 ∧ 1 < p1 ∧ 1 < p2 ∧ 1 < p3 ∧ 1 < Mup ∧
      (p3 % 7 = 2 ∨ p3 % 7 = 4) ∧
      27 * (d1 * d2 * p3 ^ 4 * Nlo ^ 2) ≤ 26 * (n1 * n2 * (p3 ^ 4 + p3 ^ 3 + p3 ^ 2 + p3 + 1) * (Nlo ^ 2 + Nlo + 1)) ∧
      26 * (p1 * p2 * p3 * Mup) < 27 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (Mup - 1))) : False :=
  cm4k k (ls2m7 k.hx hchk.2.2.1 hd hchk.2.2.2.2.2.2.2.2.2.2.2.2.1) hsplit
    ⟨hchk.1, hchk.2.1, hchk.2.2.1, hchk.2.2.2.1, hchk.2.2.2.2.1,
     hchk.2.2.2.2.2.1, hchk.2.2.2.2.2.2.1, hchk.2.2.2.2.2.2.2.1,
     hchk.2.2.2.2.2.2.2.2.1, hchk.2.2.2.2.2.2.2.2.2.1, hchk.2.2.2.2.2.2.2.2.2.2.1, hchk.2.2.2.2.2.2.2.2.2.2.2.1,
     hchk.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hchk.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private lemma cm4uk {m p1 p2 p3 p4 kn1 kd1 kn2 kd2 n1 d1 n2 d2 n3 d3 Nlo Mup un1 ud1 un2 ud2 un3 ud3 : ℕ}
    (k : K2 m p1 p2 p3 p4 kn1 kd1 kn2 kd2)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hu1 : ud1 * sigma 1 (p1 ^ (2 * m.factorization p1)) ≤ un1 * p1 ^ (2 * m.factorization p1) ∧ ud1 ≤ p1 ^ (2 * m.factorization p1))
    (hu2 : ud2 * sigma 1 (p2 ^ (2 * m.factorization p2)) ≤ un2 * p2 ^ (2 * m.factorization p2) ∧ ud2 ≤ p2 ^ (2 * m.factorization p2))
    (hu3 : ud3 * sigma 1 (p3 ^ (2 * m.factorization p3)) ≤ un3 * p3 ^ (2 * m.factorization p3) ∧ ud3 ≤ p3 ^ (2 * m.factorization p3))
    (hsplit : p4 ≤ Nlo ∨ Mup ≤ p4)
    (hchk : p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p1 < p2 ∧ p2 < p3 ∧
      0 < d1 ∧ 0 < d2 ∧ 0 < d3 ∧ 1 < Mup ∧
      27 * (d1 * d2 * d3 * Nlo ^ 2) ≤ 26 * (n1 * n2 * n3 * (Nlo ^ 2 + Nlo + 1)) ∧
      26 * (un1 * un2 * un3 * Mup) < 27 * (ud1 * ud2 * ud3 * (Mup - 1))) : False := by
  rcases hchk with ⟨hp1, hp2, hp3, h12, h23, hd1, hd2, hd3, hM1, hr_lo, hr_up⟩
  exact close_mono4_u Nlo Mup k.hx.hm0 k.hx.heq hp1 hp2 hp3 k.hp4 h12 h23 k.h34 k.hpf
    hd1 hd2 hd3 hM1 hl1 hl2 hl3 hu1.1 hu2.1 hu3.1 hu1.2 hu2.2 hu3.2 hsplit hr_lo hr_up

private lemma cut_p3 {m p1 p2 p3 p4 Mup ud1 ud2 ud3 un1 un2 un3 : ℕ}
    (hx : Ctx m) (hp4 : p4.Prime) (h34 : p3 < p4) (hpf : m.primeFactors = {p1, p2, p3, p4})
    (hu1 : ud1 * sigma 1 (p1 ^ (2 * m.factorization p1)) ≤ un1 * p1 ^ (2 * m.factorization p1) ∧ ud1 ≤ p1 ^ (2 * m.factorization p1))
    (hu2 : ud2 * sigma 1 (p2 ^ (2 * m.factorization p2)) ≤ un2 * p2 ^ (2 * m.factorization p2) ∧ ud2 ≤ p2 ^ (2 * m.factorization p2))
    (hu3 : ud3 * sigma 1 (p3 ^ (2 * m.factorization p3)) ≤ un3 * p3 ^ (2 * m.factorization p3) ∧ ud3 ≤ p3 ^ (2 * m.factorization p3))
    (hup : Mup ≤ p4)
    (hchk : p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p1 < p2 ∧ p2 < p3 ∧ 1 < Mup ∧
      26 * (un1 * un2 * un3 * Mup) < 27 * (ud1 * ud2 * ud3 * (Mup - 1))) : False := by
  rcases hchk with ⟨hp1, hp2, hp3, h12, h23, hM1, hr_up⟩
  obtain ⟨hmsq, hs0⟩ := factor_m4 hx.hm0 hp1 hp2 hp3 hp4 h12 h23 h34 hpf
  have hm_ge : ∀ {p : ℕ}, p.Prime → p ∈ m.primeFactors → 1 ≤ m.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hx.hm0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he4 : 1 ≤ m.factorization p4 := hm_ge hp4 (by rw [hpf]; simp)
  have hu4 := up_mono (e := m.factorization p4) hp4 hM1 hup
  have hU := up_step (up_step (up_step hu1.1 hu2.1) hu3.1) hu4
  rw [← hmsq, ← hs0] at hU
  have h4p : Mup - 1 < p4 ^ (2 * m.factorization p4) :=
    lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one)
      (le_trans hup (Nat.le_self_pow (by linarith only [he4]) p4))
  have h123 : ud1 * ud2 * ud3 ≤
      p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) :=
    Nat.mul_le_mul (Nat.mul_le_mul hu1.2 hu2.2) hu3.2
  have hDm : ud1 * ud2 * ud3 * (Mup - 1) < m ^ 2 := by
    rw [hmsq]
    calc ud1 * ud2 * ud3 * (Mup - 1)
        ≤ p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * (Mup - 1) :=
          Nat.mul_le_mul_right (Mup - 1) h123
      _ < p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) :=
          Nat.mul_lt_mul_of_pos_left h4p
            (mul_pos (mul_pos (pow_pos hp1.pos _) (pow_pos hp2.pos _)) (pow_pos hp3.pos _))
  exact elim_upper27 hx.heq hx.hm0 hDm hU hr_up

private lemma upper_m4_g {m p1 p2 p3 p4 ud1 ud2 ud3 ud4 un1 un2 un3 un4 : ℕ}
    (hx : Ctx m) (hpf : m.primeFactors = {p1, p2, p3, p4})
    (hu1 : ud1 * sigma 1 (p1 ^ (2 * m.factorization p1)) ≤ un1 * p1 ^ (2 * m.factorization p1) ∧ ud1 ≤ p1 ^ (2 * m.factorization p1))
    (hu2 : ud2 * sigma 1 (p2 ^ (2 * m.factorization p2)) ≤ un2 * p2 ^ (2 * m.factorization p2) ∧ ud2 ≤ p2 ^ (2 * m.factorization p2))
    (hu3 : ud3 * sigma 1 (p3 ^ (2 * m.factorization p3)) ≤ un3 * p3 ^ (2 * m.factorization p3) ∧ ud3 ≤ p3 ^ (2 * m.factorization p3))
    (hu4 : ud4 * sigma 1 (p4 ^ (2 * m.factorization p4)) ≤ un4 * p4 ^ (2 * m.factorization p4) ∧ ud4 ≤ p4 ^ (2 * m.factorization p4))
    (hb2lt : ud2 < p2 ^ (2 * m.factorization p2))
    (hchk : p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧
      26 * (un1 * un2 * un3 * un4) < 27 * (ud1 * ud2 * ud3 * ud4)) : False := by
  rcases hchk with ⟨hp1, hp2, hp3, hp4, h12, h23, h34, hr_up⟩
  obtain ⟨hmsq, hs0⟩ := factor_m4 hx.hm0 hp1 hp2 hp3 hp4 h12 h23 h34 hpf
  have hU := up_step (up_step (up_step hu1.1 hu2.1) hu3.1) hu4.1
  rw [← hmsq, ← hs0] at hU
  have hb12 : ud1 * ud2 < p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hu1.2) (Nat.mul_lt_mul_of_pos_left hb2lt (by have := hp1.pos; positivity))
  have hb34 : ud3 * ud4 ≤ p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) :=
    Nat.mul_le_mul hu3.2 hu4.2
  have hb34_pos : 0 < p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) := by
    have := hp3.pos; have := hp4.pos; positivity
  have hDm : ud1 * ud2 * ud3 * ud4 < m ^ 2 := by
    rw [hmsq]
    have h' : (ud1 * ud2) * (ud3 * ud4) <
        (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2)) *
        (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4)) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hb34) (Nat.mul_lt_mul_of_pos_right hb12 hb34_pos)
    have hp_a : p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
        p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) =
        (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2)) *
        (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4)) := by ring
    have hb_a : ud1 * ud2 * ud3 * ud4 = (ud1 * ud2) * (ud3 * ud4) := by ring
    rw [hb_a, hp_a]; exact h'
  exact elim_upper27 hx.heq hx.hm0 hDm hU hr_up

private lemma up_eq_1 {m p : ℕ} (hp : p.Prime) (ha : m.factorization p = 1) :
    p ^ 2 * sigma 1 (p ^ (2 * m.factorization p)) ≤ (p^2+p+1) * p ^ (2 * m.factorization p) ∧
    p ^ 2 ≤ p ^ (2 * m.factorization p) := by
  rw [ha, show 2 * 1 = 2 by rfl, sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
  constructor; · ring_nf; exact le_rfl
  · exact le_rfl

private lemma up_eq_2 {m p : ℕ} (hp : p.Prime) (ha : m.factorization p = 2) :
    p ^ 4 * sigma 1 (p ^ (2 * m.factorization p)) ≤ (p^4+p^3+p^2+p+1) * p ^ (2 * m.factorization p) ∧
    p ^ 4 ≤ p ^ (2 * m.factorization p) := by
  rw [ha, show 2 * 2 = 4 by rfl, sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
  constructor; · ring_nf; exact le_rfl
  · exact le_rfl

private lemma lo_of_ge_2 {m p : ℕ} (hp : p.Prime) (he : 2 ≤ m.factorization p) :
    (p^4+p^3+p^2+p+1) * p ^ (2 * m.factorization p) ≤ p ^ 4 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have h := sigma_p2e_lower hp he
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma lo_of_ge_3 {m p : ℕ} (hp : p.Prime) (he : 3 ≤ m.factorization p) :
    (p^6 + p^5 + p^4 + p^3 + p^2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 6 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have h := sigma_p2e_lower hp he
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma lo_of_ge_5 {m p : ℕ} (hp : p.Prime) (he : 5 ≤ m.factorization p) :
    (p^10 + p^9 + p^8 + p^7 + p^6 + p^5 + p^4 + p^3 + p^2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 10 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have h := sigma_p2e_lower hp he
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma lo_of_ge_6 {m p : ℕ} (hp : p.Prime) (he : 6 ≤ m.factorization p) :
    (p^12 + p^11 + p^10 + p^9 + p^8 + p^7 + p^6 + p^5 + p^4 + p^3 + p^2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 12 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have h := sigma_p2e_lower hp he
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma lo_of_ge_8 {m p : ℕ} (hp : p.Prime) (he : 8 ≤ m.factorization p) :
    (p^16 + p^15 + p^14 + p^13 + p^12 + p^11 + p^10 + p^9 + p^8 + p^7 + p^6 + p^5 + p^4 + p^3 + p^2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 16 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have h := sigma_p2e_lower hp he
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma g_151_157 {q : ℕ} (hq : q.Prime) : q ≤ 151 ∨ 157 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_157_163 {q : ℕ} (hq : q.Prime) : q ≤ 157 ∨ 163 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_163_167 {q : ℕ} (hq : q.Prime) : q ≤ 163 ∨ 167 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_167_173 {q : ℕ} (hq : q.Prime) : q ≤ 167 ∨ 173 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_173_179 {q : ℕ} (hq : q.Prime) : q ≤ 173 ∨ 179 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_179_181 {q : ℕ} (hq : q.Prime) : q ≤ 179 ∨ 181 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_181_191 {q : ℕ} (hq : q.Prime) : q ≤ 181 ∨ 191 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_191_193 {q : ℕ} (hq : q.Prime) : q ≤ 191 ∨ 193 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_193_197 {q : ℕ} (hq : q.Prime) : q ≤ 193 ∨ 197 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_197_199 {q : ℕ} (hq : q.Prime) : q ≤ 197 ∨ 199 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_199_211 {q : ℕ} (hq : q.Prime) : q ≤ 199 ∨ 211 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_211_223 {q : ℕ} (hq : q.Prime) : q ≤ 211 ∨ 223 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_223_227 {q : ℕ} (hq : q.Prime) : q ≤ 223 ∨ 227 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_227_229 {q : ℕ} (hq : q.Prime) : q ≤ 227 ∨ 229 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_229_233 {q : ℕ} (hq : q.Prime) : q ≤ 229 ∨ 233 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_233_239 {q : ℕ} (hq : q.Prime) : q ≤ 233 ∨ 239 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_239_241 {q : ℕ} (hq : q.Prime) : q ≤ 239 ∨ 241 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_241_251 {q : ℕ} (hq : q.Prime) : q ≤ 241 ∨ 251 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_251_257 {q : ℕ} (hq : q.Prime) : q ≤ 251 ∨ 257 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_257_263 {q : ℕ} (hq : q.Prime) : q ≤ 257 ∨ 263 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_263_269 {q : ℕ} (hq : q.Prime) : q ≤ 263 ∨ 269 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_269_271 {q : ℕ} (hq : q.Prime) : q ≤ 269 ∨ 271 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_271_277 {q : ℕ} (hq : q.Prime) : q ≤ 271 ∨ 277 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_277_281 {q : ℕ} (hq : q.Prime) : q ≤ 277 ∨ 281 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_281_283 {q : ℕ} (hq : q.Prime) : q ≤ 281 ∨ 283 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_283_293 {q : ℕ} (hq : q.Prime) : q ≤ 283 ∨ 293 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_293_307 {q : ℕ} (hq : q.Prime) : q ≤ 293 ∨ 307 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_307_311 {q : ℕ} (hq : q.Prime) : q ≤ 307 ∨ 311 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_311_313 {q : ℕ} (hq : q.Prime) : q ≤ 311 ∨ 313 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_313_317 {q : ℕ} (hq : q.Prime) : q ≤ 313 ∨ 317 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_317_331 {q : ℕ} (hq : q.Prime) : q ≤ 317 ∨ 331 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_331_337 {q : ℕ} (hq : q.Prime) : q ≤ 331 ∨ 337 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_337_347 {q : ℕ} (hq : q.Prime) : q ≤ 337 ∨ 347 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_347_349 {q : ℕ} (hq : q.Prime) : q ≤ 347 ∨ 349 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_349_353 {q : ℕ} (hq : q.Prime) : q ≤ 349 ∨ 353 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_353_359 {q : ℕ} (hq : q.Prime) : q ≤ 353 ∨ 359 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_359_367 {q : ℕ} (hq : q.Prime) : q ≤ 359 ∨ 367 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_367_373 {q : ℕ} (hq : q.Prime) : q ≤ 367 ∨ 373 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_373_379 {q : ℕ} (hq : q.Prime) : q ≤ 373 ∨ 379 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_379_383 {q : ℕ} (hq : q.Prime) : q ≤ 379 ∨ 383 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_383_389 {q : ℕ} (hq : q.Prime) : q ≤ 383 ∨ 389 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_389_397 {q : ℕ} (hq : q.Prime) : q ≤ 389 ∨ 397 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_401_409 {q : ℕ} (hq : q.Prime) : q ≤ 401 ∨ 409 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_409_419 {q : ℕ} (hq : q.Prime) : q ≤ 409 ∨ 419 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_419_421 {q : ℕ} (hq : q.Prime) : q ≤ 419 ∨ 421 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_421_431 {q : ℕ} (hq : q.Prime) : q ≤ 421 ∨ 431 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_433_439 {q : ℕ} (hq : q.Prime) : q ≤ 433 ∨ 439 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_439_443 {q : ℕ} (hq : q.Prime) : q ≤ 439 ∨ 443 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_443_449 {q : ℕ} (hq : q.Prime) : q ≤ 443 ∨ 449 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_449_457 {q : ℕ} (hq : q.Prime) : q ≤ 449 ∨ 457 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_457_461 {q : ℕ} (hq : q.Prime) : q ≤ 457 ∨ 461 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_461_463 {q : ℕ} (hq : q.Prime) : q ≤ 461 ∨ 463 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_463_467 {q : ℕ} (hq : q.Prime) : q ≤ 463 ∨ 467 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_467_479 {q : ℕ} (hq : q.Prime) : q ≤ 467 ∨ 479 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_479_487 {q : ℕ} (hq : q.Prime) : q ≤ 479 ∨ 487 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_487_491 {q : ℕ} (hq : q.Prime) : q ≤ 487 ∨ 491 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_491_499 {q : ℕ} (hq : q.Prime) : q ≤ 491 ∨ 499 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_503_509 {q : ℕ} (hq : q.Prime) : q ≤ 503 ∨ 509 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_509_521 {q : ℕ} (hq : q.Prime) : q ≤ 509 ∨ 521 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_523_541 {q : ℕ} (hq : q.Prime) : q ≤ 523 ∨ 541 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_541_547 {q : ℕ} (hq : q.Prime) : q ≤ 541 ∨ 547 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_547_557 {q : ℕ} (hq : q.Prime) : q ≤ 547 ∨ 557 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_557_563 {q : ℕ} (hq : q.Prime) : q ≤ 557 ∨ 563 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_563_569 {q : ℕ} (hq : q.Prime) : q ≤ 563 ∨ 569 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_571_577 {q : ℕ} (hq : q.Prime) : q ≤ 571 ∨ 577 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_577_587 {q : ℕ} (hq : q.Prime) : q ≤ 577 ∨ 587 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_587_593 {q : ℕ} (hq : q.Prime) : q ≤ 587 ∨ 593 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_593_599 {q : ℕ} (hq : q.Prime) : q ≤ 593 ∨ 599 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_599_601 {q : ℕ} (hq : q.Prime) : q ≤ 599 ∨ 601 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_601_607 {q : ℕ} (hq : q.Prime) : q ≤ 601 ∨ 607 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_607_613 {q : ℕ} (hq : q.Prime) : q ≤ 607 ∨ 613 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_613_617 {q : ℕ} (hq : q.Prime) : q ≤ 613 ∨ 617 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_617_619 {q : ℕ} (hq : q.Prime) : q ≤ 617 ∨ 619 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_619_631 {q : ℕ} (hq : q.Prime) : q ≤ 619 ∨ 631 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_631_641 {q : ℕ} (hq : q.Prime) : q ≤ 631 ∨ 641 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_647_653 {q : ℕ} (hq : q.Prime) : q ≤ 647 ∨ 653 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_653_659 {q : ℕ} (hq : q.Prime) : q ≤ 653 ∨ 659 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_661_673 {q : ℕ} (hq : q.Prime) : q ≤ 661 ∨ 673 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_673_677 {q : ℕ} (hq : q.Prime) : q ≤ 673 ∨ 677 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_683_691 {q : ℕ} (hq : q.Prime) : q ≤ 683 ∨ 691 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_701_709 {q : ℕ} (hq : q.Prime) : q ≤ 701 ∨ 709 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_709_719 {q : ℕ} (hq : q.Prime) : q ≤ 709 ∨ 719 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_719_727 {q : ℕ} (hq : q.Prime) : q ≤ 719 ∨ 727 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_727_733 {q : ℕ} (hq : q.Prime) : q ≤ 727 ∨ 733 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_733_739 {q : ℕ} (hq : q.Prime) : q ≤ 733 ∨ 739 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_739_743 {q : ℕ} (hq : q.Prime) : q ≤ 739 ∨ 743 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_743_751 {q : ℕ} (hq : q.Prime) : q ≤ 743 ∨ 751 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_751_757 {q : ℕ} (hq : q.Prime) : q ≤ 751 ∨ 757 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_757_761 {q : ℕ} (hq : q.Prime) : q ≤ 757 ∨ 761 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_761_769 {q : ℕ} (hq : q.Prime) : q ≤ 761 ∨ 769 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_773_787 {q : ℕ} (hq : q.Prime) : q ≤ 773 ∨ 787 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_787_797 {q : ℕ} (hq : q.Prime) : q ≤ 787 ∨ 797 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_797_809 {q : ℕ} (hq : q.Prime) : q ≤ 797 ∨ 809 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_829_839 {q : ℕ} (hq : q.Prime) : q ≤ 829 ∨ 839 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_839_853 {q : ℕ} (hq : q.Prime) : q ≤ 839 ∨ 853 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_863_877 {q : ℕ} (hq : q.Prime) : q ≤ 863 ∨ 877 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_883_887 {q : ℕ} (hq : q.Prime) : q ≤ 883 ∨ 887 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_887_907 {q : ℕ} (hq : q.Prime) : q ≤ 887 ∨ 907 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_911_919 {q : ℕ} (hq : q.Prime) : q ≤ 911 ∨ 919 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_919_929 {q : ℕ} (hq : q.Prime) : q ≤ 919 ∨ 929 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_929_937 {q : ℕ} (hq : q.Prime) : q ≤ 929 ∨ 937 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_937_941 {q : ℕ} (hq : q.Prime) : q ≤ 937 ∨ 941 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_941_947 {q : ℕ} (hq : q.Prime) : q ≤ 941 ∨ 947 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_953_967 {q : ℕ} (hq : q.Prime) : q ≤ 953 ∨ 967 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_967_971 {q : ℕ} (hq : q.Prime) : q ≤ 967 ∨ 971 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_971_977 {q : ℕ} (hq : q.Prime) : q ≤ 971 ∨ 977 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_977_983 {q : ℕ} (hq : q.Prime) : q ≤ 977 ∨ 983 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_983_991 {q : ℕ} (hq : q.Prime) : q ≤ 983 ∨ 991 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_991_997 {q : ℕ} (hq : q.Prime) : q ≤ 991 ∨ 997 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_997_1009 {q : ℕ} (hq : q.Prime) : q ≤ 997 ∨ 1009 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1009_1013 {q : ℕ} (hq : q.Prime) : q ≤ 1009 ∨ 1013 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1021_1031 {q : ℕ} (hq : q.Prime) : q ≤ 1021 ∨ 1031 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1031_1033 {q : ℕ} (hq : q.Prime) : q ≤ 1031 ∨ 1033 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1033_1039 {q : ℕ} (hq : q.Prime) : q ≤ 1033 ∨ 1039 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1039_1049 {q : ℕ} (hq : q.Prime) : q ≤ 1039 ∨ 1049 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1049_1051 {q : ℕ} (hq : q.Prime) : q ≤ 1049 ∨ 1051 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1051_1061 {q : ℕ} (hq : q.Prime) : q ≤ 1051 ∨ 1061 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1061_1063 {q : ℕ} (hq : q.Prime) : q ≤ 1061 ∨ 1063 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1063_1069 {q : ℕ} (hq : q.Prime) : q ≤ 1063 ∨ 1069 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1069_1087 {q : ℕ} (hq : q.Prime) : q ≤ 1069 ∨ 1087 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1093_1097 {q : ℕ} (hq : q.Prime) : q ≤ 1093 ∨ 1097 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1097_1103 {q : ℕ} (hq : q.Prime) : q ≤ 1097 ∨ 1103 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1103_1109 {q : ℕ} (hq : q.Prime) : q ≤ 1103 ∨ 1109 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1117_1123 {q : ℕ} (hq : q.Prime) : q ≤ 1117 ∨ 1123 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1123_1129 {q : ℕ} (hq : q.Prime) : q ≤ 1123 ∨ 1129 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1151_1153 {q : ℕ} (hq : q.Prime) : q ≤ 1151 ∨ 1153 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1153_1163 {q : ℕ} (hq : q.Prime) : q ≤ 1153 ∨ 1163 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1171_1181 {q : ℕ} (hq : q.Prime) : q ≤ 1171 ∨ 1181 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1187_1193 {q : ℕ} (hq : q.Prime) : q ≤ 1187 ∨ 1193 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1193_1201 {q : ℕ} (hq : q.Prime) : q ≤ 1193 ∨ 1201 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1201_1213 {q : ℕ} (hq : q.Prime) : q ≤ 1201 ∨ 1213 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1223_1229 {q : ℕ} (hq : q.Prime) : q ≤ 1223 ∨ 1229 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1229_1231 {q : ℕ} (hq : q.Prime) : q ≤ 1229 ∨ 1231 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1231_1237 {q : ℕ} (hq : q.Prime) : q ≤ 1231 ∨ 1237 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1237_1249 {q : ℕ} (hq : q.Prime) : q ≤ 1237 ∨ 1249 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1249_1259 {q : ℕ} (hq : q.Prime) : q ≤ 1249 ∨ 1259 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1259_1277 {q : ℕ} (hq : q.Prime) : q ≤ 1259 ∨ 1277 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1277_1279 {q : ℕ} (hq : q.Prime) : q ≤ 1277 ∨ 1279 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1279_1283 {q : ℕ} (hq : q.Prime) : q ≤ 1279 ∨ 1283 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1283_1289 {q : ℕ} (hq : q.Prime) : q ≤ 1283 ∨ 1289 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1289_1291 {q : ℕ} (hq : q.Prime) : q ≤ 1289 ∨ 1291 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1291_1297 {q : ℕ} (hq : q.Prime) : q ≤ 1291 ∨ 1297 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1297_1301 {q : ℕ} (hq : q.Prime) : q ≤ 1297 ∨ 1301 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1301_1303 {q : ℕ} (hq : q.Prime) : q ≤ 1301 ∨ 1303 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1307_1319 {q : ℕ} (hq : q.Prime) : q ≤ 1307 ∨ 1319 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1319_1321 {q : ℕ} (hq : q.Prime) : q ≤ 1319 ∨ 1321 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1321_1327 {q : ℕ} (hq : q.Prime) : q ≤ 1321 ∨ 1327 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1327_1361 {q : ℕ} (hq : q.Prime) : q ≤ 1327 ∨ 1361 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1361_1367 {q : ℕ} (hq : q.Prime) : q ≤ 1361 ∨ 1367 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1367_1373 {q : ℕ} (hq : q.Prime) : q ≤ 1367 ∨ 1373 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1373_1381 {q : ℕ} (hq : q.Prime) : q ≤ 1373 ∨ 1381 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1381_1399 {q : ℕ} (hq : q.Prime) : q ≤ 1381 ∨ 1399 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1399_1409 {q : ℕ} (hq : q.Prime) : q ≤ 1399 ∨ 1409 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1409_1423 {q : ℕ} (hq : q.Prime) : q ≤ 1409 ∨ 1423 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1423_1427 {q : ℕ} (hq : q.Prime) : q ≤ 1423 ∨ 1427 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1427_1429 {q : ℕ} (hq : q.Prime) : q ≤ 1427 ∨ 1429 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1433_1439 {q : ℕ} (hq : q.Prime) : q ≤ 1433 ∨ 1439 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1447_1451 {q : ℕ} (hq : q.Prime) : q ≤ 1447 ∨ 1451 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1453_1459 {q : ℕ} (hq : q.Prime) : q ≤ 1453 ∨ 1459 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1459_1471 {q : ℕ} (hq : q.Prime) : q ≤ 1459 ∨ 1471 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1471_1481 {q : ℕ} (hq : q.Prime) : q ≤ 1471 ∨ 1481 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1499_1511 {q : ℕ} (hq : q.Prime) : q ≤ 1499 ∨ 1511 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1511_1523 {q : ℕ} (hq : q.Prime) : q ≤ 1511 ∨ 1523 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1523_1531 {q : ℕ} (hq : q.Prime) : q ≤ 1523 ∨ 1531 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1531_1543 {q : ℕ} (hq : q.Prime) : q ≤ 1531 ∨ 1543 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1549_1553 {q : ℕ} (hq : q.Prime) : q ≤ 1549 ∨ 1553 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1553_1559 {q : ℕ} (hq : q.Prime) : q ≤ 1553 ∨ 1559 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1559_1567 {q : ℕ} (hq : q.Prime) : q ≤ 1559 ∨ 1567 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1571_1579 {q : ℕ} (hq : q.Prime) : q ≤ 1571 ∨ 1579 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1579_1583 {q : ℕ} (hq : q.Prime) : q ≤ 1579 ∨ 1583 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1583_1597 {q : ℕ} (hq : q.Prime) : q ≤ 1583 ∨ 1597 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1601_1607 {q : ℕ} (hq : q.Prime) : q ≤ 1601 ∨ 1607 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1609_1613 {q : ℕ} (hq : q.Prime) : q ≤ 1609 ∨ 1613 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1619_1621 {q : ℕ} (hq : q.Prime) : q ≤ 1619 ∨ 1621 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1621_1627 {q : ℕ} (hq : q.Prime) : q ≤ 1621 ∨ 1627 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1627_1637 {q : ℕ} (hq : q.Prime) : q ≤ 1627 ∨ 1637 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1637_1657 {q : ℕ} (hq : q.Prime) : q ≤ 1637 ∨ 1657 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1657_1663 {q : ℕ} (hq : q.Prime) : q ≤ 1657 ∨ 1663 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1669_1693 {q : ℕ} (hq : q.Prime) : q ≤ 1669 ∨ 1693 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1699_1709 {q : ℕ} (hq : q.Prime) : q ≤ 1699 ∨ 1709 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1709_1721 {q : ℕ} (hq : q.Prime) : q ≤ 1709 ∨ 1721 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1723_1733 {q : ℕ} (hq : q.Prime) : q ≤ 1723 ∨ 1733 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1733_1741 {q : ℕ} (hq : q.Prime) : q ≤ 1733 ∨ 1741 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1741_1747 {q : ℕ} (hq : q.Prime) : q ≤ 1741 ∨ 1747 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1747_1753 {q : ℕ} (hq : q.Prime) : q ≤ 1747 ∨ 1753 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1759_1777 {q : ℕ} (hq : q.Prime) : q ≤ 1759 ∨ 1777 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1801_1811 {q : ℕ} (hq : q.Prime) : q ≤ 1801 ∨ 1811 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1823_1831 {q : ℕ} (hq : q.Prime) : q ≤ 1823 ∨ 1831 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1831_1847 {q : ℕ} (hq : q.Prime) : q ≤ 1831 ∨ 1847 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1847_1861 {q : ℕ} (hq : q.Prime) : q ≤ 1847 ∨ 1861 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1867_1871 {q : ℕ} (hq : q.Prime) : q ≤ 1867 ∨ 1871 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1871_1873 {q : ℕ} (hq : q.Prime) : q ≤ 1871 ∨ 1873 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1879_1889 {q : ℕ} (hq : q.Prime) : q ≤ 1879 ∨ 1889 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1901_1907 {q : ℕ} (hq : q.Prime) : q ≤ 1901 ∨ 1907 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1913_1931 {q : ℕ} (hq : q.Prime) : q ≤ 1913 ∨ 1931 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1933_1949 {q : ℕ} (hq : q.Prime) : q ≤ 1933 ∨ 1949 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1951_1973 {q : ℕ} (hq : q.Prime) : q ≤ 1951 ∨ 1973 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1979_1987 {q : ℕ} (hq : q.Prime) : q ≤ 1979 ∨ 1987 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1999_2003 {q : ℕ} (hq : q.Prime) : q ≤ 1999 ∨ 2003 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2003_2011 {q : ℕ} (hq : q.Prime) : q ≤ 2003 ∨ 2011 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2017_2027 {q : ℕ} (hq : q.Prime) : q ≤ 2017 ∨ 2027 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2029_2039 {q : ℕ} (hq : q.Prime) : q ≤ 2029 ∨ 2039 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2063_2069 {q : ℕ} (hq : q.Prime) : q ≤ 2063 ∨ 2069 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2099_2111 {q : ℕ} (hq : q.Prime) : q ≤ 2099 ∨ 2111 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2129_2131 {q : ℕ} (hq : q.Prime) : q ≤ 2129 ∨ 2131 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2141_2143 {q : ℕ} (hq : q.Prime) : q ≤ 2141 ∨ 2143 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2153_2161 {q : ℕ} (hq : q.Prime) : q ≤ 2153 ∨ 2161 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2161_2179 {q : ℕ} (hq : q.Prime) : q ≤ 2161 ∨ 2179 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2179_2203 {q : ℕ} (hq : q.Prime) : q ≤ 2179 ∨ 2203 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2251_2267 {q : ℕ} (hq : q.Prime) : q ≤ 2251 ∨ 2267 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2281_2287 {q : ℕ} (hq : q.Prime) : q ≤ 2281 ∨ 2287 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2297_2309 {q : ℕ} (hq : q.Prime) : q ≤ 2297 ∨ 2309 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2309_2311 {q : ℕ} (hq : q.Prime) : q ≤ 2309 ∨ 2311 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2311_2333 {q : ℕ} (hq : q.Prime) : q ≤ 2311 ∨ 2333 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2333_2339 {q : ℕ} (hq : q.Prime) : q ≤ 2333 ∨ 2339 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2351_2357 {q : ℕ} (hq : q.Prime) : q ≤ 2351 ∨ 2357 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2357_2371 {q : ℕ} (hq : q.Prime) : q ≤ 2357 ∨ 2371 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2399_2411 {q : ℕ} (hq : q.Prime) : q ≤ 2399 ∨ 2411 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2411_2417 {q : ℕ} (hq : q.Prime) : q ≤ 2411 ∨ 2417 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2417_2423 {q : ℕ} (hq : q.Prime) : q ≤ 2417 ∨ 2423 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2437_2441 {q : ℕ} (hq : q.Prime) : q ≤ 2437 ∨ 2441 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2467_2473 {q : ℕ} (hq : q.Prime) : q ≤ 2467 ∨ 2473 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2473_2477 {q : ℕ} (hq : q.Prime) : q ≤ 2473 ∨ 2477 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2521_2531 {q : ℕ} (hq : q.Prime) : q ≤ 2521 ∨ 2531 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2543_2549 {q : ℕ} (hq : q.Prime) : q ≤ 2543 ∨ 2549 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2551_2557 {q : ℕ} (hq : q.Prime) : q ≤ 2551 ∨ 2557 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2557_2579 {q : ℕ} (hq : q.Prime) : q ≤ 2557 ∨ 2579 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2579_2591 {q : ℕ} (hq : q.Prime) : q ≤ 2579 ∨ 2591 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2593_2609 {q : ℕ} (hq : q.Prime) : q ≤ 2593 ∨ 2609 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2617_2621 {q : ℕ} (hq : q.Prime) : q ≤ 2617 ∨ 2621 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2633_2647 {q : ℕ} (hq : q.Prime) : q ≤ 2633 ∨ 2647 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2711_2713 {q : ℕ} (hq : q.Prime) : q ≤ 2711 ∨ 2713 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2731_2741 {q : ℕ} (hq : q.Prime) : q ≤ 2731 ∨ 2741 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2741_2749 {q : ℕ} (hq : q.Prime) : q ≤ 2741 ∨ 2749 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2767_2777 {q : ℕ} (hq : q.Prime) : q ≤ 2767 ∨ 2777 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2837_2843 {q : ℕ} (hq : q.Prime) : q ≤ 2837 ∨ 2843 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2843_2851 {q : ℕ} (hq : q.Prime) : q ≤ 2843 ∨ 2851 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2861_2879 {q : ℕ} (hq : q.Prime) : q ≤ 2861 ∨ 2879 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2879_2887 {q : ℕ} (hq : q.Prime) : q ≤ 2879 ∨ 2887 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_2917_2927 {q : ℕ} (hq : q.Prime) : q ≤ 2917 ∨ 2927 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_3001_3011 {q : ℕ} (hq : q.Prime) : q ≤ 3001 ∨ 3011 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_3019_3023 {q : ℕ} (hq : q.Prime) : q ≤ 3019 ∨ 3023 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_3061_3067 {q : ℕ} (hq : q.Prime) : q ≤ 3061 ∨ 3067 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_3137_3163 {q : ℕ} (hq : q.Prime) : q ≤ 3137 ∨ 3163 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_3169_3181 {q : ℕ} (hq : q.Prime) : q ≤ 3169 ∨ 3181 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_3191_3203 {q : ℕ} (hq : q.Prime) : q ≤ 3191 ∨ 3203 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_3229_3251 {q : ℕ} (hq : q.Prime) : q ≤ 3229 ∨ 3251 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_3271_3299 {q : ℕ} (hq : q.Prime) : q ≤ 3271 ∨ 3299 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_3319_3323 {q : ℕ} (hq : q.Prime) : q ≤ 3319 ∨ 3323 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_3373_3389 {q : ℕ} (hq : q.Prime) : q ≤ 3373 ∨ 3389 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_3469_3491 {q : ℕ} (hq : q.Prime) : q ≤ 3469 ∨ 3491 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_3533_3539 {q : ℕ} (hq : q.Prime) : q ≤ 3533 ∨ 3539 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_3559_3571 {q : ℕ} (hq : q.Prime) : q ≤ 3559 ∨ 3571 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_3623_3631 {q : ℕ} (hq : q.Prime) : q ≤ 3623 ∨ 3631 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_3701_3709 {q : ℕ} (hq : q.Prime) : q ≤ 3701 ∨ 3709 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_3769_3779 {q : ℕ} (hq : q.Prime) : q ≤ 3769 ∨ 3779 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_3907_3911 {q : ℕ} (hq : q.Prime) : q ≤ 3907 ∨ 3911 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_3967_3989 {q : ℕ} (hq : q.Prime) : q ≤ 3967 ∨ 3989 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_4013_4019 {q : ℕ} (hq : q.Prime) : q ≤ 4013 ∨ 4019 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_4021_4027 {q : ℕ} (hq : q.Prime) : q ≤ 4021 ∨ 4027 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_4099_4111 {q : ℕ} (hq : q.Prime) : q ≤ 4099 ∨ 4111 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_4139_4153 {q : ℕ} (hq : q.Prime) : q ≤ 4139 ∨ 4153 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_4211_4217 {q : ℕ} (hq : q.Prime) : q ≤ 4211 ∨ 4217 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_4243_4253 {q : ℕ} (hq : q.Prime) : q ≤ 4243 ∨ 4253 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_4297_4327 {q : ℕ} (hq : q.Prime) : q ≤ 4297 ∨ 4327 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_4423_4441 {q : ℕ} (hq : q.Prime) : q ≤ 4423 ∨ 4441 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_4519_4523 {q : ℕ} (hq : q.Prime) : q ≤ 4519 ∨ 4523 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_4733_4751 {q : ℕ} (hq : q.Prime) : q ≤ 4733 ∨ 4751 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_4759_4783 {q : ℕ} (hq : q.Prime) : q ≤ 4759 ∨ 4783 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_4831_4861 {q : ℕ} (hq : q.Prime) : q ≤ 4831 ∨ 4861 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_5087_5099 {q : ℕ} (hq : q.Prime) : q ≤ 5087 ∨ 5099 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_5231_5233 {q : ℕ} (hq : q.Prime) : q ≤ 5231 ∨ 5233 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_5351_5381 {q : ℕ} (hq : q.Prime) : q ≤ 5351 ∨ 5381 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_5521_5527 {q : ℕ} (hq : q.Prime) : q ≤ 5521 ∨ 5527 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_5711_5717 {q : ℕ} (hq : q.Prime) : q ≤ 5711 ∨ 5717 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_5749_5779 {q : ℕ} (hq : q.Prime) : q ≤ 5749 ∨ 5779 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_5783_5791 {q : ℕ} (hq : q.Prime) : q ≤ 5783 ∨ 5791 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_5801_5807 {q : ℕ} (hq : q.Prime) : q ≤ 5801 ∨ 5807 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_5869_5879 {q : ℕ} (hq : q.Prime) : q ≤ 5869 ∨ 5879 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_6373_6379 {q : ℕ} (hq : q.Prime) : q ≤ 6373 ∨ 6379 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_6397_6421 {q : ℕ} (hq : q.Prime) : q ≤ 6397 ∨ 6421 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_6473_6481 {q : ℕ} (hq : q.Prime) : q ≤ 6473 ∨ 6481 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_6689_6691 {q : ℕ} (hq : q.Prime) : q ≤ 6689 ∨ 6691 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_6737_6761 {q : ℕ} (hq : q.Prime) : q ≤ 6737 ∨ 6761 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_7253_7283 {q : ℕ} (hq : q.Prime) : q ≤ 7253 ∨ 7283 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_7459_7477 {q : ℕ} (hq : q.Prime) : q ≤ 7459 ∨ 7477 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_7547_7549 {q : ℕ} (hq : q.Prime) : q ≤ 7547 ∨ 7549 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_7621_7639 {q : ℕ} (hq : q.Prime) : q ≤ 7621 ∨ 7639 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_8039_8053 {q : ℕ} (hq : q.Prime) : q ≤ 8039 ∨ 8053 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_8053_8059 {q : ℕ} (hq : q.Prime) : q ≤ 8053 ∨ 8059 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_8363_8369 {q : ℕ} (hq : q.Prime) : q ≤ 8363 ∨ 8369 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_8647_8663 {q : ℕ} (hq : q.Prime) : q ≤ 8647 ∨ 8663 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_8737_8741 {q : ℕ} (hq : q.Prime) : q ≤ 8737 ∨ 8741 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_9029_9041 {q : ℕ} (hq : q.Prime) : q ≤ 9029 ∨ 9041 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_9311_9319 {q : ℕ} (hq : q.Prime) : q ≤ 9311 ∨ 9319 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_10477_10487 {q : ℕ} (hq : q.Prime) : q ≤ 10477 ∨ 10487 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_10487_10499 {q : ℕ} (hq : q.Prime) : q ≤ 10487 ∨ 10499 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_10799_10831 {q : ℕ} (hq : q.Prime) : q ≤ 10799 ∨ 10831 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_11197_11213 {q : ℕ} (hq : q.Prime) : q ≤ 11197 ∨ 11213 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_11287_11299 {q : ℕ} (hq : q.Prime) : q ≤ 11287 ∨ 11299 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_11657_11677 {q : ℕ} (hq : q.Prime) : q ≤ 11657 ∨ 11677 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_11909_11923 {q : ℕ} (hq : q.Prime) : q ≤ 11909 ∨ 11923 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_11941_11953 {q : ℕ} (hq : q.Prime) : q ≤ 11941 ∨ 11953 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_12641_12647 {q : ℕ} (hq : q.Prime) : q ≤ 12641 ∨ 12647 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_13697_13709 {q : ℕ} (hq : q.Prime) : q ≤ 13697 ∨ 13709 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_14281_14293 {q : ℕ} (hq : q.Prime) : q ≤ 14281 ∨ 14293 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_14713_14717 {q : ℕ} (hq : q.Prime) : q ≤ 14713 ∨ 14717 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_15017_15031 {q : ℕ} (hq : q.Prime) : q ≤ 15017 ∨ 15031 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_15349_15359 {q : ℕ} (hq : q.Prime) : q ≤ 15349 ∨ 15359 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_17923_17929 {q : ℕ} (hq : q.Prime) : q ≤ 17923 ∨ 17929 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_19609_19661 {q : ℕ} (hq : q.Prime) : q ≤ 19609 ∨ 19661 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_20959_20963 {q : ℕ} (hq : q.Prime) : q ≤ 20959 ∨ 20963 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_20963_20981 {q : ℕ} (hq : q.Prime) : q ≤ 20963 ∨ 20981 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_21269_21277 {q : ℕ} (hq : q.Prime) : q ≤ 21269 ∨ 21277 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_21661_21673 {q : ℕ} (hq : q.Prime) : q ≤ 21661 ∨ 21673 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_24203_24223 {q : ℕ} (hq : q.Prime) : q ≤ 24203 ∨ 24223 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_24223_24229 {q : ℕ} (hq : q.Prime) : q ≤ 24223 ∨ 24229 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_26573_26591 {q : ℕ} (hq : q.Prime) : q ≤ 26573 ∨ 26591 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_27449_27457 {q : ℕ} (hq : q.Prime) : q ≤ 27449 ∨ 27457 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_27457_27479 {q : ℕ} (hq : q.Prime) : q ≤ 27457 ∨ 27479 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_52051_52057 {q : ℕ} (hq : q.Prime) : q ≤ 52051 ∨ 52057 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_52057_52067 {q : ℕ} (hq : q.Prime) : q ≤ 52057 ∨ 52067 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_60497_60509 {q : ℕ} (hq : q.Prime) : q ≤ 60497 ∨ 60509 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_60509_60521 {q : ℕ} (hq : q.Prime) : q ≤ 60509 ∨ 60521 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_62873_62897 {q : ℕ} (hq : q.Prime) : q ≤ 62873 ∨ 62897 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_76261_76283 {q : ℕ} (hq : q.Prime) : q ≤ 76261 ∨ 76283 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_76283_76289 {q : ℕ} (hq : q.Prime) : q ≤ 76283 ∨ 76289 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_85751_85781 {q : ℕ} (hq : q.Prime) : q ≤ 85751 ∨ 85781 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_85781_85793 {q : ℕ} (hq : q.Prime) : q ≤ 85781 ∨ 85793 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1491521_1491547 {q : ℕ} (hq : q.Prime) : q ≤ 1491521 ∨ 1491547 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_1496837_1496917 {q : ℕ} (hq : q.Prime) : q ≤ 1496837 ∨ 1496917 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma psl_55_103 {q : ℕ} (h1 : 55 ≤ q) (h2 : q ≤ 103) (hq : q.Prime) :
    q ∈ ({59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_104_151 {q : ℕ} (h1 : 104 ≤ q) (h2 : q ≤ 151) (hq : q.Prime) :
    q ∈ ({107, 109, 113, 127, 131, 137, 139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_55_151 {q : ℕ} (h1 : 55 ≤ q) (h2 : q ≤ 151) (hq : q.Prime) :
    q ∈ ({59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151} : Finset ℕ) := by
  by_cases hm : q ≤ 103
  · have h := psl_55_103 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_104_151 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_61_117 {q : ℕ} (h1 : 61 ≤ q) (h2 : q ≤ 117) (hq : q.Prime) :
    q ∈ ({61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_118_173 {q : ℕ} (h1 : 118 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151, 157, 163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_61_173 {q : ℕ} (h1 : 61 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173} : Finset ℕ) := by
  by_cases hm : q ≤ 117
  · have h := psl_61_117 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_118_173 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_63_107 {q : ℕ} (h1 : 63 ≤ q) (h2 : q ≤ 107) (hq : q.Prime) :
    q ∈ ({67, 71, 73, 79, 83, 89, 97, 101, 103, 107} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_108_151 {q : ℕ} (h1 : 108 ≤ q) (h2 : q ≤ 151) (hq : q.Prime) :
    q ∈ ({109, 113, 127, 131, 137, 139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_63_151 {q : ℕ} (h1 : 63 ≤ q) (h2 : q ≤ 151) (hq : q.Prime) :
    q ∈ ({67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151} : Finset ℕ) := by
  by_cases hm : q ≤ 107
  · have h := psl_63_107 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_108_151 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_152_195 {q : ℕ} (h1 : 152 ≤ q) (h2 : q ≤ 195) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173, 179, 181, 191, 193} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_196_239 {q : ℕ} (h1 : 196 ≤ q) (h2 : q ≤ 239) (hq : q.Prime) :
    q ∈ ({197, 199, 211, 223, 227, 229, 233, 239} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_152_239 {q : ℕ} (h1 : 152 ≤ q) (h2 : q ≤ 239) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239} : Finset ℕ) := by
  by_cases hm : q ≤ 195
  · have h := psl_152_195 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_196_239 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_63_239 {q : ℕ} (h1 : 63 ≤ q) (h2 : q ≤ 239) (hq : q.Prime) :
    q ∈ ({67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239} : Finset ℕ) := by
  by_cases hm : q ≤ 151
  · have h := psl_63_151 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_152_239 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_69_121 {q : ℕ} (h1 : 69 ≤ q) (h2 : q ≤ 121) (hq : q.Prime) :
    q ∈ ({71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_122_173 {q : ℕ} (h1 : 122 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151, 157, 163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_69_173 {q : ℕ} (h1 : 69 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173} : Finset ℕ) := by
  by_cases hm : q ≤ 121
  · have h := psl_69_121 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_122_173 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_174_225 {q : ℕ} (h1 : 174 ≤ q) (h2 : q ≤ 225) (hq : q.Prime) :
    q ∈ ({179, 181, 191, 193, 197, 199, 211, 223} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_226_277 {q : ℕ} (h1 : 226 ≤ q) (h2 : q ≤ 277) (hq : q.Prime) :
    q ∈ ({227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_174_277 {q : ℕ} (h1 : 174 ≤ q) (h2 : q ≤ 277) (hq : q.Prime) :
    q ∈ ({179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277} : Finset ℕ) := by
  by_cases hm : q ≤ 225
  · have h := psl_174_225 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_226_277 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_69_277 {q : ℕ} (h1 : 69 ≤ q) (h2 : q ≤ 277) (hq : q.Prime) :
    q ∈ ({71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277} : Finset ℕ) := by
  by_cases hm : q ≤ 173
  · have h := psl_69_173 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_174_277 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_73_114 {q : ℕ} (h1 : 73 ≤ q) (h2 : q ≤ 114) (hq : q.Prime) :
    q ∈ ({73, 79, 83, 89, 97, 101, 103, 107, 109, 113} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_115_156 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 156) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_73_156 {q : ℕ} (h1 : 73 ≤ q) (h2 : q ≤ 156) (hq : q.Prime) :
    q ∈ ({73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151} : Finset ℕ) := by
  by_cases hm : q ≤ 114
  · have h := psl_73_114 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_115_156 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_157_198 {q : ℕ} (h1 : 157 ≤ q) (h2 : q ≤ 198) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173, 179, 181, 191, 193, 197} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_199_239 {q : ℕ} (h1 : 199 ≤ q) (h2 : q ≤ 239) (hq : q.Prime) :
    q ∈ ({199, 211, 223, 227, 229, 233, 239} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_157_239 {q : ℕ} (h1 : 157 ≤ q) (h2 : q ≤ 239) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239} : Finset ℕ) := by
  by_cases hm : q ≤ 198
  · have h := psl_157_198 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_199_239 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_73_239 {q : ℕ} (h1 : 73 ≤ q) (h2 : q ≤ 239) (hq : q.Prime) :
    q ∈ ({73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239} : Finset ℕ) := by
  by_cases hm : q ≤ 156
  · have h := psl_73_156 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_157_239 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_75_152 {q : ℕ} (h1 : 75 ≤ q) (h2 : q ≤ 152) (hq : q.Prime) :
    q ∈ ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_153_229 {q : ℕ} (h1 : 153 ≤ q) (h2 : q ≤ 229) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_75_229 {q : ℕ} (h1 : 75 ≤ q) (h2 : q ≤ 229) (hq : q.Prime) :
    q ∈ ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229} : Finset ℕ) := by
  by_cases hm : q ≤ 152
  · have h := psl_75_152 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_153_229 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_81_143 {q : ℕ} (h1 : 81 ≤ q) (h2 : q ≤ 143) (hq : q.Prime) :
    q ∈ ({83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_144_206 {q : ℕ} (h1 : 144 ≤ q) (h2 : q ≤ 206) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_81_206 {q : ℕ} (h1 : 81 ≤ q) (h2 : q ≤ 206) (hq : q.Prime) :
    q ∈ ({83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  by_cases hm : q ≤ 143
  · have h := psl_81_143 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_144_206 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_207_269 {q : ℕ} (h1 : 207 ≤ q) (h2 : q ≤ 269) (hq : q.Prime) :
    q ∈ ({211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_270_331 {q : ℕ} (h1 : 270 ≤ q) (h2 : q ≤ 331) (hq : q.Prime) :
    q ∈ ({271, 277, 281, 283, 293, 307, 311, 313, 317, 331} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_207_331 {q : ℕ} (h1 : 207 ≤ q) (h2 : q ≤ 331) (hq : q.Prime) :
    q ∈ ({211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331} : Finset ℕ) := by
  by_cases hm : q ≤ 269
  · have h := psl_207_269 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_270_331 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_81_331 {q : ℕ} (h1 : 81 ≤ q) (h2 : q ≤ 331) (hq : q.Prime) :
    q ∈ ({83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331} : Finset ℕ) := by
  by_cases hm : q ≤ 206
  · have h := psl_81_206 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_207_331 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_85_137 {q : ℕ} (h1 : 85 ≤ q) (h2 : q ≤ 137) (hq : q.Prime) :
    q ∈ ({89, 97, 101, 103, 107, 109, 113, 127, 131, 137} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_138_189 {q : ℕ} (h1 : 138 ≤ q) (h2 : q ≤ 189) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_85_189 {q : ℕ} (h1 : 85 ≤ q) (h2 : q ≤ 189) (hq : q.Prime) :
    q ∈ ({89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  by_cases hm : q ≤ 137
  · have h := psl_85_137 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_138_189 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_190_241 {q : ℕ} (h1 : 190 ≤ q) (h2 : q ≤ 241) (hq : q.Prime) :
    q ∈ ({191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_242_293 {q : ℕ} (h1 : 242 ≤ q) (h2 : q ≤ 293) (hq : q.Prime) :
    q ∈ ({251, 257, 263, 269, 271, 277, 281, 283, 293} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_190_293 {q : ℕ} (h1 : 190 ≤ q) (h2 : q ≤ 293) (hq : q.Prime) :
    q ∈ ({191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293} : Finset ℕ) := by
  by_cases hm : q ≤ 241
  · have h := psl_190_241 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_242_293 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_85_293 {q : ℕ} (h1 : 85 ≤ q) (h2 : q ≤ 293) (hq : q.Prime) :
    q ∈ ({89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293} : Finset ℕ) := by
  by_cases hm : q ≤ 189
  · have h := psl_85_189 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_190_293 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_91_135 {q : ℕ} (h1 : 91 ≤ q) (h2 : q ≤ 135) (hq : q.Prime) :
    q ∈ ({97, 101, 103, 107, 109, 113, 127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_136_180 {q : ℕ} (h1 : 136 ≤ q) (h2 : q ≤ 180) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163, 167, 173, 179} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_91_180 {q : ℕ} (h1 : 91 ≤ q) (h2 : q ≤ 180) (hq : q.Prime) :
    q ∈ ({97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179} : Finset ℕ) := by
  by_cases hm : q ≤ 135
  · have h := psl_91_135 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_136_180 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_181_225 {q : ℕ} (h1 : 181 ≤ q) (h2 : q ≤ 225) (hq : q.Prime) :
    q ∈ ({181, 191, 193, 197, 199, 211, 223} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_226_269 {q : ℕ} (h1 : 226 ≤ q) (h2 : q ≤ 269) (hq : q.Prime) :
    q ∈ ({227, 229, 233, 239, 241, 251, 257, 263, 269} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_181_269 {q : ℕ} (h1 : 181 ≤ q) (h2 : q ≤ 269) (hq : q.Prime) :
    q ∈ ({181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269} : Finset ℕ) := by
  by_cases hm : q ≤ 225
  · have h := psl_181_225 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_226_269 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_91_269 {q : ℕ} (h1 : 91 ≤ q) (h2 : q ≤ 269) (hq : q.Prime) :
    q ∈ ({97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269} : Finset ℕ) := by
  by_cases hm : q ≤ 180
  · have h := psl_91_180 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_181_269 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_99_169 {q : ℕ} (h1 : 99 ≤ q) (h2 : q ≤ 169) (hq : q.Prime) :
    q ∈ ({101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_170_239 {q : ℕ} (h1 : 170 ≤ q) (h2 : q ≤ 239) (hq : q.Prime) :
    q ∈ ({173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_99_239 {q : ℕ} (h1 : 99 ≤ q) (h2 : q ≤ 239) (hq : q.Prime) :
    q ∈ ({101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239} : Finset ℕ) := by
  by_cases hm : q ≤ 169
  · have h := psl_99_169 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_170_239 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_103_165 {q : ℕ} (h1 : 103 ≤ q) (h2 : q ≤ 165) (hq : q.Prime) :
    q ∈ ({103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_166_227 {q : ℕ} (h1 : 166 ≤ q) (h2 : q ≤ 227) (hq : q.Prime) :
    q ∈ ({167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_103_227 {q : ℕ} (h1 : 103 ≤ q) (h2 : q ≤ 227) (hq : q.Prime) :
    q ∈ ({103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227} : Finset ℕ) := by
  by_cases hm : q ≤ 165
  · have h := psl_103_165 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_166_227 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_105_158 {q : ℕ} (h1 : 105 ≤ q) (h2 : q ≤ 158) (hq : q.Prime) :
    q ∈ ({107, 109, 113, 127, 131, 137, 139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_159_211 {q : ℕ} (h1 : 159 ≤ q) (h2 : q ≤ 211) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179, 181, 191, 193, 197, 199, 211} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_105_211 {q : ℕ} (h1 : 105 ≤ q) (h2 : q ≤ 211) (hq : q.Prime) :
    q ∈ ({107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211} : Finset ℕ) := by
  by_cases hm : q ≤ 158
  · have h := psl_105_158 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_159_211 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_109_154 {q : ℕ} (h1 : 109 ≤ q) (h2 : q ≤ 154) (hq : q.Prime) :
    q ∈ ({109, 113, 127, 131, 137, 139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_155_199 {q : ℕ} (h1 : 155 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_109_199 {q : ℕ} (h1 : 109 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  by_cases hm : q ≤ 154
  · have h := psl_109_154 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_155_199 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_111_155 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 155) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137, 139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_156_199 {q : ℕ} (h1 : 156 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_111_199 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  by_cases hm : q ≤ 155
  · have h := psl_111_155 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_156_199 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_157_197 {q : ℕ} (h1 : 157 ≤ q) (h2 : q ≤ 197) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173, 179, 181, 191, 193, 197} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_115_197 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 197) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197} : Finset ℕ) := by
  by_cases hm : q ≤ 156
  · have h := psl_115_156 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_157_197 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_129_181 {q : ℕ} (h1 : 129 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_133_179 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 179) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163, 167, 173, 179} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_139_173 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157, 163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_141_167 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 167) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_151_163 {q : ℕ} (h1 : 151 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({151, 157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_153_163 {q : ℕ} (h1 : 153 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_179_243 {q : ℕ} (h1 : 179 ≤ q) (h2 : q ≤ 243) (hq : q.Prime) :
    q ∈ ({179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_244_307 {q : ℕ} (h1 : 244 ≤ q) (h2 : q ≤ 307) (hq : q.Prime) :
    q ∈ ({251, 257, 263, 269, 271, 277, 281, 283, 293, 307} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_179_307 {q : ℕ} (h1 : 179 ≤ q) (h2 : q ≤ 307) (hq : q.Prime) :
    q ∈ ({179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307} : Finset ℕ) := by
  by_cases hm : q ≤ 243
  · have h := psl_179_243 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_244_307 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_233_275 {q : ℕ} (h1 : 233 ≤ q) (h2 : q ≤ 275) (hq : q.Prime) :
    q ∈ ({233, 239, 241, 251, 257, 263, 269, 271} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_276_317 {q : ℕ} (h1 : 276 ≤ q) (h2 : q ≤ 317) (hq : q.Prime) :
    q ∈ ({277, 281, 283, 293, 307, 311, 313, 317} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_233_317 {q : ℕ} (h1 : 233 ≤ q) (h2 : q ≤ 317) (hq : q.Prime) :
    q ∈ ({233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317} : Finset ℕ) := by
  by_cases hm : q ≤ 275
  · have h := psl_233_275 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_276_317 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_318_359 {q : ℕ} (h1 : 318 ≤ q) (h2 : q ≤ 359) (hq : q.Prime) :
    q ∈ ({331, 337, 347, 349, 353, 359} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_360_401 {q : ℕ} (h1 : 360 ≤ q) (h2 : q ≤ 401) (hq : q.Prime) :
    q ∈ ({367, 373, 379, 383, 389, 397, 401} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_318_401 {q : ℕ} (h1 : 318 ≤ q) (h2 : q ≤ 401) (hq : q.Prime) :
    q ∈ ({331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401} : Finset ℕ) := by
  by_cases hm : q ≤ 359
  · have h := psl_318_359 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_360_401 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_233_401 {q : ℕ} (h1 : 233 ≤ q) (h2 : q ≤ 401) (hq : q.Prime) :
    q ∈ ({233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401} : Finset ℕ) := by
  by_cases hm : q ≤ 317
  · have h := psl_233_317 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_318_401 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_241_290 {q : ℕ} (h1 : 241 ≤ q) (h2 : q ≤ 290) (hq : q.Prime) :
    q ∈ ({241, 251, 257, 263, 269, 271, 277, 281, 283} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_291_340 {q : ℕ} (h1 : 291 ≤ q) (h2 : q ≤ 340) (hq : q.Prime) :
    q ∈ ({293, 307, 311, 313, 317, 331, 337} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_241_340 {q : ℕ} (h1 : 241 ≤ q) (h2 : q ≤ 340) (hq : q.Prime) :
    q ∈ ({241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337} : Finset ℕ) := by
  by_cases hm : q ≤ 290
  · have h := psl_241_290 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_291_340 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_341_390 {q : ℕ} (h1 : 341 ≤ q) (h2 : q ≤ 390) (hq : q.Prime) :
    q ∈ ({347, 349, 353, 359, 367, 373, 379, 383, 389} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_391_439 {q : ℕ} (h1 : 391 ≤ q) (h2 : q ≤ 439) (hq : q.Prime) :
    q ∈ ({397, 401, 409, 419, 421, 431, 433, 439} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_341_439 {q : ℕ} (h1 : 341 ≤ q) (h2 : q ≤ 439) (hq : q.Prime) :
    q ∈ ({347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439} : Finset ℕ) := by
  by_cases hm : q ≤ 390
  · have h := psl_341_390 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_391_439 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_241_439 {q : ℕ} (h1 : 241 ≤ q) (h2 : q ≤ 439) (hq : q.Prime) :
    q ∈ ({241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439} : Finset ℕ) := by
  by_cases hm : q ≤ 340
  · have h := psl_241_340 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_341_439 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_241_293 {q : ℕ} (h1 : 241 ≤ q) (h2 : q ≤ 293) (hq : q.Prime) :
    q ∈ ({241, 251, 257, 263, 269, 271, 277, 281, 283, 293} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_294_345 {q : ℕ} (h1 : 294 ≤ q) (h2 : q ≤ 345) (hq : q.Prime) :
    q ∈ ({307, 311, 313, 317, 331, 337} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_241_345 {q : ℕ} (h1 : 241 ≤ q) (h2 : q ≤ 345) (hq : q.Prime) :
    q ∈ ({241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337} : Finset ℕ) := by
  by_cases hm : q ≤ 293
  · have h := psl_241_293 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_294_345 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_346_397 {q : ℕ} (h1 : 346 ≤ q) (h2 : q ≤ 397) (hq : q.Prime) :
    q ∈ ({347, 349, 353, 359, 367, 373, 379, 383, 389, 397} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_398_449 {q : ℕ} (h1 : 398 ≤ q) (h2 : q ≤ 449) (hq : q.Prime) :
    q ∈ ({401, 409, 419, 421, 431, 433, 439, 443, 449} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_346_449 {q : ℕ} (h1 : 346 ≤ q) (h2 : q ≤ 449) (hq : q.Prime) :
    q ∈ ({347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449} : Finset ℕ) := by
  by_cases hm : q ≤ 397
  · have h := psl_346_397 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_398_449 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_241_449 {q : ℕ} (h1 : 241 ≤ q) (h2 : q ≤ 449) (hq : q.Prime) :
    q ∈ ({241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449} : Finset ℕ) := by
  by_cases hm : q ≤ 345
  · have h := psl_241_345 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_346_449 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_281_346 {q : ℕ} (h1 : 281 ≤ q) (h2 : q ≤ 346) (hq : q.Prime) :
    q ∈ ({281, 283, 293, 307, 311, 313, 317, 331, 337} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_347_411 {q : ℕ} (h1 : 347 ≤ q) (h2 : q ≤ 411) (hq : q.Prime) :
    q ∈ ({347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_281_411 {q : ℕ} (h1 : 281 ≤ q) (h2 : q ≤ 411) (hq : q.Prime) :
    q ∈ ({281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409} : Finset ℕ) := by
  by_cases hm : q ≤ 346
  · have h := psl_281_346 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_347_411 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_412_476 {q : ℕ} (h1 : 412 ≤ q) (h2 : q ≤ 476) (hq : q.Prime) :
    q ∈ ({419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_477_541 {q : ℕ} (h1 : 477 ≤ q) (h2 : q ≤ 541) (hq : q.Prime) :
    q ∈ ({479, 487, 491, 499, 503, 509, 521, 523, 541} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_412_541 {q : ℕ} (h1 : 412 ≤ q) (h2 : q ≤ 541) (hq : q.Prime) :
    q ∈ ({419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541} : Finset ℕ) := by
  by_cases hm : q ≤ 476
  · have h := psl_412_476 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_477_541 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_281_541 {q : ℕ} (h1 : 281 ≤ q) (h2 : q ≤ 541) (hq : q.Prime) :
    q ∈ ({281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541} : Finset ℕ) := by
  by_cases hm : q ≤ 411
  · have h := psl_281_411 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_412_541 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_311_377 {q : ℕ} (h1 : 311 ≤ q) (h2 : q ≤ 377) (hq : q.Prime) :
    q ∈ ({311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_378_443 {q : ℕ} (h1 : 378 ≤ q) (h2 : q ≤ 443) (hq : q.Prime) :
    q ∈ ({379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_311_443 {q : ℕ} (h1 : 311 ≤ q) (h2 : q ≤ 443) (hq : q.Prime) :
    q ∈ ({311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443} : Finset ℕ) := by
  by_cases hm : q ≤ 377
  · have h := psl_311_377 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_378_443 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_449_525 {q : ℕ} (h1 : 449 ≤ q) (h2 : q ≤ 525) (hq : q.Prime) :
    q ∈ ({449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_526_601 {q : ℕ} (h1 : 526 ≤ q) (h2 : q ≤ 601) (hq : q.Prime) :
    q ∈ ({541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_449_601 {q : ℕ} (h1 : 449 ≤ q) (h2 : q ≤ 601) (hq : q.Prime) :
    q ∈ ({449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601} : Finset ℕ) := by
  by_cases hm : q ≤ 525
  · have h := psl_449_525 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_526_601 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_457_511 {q : ℕ} (h1 : 457 ≤ q) (h2 : q ≤ 511) (hq : q.Prime) :
    q ∈ ({457, 461, 463, 467, 479, 487, 491, 499, 503, 509} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_512_565 {q : ℕ} (h1 : 512 ≤ q) (h2 : q ≤ 565) (hq : q.Prime) :
    q ∈ ({521, 523, 541, 547, 557, 563} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_457_565 {q : ℕ} (h1 : 457 ≤ q) (h2 : q ≤ 565) (hq : q.Prime) :
    q ∈ ({457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563} : Finset ℕ) := by
  by_cases hm : q ≤ 511
  · have h := psl_457_511 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_512_565 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_566_619 {q : ℕ} (h1 : 566 ≤ q) (h2 : q ≤ 619) (hq : q.Prime) :
    q ∈ ({569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_620_673 {q : ℕ} (h1 : 620 ≤ q) (h2 : q ≤ 673) (hq : q.Prime) :
    q ∈ ({631, 641, 643, 647, 653, 659, 661, 673} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_566_673 {q : ℕ} (h1 : 566 ≤ q) (h2 : q ≤ 673) (hq : q.Prime) :
    q ∈ ({569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673} : Finset ℕ) := by
  by_cases hm : q ≤ 619
  · have h := psl_566_619 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_620_673 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_457_673 {q : ℕ} (h1 : 457 ≤ q) (h2 : q ≤ 673) (hq : q.Prime) :
    q ∈ ({457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673} : Finset ℕ) := by
  by_cases hm : q ≤ 565
  · have h := psl_457_565 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_566_673 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_607_679 {q : ℕ} (h1 : 607 ≤ q) (h2 : q ≤ 679) (hq : q.Prime) :
    q ∈ ({607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_680_751 {q : ℕ} (h1 : 680 ≤ q) (h2 : q ≤ 751) (hq : q.Prime) :
    q ∈ ({683, 691, 701, 709, 719, 727, 733, 739, 743, 751} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_607_751 {q : ℕ} (h1 : 607 ≤ q) (h2 : q ≤ 751) (hq : q.Prime) :
    q ∈ ({607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751} : Finset ℕ) := by
  by_cases hm : q ≤ 679
  · have h := psl_607_679 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_680_751 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_677_737 {q : ℕ} (h1 : 677 ≤ q) (h2 : q ≤ 737) (hq : q.Prime) :
    q ∈ ({677, 683, 691, 701, 709, 719, 727, 733} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_738_798 {q : ℕ} (h1 : 738 ≤ q) (h2 : q ≤ 798) (hq : q.Prime) :
    q ∈ ({739, 743, 751, 757, 761, 769, 773, 787, 797} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_677_798 {q : ℕ} (h1 : 677 ≤ q) (h2 : q ≤ 798) (hq : q.Prime) :
    q ∈ ({677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797} : Finset ℕ) := by
  by_cases hm : q ≤ 737
  · have h := psl_677_737 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_738_798 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_799_859 {q : ℕ} (h1 : 799 ≤ q) (h2 : q ≤ 859) (hq : q.Prime) :
    q ∈ ({809, 811, 821, 823, 827, 829, 839, 853, 857, 859} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_860_919 {q : ℕ} (h1 : 860 ≤ q) (h2 : q ≤ 919) (hq : q.Prime) :
    q ∈ ({863, 877, 881, 883, 887, 907, 911, 919} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_799_919 {q : ℕ} (h1 : 799 ≤ q) (h2 : q ≤ 919) (hq : q.Prime) :
    q ∈ ({809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919} : Finset ℕ) := by
  by_cases hm : q ≤ 859
  · have h := psl_799_859 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_860_919 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_677_919 {q : ℕ} (h1 : 677 ≤ q) (h2 : q ≤ 919) (hq : q.Prime) :
    q ∈ ({677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919} : Finset ℕ) := by
  by_cases hm : q ≤ 798
  · have h := psl_677_798 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_799_919 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_757_834 {q : ℕ} (h1 : 757 ≤ q) (h2 : q ≤ 834) (hq : q.Prime) :
    q ∈ ({757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_835_911 {q : ℕ} (h1 : 835 ≤ q) (h2 : q ≤ 911) (hq : q.Prime) :
    q ∈ ({839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_757_911 {q : ℕ} (h1 : 757 ≤ q) (h2 : q ≤ 911) (hq : q.Prime) :
    q ∈ ({757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911} : Finset ℕ) := by
  by_cases hm : q ≤ 834
  · have h := psl_757_834 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_835_911 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_919_991 {q : ℕ} (h1 : 919 ≤ q) (h2 : q ≤ 991) (hq : q.Prime) :
    q ∈ ({919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_992_1063 {q : ℕ} (h1 : 992 ≤ q) (h2 : q ≤ 1063) (hq : q.Prime) :
    q ∈ ({997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_919_1063 {q : ℕ} (h1 : 919 ≤ q) (h2 : q ≤ 1063) (hq : q.Prime) :
    q ∈ ({919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063} : Finset ℕ) := by
  by_cases hm : q ≤ 991
  · have h := psl_919_991 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_992_1063 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1069_1111 {q : ℕ} (h1 : 1069 ≤ q) (h2 : q ≤ 1111) (hq : q.Prime) :
    q ∈ ({1069, 1087, 1091, 1093, 1097, 1103, 1109} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1112_1153 {q : ℕ} (h1 : 1112 ≤ q) (h2 : q ≤ 1153) (hq : q.Prime) :
    q ∈ ({1117, 1123, 1129, 1151, 1153} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1069_1153 {q : ℕ} (h1 : 1069 ≤ q) (h2 : q ≤ 1153) (hq : q.Prime) :
    q ∈ ({1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153} : Finset ℕ) := by
  by_cases hm : q ≤ 1111
  · have h := psl_1069_1111 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1112_1153 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1154_1195 {q : ℕ} (h1 : 1154 ≤ q) (h2 : q ≤ 1195) (hq : q.Prime) :
    q ∈ ({1163, 1171, 1181, 1187, 1193} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1196_1237 {q : ℕ} (h1 : 1196 ≤ q) (h2 : q ≤ 1237) (hq : q.Prime) :
    q ∈ ({1201, 1213, 1217, 1223, 1229, 1231, 1237} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1154_1237 {q : ℕ} (h1 : 1154 ≤ q) (h2 : q ≤ 1237) (hq : q.Prime) :
    q ∈ ({1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237} : Finset ℕ) := by
  by_cases hm : q ≤ 1195
  · have h := psl_1154_1195 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1196_1237 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1069_1237 {q : ℕ} (h1 : 1069 ≤ q) (h2 : q ≤ 1237) (hq : q.Prime) :
    q ∈ ({1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237} : Finset ℕ) := by
  by_cases hm : q ≤ 1153
  · have h := psl_1069_1153 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1154_1237 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma sp_1 {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ (2 * 1)) = (p^2+p+1) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma sp_2 {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ (2 * 2)) = (p^4+p^3+p^2+p+1) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma sp_3 {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ (2 * 3)) = (p^6 + p^5 + p^4 + p^3 + p^2 + p + 1) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma sp_4 {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ (2 * 4)) = (p^8 + p^7 + p^6 + p^5 + p^4 + p^3 + p^2 + p + 1) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma sp_5 {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ (2 * 5)) = (p^10 + p^9 + p^8 + p^7 + p^6 + p^5 + p^4 + p^3 + p^2 + p + 1) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma sp_6 {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ (2 * 6)) = (p^12 + p^11 + p^10 + p^9 + p^8 + p^7 + p^6 + p^5 + p^4 + p^3 + p^2 + p + 1) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma sp_7 {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ (2 * 7)) = (p^14 + p^13 + p^12 + p^11 + p^10 + p^9 + p^8 + p^7 + p^6 + p^5 + p^4 + p^3 + p^2 + p + 1) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma lo_61_3 {m : ℕ} (hx : Ctx m) (hd : 61 ∣ m) :
    52379047267 * 61 ^ (2 * m.factorization 61) ≤ 51520374361 * sigma 1 (61 ^ (2 * m.factorization 61)) := by
  have hp : Nat.Prime 61 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_83_2 {m : ℕ} (hx : Ctx m) (hd : 83 ∣ m) :
    48037081 * 83 ^ (2 * m.factorization 83) ≤ 47458321 * sigma 1 (83 ^ (2 * m.factorization 83)) := by
  have hp : Nat.Prime 83 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := sb hx hp he1 hx.hb.2.2.2.2.1 (by rw [sp_1 hp]; norm_num)
  have h := lo_of_ge_2 hp he2
  norm_num at h ⊢; exact h

private lemma lo_97_8 {m : ℕ} (hx : Ctx m) (hd : 97 ∣ m) :
    62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97)) := by
  have hp : Nat.Prime 97 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.2.2.2.2.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  have he6 := se hx hp he5 (by norm_num) (by norm_num) euler_bad_89 (by rw [sp_5 hp]; norm_num)
  have he7 := sb hx hp he6 hx.hb.2.2.2.2.2.2.2.2.2.1 (by rw [sp_6 hp]; norm_num)
  have he8 := sb hx hp he7 hx.hb.1 (by rw [sp_7 hp]; norm_num)
  have h := lo_of_ge_8 hp he8
  norm_num at h ⊢; exact h

private lemma lo_107_6 {m : ℕ} (hx : Ctx m) (hd : 107 ∣ m) :
    2273438679422717897508601 * 107 ^ (2 * m.factorization 107) ≤ 2252191588960823337718801 * sigma 1 (107 ^ (2 * m.factorization 107)) := by
  have hp : Nat.Prime 107 := by norm_num
  have he2 := g7 hx hd hp (by decide)
  have he3 := se hx hp he2 (by norm_num) (by norm_num) euler_bad_211 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.2.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.2.2.1 (by rw [sp_4 hp]; norm_num)
  have he6 := sb hx hp he5 hx.hb.2.2.2.2.2.2.2.2.2.2 (by rw [sp_5 hp]; norm_num)
  have h := lo_of_ge_6 hp he6
  norm_num at h ⊢; exact h

private lemma lo_109_5 {m : ℕ} (hx : Ctx m) (hd : 109 ∣ m) :
    238928370861611831951 * 109 ^ (2 * m.factorization 109) ≤ 236736367459211723401 * sigma 1 (109 ^ (2 * m.factorization 109)) := by
  have hp : Nat.Prime 109 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := se hx hp he3 (by norm_num) (by norm_num) euler_bad_113 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_137_3 {m : ℕ} (hx : Ctx m) (hd : 137 ∣ m) :
    6660472840687 * 137 ^ (2 * m.factorization 137) ≤ 6611856250609 * sigma 1 (137 ^ (2 * m.factorization 137)) := by
  have hp : Nat.Prime 137 := by norm_num
  have he2 := g7 hx hd hp (by decide)
  have he3 := se hx hp he2 (by norm_num) (by norm_num) euler_bad_101 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_139_6 {m : ℕ} (hx : Ctx m) (hd : 139 ∣ m) :
    52397831856399875954504761 * 139 ^ (2 * m.factorization 139) ≤ 52020869037289085480011921 * sigma 1 (139 ^ (2 * m.factorization 139)) := by
  have hp : Nat.Prime 139 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.2.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  have he6 := se hx hp he5 (by norm_num) (by norm_num) euler_bad_199 (by rw [sp_5 hp]; norm_num)
  have h := lo_of_ge_6 hp he6
  norm_num at h ⊢; exact h

private lemma lo_151_3 {m : ℕ} (hx : Ctx m) (hd : 151 ∣ m) :
    11932937665657 * 151 ^ (2 * m.factorization 151) ≤ 11853911588401 * sigma 1 (151 ^ (2 * m.factorization 151)) := by
  have hp : Nat.Prime 151 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_157_3 {m : ℕ} (hx : Ctx m) (hd : 157 ∣ m) :
    15072072291907 * 157 ^ (2 * m.factorization 157) ≤ 14976071831449 * sigma 1 (157 ^ (2 * m.factorization 157)) := by
  have hp : Nat.Prime 157 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_163_3 {m : ℕ} (hx : Ctx m) (hd : 163 ∣ m) :
    18871143464293 * 163 ^ (2 * m.factorization 163) ≤ 18755369578009 * sigma 1 (163 ^ (2 * m.factorization 163)) := by
  have hp : Nat.Prime 163 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_181_5 {m : ℕ} (hx : Ctx m) (hd : 181 ∣ m) :
    37948255718327680635911 * 181 ^ (2 * m.factorization 181) ≤ 37738596846955704499801 * sigma 1 (181 ^ (2 * m.factorization 181)) := by
  have hp : Nat.Prime 181 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.2.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_191_5 {m : ℕ} (hx : Ctx m) (hd : 191 ∣ m) :
    64955127378814706256961 * 191 ^ (2 * m.factorization 191) ≤ 64615048177878503606401 * sigma 1 (191 ^ (2 * m.factorization 191)) := by
  have hp : Nat.Prime 191 := by norm_num
  have he2 := g7 hx hd hp (by decide)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := se hx hp he3 (by norm_num) (by norm_num) euler_bad_127 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.2.2.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_197_2 {m : ℕ} (hx : Ctx m) (hd : 197 ∣ m) :
    1513822861 * 197 ^ (2 * m.factorization 197) ≤ 1506138481 * sigma 1 (197 ^ (2 * m.factorization 197)) := by
  have hp : Nat.Prime 197 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := sb hx hp he1 hx.hb.2.2.2.2.1 (by rw [sp_1 hp]; norm_num)
  have h := lo_of_ge_2 hp he2
  norm_num at h ⊢; exact h

private lemma lo_211_5 {m : ℕ} (hx : Ctx m) (hd : 211 ∣ m) :
    175746916309386111838061 * 211 ^ (2 * m.factorization 211) ≤ 174913992535407978606601 * sigma 1 (211 ^ (2 * m.factorization 211)) := by
  have hp : Nat.Prime 211 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_223_8 {m : ℕ} (hx : Ctx m) (hd : 223 ∣ m) :
    37569005369139820453037826654141610241 * 223 ^ (2 * m.factorization 223) ≤ 37400534493045023051903127879907791361 * sigma 1 (223 ^ (2 * m.factorization 223)) := by
  have hp : Nat.Prime 223 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.2.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  have he6 := sb hx hp he5 hx.hb.2.2.2.2.2.2.2.2.2.2 (by rw [sp_5 hp]; norm_num)
  have he7 := se hx hp he6 (by norm_num) (by norm_num) euler_bad_79 (by rw [sp_6 hp]; norm_num)
  have he8 := sb hx hp he7 hx.hb.1 (by rw [sp_7 hp]; norm_num)
  have h := lo_of_ge_8 hp he8
  norm_num at h ⊢; exact h

private lemma lo_233_5 {m : ℕ} (hx : Ctx m) (hd : 233 ∣ m) :
    473616851514269191862563 * 233 ^ (2 * m.factorization 233) ≤ 471584161164422542970449 * sigma 1 (233 ^ (2 * m.factorization 233)) := by
  have hp : Nat.Prime 233 := by norm_num
  have he2 := g7 hx hd hp (by decide)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := se hx hp he3 (by norm_num) (by norm_num) euler_bad_197 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.2.2.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_239_2 {m : ℕ} (hx : Ctx m) (hd : 239 ∣ m) :
    3276517921 * 239 ^ (2 * m.factorization 239) ≤ 3262808641 * sigma 1 (239 ^ (2 * m.factorization 239)) := by
  have hp : Nat.Prime 239 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := sb hx hp he1 hx.hb.2.2.2.2.1 (by rw [sp_1 hp]; norm_num)
  have h := lo_of_ge_2 hp he2
  norm_num at h ⊢; exact h

private lemma lo_241_3 {m : ℕ} (hx : Ctx m) (hd : 241 ∣ m) :
    196746971621047 * 241 ^ (2 * m.factorization 241) ≤ 195930594145441 * sigma 1 (241 ^ (2 * m.factorization 241)) := by
  have hp : Nat.Prime 241 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_251_3 {m : ℕ} (hx : Ctx m) (hd : 251 ∣ m) :
    251059142817757 * 251 ^ (2 * m.factorization 251) ≤ 250058907189001 * sigma 1 (251 ^ (2 * m.factorization 251)) := by
  have hp : Nat.Prime 251 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := sb hx hp he1 hx.hb.2.2.2.2.2.2.2.2.1 (by rw [sp_1 hp]; norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_269_2 {m : ℕ} (hx : Ctx m) (hd : 269 ∣ m) :
    5255652061 * 269 ^ (2 * m.factorization 269) ≤ 5236114321 * sigma 1 (269 ^ (2 * m.factorization 269)) := by
  have hp : Nat.Prime 269 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := se hx hp he1 (by norm_num) (by norm_num) euler_bad_151 (by rw [sp_1 hp]; norm_num)
  have h := lo_of_ge_2 hp he2
  norm_num at h ⊢; exact h

private lemma lo_271_3 {m : ℕ} (hx : Ctx m) (hd : 271 ∣ m) :
    397577017972177 * 271 ^ (2 * m.factorization 271) ≤ 396109944105121 * sigma 1 (271 ^ (2 * m.factorization 271)) := by
  have hp : Nat.Prime 271 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_283_3 {m : ℕ} (hx : Ctx m) (hd : 283 ∣ m) :
    515532370900093 * 283 ^ (2 * m.factorization 283) ≤ 513710701744969 * sigma 1 (283 ^ (2 * m.factorization 283)) := by
  have hp : Nat.Prime 283 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_311_5 {m : ℕ} (hx : Ctx m) (hd : 311 ∣ m) :
    8491855304297757670123561 * 311 ^ (2 * m.factorization 311) ≤ 8464550303319308288547601 * sigma 1 (311 ^ (2 * m.factorization 311)) := by
  have hp : Nat.Prime 311 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := sb hx hp he1 hx.hb.2.2.2.2.1 (by rw [sp_1 hp]; norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := se hx hp he3 (by norm_num) (by norm_num) euler_bad_197 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.2.2.2.2.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_331_3 {m : ℕ} (hx : Ctx m) (hd : 331 ∣ m) :
    1319113049123437 * 331 ^ (2 * m.factorization 331) ≤ 1315127813325481 * sigma 1 (331 ^ (2 * m.factorization 331)) := by
  have hp : Nat.Prime 331 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_349_3 {m : ℕ} (hx : Ctx m) (hd : 349 ∣ m) :
    1812169199976451 * 349 ^ (2 * m.factorization 349) ≤ 1806976738085401 * sigma 1 (349 ^ (2 * m.factorization 349)) := by
  have hp : Nat.Prime 349 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_353_2 {m : ℕ} (hx : Ctx m) (hd : 353 ∣ m) :
    15571514821 * 353 ^ (2 * m.factorization 353) ≤ 15527402881 * sigma 1 (353 ^ (2 * m.factorization 353)) := by
  have hp : Nat.Prime 353 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := sb hx hp he1 hx.hb.2.2.2.2.1 (by rw [sp_1 hp]; norm_num)
  have h := lo_of_ge_2 hp he2
  norm_num at h ⊢; exact h

private lemma lo_367_5 {m : ℕ} (hx : Ctx m) (hd : 367 ∣ m) :
    44447324251964285083124177 * 367 ^ (2 * m.factorization 367) ≤ 44326214376618333352652449 * sigma 1 (367 ^ (2 * m.factorization 367)) := by
  have hp : Nat.Prime 367 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := se hx hp he2 (by norm_num) (by norm_num) euler_bad_281 (by rw [sp_2 hp]; norm_num)
  have he4 := se hx hp he3 (by norm_num) (by norm_num) euler_bad_113 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_379_5 {m : ℕ} (hx : Ctx m) (hd : 379 ∣ m) :
    61311156725554872362568101 * 379 ^ (2 * m.factorization 379) ≤ 61149385863482168213854201 * sigma 1 (379 ^ (2 * m.factorization 379)) := by
  have hp : Nat.Prime 379 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_401_6 {m : ℕ} (hx : Ctx m) (hd : 401 ∣ m) :
    17330729856682067140833005791213 * 401 ^ (2 * m.factorization 401) ≤ 17287511078984605626766090564801 * sigma 1 (401 ^ (2 * m.factorization 401)) := by
  have hp : Nat.Prime 401 := by norm_num
  have he2 := g7 hx hd hp (by decide)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.2.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.2.2.1 (by rw [sp_4 hp]; norm_num)
  have he6 := se hx hp he5 (by norm_num) (by norm_num) euler_bad_89 (by rw [sp_5 hp]; norm_num)
  have h := lo_of_ge_6 hp he6
  norm_num at h ⊢; exact h

private lemma lo_421_5 {m : ℕ} (hx : Ctx m) (hd : 421 ∣ m) :
    175329003232435390152089111 * 421 ^ (2 * m.factorization 421) ≤ 174912544792453358346502201 * sigma 1 (421 ^ (2 * m.factorization 421)) := by
  have hp : Nat.Prime 421 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_431_5 {m : ℕ} (hx : Ctx m) (hd : 431 ∣ m) :
    221708077559240312415062161 * 431 ^ (2 * m.factorization 431) ≤ 221193673666991494984864801 * sigma 1 (431 ^ (2 * m.factorization 431)) := by
  have hp : Nat.Prime 431 := by norm_num
  have he2 := g7 hx hd hp (by decide)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.2.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.2.2.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_467_5 {m : ℕ} (hx : Ctx m) (hd : 467 ∣ m) :
    494424256962371823779424877 * 467 ^ (2 * m.factorization 467) ≤ 493365532643394582186749449 * sigma 1 (467 ^ (2 * m.factorization 467)) := by
  have hp : Nat.Prime 467 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := sb hx hp he1 hx.hb.2.2.2.2.1 (by rw [sp_1 hp]; norm_num)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := se hx hp he3 (by norm_num) (by norm_num) euler_bad_449 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.2.2.2.2.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_479_2 {m : ℕ} (hx : Ctx m) (hd : 479 ∣ m) :
    52753304641 * 479 ^ (2 * m.factorization 479) ≤ 52643172481 * sigma 1 (479 ^ (2 * m.factorization 479)) := by
  have hp : Nat.Prime 479 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := sb hx hp he1 hx.hb.2.2.2.2.2.2.2.2.1 (by rw [sp_1 hp]; norm_num)
  have h := lo_of_ge_2 hp he2
  norm_num at h ⊢; exact h

private lemma lo_499_3 {m : ℕ} (hx : Ctx m) (hd : 499 ∣ m) :
    15469435877248501 * 499 ^ (2 * m.factorization 499) ≤ 15438435003747001 * sigma 1 (499 ^ (2 * m.factorization 499)) := by
  have hp : Nat.Prime 499 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := se hx hp he2 (by norm_num) (by norm_num) euler_bad_101 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_509_2 {m : ℕ} (hx : Ctx m) (hd : 509 ∣ m) :
    67255096381 * 509 ^ (2 * m.factorization 509) ≤ 67122964561 * sigma 1 (509 ^ (2 * m.factorization 509)) := by
  have hp : Nat.Prime 509 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := sb hx hp he1 hx.hb.2.2.2.2.2.2.2.2.1 (by rw [sp_1 hp]; norm_num)
  have h := lo_of_ge_2 hp he2
  norm_num at h ⊢; exact h

private lemma lo_521_3 {m : ℕ} (hx : Ctx m) (hd : 521 ∣ m) :
    20038292856514927 * 521 ^ (2 * m.factorization 521) ≤ 19999831641819121 * sigma 1 (521 ^ (2 * m.factorization 521)) := by
  have hp : Nat.Prime 521 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := sb hx hp he1 hx.hb.2.2.2.2.2.2.1 (by rw [sp_1 hp]; norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_541_3 {m : ℕ} (hx : Ctx m) (hd : 541 ∣ m) :
    25118117976017347 * 541 ^ (2 * m.factorization 541) ≤ 25071688922457241 * sigma 1 (541 ^ (2 * m.factorization 541)) := by
  have hp : Nat.Prime 541 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_563_2 {m : ℕ} (hx : Ctx m) (hd : 563 ∣ m) :
    100648118041 * 563 ^ (2 * m.factorization 563) ≤ 100469346961 * sigma 1 (563 ^ (2 * m.factorization 563)) := by
  have hp : Nat.Prime 563 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := sb hx hp he1 hx.hb.2.2.2.2.2.2.1 (by rw [sp_1 hp]; norm_num)
  have h := lo_of_ge_2 hp he2
  norm_num at h ⊢; exact h

private lemma lo_571_5 {m : ℕ} (hx : Ctx m) (hd : 571 ∣ m) :
    3690815493368791486045349861 * 571 ^ (2 * m.factorization 571) ≤ 3684351718424187648066286201 * sigma 1 (571 ^ (2 * m.factorization 571)) := by
  have hp : Nat.Prime 571 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.2.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_593_5 {m : ℕ} (hx : Ctx m) (hd : 593 ∣ m) :
    5386168309002247824703683643 * 593 ^ (2 * m.factorization 593) ≤ 5377085394484537457377033249 * sigma 1 (593 ^ (2 * m.factorization 593)) := by
  have hp : Nat.Prime 593 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := se hx hp he1 (by norm_num) (by norm_num) euler_bad_163 (by rw [sp_1 hp]; norm_num)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := se hx hp he3 (by norm_num) (by norm_num) euler_bad_113 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.2.2.2.2.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_601_3 {m : ℕ} (hx : Ctx m) (hd : 601 ∣ m) :
    47203049172612607 * 601 ^ (2 * m.factorization 601) ≤ 47124508325403601 * sigma 1 (601 ^ (2 * m.factorization 601)) := by
  have hp : Nat.Prime 601 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_631_6 {m : ℕ} (hx : Ctx m) (hd : 631 ∣ m) :
    3990626854076403638058349718037553 * 631 ^ (2 * m.factorization 631) ≤ 3984302564291813457966339655092961 * sigma 1 (631 ^ (2 * m.factorization 631)) := by
  have hp : Nat.Prime 631 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  have he6 := se hx hp he5 (by norm_num) (by norm_num) euler_bad_89 (by rw [sp_5 hp]; norm_num)
  have h := lo_of_ge_6 hp he6
  norm_num at h ⊢; exact h

private lemma lo_641_5 {m : ℕ} (hx : Ctx m) (hd : 641 ∣ m) :
    11728928821548535306061859211 * 641 ^ (2 * m.factorization 641) ≤ 11710630960672484548954118401 * sigma 1 (641 ^ (2 * m.factorization 641)) := by
  have hp : Nat.Prime 641 := by norm_num
  have he2 := g7 hx hd hp (by decide)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := se hx hp he3 (by norm_num) (by norm_num) euler_bad_281 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.2.2.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_647_2 {m : ℕ} (hx : Ctx m) (hd : 647 ∣ m) :
    175504754161 * 647 ^ (2 * m.factorization 647) ≤ 175233494881 * sigma 1 (647 ^ (2 * m.factorization 647)) := by
  have hp : Nat.Prime 647 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := se hx hp he1 (by norm_num) (by norm_num) euler_bad_211 (by rw [sp_1 hp]; norm_num)
  have h := lo_of_ge_2 hp he2
  norm_num at h ⊢; exact h

private lemma lo_653_3 {m : ℕ} (hx : Ctx m) (hd : 653 ∣ m) :
    77650574495881843 * 653 ^ (2 * m.factorization 653) ≤ 77531660905535929 * sigma 1 (653 ^ (2 * m.factorization 653)) := by
  have hp : Nat.Prime 653 := by norm_num
  have he2 := g7 hx hd hp (by decide)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_661_5 {m : ℕ} (hx : Ctx m) (hd : 661 ∣ m) :
    15946747540943146154917110311 * 661 ^ (2 * m.factorization 661) ≤ 15922622355555940184939928601 * sigma 1 (661 ^ (2 * m.factorization 661)) := by
  have hp : Nat.Prime 661 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.2.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_691_5 {m : ℕ} (hx : Ctx m) (hd : 691 ∣ m) :
    24854751785966517721989384461 * 691 ^ (2 * m.factorization 691) ≤ 24818782535914467768701411401 * sigma 1 (691 ^ (2 * m.factorization 691)) := by
  have hp : Nat.Prime 691 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.2.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_719_5 {m : ℕ} (hx : Ctx m) (hd : 719 ∣ m) :
    36973737193949719296919196401 * 719 ^ (2 * m.factorization 719) ≤ 36922313359187619548244760801 * sigma 1 (719 ^ (2 * m.factorization 719)) := by
  have hp : Nat.Prime 719 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := se hx hp he1 (by norm_num) (by norm_num) euler_bad_487 (by rw [sp_1 hp]; norm_num)
  have he3 := se hx hp he2 (by norm_num) (by norm_num) euler_bad_401 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.2.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.2.2.2.2.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_751_3 {m : ℕ} (hx : Ctx m) (hd : 751 ∣ m) :
    179646307754078257 * 751 ^ (2 * m.factorization 751) ≤ 179407098289692001 * sigma 1 (751 ^ (2 * m.factorization 751)) := by
  have hp : Nat.Prime 751 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_811_5 {m : ℕ} (hx : Ctx m) (hd : 811 ∣ m) :
    123237925029945549681541051061 * 811 ^ (2 * m.factorization 811) ≤ 123085967045938218547531752601 * sigma 1 (811 ^ (2 * m.factorization 811)) := by
  have hp : Nat.Prime 811 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := se hx hp he3 (by norm_num) (by norm_num) euler_bad_281 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_821_5 {m : ℕ} (hx : Ctx m) (hd : 821 ∣ m) :
    139303130397786313066993951111 * 821 ^ (2 * m.factorization 821) ≤ 139133455452113004524890426201 * sigma 1 (821 ^ (2 * m.factorization 821)) := by
  have hp : Nat.Prime 821 := by norm_num
  have he2 := g7 hx hd hp (by decide)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.2.2.2.2.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.2.2.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_823_3 {m : ℕ} (hx : Ctx m) (hd : 823 ∣ m) :
    311119354403376793 * 823 ^ (2 * m.factorization 823) ≤ 310741323596082289 * sigma 1 (823 ^ (2 * m.factorization 823)) := by
  have hp : Nat.Prime 823 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := se hx hp he2 (by norm_num) (by norm_num) euler_bad_271 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_829_3 {m : ℕ} (hx : Ctx m) (hd : 829 ∣ m) :
    324976066035776611 * 829 ^ (2 * m.factorization 829) ≤ 324584056305938521 * sigma 1 (829 ^ (2 * m.factorization 829)) := by
  have hp : Nat.Prime 829 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := se hx hp he2 (by norm_num) (by norm_num) euler_bad_461 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_853_3 {m : ℕ} (hx : Ctx m) (hd : 853 ∣ m) :
    385659135509482843 * 853 ^ (2 * m.factorization 853) ≤ 385207014600327529 * sigma 1 (853 ^ (2 * m.factorization 853)) := by
  have hp : Nat.Prime 853 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_877_5 {m : ℕ} (hx : Ctx m) (hd : 877 ∣ m) :
    269458210250114253815773020047 * 877 ^ (2 * m.factorization 877) ≤ 269150960295439095031490496649 * sigma 1 (877 ^ (2 * m.factorization 877)) := by
  have hp : Nat.Prime 877 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.2.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_881_5 {m : ℕ} (hx : Ctx m) (hd : 881 ∣ m) :
    282002085693354792001351504411 * 881 ^ (2 * m.factorization 881) ≤ 281681992520036568627910696801 * sigma 1 (881 ^ (2 * m.factorization 881)) := by
  have hp : Nat.Prime 881 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := sb hx hp he1 hx.hb.2.2.2.2.1 (by rw [sp_1 hp]; norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.2.2.2.2.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.2.2.2.2.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_907_5 {m : ℕ} (hx : Ctx m) (hd : 907 ∣ m) :
    377182869332354606600241676757 * 907 ^ (2 * m.factorization 907) ≤ 376767011703542749261101388249 * sigma 1 (907 ^ (2 * m.factorization 907)) := by
  have hp : Nat.Prime 907 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.2.2.2.2.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_971_3 {m : ℕ} (hx : Ctx m) (hd : 971 ∣ m) :
    839001766234416877 * 971 ^ (2 * m.factorization 971) ≤ 838137706742929321 * sigma 1 (971 ^ (2 * m.factorization 971)) := by
  have hp : Nat.Prime 971 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := se hx hp he1 (by norm_num) (by norm_num) euler_bad_79 (by rw [sp_1 hp]; norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_977_5 {m : ℕ} (hx : Ctx m) (hd : 977 ∣ m) :
    793214022767771541397334146747 * 977 ^ (2 * m.factorization 977) ≤ 792402135334027660597541583649 * sigma 1 (977 ^ (2 * m.factorization 977)) := by
  have hp : Nat.Prime 977 := by norm_num
  have he2 := g7 hx hd hp (by decide)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.2.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.2.2.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_983_2 {m : ℕ} (hx : Ctx m) (hd : 983 ∣ m) :
    934665260881 * 983 ^ (2 * m.factorization 983) ≤ 933714431521 * sigma 1 (983 ^ (2 * m.factorization 983)) := by
  have hp : Nat.Prime 983 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := se hx hp he1 (by norm_num) (by norm_num) euler_bad_103 (by rw [sp_1 hp]; norm_num)
  have h := lo_of_ge_2 hp he2
  norm_num at h ⊢; exact h

private lemma lo_991_3 {m : ℕ} (hx : Ctx m) (hd : 991 ∣ m) :
    948157286261299297 * 991 ^ (2 * m.factorization 991) ≤ 947200518061237441 * sigma 1 (991 ^ (2 * m.factorization 991)) := by
  have hp : Nat.Prime 991 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_1021_5 {m : ℕ} (hx : Ctx m) (hd : 1021 ∣ m) :
    1232205069420837021133426682111 * 1021 ^ (2 * m.factorization 1021) ≤ 1230998208432178023071591788201 * sigma 1 (1021 ^ (2 * m.factorization 1021)) := by
  have hp : Nat.Prime 1021 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := se hx hp he3 (by norm_num) (by norm_num) euler_bad_197 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_1031_5 {m : ℕ} (hx : Ctx m) (hd : 1031 ∣ m) :
    1358338760044481087714791835161 * 1031 ^ (2 * m.factorization 1031) ≤ 1357021263671984015854738690801 * sigma 1 (1031 ^ (2 * m.factorization 1031)) := by
  have hp : Nat.Prime 1031 := by norm_num
  have he2 := g7 hx hd hp (by decide)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.2.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.2.2.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_1039_5 {m : ℕ} (hx : Ctx m) (hd : 1039 ∣ m) :
    1467484996098689051884268954801 * 1039 ^ (2 * m.factorization 1039) ≤ 1466072594754994452219317781601 * sigma 1 (1039 ^ (2 * m.factorization 1039)) := by
  have hp : Nat.Prime 1039 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.2.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_1049_2 {m : ℕ} (hx : Ctx m) (hd : 1049 ∣ m) :
    1212037782901 * 1049 ^ (2 * m.factorization 1049) ≤ 1210882360801 * sigma 1 (1049 ^ (2 * m.factorization 1049)) := by
  have hp : Nat.Prime 1049 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := se hx hp he1 (by norm_num) (by norm_num) euler_bad_439 (by rw [sp_1 hp]; norm_num)
  have h := lo_of_ge_2 hp he2
  norm_num at h ⊢; exact h

private lemma lo_1051_5 {m : ℕ} (hx : Ctx m) (hd : 1051 ∣ m) :
    1646040729817004980277960720261 * 1051 ^ (2 * m.factorization 1051) ≤ 1644474563565989751942777123001 * sigma 1 (1051 ^ (2 * m.factorization 1051)) := by
  have hp : Nat.Prime 1051 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_1061_3 {m : ℕ} (hx : Ctx m) (hd : 1061 ∣ m) :
    1427913245040268267 * 1061 ^ (2 * m.factorization 1061) ≤ 1426567426713180361 * sigma 1 (1061 ^ (2 * m.factorization 1061)) := by
  have hp : Nat.Prime 1061 := by norm_num
  have he2 := g7 hx hd hp (by decide)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_1087_3 {m : ℕ} (hx : Ctx m) (hd : 1087 ∣ m) :
    1651113709150307137 * 1087 ^ (2 * m.factorization 1087) ≤ 1649594745296443009 * sigma 1 (1087 ^ (2 * m.factorization 1087)) := by
  have hp : Nat.Prime 1087 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_1093_5 {m : ℕ} (hx : Ctx m) (hd : 1093 ∣ m) :
    2435561739614584773669373665143 * 1093 ^ (2 * m.factorization 1093) ≤ 2433333412313930990710847248249 * sigma 1 (1093 ^ (2 * m.factorization 1093)) := by
  have hp : Nat.Prime 1093 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_1103_3 {m : ℕ} (hx : Ctx m) (hd : 1103 ∣ m) :
    1802382626809496593 * 1103 ^ (2 * m.factorization 1103) ≤ 1800748553711754529 * sigma 1 (1103 ^ (2 * m.factorization 1103)) := by
  have hp : Nat.Prime 1103 := by norm_num
  have he2 := g7 hx hd hp (by decide)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_1109_2 {m : ℕ} (hx : Ctx m) (hd : 1109 ∣ m) :
    1513972443181 * 1109 ^ (2 * m.factorization 1109) ≤ 1512607274161 * sigma 1 (1109 ^ (2 * m.factorization 1109)) := by
  have hp : Nat.Prime 1109 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := sb hx hp he1 hx.hb.2.2.2.2.1 (by rw [sp_1 hp]; norm_num)
  have h := lo_of_ge_2 hp he2
  norm_num at h ⊢; exact h

private lemma lo_1117_3 {m : ℕ} (hx : Ctx m) (hd : 1117 ∣ m) :
    1944052625982187267 * 1117 ^ (2 * m.factorization 1117) ≤ 1942312202861343769 * sigma 1 (1117 ^ (2 * m.factorization 1117)) := by
  have hp : Nat.Prime 1117 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_1123_5 {m : ℕ} (hx : Ctx m) (hd : 1123 ∣ m) :
    3192893714737489561249798235933 * 1123 ^ (2 * m.factorization 1123) ≤ 3190050532444758047838177756649 * sigma 1 (1123 ^ (2 * m.factorization 1123)) := by
  have hp : Nat.Prime 1123 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := se hx hp he3 (by norm_num) (by norm_num) euler_bad_113 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_1151_6 {m : ℕ} (hx : Ctx m) (hd : 1151 ∣ m) :
    5411047755429177909534014023847699713 * 1151 ^ (2 * m.factorization 1151) ≤ 5406346584486146477814175610273548801 * sigma 1 (1151 ^ (2 * m.factorization 1151)) := by
  have hp : Nat.Prime 1151 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := sb hx hp he1 hx.hb.2.2.2.2.1 (by rw [sp_1 hp]; norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.2.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.2.2.2.2.1 (by rw [sp_4 hp]; norm_num)
  have he6 := se hx hp he5 (by norm_num) (by norm_num) euler_bad_463 (by rw [sp_5 hp]; norm_num)
  have h := lo_of_ge_6 hp he6
  norm_num at h ⊢; exact h

private lemma lo_1171_3 {m : ℕ} (hx : Ctx m) (hd : 1171 ∣ m) :
    2580550745754701077 * 1171 ^ (2 * m.factorization 1171) ≤ 2578347030344150521 * sigma 1 (1171 ^ (2 * m.factorization 1171)) := by
  have hp : Nat.Prime 1171 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_1201_3 {m : ℕ} (hx : Ctx m) (hd : 1201 ∣ m) :
    3003445846130425207 * 1201 ^ (2 * m.factorization 1201) ≤ 3000945058581607201 * sigma 1 (1201 ^ (2 * m.factorization 1201)) := by
  have hp : Nat.Prime 1201 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have h := lo_of_ge_3 hp he3
  norm_num at h ⊢; exact h

private lemma lo_1213_5 {m : ℕ} (hx : Ctx m) (hd : 1213 ∣ m) :
    6901860700121203154729787223103 * 1213 ^ (2 * m.factorization 1213) ≤ 6896170790228275534651691767849 * sigma 1 (1213 ^ (2 * m.factorization 1213)) := by
  have hp : Nat.Prime 1213 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.2.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  have h := lo_of_ge_5 hp he5
  norm_num at h ⊢; exact h

private lemma lo_1223_2 {m : ℕ} (hx : Ctx m) (hd : 1223 ∣ m) :
    2239036014961 * 1223 ^ (2 * m.factorization 1223) ≤ 2237205241441 * sigma 1 (1223 ^ (2 * m.factorization 1223)) := by
  have hp : Nat.Prime 1223 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := sb hx hp he1 hx.hb.2.2.2.2.1 (by rw [sp_1 hp]; norm_num)
  have h := lo_of_ge_2 hp he2
  norm_num at h ⊢; exact h

private lemma lo_1231_8 {m : ℕ} (hx : Ctx m) (hd : 1231 ∣ m) :
    27827986781526675197594881267427724530922506279297 * 1231 ^ (2 * m.factorization 1231) ≤ 27805380780891803812381562923587409563797467687681 * sigma 1 (1231 ^ (2 * m.factorization 1231)) := by
  have hp : Nat.Prime 1231 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := se hx hp he3 (by norm_num) (by norm_num) euler_bad_379 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  have he6 := sb hx hp he5 hx.hb.2.2.2.2.2.2.2.2.2.2 (by rw [sp_5 hp]; norm_num)
  have he7 := se hx hp he6 (by norm_num) (by norm_num) euler_bad_79 (by rw [sp_6 hp]; norm_num)
  have he8 := sb hx hp he7 hx.hb.1 (by rw [sp_7 hp]; norm_num)
  have h := lo_of_ge_8 hp he8
  norm_num at h ⊢; exact h

private lemma e_53_59 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 59 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 53 ∣ m) (h2d : 59 ∣ m) (h3d : p3 ∣ m)
    (hl1 : L m 53 (53^4+53^3+53^2+53+1) (53^4)) (hl2 : L m 59 (59^2+59+1) (59^2))
    (hpf : m.primeFactors = {53, 59, p3, p4}) : False := by
  by_cases h3_cut : 1249 ≤ p3
  · have h4_cut : 1259 ≤ p4 := (g_1249_1259 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have k := K2.mk hx hp4 h34 hpf hl1 hl2
    by_cases hc_186_601 : p3 ≤ 601
    ·
      by_cases hc_93_307 : p3 ≤ 307
      ·
        by_cases hc_46_173 : p3 ≤ 173
        ·
          have hlist := psl_61_173 (odd_ge_of_gt h23 (by decide) hp3_o) hc_46_173 hp3
          simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
          rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact c3k k (lo_61_3 hx h3d) (by norm_num)
          · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
          · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
          · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
          · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
          · exact c3k k (lo_83_2 hx h3d) (by norm_num)
          · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
          · exact c3k k (lo_97_8 hx h3d) (by norm_num)
          · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
          · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
          · exact c3k k (lo_107_6 hx h3d) (by norm_num)
          · exact c3k k (lo_109_5 hx h3d) (by norm_num)
          · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
          · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
          · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
          · exact c3k k (lo_137_3 hx h3d) (by norm_num)
          · exact c3k k (lo_139_6 hx h3d) (by norm_num)
          · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
          · exact c3k k (lo_151_3 hx h3d) (by norm_num)
          · exact c3k k (lo_157_3 hx h3d) (by norm_num)
          · exact c3k k (lo_163_3 hx h3d) (by norm_num)
          · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
          · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
        · have hc_46_173_r : 179 ≤ p3 := (g_173_179 hp3).resolve_left hc_46_173
          have hlist := psl_179_307 hc_46_173_r hc_93_307 hp3
          simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
          rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
          · exact c3k k (lo_181_5 hx h3d) (by norm_num)
          · exact c3k k (lo_191_5 hx h3d) (by norm_num)
          · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
          · exact c3k k (lo_197_2 hx h3d) (by norm_num)
          · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
          · exact c3k k (lo_211_5 hx h3d) (by norm_num)
          · exact c3k k (lo_223_8 hx h3d) (by norm_num)
          · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
          · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
          · exact c3k k (lo_233_5 hx h3d) (by norm_num)
          · exact c3k k (lo_239_2 hx h3d) (by norm_num)
          · exact c3k k (lo_241_3 hx h3d) (by norm_num)
          · exact c3k k (lo_251_3 hx h3d) (by norm_num)
          · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
          · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
          · exact c3k k (lo_269_2 hx h3d) (by norm_num)
          · exact c3k k (lo_271_3 hx h3d) (by norm_num)
          · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
          · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
          · exact c3k k (lo_283_3 hx h3d) (by norm_num)
          · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
          · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
      · have hc_93_307_r : 311 ≤ p3 := (g_307_311 hp3).resolve_left hc_93_307
        by_cases hc_47_443 : p3 ≤ 443
        ·
          have hlist := psl_311_443 hc_93_307_r hc_47_443 hp3
          simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
          rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact c3k k (lo_311_5 hx h3d) (by norm_num)
          · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
          · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
          · exact c3k k (lo_331_3 hx h3d) (by norm_num)
          · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
          · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
          · exact c3k k (lo_349_3 hx h3d) (by norm_num)
          · exact c3k k (lo_353_2 hx h3d) (by norm_num)
          · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
          · exact c3k k (lo_367_5 hx h3d) (by norm_num)
          · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
          · exact c3k k (lo_379_5 hx h3d) (by norm_num)
          · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
          · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
          · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
          · exact c3k k (lo_401_6 hx h3d) (by norm_num)
          · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
          · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
          · exact c3k k (lo_421_5 hx h3d) (by norm_num)
          · exact c3k k (lo_431_5 hx h3d) (by norm_num)
          · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
          · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
          · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
        · have hc_47_443_r : 449 ≤ p3 := (g_443_449 hp3).resolve_left hc_47_443
          have hlist := psl_449_601 hc_47_443_r hc_186_601 hp3
          simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
          rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
          · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
          · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
          · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
          · exact c3k k (lo_467_5 hx h3d) (by norm_num)
          · exact c3k k (lo_479_2 hx h3d) (by norm_num)
          · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
          · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
          · exact c3k k (lo_499_3 hx h3d) (by norm_num)
          · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
          · exact c3k k (lo_509_2 hx h3d) (by norm_num)
          · exact c3k k (lo_521_3 hx h3d) (by norm_num)
          · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
          · exact c3k k (lo_541_3 hx h3d) (by norm_num)
          · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
          · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
          · exact c3k k (lo_563_2 hx h3d) (by norm_num)
          · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
          · exact c3k k (lo_571_5 hx h3d) (by norm_num)
          · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
          · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
          · exact c3k k (lo_593_5 hx h3d) (by norm_num)
          · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
          · exact c3k k (lo_601_3 hx h3d) (by norm_num)
    · have hc_186_601_r : 607 ≤ p3 := (g_601_607 hp3).resolve_left hc_186_601
      by_cases hc_93_911 : p3 ≤ 911
      ·
        by_cases hc_46_751 : p3 ≤ 751
        ·
          have hlist := psl_607_751 hc_186_601_r hc_46_751 hp3
          simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
          rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
          · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
          · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
          · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
          ·
            have hl3 := lo_631_6 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              have hge_3_0 := g7 hx h1d (by norm_num) (by decide)
              by_cases ha_3_0 : m.factorization 53 = 2
              ·
                exact cm4uk k k.hl1 k.hl2 hl3 (up_eq_2 (by norm_num) ha_3_0) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_60497_60509 hp4) (by norm_num)
              · have hge_3_0_n : 3 ≤ m.factorization 53 := ge_of_le_ne hge_3_0 ha_3_0
                have hlb_3_0 := lo_of_ge_3 (by norm_num : Nat.Prime 53) hge_3_0_n
                exact cm4uk k hlb_3_0 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_60509_60521 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              have hge_4_0 := g7 hx h1d (by norm_num) (by decide)
              by_cases ha_4_0 : m.factorization 53 = 2
              ·
                exact cm4uk k k.hl1 hlb_1_1 hl3 (up_eq_2 (by norm_num) ha_4_0) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_85751_85781 hp4) (by norm_num)
              · have hge_4_0_n : 3 ≤ m.factorization 53 := ge_of_le_ne hge_4_0 ha_4_0
                have hlb_4_0 := lo_of_ge_3 (by norm_num : Nat.Prime 53) hge_4_0_n
                by_cases ha_10_1 : m.factorization 59 = 2
                ·
                  exact cm4uk k hlb_4_0 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (up_eq_2 (by norm_num) ha_10_1) (ud hx (by norm_num) h3d) (g_85751_85781 hp4) (by norm_num)
                · have hge_10_1_n : 3 ≤ m.factorization 59 := ge_of_le_ne hge_1_1_n ha_10_1
                  have hlb_10_1 := lo_of_ge_3 (by norm_num : Nat.Prime 59) hge_10_1_n
                  exact cm4uk k hlb_4_0 hlb_10_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_85781_85793 hp4) (by norm_num)
          ·
            have hl3 := lo_641_5 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_24203_24223 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              have hge_4_0 := g7 hx h1d (by norm_num) (by decide)
              by_cases ha_4_0 : m.factorization 53 = 2
              ·
                exact cm4uk k k.hl1 hlb_1_1 hl3 (up_eq_2 (by norm_num) ha_4_0) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_27449_27457 hp4) (by norm_num)
              · have hge_4_0_n : 3 ≤ m.factorization 53 := ge_of_le_ne hge_4_0 ha_4_0
                have hlb_4_0 := lo_of_ge_3 (by norm_num : Nat.Prime 53) hge_4_0_n
                exact cm4uk k hlb_4_0 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_27457_27479 hp4) (by norm_num)
          ·
            have hl3 := ls2m3 hx (by norm_num) h3d (by norm_num)
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_21661_21673 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_24223_24229 hp4) (by norm_num)
          ·
            have hl3 := lo_647_2 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_17923_17929 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_19609_19661 hp4) (by norm_num)
          ·
            have hl3 := lo_653_3 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_14281_14293 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_15349_15359 hp4) (by norm_num)
          ·
            have hl3 := lb1 hx (by norm_num) h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_11909_11923 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_12641_12647 hp4) (by norm_num)
          ·
            have hl3 := lo_661_5 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_11287_11299 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_11941_11953 hp4) (by norm_num)
          ·
            have hl3 := ls2m3 hx (by norm_num) h3d (by norm_num)
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_8647_8663 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_9029_9041 hp4) (by norm_num)
          ·
            have hl3 := lb1 hx (by norm_num) h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_8039_8053 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_8363_8369 hp4) (by norm_num)
          ·
            have hl3 := ls2m7 hx (by norm_num) h3d (by decide)
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_7253_7283 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_7547_7549 hp4) (by norm_num)
          ·
            have hl3 := lo_691_5 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_6473_6481 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_6689_6691 hp4) (by norm_num)
          ·
            have hl3 := lb1 hx (by norm_num) h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_5711_5717 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_5869_5879 hp4) (by norm_num)
          ·
            have hl3 := ls2m3 hx (by norm_num) h3d (by norm_num)
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_5231_5233 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_5351_5381 hp4) (by norm_num)
          ·
            have hl3 := lo_719_5 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_4733_4751 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_4831_4861 hp4) (by norm_num)
          ·
            have hl3 := ls2m3 hx (by norm_num) h3d (by norm_num)
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_4423_4441 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_4519_4523 hp4) (by norm_num)
          ·
            have hl3 := ls2m3 hx (by norm_num) h3d (by norm_num)
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_4211_4217 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_4297_4327 hp4) (by norm_num)
          ·
            have hl3 := ls2m3 hx (by norm_num) h3d (by norm_num)
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_4021_4027 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_4099_4111 hp4) (by norm_num)
          ·
            have hl3 := lb1 hx (by norm_num) h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_3907_3911 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_3967_3989 hp4) (by norm_num)
          ·
            have hl3 := lo_751_3 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_3701_3709 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_3769_3779 hp4) (by norm_num)
        · have hc_46_751_r : 757 ≤ p3 := (g_751_757 hp3).resolve_left hc_46_751
          have hlist := psl_757_911 hc_46_751_r hc_93_911 hp3
          simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
          rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          ·
            have hl3 := ls2m3 hx (by norm_num) h3d (by norm_num)
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_3559_3571 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_3623_3631 hp4) (by norm_num)
          ·
            have hl3 := lb1 hx (by norm_num) h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_3469_3491 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_3533_3539 hp4) (by norm_num)
          ·
            have hl3 := ls2m3 hx (by norm_num) h3d (by norm_num)
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_3319_3323 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_3373_3389 hp4) (by norm_num)
          ·
            have hl3 := lb1 hx (by norm_num) h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_3229_3251 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_3271_3299 hp4) (by norm_num)
          ·
            have hl3 := ls2m3 hx (by norm_num) h3d (by norm_num)
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_3019_3023 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_3061_3067 hp4) (by norm_num)
          ·
            have hl3 := lb1 hx (by norm_num) h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_2879_2887 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_2917_2927 hp4) (by norm_num)
          ·
            have hl3 := ls2m7 hx (by norm_num) h3d (by decide)
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_2731_2741 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_2767_2777 hp4) (by norm_num)
          ·
            have hl3 := lo_811_5 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_2711_2713 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_2741_2749 hp4) (by norm_num)
          ·
            have hl3 := lo_821_5 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_2593_2609 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_2633_2647 hp4) (by norm_num)
          ·
            have hl3 := lo_823_3 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_2579_2591 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_2617_2621 hp4) (by norm_num)
          ·
            have hl3 := lb1 hx (by norm_num) h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_2543_2549 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_2579_2591 hp4) (by norm_num)
          ·
            have hl3 := lo_829_3 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_2521_2531 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_2557_2579 hp4) (by norm_num)
          ·
            have hl3 := lb1 hx (by norm_num) h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_2437_2441 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_2467_2473 hp4) (by norm_num)
          ·
            have hl3 := lo_853_3 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_2311_2333 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_2351_2357 hp4) (by norm_num)
          ·
            have hl3 := lb1 hx (by norm_num) h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_2297_2309 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_2311_2333 hp4) (by norm_num)
          ·
            have hl3 := ls2m3 hx (by norm_num) h3d (by norm_num)
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_2281_2287 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_2309_2311 hp4) (by norm_num)
          ·
            have hl3 := ls2m7 hx (by norm_num) h3d (by decide)
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_2251_2267 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_2281_2287 hp4) (by norm_num)
          ·
            have hl3 := lo_877_5 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_2161_2179 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_2179_2203 hp4) (by norm_num)
          ·
            have hl3 := lo_881_5 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_2141_2143 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_2161_2179 hp4) (by norm_num)
          ·
            have hl3 := ls2m3 hx (by norm_num) h3d (by norm_num)
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_2129_2131 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_2153_2161 hp4) (by norm_num)
          ·
            have hl3 := lb1 hx (by norm_num) h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_2099_2111 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_2129_2131 hp4) (by norm_num)
          ·
            have hl3 := lo_907_5 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1999_2003 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_2017_2027 hp4) (by norm_num)
          ·
            have hl3 := lb1 hx (by norm_num) h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1979_1987 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1999_2003 hp4) (by norm_num)
      · have hc_93_911_r : 919 ≤ p3 := (g_911_919 hp3).resolve_left hc_93_911
        by_cases hc_47_1063 : p3 ≤ 1063
        ·
          have hlist := psl_919_1063 hc_93_911_r hc_47_1063 hp3
          simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
          rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          ·
            have hl3 := ls2m3 hx (by norm_num) h3d (by norm_num)
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1933_1949 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1951_1973 hp4) (by norm_num)
          ·
            have hl3 := lb1 hx (by norm_num) h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1901_1907 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1913_1931 hp4) (by norm_num)
          ·
            have hl3 := ls2m3 hx (by norm_num) h3d (by norm_num)
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1867_1871 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1879_1889 hp4) (by norm_num)
          ·
            have hl3 := lb1 hx (by norm_num) h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1847_1861 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1871_1873 hp4) (by norm_num)
          ·
            have hl3 := ls2m7 hx (by norm_num) h3d (by decide)
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1831_1847 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1847_1861 hp4) (by norm_num)
          ·
            have hl3 := lb1 hx (by norm_num) h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1801_1811 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1823_1831 hp4) (by norm_num)
          · exact c43 k h3d (g_1759_1777 hp4) (by norm_num)
          ·
            have hl3 := lo_971_3 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1747_1753 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1759_1777 hp4) (by norm_num)
          ·
            have hl3 := lo_977_5 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1723_1733 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1741_1747 hp4) (by norm_num)
          ·
            have hl3 := lo_983_2 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1709_1721 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1723_1733 hp4) (by norm_num)
          ·
            have hl3 := lo_991_3 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1669_1693 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1699_1709 hp4) (by norm_num)
          · exact c43 k h3d (g_1669_1693 hp4) (by norm_num)
          · exact c43 k h3d (g_1637_1657 hp4) (by norm_num)
          ·
            have hl3 := lb1 hx (by norm_num) h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1621_1627 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1637_1657 hp4) (by norm_num)
          ·
            have hl3 := ls2m7 hx (by norm_num) h3d (by decide)
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1609_1613 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1621_1627 hp4) (by norm_num)
          ·
            have hl3 := lo_1021_5 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1601_1607 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1619_1621 hp4) (by norm_num)
          ·
            have hl3 := lo_1031_5 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1579_1583 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1583_1597 hp4) (by norm_num)
          ·
            have hl3 := ls2m3 hx (by norm_num) h3d (by norm_num)
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1571_1579 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1583_1597 hp4) (by norm_num)
          ·
            have hl3 := lo_1039_5 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1559_1567 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1571_1579 hp4) (by norm_num)
          ·
            have hl3 := lo_1049_2 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1531_1543 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1553_1559 hp4) (by norm_num)
          ·
            have hl3 := lo_1051_5 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1531_1543 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1549_1553 hp4) (by norm_num)
          ·
            have hl3 := lo_1061_3 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1511_1523 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1523_1531 hp4) (by norm_num)
          ·
            have hl3 := ls2m3 hx (by norm_num) h3d (by norm_num)
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1511_1523 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1523_1531 hp4) (by norm_num)
        · have hc_47_1063_r : 1069 ≤ p3 := (g_1063_1069 hp3).resolve_left hc_47_1063
          have hlist := psl_1069_1237 hc_47_1063_r ((g_1237_1249 hp3).resolve_right h3_cut) hp3
          simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
          rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          ·
            have hl3 := ls2m3 hx (by norm_num) h3d (by norm_num)
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1499_1511 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1511_1523 hp4) (by norm_num)
          ·
            have hl3 := lo_1087_3 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1459_1471 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1471_1481 hp4) (by norm_num)
          · exact c41 k h3d (g_1459_1471 hp4) (by norm_num)
          ·
            have hl3 := lo_1093_5 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1453_1459 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1459_1471 hp4) (by norm_num)
          ·
            have hl3 := lb1 hx (by norm_num) h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1447_1451 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1453_1459 hp4) (by norm_num)
          ·
            have hl3 := lo_1103_3 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1433_1439 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1447_1451 hp4) (by norm_num)
          ·
            have hl3 := lo_1109_2 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1427_1429 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1433_1439 hp4) (by norm_num)
          ·
            have hl3 := lo_1117_3 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1409_1423 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1423_1427 hp4) (by norm_num)
          ·
            have hl3 := lo_1123_5 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1399_1409 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1409_1423 hp4) (by norm_num)
          ·
            have hl3 := ls2m3 hx (by norm_num) h3d (by norm_num)
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1381_1399 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1399_1409 hp4) (by norm_num)
          ·
            have hl3 := lo_1151_6 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1361_1367 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1373_1381 hp4) (by norm_num)
          ·
            have hl3 := ls2m3 hx (by norm_num) h3d (by norm_num)
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1361_1367 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1367_1373 hp4) (by norm_num)
          · exact c41 k h3d (g_1327_1361 hp4) (by norm_num)
          · exact cm4k k (lo_1171_3 hx h3d) (g_1327_1361 hp4) (by norm_num)
          ·
            have hl3 := lb1 hx (by norm_num) h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1321_1327 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1327_1361 hp4) (by norm_num)
          ·
            have hl3 := ls2m7 hx (by norm_num) h3d (by decide)
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1307_1319 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1321_1327 hp4) (by norm_num)
          · exact c41 k h3d (g_1307_1319 hp4) (by norm_num)
          ·
            have hl3 := lo_1201_3 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1297_1301 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1307_1319 hp4) (by norm_num)
          ·
            have hl3 := lo_1213_5 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1283_1289 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1291_1297 hp4) (by norm_num)
          ·
            have hl3 := lb1 hx (by norm_num) h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1279_1283 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1289_1291 hp4) (by norm_num)
          ·
            have hl3 := lo_1223_2 hx h3d
            have hge_1_1 := g1 hx h2d (by norm_num)
            by_cases ha_1_1 : m.factorization 59 = 1
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1259_1277 hp4) (by norm_num)
            · have hge_1_1_n : 2 ≤ m.factorization 59 := ge_of_le_ne hge_1_1 ha_1_1
              have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 59) hge_1_1_n
              exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1283_1289 hp4) (by norm_num)
          · exact c47 k h3d (g_1259_1277 hp4) (by norm_num)
          · exact cm4k k (lo_1231_8 hx h3d) (g_1259_1277 hp4) (by norm_num)
          · exact c43 k h3d (g_1259_1277 hp4) (by norm_num)

private lemma e_53_61 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 61 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 53 ∣ m) (h2d : 61 ∣ m) (h3d : p3 ∣ m)
    (hl1 : L m 53 (53^4+53^3+53^2+53+1) (53^4)) (hl2 : L m 61 52379047267 51520374361)
    (hpf : m.primeFactors = {53, 61, p3, p4}) : False := by
  by_cases h3_cut : 929 ≤ p3
  · have h4_cut : 937 ≤ p4 := (g_929_937 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have k := K2.mk hx hp4 h34 hpf hl1 hl2
    by_cases hc_139_449 : p3 ≤ 449
    ·
      by_cases hc_69_239 : p3 ≤ 239
      ·
        have hlist := psl_63_239 (odd_ge_of_gt h23 (by decide) hp3_o) hc_69_239 hp3
        simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
        rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
        · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
        · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
        · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
        · exact c3k k (lo_83_2 hx h3d) (by norm_num)
        · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
        · exact c3k k (lo_97_8 hx h3d) (by norm_num)
        · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
        · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
        · exact c3k k (lo_107_6 hx h3d) (by norm_num)
        · exact c3k k (lo_109_5 hx h3d) (by norm_num)
        · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
        · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
        · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
        · exact c3k k (lo_137_3 hx h3d) (by norm_num)
        · exact c3k k (lo_139_6 hx h3d) (by norm_num)
        · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
        · exact c3k k (lo_151_3 hx h3d) (by norm_num)
        · exact c3k k (lo_157_3 hx h3d) (by norm_num)
        · exact c3k k (lo_163_3 hx h3d) (by norm_num)
        · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
        · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
        · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
        · exact c3k k (lo_181_5 hx h3d) (by norm_num)
        · exact c3k k (lo_191_5 hx h3d) (by norm_num)
        · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
        · exact c3k k (lo_197_2 hx h3d) (by norm_num)
        · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
        · exact c3k k (lo_211_5 hx h3d) (by norm_num)
        · exact c3k k (lo_223_8 hx h3d) (by norm_num)
        · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
        · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
        · exact c3k k (lo_233_5 hx h3d) (by norm_num)
        · exact c3k k (lo_239_2 hx h3d) (by norm_num)
      · have hc_69_239_r : 241 ≤ p3 := (g_239_241 hp3).resolve_left hc_69_239
        have hlist := psl_241_449 hc_69_239_r hc_139_449 hp3
        simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
        rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact c3k k (lo_241_3 hx h3d) (by norm_num)
        · exact c3k k (lo_251_3 hx h3d) (by norm_num)
        · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
        · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
        · exact c3k k (lo_269_2 hx h3d) (by norm_num)
        · exact c3k k (lo_271_3 hx h3d) (by norm_num)
        · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
        · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
        · exact c3k k (lo_283_3 hx h3d) (by norm_num)
        · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
        · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
        · exact c3k k (lo_311_5 hx h3d) (by norm_num)
        · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
        · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
        · exact c3k k (lo_331_3 hx h3d) (by norm_num)
        · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
        · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
        · exact c3k k (lo_349_3 hx h3d) (by norm_num)
        · exact c3k k (lo_353_2 hx h3d) (by norm_num)
        · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
        · exact c3k k (lo_367_5 hx h3d) (by norm_num)
        · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
        · exact c3k k (lo_379_5 hx h3d) (by norm_num)
        · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
        · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
        · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
        · exact c3k k (lo_401_6 hx h3d) (by norm_num)
        · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
        · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
        · exact c3k k (lo_421_5 hx h3d) (by norm_num)
        · exact c3k k (lo_431_5 hx h3d) (by norm_num)
        · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
        · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
        · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
        · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
    · have hc_139_449_r : 457 ≤ p3 := (g_449_457 hp3).resolve_left hc_139_449
      by_cases hc_70_673 : p3 ≤ 673
      ·
        have hlist := psl_457_673 hc_139_449_r hc_70_673 hp3
        simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
        rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
        · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
        ·
          have hl3 := ls2m3 hx (by norm_num) h3d (by norm_num)
          have hge_1_0 := g7 hx h1d (by norm_num) (by decide)
          by_cases ha_1_0 : m.factorization 53 = 2
          ·
            exact cm4uk k k.hl1 k.hl2 hl3 (up_eq_2 (by norm_num) ha_1_0) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1491521_1491547 hp4) (by norm_num)
          · have hge_1_0_n : 3 ≤ m.factorization 53 := ge_of_le_ne hge_1_0 ha_1_0
            have hlb_1_0 := lo_of_ge_3 (by norm_num : Nat.Prime 53) hge_1_0_n
            exact cm4uk k hlb_1_0 k.hl2 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1496837_1496917 hp4) (by norm_num)
        ·
          have hl3 := lo_467_5 hx h3d
          have hge_1_0 := g7 hx h1d (by norm_num) (by decide)
          by_cases ha_1_0 : m.factorization 53 = 2
          ·
            exact cm4uk k k.hl1 k.hl2 hl3 (up_eq_2 (by norm_num) ha_1_0) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_52051_52057 hp4) (by norm_num)
          · have hge_1_0_n : 3 ≤ m.factorization 53 := ge_of_le_ne hge_1_0 ha_1_0
            have hlb_1_0 := lo_of_ge_3 (by norm_num : Nat.Prime 53) hge_1_0_n
            exact cm4uk k hlb_1_0 k.hl2 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_52057_52067 hp4) (by norm_num)
        · exact cm4k k (lo_479_2 hx h3d) (g_13697_13709 hp4) (by norm_num)
        · exact c43 k h3d (g_9311_9319 hp4) (by norm_num)
        · exact c41 k h3d (g_8053_8059 hp4) (by norm_num)
        · exact cm4k k (lo_499_3 hx h3d) (g_6373_6379 hp4) (by norm_num)
        · exact c41 k h3d (g_5783_5791 hp4) (by norm_num)
        · exact cm4k k (lo_509_2 hx h3d) (g_5087_5099 hp4) (by norm_num)
        · exact cm4k k (lo_521_3 hx h3d) (g_4139_4153 hp4) (by norm_num)
        · exact c43 k h3d (g_4013_4019 hp4) (by norm_num)
        · exact cm4k k (lo_541_3 hx h3d) (g_3191_3203 hp4) (by norm_num)
        · exact c43 k h3d (g_3001_3011 hp4) (by norm_num)
        · exact c47 k h3d (g_2731_2741 hp4) (by norm_num)
        · exact cm4k k (lo_563_2 hx h3d) (g_2593_2609 hp4) (by norm_num)
        · exact c47 k h3d (g_2473_2477 hp4) (by norm_num)
        · exact cm4k k (lo_571_5 hx h3d) (g_2437_2441 hp4) (by norm_num)
        · exact c43 k h3d (g_2333_2339 hp4) (by norm_num)
        · exact c41 k h3d (g_2179_2203 hp4) (by norm_num)
        · exact cm4k k (lo_593_5 hx h3d) (g_2099_2111 hp4) (by norm_num)
        · exact c47 k h3d (g_2029_2039 hp4) (by norm_num)
        · exact cm4k k (lo_601_3 hx h3d) (g_2003_2011 hp4) (by norm_num)
        · exact c43 k h3d (g_1933_1949 hp4) (by norm_num)
        · exact c43 k h3d (g_1879_1889 hp4) (by norm_num)
        · exact c41 k h3d (g_1847_1861 hp4) (by norm_num)
        · exact c43 k h3d (g_1831_1847 hp4) (by norm_num)
        · exact cm4k k (lo_631_6 hx h3d) (g_1733_1741 hp4) (by norm_num)
        · exact cm4k k (lo_641_5 hx h3d) (g_1657_1663 hp4) (by norm_num)
        · exact c43 k h3d (g_1637_1657 hp4) (by norm_num)
        · exact cm4k k (lo_647_2 hx h3d) (g_1621_1627 hp4) (by norm_num)
        · exact cm4k k (lo_653_3 hx h3d) (g_1583_1597 hp4) (by norm_num)
        · exact c41 k h3d (g_1549_1553 hp4) (by norm_num)
        · exact cm4k k (lo_661_5 hx h3d) (g_1531_1543 hp4) (by norm_num)
        · exact c43 k h3d (g_1471_1481 hp4) (by norm_num)
      · have hc_70_673_r : 677 ≤ p3 := (g_673_677 hp3).resolve_left hc_70_673
        have hlist := psl_677_919 hc_70_673_r ((g_919_929 hp3).resolve_right h3_cut) hp3
        simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
        rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact c41 k h3d (g_1459_1471 hp4) (by norm_num)
        · exact c47 k h3d (g_1433_1439 hp4) (by norm_num)
        · exact cm4k k (lo_691_5 hx h3d) (g_1399_1409 hp4) (by norm_num)
        · exact c41 k h3d (g_1327_1361 hp4) (by norm_num)
        · exact c43 k h3d (g_1327_1361 hp4) (by norm_num)
        · exact cm4k k (lo_719_5 hx h3d) (g_1297_1301 hp4) (by norm_num)
        · exact c43 k h3d (g_1259_1277 hp4) (by norm_num)
        · exact c43 k h3d (g_1249_1259 hp4) (by norm_num)
        · exact c43 k h3d (g_1231_1237 hp4) (by norm_num)
        · exact c41 k h3d (g_1223_1229 hp4) (by norm_num)
        · exact cm4k k (lo_751_3 hx h3d) (g_1201_1213 hp4) (by norm_num)
        · exact c43 k h3d (g_1187_1193 hp4) (by norm_num)
        · exact c41 k h3d (g_1171_1181 hp4) (by norm_num)
        · exact c43 k h3d (g_1153_1163 hp4) (by norm_num)
        · exact c41 k h3d (g_1151_1153 hp4) (by norm_num)
        · exact c43 k h3d (g_1117_1123 hp4) (by norm_num)
        · exact c41 k h3d (g_1097_1103 hp4) (by norm_num)
        · exact c47 k h3d (g_1069_1087 hp4) (by norm_num)
        · exact cm4k k (lo_811_5 hx h3d) (g_1069_1087 hp4) (by norm_num)
        · exact cm4k k (lo_821_5 hx h3d) (g_1051_1061 hp4) (by norm_num)
        · exact cm4k k (lo_823_3 hx h3d) (g_1051_1061 hp4) (by norm_num)
        · exact c41 k h3d (g_1049_1051 hp4) (by norm_num)
        · exact cm4k k (lo_829_3 hx h3d) (g_1039_1049 hp4) (by norm_num)
        · exact c41 k h3d (g_1031_1033 hp4) (by norm_num)
        · exact cm4k k (lo_853_3 hx h3d) (g_1009_1013 hp4) (by norm_num)
        · exact c41 k h3d (g_997_1009 hp4) (by norm_num)
        · exact c43 k h3d (g_997_1009 hp4) (by norm_num)
        · exact c47 k h3d (g_997_1009 hp4) (by norm_num)
        · exact cm4k k (lo_877_5 hx h3d) (g_977_983 hp4) (by norm_num)
        · exact cm4k k (lo_881_5 hx h3d) (g_971_977 hp4) (by norm_num)
        · exact c43 k h3d (g_971_977 hp4) (by norm_num)
        · exact c41 k h3d (g_953_967 hp4) (by norm_num)
        · exact cm4k k (lo_907_5 hx h3d) (g_941_947 hp4) (by norm_num)
        · exact c41 k h3d (g_937_941 hp4) (by norm_num)
        · exact c43 k h3d (g_929_937 hp4) (by norm_num)

private lemma e_53_67 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 67 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 53 ∣ m) (h2d : 67 ∣ m) (h3d : p3 ∣ m)
    (hl1 : L m 53 (53^4+53^3+53^2+53+1) (53^4)) (hl2 : L m 67 (67^4+67^3+67^2+67+1) (67^4))
    (hpf : m.primeFactors = {53, 67, p3, p4}) : False := by
  by_cases h3_cut : 547 ≤ p3
  · have h4_cut : 557 ≤ p4 := (g_547_557 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have k := K2.mk hx hp4 h34 hpf hl1 hl2
    by_cases hc_81_277 : p3 ≤ 277
    ·
      have hlist := psl_69_277 (odd_ge_of_gt h23 (by decide) hp3_o) hc_81_277 hp3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
      rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
      · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
      · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
      · exact c3k k (lo_83_2 hx h3d) (by norm_num)
      · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
      · exact c3k k (lo_97_8 hx h3d) (by norm_num)
      · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
      · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
      · exact c3k k (lo_107_6 hx h3d) (by norm_num)
      · exact c3k k (lo_109_5 hx h3d) (by norm_num)
      · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
      · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
      · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
      · exact c3k k (lo_137_3 hx h3d) (by norm_num)
      · exact c3k k (lo_139_6 hx h3d) (by norm_num)
      · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
      · exact c3k k (lo_151_3 hx h3d) (by norm_num)
      · exact c3k k (lo_157_3 hx h3d) (by norm_num)
      · exact c3k k (lo_163_3 hx h3d) (by norm_num)
      · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
      · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
      · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
      · exact c3k k (lo_181_5 hx h3d) (by norm_num)
      · exact c3k k (lo_191_5 hx h3d) (by norm_num)
      · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
      · exact c3k k (lo_197_2 hx h3d) (by norm_num)
      · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
      · exact c3k k (lo_211_5 hx h3d) (by norm_num)
      · exact c3k k (lo_223_8 hx h3d) (by norm_num)
      · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
      · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
      · exact c3k k (lo_233_5 hx h3d) (by norm_num)
      · exact c3k k (lo_239_2 hx h3d) (by norm_num)
      · exact c3k k (lo_241_3 hx h3d) (by norm_num)
      · exact c3k k (lo_251_3 hx h3d) (by norm_num)
      · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
      · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
      · exact c3k k (lo_269_2 hx h3d) (by norm_num)
      · exact c3k k (lo_271_3 hx h3d) (by norm_num)
      · exact c43 k h3d (g_26573_26591 hp4) (by norm_num)
    · have hc_81_277_r : 281 ≤ p3 := (g_277_281 hp3).resolve_left hc_81_277
      have hlist := psl_281_541 hc_81_277_r ((g_541_547 hp3).resolve_right h3_cut) hp3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
      rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact c41 k h3d (g_11197_11213 hp4) (by norm_num)
      · exact cm4k k (lo_283_3 hx h3d) (g_8737_8741 hp4) (by norm_num)
      · exact c41 k h3d (g_4243_4253 hp4) (by norm_num)
      · exact c43 k h3d (g_2551_2557 hp4) (by norm_num)
      · exact cm4k k (lo_311_5 hx h3d) (g_2297_2309 hp4) (by norm_num)
      · exact c43 k h3d (g_2179_2203 hp4) (by norm_num)
      · exact c47 k h3d (g_2017_2027 hp4) (by norm_num)
      · exact cm4k k (lo_331_3 hx h3d) (g_1583_1597 hp4) (by norm_num)
      · exact c43 k h3d (g_1459_1471 hp4) (by norm_num)
      · exact c47 k h3d (g_1301_1303 hp4) (by norm_num)
      · exact cm4k k (lo_349_3 hx h3d) (g_1259_1277 hp4) (by norm_num)
      · exact cm4k k (lo_353_2 hx h3d) (g_1223_1229 hp4) (by norm_num)
      · exact c47 k h3d (g_1153_1163 hp4) (by norm_num)
      · exact cm4k k (lo_367_5 hx h3d) (g_1069_1087 hp4) (by norm_num)
      · exact c43 k h3d (g_1031_1033 hp4) (by norm_num)
      · exact cm4k k (lo_379_5 hx h3d) (g_983_991 hp4) (by norm_num)
      · exact c41 k h3d (g_953_967 hp4) (by norm_num)
      · exact c47 k h3d (g_919_929 hp4) (by norm_num)
      · exact c43 k h3d (g_883_887 hp4) (by norm_num)
      · exact cm4k k (lo_401_6 hx h3d) (g_863_877 hp4) (by norm_num)
      · exact c43 k h3d (g_829_839 hp4) (by norm_num)
      · exact c41 k h3d (g_787_797 hp4) (by norm_num)
      · exact cm4k k (lo_421_5 hx h3d) (g_773_787 hp4) (by norm_num)
      · exact cm4k k (lo_431_5 hx h3d) (g_751_757 hp4) (by norm_num)
      · exact c43 k h3d (g_743_751 hp4) (by norm_num)
      · exact c43 k h3d (g_727_733 hp4) (by norm_num)
      · exact c47 k h3d (g_709_719 hp4) (by norm_num)
      · exact c41 k h3d (g_701_709 hp4) (by norm_num)
      · exact c43 k h3d (g_683_691 hp4) (by norm_num)
      · exact c41 k h3d (g_673_677 hp4) (by norm_num)
      · exact c43 k h3d (g_661_673 hp4) (by norm_num)
      · exact cm4k k (lo_467_5 hx h3d) (g_661_673 hp4) (by norm_num)
      · exact cm4k k (lo_479_2 hx h3d) (g_631_641 hp4) (by norm_num)
      · exact c43 k h3d (g_619_631 hp4) (by norm_num)
      · exact c41 k h3d (g_619_631 hp4) (by norm_num)
      · exact cm4k k (lo_499_3 hx h3d) (g_607_613 hp4) (by norm_num)
      · exact c41 k h3d (g_601_607 hp4) (by norm_num)
      · exact cm4k k (lo_509_2 hx h3d) (g_593_599 hp4) (by norm_num)
      · exact cm4k k (lo_521_3 hx h3d) (g_577_587 hp4) (by norm_num)
      · exact c43 k h3d (g_571_577 hp4) (by norm_num)
      · exact cm4k k (lo_541_3 hx h3d) (g_547_557 hp4) (by norm_num)

private lemma e_53_71 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 71 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 53 ∣ m) (h2d : 71 ∣ m) (h3d : p3 ∣ m)
    (hl1 : L m 53 (53^4+53^3+53^2+53+1) (53^4)) (hl2 : L m 71 (71^2+71+1) (71^2))
    (hpf : m.primeFactors = {53, 71, p3, p4}) : False := by
  by_cases h3_cut : 443 ≤ p3
  · have h4_cut : 449 ≤ p4 := (g_443_449 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have k := K2.mk hx hp4 h34 hpf hl1 hl2
    by_cases hc_65_239 : p3 ≤ 239
    ·
      have hlist := psl_73_239 (odd_ge_of_gt h23 (by decide) hp3_o) hc_65_239 hp3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
      rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
      · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
      · exact c3k k (lo_83_2 hx h3d) (by norm_num)
      · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
      · exact c3k k (lo_97_8 hx h3d) (by norm_num)
      · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
      · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
      · exact c3k k (lo_107_6 hx h3d) (by norm_num)
      · exact c3k k (lo_109_5 hx h3d) (by norm_num)
      · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
      · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
      · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
      · exact c3k k (lo_137_3 hx h3d) (by norm_num)
      · exact c3k k (lo_139_6 hx h3d) (by norm_num)
      · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
      · exact c3k k (lo_151_3 hx h3d) (by norm_num)
      · exact c3k k (lo_157_3 hx h3d) (by norm_num)
      · exact c3k k (lo_163_3 hx h3d) (by norm_num)
      · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
      · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
      · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
      · exact c3k k (lo_181_5 hx h3d) (by norm_num)
      · exact c3k k (lo_191_5 hx h3d) (by norm_num)
      · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
      · exact c3k k (lo_197_2 hx h3d) (by norm_num)
      · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
      · exact c3k k (lo_211_5 hx h3d) (by norm_num)
      ·
        have hl3 := lo_223_8 hx h3d
        have hge_1_1 := g1 hx h2d (by norm_num)
        by_cases ha_1_1 : m.factorization 71 = 1
        ·
          exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_62873_62897 hp4) (by norm_num)
        · have hge_1_1_n : 2 ≤ m.factorization 71 := ge_of_le_ne hge_1_1 ha_1_1
          have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 71) hge_1_1_n
          have hge_4_0 := g7 hx h1d (by norm_num) (by decide)
          by_cases ha_4_0 : m.factorization 53 = 2
          ·
            exact cm4uk k k.hl1 hlb_1_1 hl3 (up_eq_2 (by norm_num) ha_4_0) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_76261_76283 hp4) (by norm_num)
          · have hge_4_0_n : 3 ≤ m.factorization 53 := ge_of_le_ne hge_4_0 ha_4_0
            have hlb_4_0 := lo_of_ge_3 (by norm_num : Nat.Prime 53) hge_4_0_n
            exact cm4uk k hlb_4_0 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_76283_76289 hp4) (by norm_num)
      ·
        have hl3 := lb1 hx (by norm_num) h3d
        have hge_1_1 := g1 hx h2d (by norm_num)
        by_cases ha_1_1 : m.factorization 71 = 1
        ·
          have hge_3_2 := g1 hx h3d (by norm_num)
          by_cases ha_3_2 : m.factorization 227 = 1
          ·
            have hge_7_0 := g7 hx h1d (by norm_num) (by decide)
            by_cases ha_7_0 : m.factorization 53 = 2
            ·
              exact cm4uk k k.hl1 k.hl2 hl3 (up_eq_2 (by norm_num) ha_7_0) (up_eq_1 (by norm_num) ha_1_1) (up_eq_1 (by norm_num) ha_3_2) (g_10477_10487 hp4) (by norm_num)
            · have hge_7_0_n : 3 ≤ m.factorization 53 := ge_of_le_ne hge_7_0 ha_7_0
              have hlb_7_0 := lo_of_ge_3 (by norm_num : Nat.Prime 53) hge_7_0_n
              exact cm4uk k hlb_7_0 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (up_eq_1 (by norm_num) ha_3_2) (g_10487_10499 hp4) (by norm_num)
          · have hge_3_2_n : 2 ≤ m.factorization 227 := ge_of_le_ne hge_3_2 ha_3_2
            have hlb_3_2 := lo_of_ge_2 (by norm_num : Nat.Prime 227) hge_3_2_n
            exact cm4uk k k.hl1 k.hl2 hlb_3_2 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_10487_10499 hp4) (by norm_num)
        · have hge_1_1_n : 2 ≤ m.factorization 71 := ge_of_le_ne hge_1_1 ha_1_1
          have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 71) hge_1_1_n
          exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_10799_10831 hp4) (by norm_num)
      ·
        have hl3 := ls2m3 hx (by norm_num) h3d (by norm_num)
        have hge_1_1 := g1 hx h2d (by norm_num)
        by_cases ha_1_1 : m.factorization 71 = 1
        ·
          exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_7459_7477 hp4) (by norm_num)
        · have hge_1_1_n : 2 ≤ m.factorization 71 := ge_of_le_ne hge_1_1 ha_1_1
          have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 71) hge_1_1_n
          exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_7621_7639 hp4) (by norm_num)
      ·
        have hl3 := lo_233_5 hx h3d
        have hge_1_1 := g1 hx h2d (by norm_num)
        by_cases ha_1_1 : m.factorization 71 = 1
        ·
          exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_4759_4783 hp4) (by norm_num)
        · have hge_1_1_n : 2 ≤ m.factorization 71 := ge_of_le_ne hge_1_1 ha_1_1
          have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 71) hge_1_1_n
          exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_4831_4861 hp4) (by norm_num)
      ·
        have hl3 := lo_239_2 hx h3d
        have hge_1_1 := g1 hx h2d (by norm_num)
        by_cases ha_1_1 : m.factorization 71 = 1
        ·
          exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_3137_3163 hp4) (by norm_num)
        · have hge_1_1_n : 2 ≤ m.factorization 71 := ge_of_le_ne hge_1_1 ha_1_1
          have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 71) hge_1_1_n
          exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_3169_3181 hp4) (by norm_num)
    · have hc_65_239_r : 241 ≤ p3 := (g_239_241 hp3).resolve_left hc_65_239
      have hlist := psl_241_439 hc_65_239_r ((g_439_443 hp3).resolve_right h3_cut) hp3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
      rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      ·
        have hl3 := lo_241_3 hx h3d
        have hge_1_1 := g1 hx h2d (by norm_num)
        by_cases ha_1_1 : m.factorization 71 = 1
        ·
          exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_2837_2843 hp4) (by norm_num)
        · have hge_1_1_n : 2 ≤ m.factorization 71 := ge_of_le_ne hge_1_1 ha_1_1
          have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 71) hge_1_1_n
          exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_2861_2879 hp4) (by norm_num)
      ·
        have hl3 := lo_251_3 hx h3d
        have hge_1_1 := g1 hx h2d (by norm_num)
        by_cases ha_1_1 : m.factorization 71 = 1
        ·
          exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1913_1931 hp4) (by norm_num)
        · have hge_1_1_n : 2 ≤ m.factorization 71 := ge_of_le_ne hge_1_1 ha_1_1
          have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 71) hge_1_1_n
          exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1933_1949 hp4) (by norm_num)
      ·
        have hl3 := lb1 hx (by norm_num) h3d
        have hge_1_1 := g1 hx h2d (by norm_num)
        by_cases ha_1_1 : m.factorization 71 = 1
        ·
          exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1627_1637 hp4) (by norm_num)
        · have hge_1_1_n : 2 ≤ m.factorization 71 := ge_of_le_ne hge_1_1 ha_1_1
          have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 71) hge_1_1_n
          exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1637_1657 hp4) (by norm_num)
      ·
        have hl3 := ls2m7 hx (by norm_num) h3d (by decide)
        have hge_1_1 := g1 hx h2d (by norm_num)
        by_cases ha_1_1 : m.factorization 71 = 1
        ·
          exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1427_1429 hp4) (by norm_num)
        · have hge_1_1_n : 2 ≤ m.factorization 71 := ge_of_le_ne hge_1_1 ha_1_1
          have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 71) hge_1_1_n
          exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1433_1439 hp4) (by norm_num)
      ·
        have hl3 := lo_269_2 hx h3d
        have hge_1_1 := g1 hx h2d (by norm_num)
        by_cases ha_1_1 : m.factorization 71 = 1
        ·
          exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1259_1277 hp4) (by norm_num)
        · have hge_1_1_n : 2 ≤ m.factorization 71 := ge_of_le_ne hge_1_1 ha_1_1
          have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 71) hge_1_1_n
          exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1277_1279 hp4) (by norm_num)
      ·
        have hl3 := lo_271_3 hx h3d
        have hge_1_1 := g1 hx h2d (by norm_num)
        by_cases ha_1_1 : m.factorization 71 = 1
        ·
          exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1229_1231 hp4) (by norm_num)
        · have hge_1_1_n : 2 ≤ m.factorization 71 := ge_of_le_ne hge_1_1 ha_1_1
          have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 71) hge_1_1_n
          exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1231_1237 hp4) (by norm_num)
      ·
        have hl3 := ls2m3 hx (by norm_num) h3d (by norm_num)
        have hge_1_1 := g1 hx h2d (by norm_num)
        by_cases ha_1_1 : m.factorization 71 = 1
        ·
          exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1117_1123 hp4) (by norm_num)
        · have hge_1_1_n : 2 ≤ m.factorization 71 := ge_of_le_ne hge_1_1 ha_1_1
          have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 71) hge_1_1_n
          exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1123_1129 hp4) (by norm_num)
      ·
        have hl3 := lb1 hx (by norm_num) h3d
        have hge_1_1 := g1 hx h2d (by norm_num)
        by_cases ha_1_1 : m.factorization 71 = 1
        ·
          exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1051_1061 hp4) (by norm_num)
        · have hge_1_1_n : 2 ≤ m.factorization 71 := ge_of_le_ne hge_1_1 ha_1_1
          have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 71) hge_1_1_n
          exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1061_1063 hp4) (by norm_num)
      ·
        have hl3 := lo_283_3 hx h3d
        have hge_1_1 := g1 hx h2d (by norm_num)
        by_cases ha_1_1 : m.factorization 71 = 1
        ·
          exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_1021_1031 hp4) (by norm_num)
        · have hge_1_1_n : 2 ≤ m.factorization 71 := ge_of_le_ne hge_1_1 ha_1_1
          have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 71) hge_1_1_n
          exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_1033_1039 hp4) (by norm_num)
      ·
        have hl3 := lb1 hx (by norm_num) h3d
        have hge_1_1 := g1 hx h2d (by norm_num)
        by_cases ha_1_1 : m.factorization 71 = 1
        ·
          exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_911_919 hp4) (by norm_num)
        · have hge_1_1_n : 2 ≤ m.factorization 71 := ge_of_le_ne hge_1_1 ha_1_1
          have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 71) hge_1_1_n
          have hge_4_2 := g1 hx h3d (by norm_num)
          by_cases ha_4_2 : m.factorization 293 = 1
          ·
            have hge_9_0 := g7 hx h1d (by norm_num) (by decide)
            by_cases ha_9_0 : m.factorization 53 = 2
            ·
              exact cm4uk k k.hl1 hlb_1_1 hl3 (up_eq_2 (by norm_num) ha_9_0) (ud hx (by norm_num) h2d) (up_eq_1 (by norm_num) ha_4_2) (g_911_919 hp4) (by norm_num)
            · have hge_9_0_n : 3 ≤ m.factorization 53 := ge_of_le_ne hge_9_0 ha_9_0
              have hlb_9_0 := lo_of_ge_3 (by norm_num : Nat.Prime 53) hge_9_0_n
              rcases g_919_929 hp4 with h4_919 | h4_929
              ·
                rcases g_911_919 hp4 with h4_911 | h4_lo_919
                ·
                  exact cm4uk k hlb_9_0 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (up_eq_1 (by norm_num) ha_4_2) (Or.inl h4_911 : p4 ≤ 911 ∨ 929 ≤ p4) (by norm_num)
                · have heq4 : p4 = 919 := le_antisymm h4_919 h4_lo_919
                  subst heq4
                  have h4d : 919 ∣ m := Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)
                  have hl4 := ls2m3 hx (by norm_num) h4d (by norm_num)
                  exact c_lo4 hx hpf (by positivity) (by positivity) (by positivity) (by positivity) hlb_9_0 hlb_1_1 hl3 hl4 (by norm_num)
              · exact cm4uk k hlb_9_0 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (up_eq_1 (by norm_num) ha_4_2) (Or.inr h4_929 : p4 ≤ 911 ∨ 929 ≤ p4) (by norm_num)
          · have hge_4_2_n : 2 ≤ m.factorization 293 := ge_of_le_ne hge_4_2 ha_4_2
            have hlb_4_2 := lo_of_ge_2 (by norm_num : Nat.Prime 293) hge_4_2_n
            exact cm4uk k k.hl1 hlb_1_1 hlb_4_2 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_919_929 hp4) (by norm_num)
      · exact c43 k h3d (g_797_809 hp4) (by norm_num)
      · exact cm4k k (lo_311_5 hx h3d) (g_773_787 hp4) (by norm_num)
      · exact c43 k h3d (g_761_769 hp4) (by norm_num)
      · exact c47 k h3d (g_739_743 hp4) (by norm_num)
      · exact cm4k k (lo_331_3 hx h3d) (g_673_677 hp4) (by norm_num)
      · exact c43 k h3d (g_647_653 hp4) (by norm_num)
      ·
        have hl3 := ls2m7 hx (by norm_num) h3d (by decide)
        have hge_1_1 := g1 hx h2d (by norm_num)
        by_cases ha_1_1 : m.factorization 71 = 1
        ·
          exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_613_617 hp4) (by norm_num)
        · have hge_1_1_n : 2 ≤ m.factorization 71 := ge_of_le_ne hge_1_1 ha_1_1
          have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 71) hge_1_1_n
          exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_617_619 hp4) (by norm_num)
      · exact cm4k k (lo_349_3 hx h3d) (g_607_613 hp4) (by norm_num)
      ·
        have hl3 := lo_353_2 hx h3d
        have hge_1_1 := g1 hx h2d (by norm_num)
        by_cases ha_1_1 : m.factorization 71 = 1
        ·
          exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_593_599 hp4) (by norm_num)
        · have hge_1_1_n : 2 ≤ m.factorization 71 := ge_of_le_ne hge_1_1 ha_1_1
          have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 71) hge_1_1_n
          exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_599_601 hp4) (by norm_num)
      · exact c47 k h3d (g_577_587 hp4) (by norm_num)
      · exact cm4k k (lo_367_5 hx h3d) (g_557_563 hp4) (by norm_num)
      · exact c43 k h3d (g_547_557 hp4) (by norm_num)
      · exact cm4k k (lo_379_5 hx h3d) (g_523_541 hp4) (by norm_num)
      · exact c41 k h3d (g_523_541 hp4) (by norm_num)
      · exact c47 k h3d (g_509_521 hp4) (by norm_num)
      · exact c43 k h3d (g_503_509 hp4) (by norm_num)
      · exact cm4k k (lo_401_6 hx h3d) (g_491_499 hp4) (by norm_num)
      · exact c43 k h3d (g_479_487 hp4) (by norm_num)
      · exact c41 k h3d (g_467_479 hp4) (by norm_num)
      · exact cm4k k (lo_421_5 hx h3d) (g_467_479 hp4) (by norm_num)
      · exact cm4k k (lo_431_5 hx h3d) (g_457_461 hp4) (by norm_num)
      · exact c43 k h3d (g_449_457 hp4) (by norm_num)
      ·
        have hl3 := ls2m3 hx (by norm_num) h3d (by norm_num)
        have hge_1_1 := g1 hx h2d (by norm_num)
        by_cases ha_1_1 : m.factorization 71 = 1
        ·
          exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_443_449 hp4) (by norm_num)
        · have hge_1_1_n : 2 ≤ m.factorization 71 := ge_of_le_ne hge_1_1 ha_1_1
          have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 71) hge_1_1_n
          exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_449_457 hp4) (by norm_num)

private lemma e_53_73 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 73 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 53 ∣ m) (h2d : 73 ∣ m) (h3d : p3 ∣ m)
    (hl1 : L m 53 (53^4+53^3+53^2+53+1) (53^4)) (hl2 : L m 73 (73^4+73^3+73^2+73+1) (73^4))
    (hpf : m.primeFactors = {53, 73, p3, p4}) : False := by
  by_cases h3_cut : 409 ≤ p3
  · have h4_cut : 419 ≤ p4 := (g_409_419 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have k := K2.mk hx hp4 h34 hpf hl1 hl2
    by_cases hc_58_229 : p3 ≤ 229
    ·
      have hlist := psl_75_229 (odd_ge_of_gt h23 (by decide) hp3_o) hc_58_229 hp3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
      rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
      · exact c3k k (lo_83_2 hx h3d) (by norm_num)
      · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
      · exact c3k k (lo_97_8 hx h3d) (by norm_num)
      · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
      · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
      · exact c3k k (lo_107_6 hx h3d) (by norm_num)
      · exact c3k k (lo_109_5 hx h3d) (by norm_num)
      · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
      · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
      · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
      · exact c3k k (lo_137_3 hx h3d) (by norm_num)
      · exact c3k k (lo_139_6 hx h3d) (by norm_num)
      · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
      · exact c3k k (lo_151_3 hx h3d) (by norm_num)
      · exact c3k k (lo_157_3 hx h3d) (by norm_num)
      · exact c3k k (lo_163_3 hx h3d) (by norm_num)
      · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
      · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
      · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
      · exact c3k k (lo_181_5 hx h3d) (by norm_num)
      · exact c3k k (lo_191_5 hx h3d) (by norm_num)
      · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
      · exact c3k k (lo_197_2 hx h3d) (by norm_num)
      · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
      · exact cm4k k (lo_211_5 hx h3d) (g_6737_6761 hp4) (by norm_num)
      · exact cm4k k (lo_223_8 hx h3d) (g_2473_2477 hp4) (by norm_num)
      · exact c41 k h3d (g_2063_2069 hp4) (by norm_num)
      · exact c43 k h3d (g_1913_1931 hp4) (by norm_num)
    · have hc_58_229_r : 233 ≤ p3 := (g_229_233 hp3).resolve_left hc_58_229
      have hlist := psl_233_401 hc_58_229_r ((g_401_409 hp3).resolve_right h3_cut) hp3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
      rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cm4k k (lo_233_5 hx h3d) (g_1669_1693 hp4) (by norm_num)
      · exact cm4k k (lo_239_2 hx h3d) (g_1409_1423 hp4) (by norm_num)
      · exact cm4k k (lo_241_3 hx h3d) (g_1327_1361 hp4) (by norm_num)
      · exact cm4k k (lo_251_3 hx h3d) (g_1103_1109 hp4) (by norm_num)
      · exact c41 k h3d (g_997_1009 hp4) (by norm_num)
      · exact c47 k h3d (g_911_919 hp4) (by norm_num)
      · exact cm4k k (lo_269_2 hx h3d) (g_839_853 hp4) (by norm_num)
      · exact cm4k k (lo_271_3 hx h3d) (g_829_839 hp4) (by norm_num)
      · exact c43 k h3d (g_773_787 hp4) (by norm_num)
      · exact c41 k h3d (g_743_751 hp4) (by norm_num)
      · exact cm4k k (lo_283_3 hx h3d) (g_733_739 hp4) (by norm_num)
      · exact c41 k h3d (g_673_677 hp4) (by norm_num)
      · exact c43 k h3d (g_607_613 hp4) (by norm_num)
      · exact cm4k k (lo_311_5 hx h3d) (g_593_599 hp4) (by norm_num)
      · exact c43 k h3d (g_587_593 hp4) (by norm_num)
      · exact c47 k h3d (g_571_577 hp4) (by norm_num)
      · exact cm4k k (lo_331_3 hx h3d) (g_523_541 hp4) (by norm_num)
      · exact c43 k h3d (g_509_521 hp4) (by norm_num)
      · exact c47 k h3d (g_491_499 hp4) (by norm_num)
      · exact cm4k k (lo_349_3 hx h3d) (g_491_499 hp4) (by norm_num)
      · exact cm4k k (lo_353_2 hx h3d) (g_479_487 hp4) (by norm_num)
      · exact c47 k h3d (g_467_479 hp4) (by norm_num)
      · exact cm4k k (lo_367_5 hx h3d) (g_461_463 hp4) (by norm_num)
      · exact c43 k h3d (g_449_457 hp4) (by norm_num)
      · exact cm4k k (lo_379_5 hx h3d) (g_443_449 hp4) (by norm_num)
      · exact c41 k h3d (g_433_439 hp4) (by norm_num)
      · exact c47 k h3d (g_421_431 hp4) (by norm_num)
      · exact c43 k h3d (g_421_431 hp4) (by norm_num)
      · exact cm4k k (lo_401_6 hx h3d) (g_409_419 hp4) (by norm_num)

private lemma e_53_79 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 79 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 53 ∣ m) (h2d : 79 ∣ m) (h3d : p3 ∣ m)
    (hl1 : L m 53 (53^4+53^3+53^2+53+1) (53^4)) (hl2 : L m 79 (79^4+79^3+79^2+79+1) (79^4))
    (hpf : m.primeFactors = {53, 79, p3, p4}) : False := by
  by_cases h3_cut : 337 ≤ p3
  · have h4_cut : 347 ≤ p4 := (g_337_347 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have k := K2.mk hx hp4 h34 hpf hl1 hl2
    have hlist := psl_81_331 (odd_ge_of_gt h23 (by decide) hp3_o) ((g_331_337 hp3).resolve_right h3_cut) hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c3k k (lo_83_2 hx h3d) (by norm_num)
    · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
    · exact c3k k (lo_97_8 hx h3d) (by norm_num)
    · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
    · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
    · exact c3k k (lo_107_6 hx h3d) (by norm_num)
    · exact c3k k (lo_109_5 hx h3d) (by norm_num)
    · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
    · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
    · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
    · exact c3k k (lo_137_3 hx h3d) (by norm_num)
    · exact c3k k (lo_139_6 hx h3d) (by norm_num)
    · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
    · exact c3k k (lo_151_3 hx h3d) (by norm_num)
    · exact c3k k (lo_157_3 hx h3d) (by norm_num)
    · exact c3k k (lo_163_3 hx h3d) (by norm_num)
    · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
    · exact c41 k h3d (g_6397_6421 hp4) (by norm_num)
    · exact c47 k h3d (g_2843_2851 hp4) (by norm_num)
    · exact cm4k k (lo_181_5 hx h3d) (g_2417_2423 hp4) (by norm_num)
    · exact cm4k k (lo_191_5 hx h3d) (g_1409_1423 hp4) (by norm_num)
    · exact c43 k h3d (g_1319_1321 hp4) (by norm_num)
    · exact cm4k k (lo_197_2 hx h3d) (g_1153_1163 hp4) (by norm_num)
    · exact c43 k h3d (g_1093_1097 hp4) (by norm_num)
    · exact cm4k k (lo_211_5 hx h3d) (g_829_839 hp4) (by norm_num)
    · exact cm4k k (lo_223_8 hx h3d) (g_683_691 hp4) (by norm_num)
    · exact c41 k h3d (g_647_653 hp4) (by norm_num)
    · exact c43 k h3d (g_631_641 hp4) (by norm_num)
    · exact cm4k k (lo_233_5 hx h3d) (g_601_607 hp4) (by norm_num)
    · exact cm4k k (lo_239_2 hx h3d) (g_563_569 hp4) (by norm_num)
    · exact cm4k k (lo_241_3 hx h3d) (g_557_563 hp4) (by norm_num)
    · exact cm4k k (lo_251_3 hx h3d) (g_509_521 hp4) (by norm_num)
    · exact c41 k h3d (g_487_491 hp4) (by norm_num)
    · exact c47 k h3d (g_467_479 hp4) (by norm_num)
    · exact cm4k k (lo_269_2 hx h3d) (g_449_457 hp4) (by norm_num)
    · exact cm4k k (lo_271_3 hx h3d) (g_443_449 hp4) (by norm_num)
    · exact c43 k h3d (g_421_431 hp4) (by norm_num)
    · exact c41 k h3d (g_419_421 hp4) (by norm_num)
    · exact cm4k k (lo_283_3 hx h3d) (g_409_419 hp4) (by norm_num)
    · exact c41 k h3d (g_389_397 hp4) (by norm_num)
    · exact c43 k h3d (g_367_373 hp4) (by norm_num)
    · exact cm4k k (lo_311_5 hx h3d) (g_359_367 hp4) (by norm_num)
    · exact c43 k h3d (g_359_367 hp4) (by norm_num)
    · exact c47 k h3d (g_353_359 hp4) (by norm_num)
    · exact cm4k k (lo_331_3 hx h3d) (g_337_347 hp4) (by norm_num)

private lemma e_53_83 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 83 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 53 ∣ m) (h2d : 83 ∣ m) (h3d : p3 ∣ m)
    (hl1 : L m 53 (53^4+53^3+53^2+53+1) (53^4)) (hl2 : L m 83 48037081 47458321)
    (hpf : m.primeFactors = {53, 83, p3, p4}) : False := by
  by_cases h3_cut : 307 ≤ p3
  · have h4_cut : 311 ≤ p4 := (g_307_311 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have k := K2.mk hx hp4 h34 hpf hl1 hl2
    have hlist := psl_85_293 (odd_ge_of_gt h23 (by decide) hp3_o) ((g_293_307 hp3).resolve_right h3_cut) hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
    · exact c3k k (lo_97_8 hx h3d) (by norm_num)
    · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
    · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
    · exact c3k k (lo_107_6 hx h3d) (by norm_num)
    · exact c3k k (lo_109_5 hx h3d) (by norm_num)
    · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
    · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
    · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
    · exact c3k k (lo_137_3 hx h3d) (by norm_num)
    · exact c3k k (lo_139_6 hx h3d) (by norm_num)
    · exact c3k k (ls2m7 hx (by norm_num) h3d (by decide)) (by norm_num)
    · exact c3k k (lo_151_3 hx h3d) (by norm_num)
    · exact cm4k k (lo_157_3 hx h3d) (g_5521_5527 hp4) (by norm_num)
    · exact cm4k k (lo_163_3 hx h3d) (g_2399_2411 hp4) (by norm_num)
    · exact c41 k h3d (g_1759_1777 hp4) (by norm_num)
    · exact c41 k h3d (g_1291_1297 hp4) (by norm_num)
    · exact c47 k h3d (g_1033_1039 hp4) (by norm_num)
    · exact cm4k k (lo_181_5 hx h3d) (g_967_971 hp4) (by norm_num)
    · exact cm4k k (lo_191_5 hx h3d) (g_757_761 hp4) (by norm_num)
    · exact c43 k h3d (g_727_733 hp4) (by norm_num)
    · exact cm4k k (lo_197_2 hx h3d) (g_673_677 hp4) (by norm_num)
    · exact c43 k h3d (g_647_653 hp4) (by norm_num)
    · exact cm4k k (lo_211_5 hx h3d) (g_547_557 hp4) (by norm_num)
    · exact cm4k k (lo_223_8 hx h3d) (g_479_487 hp4) (by norm_num)
    · exact c41 k h3d (g_463_467 hp4) (by norm_num)
    · exact c43 k h3d (g_449_457 hp4) (by norm_num)
    · exact cm4k k (lo_233_5 hx h3d) (g_439_443 hp4) (by norm_num)
    · exact cm4k k (lo_239_2 hx h3d) (g_421_431 hp4) (by norm_num)
    · exact cm4k k (lo_241_3 hx h3d) (g_409_419 hp4) (by norm_num)
    · exact cm4k k (lo_251_3 hx h3d) (g_383_389 hp4) (by norm_num)
    · exact c41 k h3d (g_373_379 hp4) (by norm_num)
    · exact c47 k h3d (g_359_367 hp4) (by norm_num)
    · exact cm4k k (lo_269_2 hx h3d) (g_349_353 hp4) (by norm_num)
    · exact cm4k k (lo_271_3 hx h3d) (g_347_349 hp4) (by norm_num)
    · exact c43 k h3d (g_337_347 hp4) (by norm_num)
    · exact c41 k h3d (g_331_337 hp4) (by norm_num)
    · exact cm4k k (lo_283_3 hx h3d) (g_317_331 hp4) (by norm_num)
    · exact c41 k h3d (g_317_331 hp4) (by norm_num)

private lemma e_53_89 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 89 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 53 ∣ m) (h2d : 89 ∣ m) (h3d : p3 ∣ m)
    (hl1 : L m 53 (53^4+53^3+53^2+53+1) (53^4)) (hl2 : L m 89 (89^2+89+1) (89^2))
    (hpf : m.primeFactors = {53, 89, p3, p4}) : False := by
  by_cases h3_cut : 271 ≤ p3
  · have h4_cut : 277 ≤ p4 := (g_271_277 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have k := K2.mk hx hp4 h34 hpf hl1 hl2
    have hlist := psl_91_269 (odd_ge_of_gt h23 (by decide) hp3_o) ((g_269_271 hp3).resolve_right h3_cut) hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c3k k (lo_97_8 hx h3d) (by norm_num)
    · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
    · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
    · exact c3k k (lo_107_6 hx h3d) (by norm_num)
    · exact c3k k (lo_109_5 hx h3d) (by norm_num)
    · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
    · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
    · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
    ·
      have hl3 := lo_137_3 hx h3d
      have hge_1_1 := g1 hx h2d (by norm_num)
      by_cases ha_1_1 : m.factorization 89 = 1
      ·
        exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_14713_14717 hp4) (by norm_num)
      · have hge_1_1_n : 2 ≤ m.factorization 89 := ge_of_le_ne hge_1_1 ha_1_1
        have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 89) hge_1_1_n
        exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_15017_15031 hp4) (by norm_num)
    ·
      have hl3 := lo_139_6 hx h3d
      have hge_1_1 := g1 hx h2d (by norm_num)
      by_cases ha_1_1 : m.factorization 89 = 1
      ·
        exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_5749_5779 hp4) (by norm_num)
      · have hge_1_1_n : 2 ≤ m.factorization 89 := ge_of_le_ne hge_1_1 ha_1_1
        have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 89) hge_1_1_n
        exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_5801_5807 hp4) (by norm_num)
    · exact c47 k h3d (g_1511_1523 hp4) (by norm_num)
    · exact cm4k k (lo_151_3 hx h3d) (g_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lo_157_3 hx h3d
      have hge_1_1 := g1 hx h2d (by norm_num)
      by_cases ha_1_1 : m.factorization 89 = 1
      ·
        exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_991_997 hp4) (by norm_num)
      · have hge_1_1_n : 2 ≤ m.factorization 89 := ge_of_le_ne hge_1_1 ha_1_1
        have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 89) hge_1_1_n
        exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_997_1009 hp4) (by norm_num)
    · exact cm4k k (lo_163_3 hx h3d) (g_797_809 hp4) (by norm_num)
    · exact c41 k h3d (g_719_727 hp4) (by norm_num)
    · exact c41 k h3d (g_619_631 hp4) (by norm_num)
    · exact c47 k h3d (g_557_563 hp4) (by norm_num)
    · exact cm4k k (lo_181_5 hx h3d) (g_523_541 hp4) (by norm_num)
    ·
      have hl3 := lo_191_5 hx h3d
      have hge_1_1 := g1 hx h2d (by norm_num)
      by_cases ha_1_1 : m.factorization 89 = 1
      ·
        exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_463_467 hp4) (by norm_num)
      · have hge_1_1_n : 2 ≤ m.factorization 89 := ge_of_le_ne hge_1_1 ha_1_1
        have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 89) hge_1_1_n
        exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_467_479 hp4) (by norm_num)
    · exact c43 k h3d (g_449_457 hp4) (by norm_num)
    · exact cm4k k (lo_197_2 hx h3d) (g_433_439 hp4) (by norm_num)
    · exact c43 k h3d (g_421_431 hp4) (by norm_num)
    ·
      have hl3 := lo_211_5 hx h3d
      have hge_1_1 := g1 hx h2d (by norm_num)
      by_cases ha_1_1 : m.factorization 89 = 1
      ·
        exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_373_379 hp4) (by norm_num)
      · have hge_1_1_n : 2 ≤ m.factorization 89 := ge_of_le_ne hge_1_1 ha_1_1
        have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 89) hge_1_1_n
        exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_379_383 hp4) (by norm_num)
    · exact cm4k k (lo_223_8 hx h3d) (g_337_347 hp4) (by norm_num)
    · exact c41 k h3d (g_331_337 hp4) (by norm_num)
    · exact c43 k h3d (g_331_337 hp4) (by norm_num)
    · exact cm4k k (lo_233_5 hx h3d) (g_317_331 hp4) (by norm_num)
    ·
      have hl3 := lo_239_2 hx h3d
      have hge_1_1 := g1 hx h2d (by norm_num)
      by_cases ha_1_1 : m.factorization 89 = 1
      ·
        exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_311_313 hp4) (by norm_num)
      · have hge_1_1_n : 2 ≤ m.factorization 89 := ge_of_le_ne hge_1_1 ha_1_1
        have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 89) hge_1_1_n
        exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_313_317 hp4) (by norm_num)
    · exact cm4k k (lo_241_3 hx h3d) (g_307_311 hp4) (by norm_num)
    · exact cm4k k (lo_251_3 hx h3d) (g_293_307 hp4) (by norm_num)
    · exact c41 k h3d (g_283_293 hp4) (by norm_num)
    · exact c47 k h3d (g_277_281 hp4) (by norm_num)
    · exact cm4k k (lo_269_2 hx h3d) (g_271_277 hp4) (by norm_num)

private lemma e_53_97 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 97 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 53 ∣ m) (h2d : 97 ∣ m) (h3d : p3 ∣ m)
    (hl1 : L m 53 (53^4+53^3+53^2+53+1) (53^4)) (hl2 : L m 97 62065212901958868055012327674641 61425365346268570446197767595521)
    (hpf : m.primeFactors = {53, 97, p3, p4}) : False := by
  by_cases h3_cut : 241 ≤ p3
  · have h4_cut : 251 ≤ p4 := (g_241_251 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have k := K2.mk hx hp4 h34 hpf hl1 hl2
    have hlist := psl_99_239 (odd_ge_of_gt h23 (by decide) hp3_o) ((g_239_241 hp3).resolve_right h3_cut) hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
    · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
    · exact c3k k (lo_107_6 hx h3d) (by norm_num)
    · exact c3k k (lo_109_5 hx h3d) (by norm_num)
    · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
    · exact c43 k h3d (g_2357_2371 hp4) (by norm_num)
    · exact c41 k h3d (g_1499_1511 hp4) (by norm_num)
    · exact cm4k k (lo_137_3 hx h3d) (g_997_1009 hp4) (by norm_num)
    · exact cm4k k (lo_139_6 hx h3d) (g_887_907 hp4) (by norm_num)
    · exact c47 k h3d (g_619_631 hp4) (by norm_num)
    · exact cm4k k (lo_151_3 hx h3d) (g_593_599 hp4) (by norm_num)
    · exact cm4k k (lo_157_3 hx h3d) (g_509_521 hp4) (by norm_num)
    · exact cm4k k (lo_163_3 hx h3d) (g_457_461 hp4) (by norm_num)
    · exact c41 k h3d (g_421_431 hp4) (by norm_num)
    · exact c41 k h3d (g_389_397 hp4) (by norm_num)
    · exact c47 k h3d (g_367_373 hp4) (by norm_num)
    · exact cm4k k (lo_181_5 hx h3d) (g_359_367 hp4) (by norm_num)
    · exact cm4k k (lo_191_5 hx h3d) (g_317_331 hp4) (by norm_num)
    · exact c43 k h3d (g_317_331 hp4) (by norm_num)
    · exact cm4k k (lo_197_2 hx h3d) (g_307_311 hp4) (by norm_num)
    · exact c43 k h3d (g_293_307 hp4) (by norm_num)
    · exact cm4k k (lo_211_5 hx h3d) (g_277_281 hp4) (by norm_num)
    · exact cm4k k (lo_223_8 hx h3d) (g_257_263 hp4) (by norm_num)
    · exact c41 k h3d (g_251_257 hp4) (by norm_num)
    · exact c43 k h3d (g_251_257 hp4) (by norm_num)
    · exact cm4k k (lo_233_5 hx h3d) (g_241_251 hp4) (by norm_num)
    · exact cm4k k (lo_239_2 hx h3d) (g_241_251 hp4) (by norm_num)

private lemma e_53_101 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 101 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 53 ∣ m) (h2d : 101 ∣ m) (h3d : p3 ∣ m)
    (hl1 : L m 53 (53^4+53^3+53^2+53+1) (53^4)) (hl2 : L m 101 (101^2+101+1) (101^2))
    (hpf : m.primeFactors = {53, 101, p3, p4}) : False := by
  by_cases h3_cut : 229 ≤ p3
  · have h4_cut : 233 ≤ p4 := (g_229_233 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have k := K2.mk hx hp4 h34 hpf hl1 hl2
    have hlist := psl_103_227 (odd_ge_of_gt h23 (by decide) hp3_o) ((g_227_229 hp3).resolve_right h3_cut) hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c3k k (ls2m3 hx (by norm_num) h3d (by norm_num)) (by norm_num)
    · exact c3k k (lo_107_6 hx h3d) (by norm_num)
    · exact c3k k (lo_109_5 hx h3d) (by norm_num)
    · exact c3k k (lb1 hx (by norm_num) h3d) (by norm_num)
    · exact c43 k h3d (g_1193_1201 hp4) (by norm_num)
    · exact c41 k h3d (g_919_929 hp4) (by norm_num)
    · exact cm4k k (lo_137_3 hx h3d) (g_701_709 hp4) (by norm_num)
    · exact cm4k k (lo_139_6 hx h3d) (g_653_659 hp4) (by norm_num)
    · exact c47 k h3d (g_491_499 hp4) (by norm_num)
    · exact cm4k k (lo_151_3 hx h3d) (g_467_479 hp4) (by norm_num)
    · exact cm4k k (lo_157_3 hx h3d) (g_421_431 hp4) (by norm_num)
    · exact cm4k k (lo_163_3 hx h3d) (g_383_389 hp4) (by norm_num)
    · exact c41 k h3d (g_359_367 hp4) (by norm_num)
    · exact c41 k h3d (g_337_347 hp4) (by norm_num)
    · exact c47 k h3d (g_317_331 hp4) (by norm_num)
    · exact cm4k k (lo_181_5 hx h3d) (g_311_313 hp4) (by norm_num)
    · exact cm4k k (lo_191_5 hx h3d) (g_283_293 hp4) (by norm_num)
    · exact c43 k h3d (g_281_283 hp4) (by norm_num)
    · exact cm4k k (lo_197_2 hx h3d) (g_271_277 hp4) (by norm_num)
    · exact c43 k h3d (g_269_271 hp4) (by norm_num)
    ·
      have hl3 := lo_211_5 hx h3d
      have hge_1_1 := g1 hx h2d (by norm_num)
      by_cases ha_1_1 : m.factorization 101 = 1
      ·
        exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (up_eq_1 (by norm_num) ha_1_1) (ud hx (by norm_num) h3d) (g_241_251 hp4) (by norm_num)
      · have hge_1_1_n : 2 ≤ m.factorization 101 := ge_of_le_ne hge_1_1 ha_1_1
        have hlb_1_1 := lo_of_ge_2 (by norm_num : Nat.Prime 101) hge_1_1_n
        exact cm4uk k k.hl1 hlb_1_1 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_251_257 hp4) (by norm_num)
    · exact cm4k k (lo_223_8 hx h3d) (g_233_239 hp4) (by norm_num)
    · exact c41 k h3d (g_229_233 hp4) (by norm_num)

private lemma e_53_103 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 103 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 53 ∣ m) (h2d : 103 ∣ m) (h3d : p3 ∣ m)
    (hl1 : L m 53 (53^4+53^3+53^2+53+1) (53^4)) (hl2 : L m 103 (103^4+103^3+103^2+103+1) (103^4))
    (hpf : m.primeFactors = {53, 103, p3, p4}) : False := by
  by_cases h3_cut : 223 ≤ p3
  · have h4_cut : 227 ≤ p4 := (g_223_227 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have k := K2.mk hx hp4 h34 hpf hl1 hl2
    have hlist := psl_105_211 (odd_ge_of_gt h23 (by decide) hp3_o) ((g_211_223 hp3).resolve_right h3_cut) hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c3k k (lo_107_6 hx h3d) (by norm_num)
    · exact c3k k (lo_109_5 hx h3d) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      have hge_1_2 := g1 hx h3d (by norm_num)
      by_cases ha_1_2 : m.factorization 113 = 1
      ·
        have hge_3_0 := g7 hx h1d (by norm_num) (by decide)
        by_cases ha_3_0 : m.factorization 53 = 2
        ·
          exact cm4uk k k.hl1 k.hl2 hl3 (up_eq_2 (by norm_num) ha_3_0) (ud hx (by norm_num) h2d) (up_eq_1 (by norm_num) ha_1_2) (g_20959_20963 hp4) (by norm_num)
        · have hge_3_0_n : 3 ≤ m.factorization 53 := ge_of_le_ne hge_3_0 ha_3_0
          have hlb_3_0 := lo_of_ge_3 (by norm_num : Nat.Prime 53) hge_3_0_n
          exact cm4uk k hlb_3_0 k.hl2 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (up_eq_1 (by norm_num) ha_1_2) (g_20963_20981 hp4) (by norm_num)
      · have hge_1_2_n : 2 ≤ m.factorization 113 := ge_of_le_ne hge_1_2 ha_1_2
        have hlb_1_2 := lo_of_ge_2 (by norm_num : Nat.Prime 113) hge_1_2_n
        exact cm4uk k k.hl1 k.hl2 hlb_1_2 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_21269_21277 hp4) (by norm_num)
    · exact c43 k h3d (g_967_971 hp4) (by norm_num)
    · exact c41 k h3d (g_773_787 hp4) (by norm_num)
    · exact cm4k k (lo_137_3 hx h3d) (g_619_631 hp4) (by norm_num)
    · exact cm4k k (lo_139_6 hx h3d) (g_577_587 hp4) (by norm_num)
    · exact c47 k h3d (g_449_457 hp4) (by norm_num)
    · exact cm4k k (lo_151_3 hx h3d) (g_433_439 hp4) (by norm_num)
    · exact cm4k k (lo_157_3 hx h3d) (g_389_397 hp4) (by norm_num)
    · exact cm4k k (lo_163_3 hx h3d) (g_359_367 hp4) (by norm_num)
    · exact c41 k h3d (g_337_347 hp4) (by norm_num)
    · exact c41 k h3d (g_317_331 hp4) (by norm_num)
    · exact c47 k h3d (g_293_307 hp4) (by norm_num)
    · exact cm4k k (lo_181_5 hx h3d) (g_293_307 hp4) (by norm_num)
    · exact cm4k k (lo_191_5 hx h3d) (g_271_277 hp4) (by norm_num)
    · exact c43 k h3d (g_263_269 hp4) (by norm_num)
    · exact cm4k k (lo_197_2 hx h3d) (g_257_263 hp4) (by norm_num)
    · exact c43 k h3d (g_257_263 hp4) (by norm_num)
    · exact cm4k k (lo_211_5 hx h3d) (g_239_241 hp4) (by norm_num)

private lemma e_53_107 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 107 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 53 ∣ m) (h2d : 107 ∣ m) (h3d : p3 ∣ m)
    (hl1 : L m 53 (53^4+53^3+53^2+53+1) (53^4)) (hl2 : L m 107 2273438679422717897508601 2252191588960823337718801)
    (hpf : m.primeFactors = {53, 107, p3, p4}) : False := by
  by_cases h3_cut : 211 ≤ p3
  · have h4_cut : 223 ≤ p4 := (g_211_223 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have k := K2.mk hx hp4 h34 hpf hl1 hl2
    have hlist := psl_109_199 (odd_ge_of_gt h23 (by decide) hp3_o) ((g_199_211 hp3).resolve_right h3_cut) hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm4k k (lo_109_5 hx h3d) (g_11657_11677 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      have hge_1_2 := g1 hx h3d (by norm_num)
      by_cases ha_1_2 : m.factorization 113 = 1
      ·
        exact cm4uk k k.hl1 k.hl2 hl3 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (up_eq_1 (by norm_num) ha_1_2) (g_2411_2417 hp4) (by norm_num)
      · have hge_1_2_n : 2 ≤ m.factorization 113 := ge_of_le_ne hge_1_2 ha_1_2
        have hlb_1_2 := lo_of_ge_2 (by norm_num : Nat.Prime 113) hge_1_2_n
        exact cm4uk k k.hl1 k.hl2 hlb_1_2 (ud hx (by norm_num) h1d) (ud hx (by norm_num) h2d) (ud hx (by norm_num) h3d) (g_2417_2423 hp4) (by norm_num)
    · exact c43 k h3d (g_709_719 hp4) (by norm_num)
    · exact c41 k h3d (g_607_613 hp4) (by norm_num)
    · exact cm4k k (lo_137_3 hx h3d) (g_503_509 hp4) (by norm_num)
    · exact cm4k k (lo_139_6 hx h3d) (g_479_487 hp4) (by norm_num)
    · exact c47 k h3d (g_389_397 hp4) (by norm_num)
    · exact cm4k k (lo_151_3 hx h3d) (g_373_379 hp4) (by norm_num)
    · exact cm4k k (lo_157_3 hx h3d) (g_337_347 hp4) (by norm_num)
    · exact cm4k k (lo_163_3 hx h3d) (g_317_331 hp4) (by norm_num)
    · exact c41 k h3d (g_293_307 hp4) (by norm_num)
    · exact c41 k h3d (g_283_293 hp4) (by norm_num)
    · exact c47 k h3d (g_269_271 hp4) (by norm_num)
    · exact cm4k k (lo_181_5 hx h3d) (g_263_269 hp4) (by norm_num)
    · exact cm4k k (lo_191_5 hx h3d) (g_241_251 hp4) (by norm_num)
    · exact c43 k h3d (g_241_251 hp4) (by norm_num)
    · exact cm4k k (lo_197_2 hx h3d) (g_233_239 hp4) (by norm_num)
    · exact c43 k h3d (g_233_239 hp4) (by norm_num)

private lemma e_53_109 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 109 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 53 ∣ m) (h2d : 109 ∣ m) (h3d : p3 ∣ m)
    (hl1 : L m 53 (53^4+53^3+53^2+53+1) (53^4)) (hl2 : L m 109 238928370861611831951 236736367459211723401)
    (hpf : m.primeFactors = {53, 109, p3, p4}) : False := by
  by_cases h3_cut : 211 ≤ p3
  · have h4_cut : 223 ≤ p4 := (g_211_223 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have k := K2.mk hx hp4 h34 hpf hl1 hl2
    have hlist := psl_111_199 (odd_ge_of_gt h23 (by decide) hp3_o) ((g_199_211 hp3).resolve_right h3_cut) hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c41 k h3d (g_1699_1709 hp4) (by norm_num)
    · exact c43 k h3d (g_631_641 hp4) (by norm_num)
    · exact c41 k h3d (g_547_557 hp4) (by norm_num)
    · exact cm4k k (lo_137_3 hx h3d) (g_463_467 hp4) (by norm_num)
    · exact cm4k k (lo_139_6 hx h3d) (g_443_449 hp4) (by norm_num)
    · exact c47 k h3d (g_359_367 hp4) (by norm_num)
    · exact cm4k k (lo_151_3 hx h3d) (g_353_359 hp4) (by norm_num)
    · exact cm4k k (lo_157_3 hx h3d) (g_317_331 hp4) (by norm_num)
    · exact cm4k k (lo_163_3 hx h3d) (g_293_307 hp4) (by norm_num)
    · exact c41 k h3d (g_283_293 hp4) (by norm_num)
    · exact c41 k h3d (g_271_277 hp4) (by norm_num)
    · exact c47 k h3d (g_257_263 hp4) (by norm_num)
    · exact cm4k k (lo_181_5 hx h3d) (g_251_257 hp4) (by norm_num)
    · exact cm4k k (lo_191_5 hx h3d) (g_233_239 hp4) (by norm_num)
    · exact c43 k h3d (g_233_239 hp4) (by norm_num)
    · exact cm4k k (lo_197_2 hx h3d) (g_227_229 hp4) (by norm_num)
    · exact c43 k h3d (g_223_227 hp4) (by norm_num)

private lemma e_53_113 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 113 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 53 ∣ m) (h2d : 113 ∣ m) (h3d : p3 ∣ m)
    (hl1 : L m 53 (53^4+53^3+53^2+53+1) (53^4)) (hl2 : L m 113 (113^2+113+1) (113^2))
    (hpf : m.primeFactors = {53, 113, p3, p4}) : False := by
  by_cases h3_cut : 199 ≤ p3
  · have h4_cut : 211 ≤ p4 := (g_199_211 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have k := K2.mk hx hp4 h34 hpf hl1 hl2
    have hlist := psl_115_197 (odd_ge_of_gt h23 (by decide) hp3_o) ((g_197_199 hp3).resolve_right h3_cut) hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c43 k h3d (g_523_541 hp4) (by norm_num)
    · exact c41 k h3d (g_467_479 hp4) (by norm_num)
    · exact cm4k k (lo_137_3 hx h3d) (g_401_409 hp4) (by norm_num)
    · exact cm4k k (lo_139_6 hx h3d) (g_383_389 hp4) (by norm_num)
    · exact c47 k h3d (g_317_331 hp4) (by norm_num)
    · exact cm4k k (lo_151_3 hx h3d) (g_317_331 hp4) (by norm_num)
    · exact cm4k k (lo_157_3 hx h3d) (g_293_307 hp4) (by norm_num)
    · exact cm4k k (lo_163_3 hx h3d) (g_271_277 hp4) (by norm_num)
    · exact c41 k h3d (g_263_269 hp4) (by norm_num)
    · exact c41 k h3d (g_241_251 hp4) (by norm_num)
    · exact c47 k h3d (g_233_239 hp4) (by norm_num)
    · exact cm4k k (lo_181_5 hx h3d) (g_233_239 hp4) (by norm_num)
    · exact cm4k k (lo_191_5 hx h3d) (g_211_223 hp4) (by norm_num)
    · exact c43 k h3d (g_211_223 hp4) (by norm_num)
    · exact cm4k k (lo_197_2 hx h3d) (g_211_223 hp4) (by norm_num)

private lemma e_53_127 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 127 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 53 ∣ m) (h2d : 127 ∣ m) (h3d : p3 ∣ m)
    (hl1 : L m 53 (53^4+53^3+53^2+53+1) (53^4)) (hl2 : L m 127 (127^4+127^3+127^2+127+1) (127^4))
    (hpf : m.primeFactors = {53, 127, p3, p4}) : False := by
  by_cases h3_cut : 191 ≤ p3
  · have h4_cut : 193 ≤ p4 := (g_191_193 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have k := K2.mk hx hp4 h34 hpf hl1 hl2
    have hlist := psl_129_181 (odd_ge_of_gt h23 (by decide) hp3_o) ((g_181_191 hp3).resolve_right h3_cut) hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c41 k h3d (g_317_331 hp4) (by norm_num)
    · exact cm4k k (lo_137_3 hx h3d) (g_283_293 hp4) (by norm_num)
    · exact cm4k k (lo_139_6 hx h3d) (g_277_281 hp4) (by norm_num)
    · exact c47 k h3d (g_241_251 hp4) (by norm_num)
    · exact cm4k k (lo_151_3 hx h3d) (g_241_251 hp4) (by norm_num)
    · exact cm4k k (lo_157_3 hx h3d) (g_227_229 hp4) (by norm_num)
    · exact cm4k k (lo_163_3 hx h3d) (g_211_223 hp4) (by norm_num)
    · exact c41 k h3d (g_199_211 hp4) (by norm_num)
    · exact c41 k h3d (g_199_211 hp4) (by norm_num)
    · exact c47 k h3d (g_193_197 hp4) (by norm_num)
    · exact cm4k k (lo_181_5 hx h3d) (g_191_193 hp4) (by norm_num)

private lemma e_53_131 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 131 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 53 ∣ m) (h2d : 131 ∣ m) (h3d : p3 ∣ m)
    (hl1 : L m 53 (53^4+53^3+53^2+53+1) (53^4)) (hl2 : L m 131 (131^2+131+1) (131^2))
    (hpf : m.primeFactors = {53, 131, p3, p4}) : False := by
  by_cases h3_cut : 181 ≤ p3
  · have h4_cut : 191 ≤ p4 := (g_181_191 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have k := K2.mk hx hp4 h34 hpf hl1 hl2
    have hlist := psl_133_179 (odd_ge_of_gt h23 (by decide) hp3_o) ((g_179_181 hp3).resolve_right h3_cut) hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm4k k (lo_137_3 hx h3d) (g_269_271 hp4) (by norm_num)
    · exact cm4k k (lo_139_6 hx h3d) (g_263_269 hp4) (by norm_num)
    · exact c47 k h3d (g_233_239 hp4) (by norm_num)
    · exact cm4k k (lo_151_3 hx h3d) (g_227_229 hp4) (by norm_num)
    · exact cm4k k (lo_157_3 hx h3d) (g_211_223 hp4) (by norm_num)
    · exact cm4k k (lo_163_3 hx h3d) (g_199_211 hp4) (by norm_num)
    · exact c41 k h3d (g_199_211 hp4) (by norm_num)
    · exact c41 k h3d (g_191_193 hp4) (by norm_num)
    · exact c47 k h3d (g_181_191 hp4) (by norm_num)

private lemma e_53_137 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 137 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 53 ∣ m) (h2d : 137 ∣ m) (h3d : p3 ∣ m)
    (hl1 : L m 53 (53^4+53^3+53^2+53+1) (53^4)) (hl2 : L m 137 6660472840687 6611856250609)
    (hpf : m.primeFactors = {53, 137, p3, p4}) : False := by
  by_cases h3_cut : 179 ≤ p3
  · have h4_cut : 181 ≤ p4 := (g_179_181 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have k := K2.mk hx hp4 h34 hpf hl1 hl2
    have hlist := psl_139_173 (odd_ge_of_gt h23 (by decide) hp3_o) ((g_173_179 hp3).resolve_right h3_cut) hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm4k k (lo_139_6 hx h3d) (g_241_251 hp4) (by norm_num)
    · exact c47 k h3d (g_211_223 hp4) (by norm_num)
    · exact cm4k k (lo_151_3 hx h3d) (g_211_223 hp4) (by norm_num)
    · exact cm4k k (lo_157_3 hx h3d) (g_199_211 hp4) (by norm_num)
    · exact cm4k k (lo_163_3 hx h3d) (g_191_193 hp4) (by norm_num)
    · exact c41 k h3d (g_181_191 hp4) (by norm_num)
    · exact c41 k h3d (g_179_181 hp4) (by norm_num)

private lemma e_53_139 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 139 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 53 ∣ m) (h2d : 139 ∣ m) (h3d : p3 ∣ m)
    (hl1 : L m 53 (53^4+53^3+53^2+53+1) (53^4)) (hl2 : L m 139 52397831856399875954504761 52020869037289085480011921)
    (hpf : m.primeFactors = {53, 139, p3, p4}) : False := by
  by_cases h3_cut : 173 ≤ p3
  · have h4_cut : 179 ≤ p4 := (g_173_179 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have k := K2.mk hx hp4 h34 hpf hl1 hl2
    have hlist := psl_141_167 (odd_ge_of_gt h23 (by decide) hp3_o) ((g_167_173 hp3).resolve_right h3_cut) hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl
    · exact c47 k h3d (g_211_223 hp4) (by norm_num)
    · exact cm4k k (lo_151_3 hx h3d) (g_199_211 hp4) (by norm_num)
    · exact cm4k k (lo_157_3 hx h3d) (g_197_199 hp4) (by norm_num)
    · exact cm4k k (lo_163_3 hx h3d) (g_181_191 hp4) (by norm_num)
    · exact c41 k h3d (g_181_191 hp4) (by norm_num)

private lemma e_53_149 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 149 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 53 ∣ m) (h2d : 149 ∣ m) (h3d : p3 ∣ m)
    (hl1 : L m 53 (53^4+53^3+53^2+53+1) (53^4)) (hl2 : L m 149 (149^4+149^3+149^2+149+1) (149^4))
    (hpf : m.primeFactors = {53, 149, p3, p4}) : False := by
  by_cases h3_cut : 167 ≤ p3
  · have h4_cut : 173 ≤ p4 := (g_167_173 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have k := K2.mk hx hp4 h34 hpf hl1 hl2
    have hlist := psl_151_163 (odd_ge_of_gt h23 (by decide) hp3_o) ((g_163_167 hp3).resolve_right h3_cut) hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    · exact cm4k k (lo_151_3 hx h3d) (g_181_191 hp4) (by norm_num)
    · exact cm4k k (lo_157_3 hx h3d) (g_179_181 hp4) (by norm_num)
    · exact cm4k k (lo_163_3 hx h3d) (g_167_173 hp4) (by norm_num)

private lemma e_53_151 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 151 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 53 ∣ m) (h2d : 151 ∣ m) (h3d : p3 ∣ m)
    (hl1 : L m 53 (53^4+53^3+53^2+53+1) (53^4)) (hl2 : L m 151 11932937665657 11853911588401)
    (hpf : m.primeFactors = {53, 151, p3, p4}) : False := by
  by_cases h3_cut : 167 ≤ p3
  · have h4_cut : 173 ≤ p4 := (g_167_173 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have k := K2.mk hx hp4 h34 hpf hl1 hl2
    have hlist := psl_153_163 (odd_ge_of_gt h23 (by decide) hp3_o) ((g_163_167 hp3).resolve_right h3_cut) hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    · exact cm4k k (lo_157_3 hx h3d) (g_173_179 hp4) (by norm_num)
    · exact cm4k k (lo_163_3 hx h3d) (g_167_173 hp4) (by norm_num)

private lemma e_53 {m p2 p3 p4 : ℕ} (hx : Ctx m)
    (h12 : 53 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp2_o : p2 % 2 = 1) (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 53 ∣ m) (h2d : p2 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {53, p2, p3, p4}) : False := by
  have hl1 := ls2m7 hx (by norm_num) h1d (by decide)
  by_cases h2_cut : 157 ≤ p2
  · have h3_cut : 163 ≤ p3 := (g_157_163 hp3).resolve_left (not_le_of_gt (lt_of_le_of_lt h2_cut h23))
    have h4_cut : 167 ≤ p4 := (g_163_167 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) hp2 hp3 hp4 h12 h23 h34 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl h2_cut h3_cut h4_cut (by norm_num)
  ·
    have hlist := psl_55_151 (odd_ge_of_gt h12 (by decide) hp2_o) ((g_151_157 hp2).resolve_right h2_cut) hp2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact e_53_59 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hl1 (lb1 hx (by norm_num) h2d) hpf
    · exact e_53_61 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hl1 (lo_61_3 hx h2d) hpf
    · exact e_53_67 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hl1 (ls2m3 hx (by norm_num) h2d (by norm_num)) hpf
    · exact e_53_71 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hl1 (lb1 hx (by norm_num) h2d) hpf
    · exact e_53_73 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hl1 (ls2m3 hx (by norm_num) h2d (by norm_num)) hpf
    · exact e_53_79 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hl1 (ls2m3 hx (by norm_num) h2d (by norm_num)) hpf
    · exact e_53_83 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hl1 (lo_83_2 hx h2d) hpf
    · exact e_53_89 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hl1 (lb1 hx (by norm_num) h2d) hpf
    · exact e_53_97 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hl1 (lo_97_8 hx h2d) hpf
    · exact e_53_101 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hl1 (lb1 hx (by norm_num) h2d) hpf
    · exact e_53_103 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hl1 (ls2m3 hx (by norm_num) h2d (by norm_num)) hpf
    · exact e_53_107 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hl1 (lo_107_6 hx h2d) hpf
    · exact e_53_109 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hl1 (lo_109_5 hx h2d) hpf
    · exact e_53_113 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hl1 (lb1 hx (by norm_num) h2d) hpf
    · exact e_53_127 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hl1 (ls2m3 hx (by norm_num) h2d (by norm_num)) hpf
    · exact e_53_131 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hl1 (lb1 hx (by norm_num) h2d) hpf
    · exact e_53_137 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hl1 (lo_137_3 hx h2d) hpf
    · exact e_53_139 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hl1 (lo_139_6 hx h2d) hpf
    · exact e_53_149 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hl1 (ls2m7 hx (by norm_num) h2d (by decide)) hpf
    · exact e_53_151 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hl1 (lo_151_3 hx h2d) hpf

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro m hodd hc4 hge h1d_p hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨p1, p2, p3, p4, h12, h23, h34, hp1, hp2, hp3, hp4, h1d, h2d, h3d, h4d, hpf, _, _⟩ :=
    omega4_decompose hm0 hc4
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ m → p % 2 = 1 := fun hp hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have hp2_o := hodd_p hp2 h2d; have hp3_o := hodd_p hp3 h3d; have hp4_o := hodd_p hp4 h4d
  have hp1_eq : p1 = 53 := by
    have hlo : 53 ≤ p1 := hge p1 hp1 h1d
    have hmem : 53 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h1d_p, hm0⟩
    rw [hpf] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> linarith only [hlo, h12, h23, h34]
  subst hp1_eq
  have hx : Ctx m := ⟨hm0, hm3, hm7, heq, hs_e, ⟨hs3, hs5, hs7, hs17, hs19, hs29, hs31, hs41, hs43, hs53, hs67⟩⟩
  exact e_53 hx h12 h23 h34 hp2 hp3 hp4 hp2_o hp3_o hp4_o h1d h2d h3d hpf

