import OMAStatements.S_oeis_a295607
import Mathlib

open OMA.S_oeis_a295607

def a295607Witness (t : ℕ) : ℕ × ℕ :=
  if t % 6 = 3 then (9, 6)
  else if t % 4 = 2 then (5, 4)
  else if t % 3 = 1 then (7, 3)
  else if t % 12 = 11 then (13, 12)
  else if t % 8 = 4 then (17, 8)
  else if t % 18 = 14 then (19, 18)
  else if t % 36 = 17 then (37, 36)
  else if t % 9 = 2 then (73, 9)
  else if t % 36 = 5 then (109, 36)
  else if t % 24 = 0 then (241, 24)
  else (433, 72)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma a295607Certificate :
    ∀ r : Fin 72,
      let t := (r : ℕ) + 3
      let q := (a295607Witness t).1
      let p := (a295607Witness t).2
      q ∣ stride ∧ p ∣ stride ∧
      (2^t * 2^72 ≡ 2^t [MOD q]) ∧ (2^t * 2^72 ≡ 2^t [MOD p]) ∧
      (2^t + start ≡ 0 [MOD q]) ∧ (2^p ≡ 1 [MOD q]) ∧
      ¬ (2^((2^t + (start - 1)) % p) ≡ 1 [MOD q]) := by
  decide

lemma a295607Shift (m t j : ℕ) (h : 2^t * 2^72 ≡ 2^t [MOD m]) :
    2^(t + 72*j) ≡ 2^t [MOD m] := by
  induction j with
  | zero => simp [Nat.ModEq.refl]
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, pow_add]
    exact (ih.mul_right _).trans h

lemma a295607Reduce (q p e : ℕ) (h : 2^p ≡ 1 [MOD q]) :
    2^e ≡ 2^(e % p) [MOD q] := by
  calc
    2^e = 2^(e % p + p * (e / p)) := congrArg (fun x : ℕ => 2^x) (Nat.mod_add_div e p).symm
    _ = 2^(e % p) * (2^p)^(e / p) := by rw [pow_add, pow_mul]
    _ ≡ 2^(e % p) [MOD q] := by simpa using (h.pow (e / p)).mul_left (2^(e % p))

lemma a295607Missing (i n : ℕ) (hn : BaseTwoPseudoprime n) :
    offset n ≠ start + stride*i := by
  intro hd
  let k := Nat.log 2 n
  have hpow : 2^k ≤ n := Nat.pow_log_le_self 2 (by have := hn.1; omega)
  have heq : n = 2^k + (start + stride*i) := by
    change n - 2^k = start + stride*i at hd
    omega
  have hk : 3 ≤ k := by
    have hn8 : 2^3 ≤ n := calc
      2^3 ≤ start := by decide
      _ ≤ start + stride*i := Nat.le_add_right _ _
      _ ≤ n := heq ▸ Nat.le_add_left _ _
    exact Nat.le_log_of_pow_le (by decide : 1 < 2) hn8
  let r : Fin 72 := ⟨(k-3) % 72, Nat.mod_lt _ (by decide)⟩
  let t := (r : ℕ) + 3
  let q := (a295607Witness t).1
  let p := (a295607Witness t).2
  obtain ⟨hqs, hps, hqshift, hpshift, hqt, hperiod, hbad⟩ := a295607Certificate r
  have hkt : k = t + 72*((k-3)/72) := by
    have h := Nat.mod_add_div (k-3) 72
    change k = (k-3) % 72 + 3 + 72*((k-3)/72)
    omega
  have hqpow : 2^k ≡ 2^t [MOD q] := by
    rw [hkt]
    exact a295607Shift q t _ hqshift
  have hppow : 2^k ≡ 2^t [MOD p] := by
    rw [hkt]
    exact a295607Shift p t _ hpshift
  have hqzero : stride*i ≡ 0 [MOD q] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hqs i)
  have hpzero : stride*i ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hps i)
  have hqn : q ∣ n := by
    apply Nat.modEq_zero_iff_dvd.mp
    rw [heq, ← Nat.add_assoc]
    simpa using (((hqpow.add (Nat.ModEq.refl start)).trans hqt).add hqzero)
  have he : n - 1 = 2^k + (start - 1) + stride*i := by
    have hs : 1 ≤ start := by decide
    have hpos : 0 < 2^k := pow_pos (by decide) _
    omega
  have hp : (n - 1) % p = (2^t + (start - 1)) % p := by
    change n - 1 ≡ 2^t + (start - 1) [MOD p]
    rw [he]
    simpa using (hppow.add (Nat.ModEq.refl (start - 1))).add hpzero
  have hfermat : 2^(n-1) ≡ 1 [MOD q] := hn.2.2.of_dvd hqn
  have hred := a295607Reduce q p (n-1) hperiod
  rw [hp] at hred
  exact hbad (hred.symm.trans hfermat)

lemma a295607Odd (i : ℕ) : Odd (start + stride*i) := by
  refine ⟨68901600217785435 + 162544560596488980*i, ?_⟩
  unfold start stride
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a295607.main := by
  refine ⟨fun i => ⟨a295607Odd i, fun n hn => a295607Missing i n hn⟩, ?_⟩
  have hinj : Function.Injective (fun i : ℕ => start + stride*i) := by
    intro i j h
    change start + stride*i = start + stride*j at h
    unfold stride at h
    omega
  apply (Set.infinite_range_of_injective hinj).mono
  rintro d ⟨i, rfl⟩
  refine ⟨?_, a295607Odd i, fun n hn => a295607Missing i n hn⟩
  change 0 < start + stride*i
  exact lt_of_lt_of_le (by decide : 0 < start) (Nat.le_add_right _ _)
