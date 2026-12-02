import OMAStatements.S_mo_482430
import Mathlib

namespace OMA.H_mo_482430

open Filter Finset Real OMA.S_mo_482430
open scoped Asymptotics

private theorem term_le_total (n r k s : ℕ)
    (hr : r < ⌈cutoff n⌉₊) (hk : k ∈ Ico (r + 1) ⌈cutoff n⌉₊)
    (hs : s ∈ Icc (r + 8) (k * r)) :
    (n : ℝ) ^ (k + r) / ((k.factorial : ℝ) * (r.factorial : ℝ)) *
      (((k * r).choose s : ℝ) * (Real.log n / (n : ℝ)) ^ s) / (n : ℝ) ^ k ≤ total n := by
  have hp : 0 ≤ Real.log n / (n : ℝ) :=
    div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg n)
  have hsum (j l : ℕ) : 0 ≤
      ∑ i ∈ Icc (j + 8) (l * j), ((l * j).choose i : ℝ) * (Real.log n / (n : ℝ)) ^ i :=
    sum_nonneg fun i _ => by positivity
  unfold total
  refine le_trans ?_ (single_le_sum (f := fun j => ∑ l ∈ Ico (j + 1) ⌈cutoff n⌉₊,
    (n : ℝ) ^ (l + j) / ((l.factorial : ℝ) * (j.factorial : ℝ)) *
      (∑ i ∈ Icc (j + 8) (l * j), ((l * j).choose i : ℝ) * (Real.log n / (n : ℝ)) ^ i) /
        (n : ℝ) ^ l) (fun j _ => sum_nonneg fun l _ => by have := hsum j l; positivity)
      (mem_range.mpr hr))
  refine le_trans ?_ (single_le_sum (f := fun l =>
    (n : ℝ) ^ (l + r) / ((l.factorial : ℝ) * (r.factorial : ℝ)) *
      (∑ i ∈ Icc (r + 8) (l * r), ((l * r).choose i : ℝ) * (Real.log n / (n : ℝ)) ^ i) /
        (n : ℝ) ^ l) (fun l _ => by have := hsum r l; positivity) hk)
  have hi := single_le_sum
    (f := fun i => ((k * r).choose i : ℝ) * (Real.log n / (n : ℝ)) ^ i)
    (fun i _ => by positivity) hs
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity))
    (by positivity)

/-- adapted from `factorial_upper` in proofs/Green87.green_87.variants.order.lean -/
private theorem factorial_upper (r : ℕ) (hr : 0 < r) :
    (r.factorial : ℝ) ≤ exp 1 * (r : ℝ) * ((r : ℝ) / exp 1) ^ r := by
  have h : Stirling.stirlingSeq r ≤ Stirling.stirlingSeq 1 := by
    cases r with
    | zero => omega
    | succ m => exact Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at h
  have hh := (div_le_iff₀ (by positivity)).mp h
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hh
  have h2 : exp 1 / √2 * (√2 * √(r : ℝ) * ((r : ℝ) / exp 1) ^ r) =
      exp 1 * √(r : ℝ) * ((r : ℝ) / exp 1) ^ r := by
    field_simp
  rw [h2] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr hr')) (by positivity)) (by positivity))

private theorem factorial_shift (r j : ℕ) (hj : r + j ≤ 2 * r) :
    ((r + j).factorial : ℝ) ≤ (2 * (r : ℝ)) ^ j * (r.factorial : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, pow_succ', mul_assoc]
    apply mul_le_mul
    · exact_mod_cast hj
    · exact ih (by omega)
    · positivity
    · positivity

private theorem edge_count (r : ℕ) (hr : 28 ≤ r) : r + 8 ≤ (r + 1) * r := by
  rw [Nat.add_mul, one_mul]
  have h := Nat.le_mul_self r
  omega

/-- Bernoulli's inequality controls the loss in replacing the descending product by a power. -/
private theorem choose_lower (r : ℕ) (hr : 28 ≤ r) :
    ((r : ℝ) ^ 2) ^ (r + 8) / 2 ≤
      (((r + 1) * r).choose (r + 8) : ℝ) * ((r + 8).factorial : ℝ) := by
  have hr' : (28 : ℝ) ≤ r := by exact_mod_cast hr
  have hpos : (0 : ℝ) < r := by linarith
  have hsq : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  have hb : (((r + 1) * r + 1 - (r + 8) : ℕ) : ℝ) = (r : ℝ) ^ 2 - 7 := by
    rw [Nat.cast_sub ((edge_count r hr).trans (Nat.le_succ _))]
    push_cast
    ring
  have hsmall : (7 : ℝ) * ((r : ℝ) + 8) / (r : ℝ) ^ 2 ≤ 1 / 2 := by
    apply (div_le_iff₀ hsq).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ (r : ℝ) + 14 by positivity)]
  have harg : -2 ≤ -(7 / (r : ℝ) ^ 2) := by
    have ht : (7 : ℝ) / (r : ℝ) ^ 2 ≤ 2 := (div_le_iff₀ hsq).mpr (by nlinarith)
    linarith
  have hbern : (1 / 2 : ℝ) ≤ (1 + -(7 / (r : ℝ) ^ 2)) ^ (r + 8) := by
    refine le_trans ?_ (one_add_mul_le_pow harg (r + 8))
    push_cast
    rw [show ((r : ℝ) + 8) * -(7 / (r : ℝ) ^ 2) =
      -(7 * ((r : ℝ) + 8) / (r : ℝ) ^ 2) by ring]
    linarith only [hsmall]
  calc
    _ = ((r : ℝ) ^ 2) ^ (r + 8) * (1 / 2) := by ring
    _ ≤ ((r : ℝ) ^ 2) ^ (r + 8) * (1 + -(7 / (r : ℝ) ^ 2)) ^ (r + 8) :=
      mul_le_mul_of_nonneg_left hbern (by positivity)
    _ = (((r + 1) * r + 1 - (r + 8) : ℕ) : ℝ) ^ (r + 8) := by
      rw [← mul_pow, hb]
      congr 1
      field_simp
      ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mp (Nat.pow_le_choose (r + 8) ((r + 1) * r))

private theorem single_lower (n r : ℕ) (hn : 0 < n) (hr : 28 ≤ r)
    (hk : ((r + 1 : ℕ) : ℝ) < cutoff n)
    (hfloor : (r : ℝ) ≤ exp 2 * log n) (hfloor' : exp 2 * log n < (r : ℝ) + 1) :
    (log n) ^ 8 / (2 ^ 10 * exp 4) * (n : ℝ) ^ (exp 2 - 8) ≤ total n := by
  let L := log n
  let R : ℝ := r
  let N : ℝ := n
  let E := exp 1
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hR1 : 1 ≤ R := Nat.one_le_cast.mpr (by omega)
  have hR : 0 < R := by linarith
  have hE : 0 < E := exp_pos 1
  have hL : 0 ≤ L := log_natCast_nonneg n
  have hcases : r + 1 < ⌈cutoff n⌉₊ := Nat.lt_ceil.mpr hk
  have ht := term_le_total n r (r + 1) (r + 8) (by omega)
    (mem_Ico.mpr ⟨le_rfl, hcases⟩) (mem_Icc.mpr ⟨le_rfl, edge_count r hr⟩)
  let K : ℝ := (r + 1).factorial
  let F : ℝ := r.factorial
  let S : ℝ := (r + 8).factorial
  let Q : ℝ := ((r + 1) * r).choose (r + 8)
  have hK : 0 < K := by dsimp [K]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  change N ^ (r + 1 + r) / (K * F) * (Q * (L / N) ^ (r + 8)) /
    N ^ (r + 1) ≤ total n at ht
  have hterm : Q * L ^ (r + 8) / (N ^ 8 * (K * F)) ≤ total n := by
    convert ht using 1
    rw [pow_add N (r + 1) r, div_pow, pow_add N r 8]
    field_simp
  have hchoose : (R ^ 2) ^ (r + 8) / 2 ≤ Q * S := choose_lower r hr
  have hk' : K ≤ (2 * R) ^ 1 * F := factorial_shift r 1 (by omega)
  have hs' : S ≤ (2 * R) ^ 8 * F := factorial_shift r 8 (by omega)
  let B := (2 * R) ^ 9 * (E * R * (R / E) ^ r) ^ 3
  have hB : 0 < B := by dsimp [B]; positivity
  have hfac : K * F * S ≤ B := by
    calc
      _ ≤ ((2 * R) ^ 1 * F) * F * ((2 * R) ^ 8 * F) := by gcongr
      _ = (2 * R) ^ 9 * F ^ 3 := by ring
      _ ≤ B := by
        dsimp only [B]
        gcongr
        exact factorial_upper r (by omega)
  have hE2 : E ^ 2 = exp 2 := by simp [E, ← exp_nat_mul]
  have hE4 : E ^ 4 = exp 4 := by simp [E, ← exp_nat_mul]
  have hbase : E ≤ E ^ 3 * L / R := by
    apply (le_div_iff₀ hR).mpr
    have h := mul_le_mul_of_nonneg_left hfloor hE.le
    change E * R ≤ E * (exp 2 * L) at h
    rw [← hE2] at h
    rwa [show E * (E ^ 2 * L) = E ^ 3 * L by ring] at h
  have hexp : exp (exp 2 * L) / E ≤ (E ^ 3 * L / R) ^ r := by
    calc
      _ = exp (exp 2 * L - 1) := (exp_sub _ _).symm
      _ ≤ exp R := exp_le_exp.mpr (by change exp 2 * L < R + 1 at hfloor'; linarith)
      _ = E ^ r := by simp [R, E, ← exp_nat_mul]
      _ ≤ _ := pow_le_pow_left₀ hE.le hbase _
  have hscale : N ^ (exp 2 - 8) = exp (exp 2 * L) / N ^ 8 := by
    rw [rpow_sub hN, rpow_def_of_pos hN (exp 2), ← rpow_natCast N 8]
    push_cast
    rw [mul_comm (log N)]
  calc
    _ = (exp (exp 2 * L) / E) * (L ^ 8 / (2 ^ 10 * E ^ 3 * N ^ 8)) := by
      change L ^ 8 / (2 ^ 10 * exp 4) * N ^ (exp 2 - 8) = _
      rw [hscale, ← hE4]
      field_simp
    _ ≤ (E ^ 3 * L / R) ^ r * (L ^ 8 / (2 ^ 10 * E ^ 3 * N ^ 8)) :=
      mul_le_mul_of_nonneg_right hexp (by positivity)
    _ ≤ (E ^ 3 * L / R) ^ r * (L ^ 8 * R ^ 4 / (2 ^ 10 * E ^ 3 * N ^ 8)) := by
      gcongr
      exact le_mul_of_one_le_right (pow_nonneg hL _) (one_le_pow₀ hR1)
    _ = ((R ^ 2) ^ (r + 8) / 2 * L ^ (r + 8)) / (N ^ 8 * B) := by
      dsimp only [B]
      rw [pow_add (R ^ 2) r 8, pow_add L r 8]
      simp only [pow_two R, mul_pow, div_pow]
      field_simp
      ring
    _ ≤ ((R ^ 2) ^ (r + 8) / 2 * L ^ (r + 8)) / (N ^ 8 * (K * F * S)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hfac (by positivity)
    _ ≤ (Q * S * L ^ (r + 8)) / (N ^ 8 * (K * F * S)) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hchoose (by positivity))
        (by positivity)
    _ = Q * L ^ (r + 8) / (N ^ 8 * (K * F)) := by field_simp
    _ ≤ total n := hterm

private theorem tendsto_nat_log : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- The term with `r = ⌊exp 2 * log n⌋₊`, `k = r + 1`, and `s = r + 8` gives the lower bound. -/
private theorem eventual_lower :
    ∀ᶠ n : ℕ in atTop,
      (log n) ^ 8 / (2 ^ 10 * exp 4) * (n : ℝ) ^ (exp 2 - 8) ≤ total n := by
  filter_upwards [tendsto_nat_log.eventually_ge_atTop 300, eventually_ge_atTop (1 : ℕ)] with n hL hn
  let L := log n
  let r := ⌊exp 2 * L⌋₊
  change (300 : ℝ) ≤ L at hL
  have hLp : 0 < L := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : 1 ≤ exp 2 := one_le_exp (by norm_num)
  have he' : exp 2 ≤ 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [exp_one_lt_three, exp_pos 1]
  have hfloor : (r : ℝ) ≤ exp 2 * L := Nat.floor_le (by positivity)
  have hfloor' : exp 2 * L < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr : 28 ≤ r := Nat.le_floor (calc
    (↑(28 : ℕ) : ℝ) ≤ L := by
      norm_num
      linarith
    _ ≤ exp 2 * L := le_mul_of_one_le_left hLp.le he)
  have hpow : L ^ 4 / 24 ≤ (n : ℝ) := by
    have h := pow_div_factorial_le_exp L hLp.le 4
    rw [show exp L = n from exp_log hn'] at h
    norm_num [Nat.factorial] at h
    exact h
  have hlog : 1 ≤ log (L ^ 2) := (le_log_iff_exp_le (by positivity)).mpr
    (by nlinarith [exp_one_lt_three])
  have hk : ((r + 1 : ℕ) : ℝ) < cutoff n := by
    calc
      _ ≤ 9 * L + 1 := by
        push_cast
        linarith [mul_le_mul_of_nonneg_right he' hLp.le]
      _ < L ^ 2 / 3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) hLp.le]
      _ ≤ 8 * (n : ℝ) / L ^ 2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
      _ ≤ cutoff n := by
        unfold cutoff
        change 8 * (n : ℝ) / L ^ 2 ≤ 8 * (n : ℝ) * log (L ^ 2) / L ^ 2
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hlog)
          (by positivity)
  exact single_lower n r hn hr hk hfloor hfloor'

end OMA.H_mo_482430

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482430.main) := by
  open Filter Real OMA.H_mo_482430 in
  intro h
  obtain ⟨C, hC⟩ := h.bound
  have hlarge := ((tendsto_pow_atTop (α := ℝ) (n := 8) (by decide)).comp
    tendsto_nat_log).eventually_gt_atTop (C * (2 ^ 10 * exp 4))
  have he : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [eventual_lower, hC, hlarge, eventually_ge_atTop (1 : ℕ)] with n hl hu hbig hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hp : 0 < (n : ℝ) ^ (exp 2 - 8) := rpow_pos_of_pos hn' _
    rw [Real.norm_of_nonneg hp.le] at hu
    have hle := hl.trans ((Real.le_norm_self _).trans hu)
    have hC' := le_of_mul_le_mul_right hle hp
    have hd : (0 : ℝ) < 2 ^ 10 * exp 4 := by positivity
    exact (not_lt_of_ge ((div_le_iff₀ hd).mp hC')) hbig
  exact he.exists.choose_spec
