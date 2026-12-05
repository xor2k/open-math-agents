import OMAStatements.S_mo_374999

open OMA.S_mo_374999

namespace Mo374999

noncomputable def P (t : ℝ) (n : ℕ) : ℤ := (convergent t n).1
noncomputable def Q (t : ℝ) (n : ℕ) : ℕ := (convergent t n).2
noncomputable def A (t : ℝ) (n : ℕ) : ℕ := 1 + ⌈(Q t n : ℝ) ^ (t - 2)⌉₊

lemma prec (t : ℝ) (n : ℕ) :
    P t (n+2) = (A t (n+1) : ℤ) * P t (n+1) + P t n := by
  rfl

lemma qrec (t : ℝ) (n : ℕ) :
    Q t (n+2) = A t (n+1) * Q t (n+1) + Q t n := by
  rfl

lemma apos (t : ℝ) (n : ℕ) : 1 ≤ A t n := by
  unfold A
  omega

lemma qmono (t : ℝ) (n : ℕ) : n+1 ≤ Q t n ∧ Q t n < Q t (n+1) := by
  induction n with
  | zero =>
    change 1 ≤ 1 ∧ 1 < 2
    omega
  | succ n ih =>
    rw [qrec]
    have h := Nat.le_mul_of_pos_left (Q t (n+1)) (apos t (n+1))
    omega

lemma qpos (t : ℝ) (n : ℕ) : 0 < (Q t n : ℝ) := by
  exact_mod_cast (show 0 < Q t n by have := (qmono t n).1; omega)

lemma fdef (t : ℝ) (n : ℕ) : fraction t n = (P t n : ℝ) / (Q t n : ℝ) := rfl

lemma qrecR (t : ℝ) (n : ℕ) :
    (Q t (n+2) : ℝ) = (A t (n+1) : ℝ) * (Q t (n+1) : ℝ) + (Q t n : ℝ) := by
  exact_mod_cast qrec t n

lemma precR (t : ℝ) (n : ℕ) :
    (P t (n+2) : ℝ) = (A t (n+1) : ℝ) * (P t (n+1) : ℝ) + (P t n : ℝ) := by
  exact_mod_cast prec t n

lemma det (t : ℝ) (n : ℕ) :
    |(P t (n+1) : ℝ) * (Q t n : ℝ) - (P t n : ℝ) * (Q t (n+1) : ℝ)| = 1 := by
  induction n with
  | zero =>
    norm_num [show P t 0 = 0 from rfl, show P t (0+1) = 1 from rfl,
      show Q t 0 = 1 from rfl, show Q t (0+1) = 2 from rfl]
  | succ n ih =>
    rw [precR, qrecR]
    convert ih using 1
    rw [← abs_neg]
    congr 1
    ring

lemma gap (t : ℝ) (n : ℕ) :
    |fraction t (n+1) - fraction t n| = 1 / ((Q t n : ℝ) * (Q t (n+1) : ℝ)) := by
  rw [fdef, fdef, div_sub_div _ _ (qpos t (n+1)).ne' (qpos t n).ne', abs_div,
    mul_comm (Q t (n+1) : ℝ) (P t n : ℝ), det,
    abs_of_pos (mul_pos (qpos t (n+1)) (qpos t n)), mul_comm]

lemma affine (t : ℝ) (n : ℕ) :
    fraction t (n+2) - fraction t n =
      ((A t (n+1) : ℝ) * (Q t (n+1) : ℝ) / (Q t (n+2) : ℝ)) *
      (fraction t (n+1) - fraction t n) := by
  simp only [fdef]
  field_simp [(qpos t n).ne', (qpos t (n+1)).ne', (qpos t (n+2)).ne']
  rw [precR, qrecR]
  ring

lemma weight (t : ℝ) (n : ℕ) :
    (1:ℝ)/2 ≤ (A t (n+1) : ℝ) * (Q t (n+1) : ℝ) / (Q t (n+2) : ℝ) ∧
    (A t (n+1) : ℝ) * (Q t (n+1) : ℝ) / (Q t (n+2) : ℝ) ≤ 1 := by
  have ha : (1:ℝ) ≤ (A t (n+1) : ℝ) := by exact_mod_cast apos t (n+1)
  have hq : (Q t n : ℝ) ≤ (Q t (n+1) : ℝ) := by exact_mod_cast (qmono t n).2.le
  have hmul := mul_le_mul_of_nonneg_right ha (qpos t (n+1)).le
  constructor
  · apply (le_div_iff₀ (qpos t (n+2))).2
    rw [qrecR]
    linarith
  · apply (div_le_iff₀ (qpos t (n+2))).2
    rw [qrecR]
    linarith [qpos t n]

lemma between (t : ℝ) (n : ℕ) :
    fraction t (n+2) ∈ Set.Icc (min (fraction t n) (fraction t (n+1)))
      (max (fraction t n) (fraction t (n+1))) := by
  have h := affine t n
  have hw := weight t n
  have hw0 : 0 ≤ (A t (n+1) : ℝ) * (Q t (n+1) : ℝ) / (Q t (n+2) : ℝ) := by linarith [hw.1]
  rcases le_total (fraction t n) (fraction t (n+1)) with hl | hl
  · rw [min_eq_left hl, max_eq_right hl]
    constructor
    · linarith [mul_nonneg hw0 (sub_nonneg.mpr hl)]
    · linarith [mul_le_mul_of_nonneg_right hw.2 (sub_nonneg.mpr hl)]
  · rw [min_eq_right hl, max_eq_left hl]
    constructor
    · linarith [mul_le_mul_of_nonpos_right hw.2 (sub_nonpos.mpr hl)]
    · linarith [mul_nonpos_of_nonneg_of_nonpos hw0 (sub_nonpos.mpr hl)]

noncomputable def lo (t : ℝ) (n : ℕ) := min (fraction t n) (fraction t (n+1))
noncomputable def hi (t : ℝ) (n : ℕ) := max (fraction t n) (fraction t (n+1))

lemma nest (t : ℝ) (n : ℕ) : lo t n ≤ lo t (n+1) ∧ hi t (n+1) ≤ hi t n := by
  have hb : fraction t (n+2) ∈ Set.Icc (lo t n) (hi t n) := between t n
  constructor
  · exact le_min (min_le_right _ _) hb.1
  · exact max_le (le_max_right _ _) hb.2

lemma inside (t : ℝ) (n : ℕ) : constructed t ∈ Set.Icc (lo t n) (hi t n) := by
  have hupper (i j : ℕ) : lo t i ≤ hi t j := by
    have hm : Monotone (lo t) := monotone_nat_of_le_succ (fun k => (nest t k).1)
    have ha : Antitone (hi t) := antitone_nat_of_succ_le (fun k => (nest t k).2)
    have hh (k : ℕ) : lo t k ≤ hi t k := le_trans (min_le_left _ _) (le_max_left _ _)
    rcases le_total i j with hij | hji
    · exact (hm hij).trans (hh j)
    · exact (hh i).trans (ha hji)
  have hb (j : ℕ) : ∀ x ∈ Set.range (lo t), x ≤ hi t j := by
    rintro x ⟨i, rfl⟩
    exact hupper i j
  change lo t n ≤ sSup (Set.range (lo t)) ∧ sSup (Set.range (lo t)) ≤ hi t n
  exact ⟨le_csSup ⟨hi t n, hb n⟩ ⟨n, rfl⟩, csSup_le ⟨lo t n, ⟨n, rfl⟩⟩ (hb n)⟩

lemma upperGap (t : ℝ) (n : ℕ) :
    |constructed t - fraction t n| ≤ 1 / ((Q t n : ℝ) * (Q t (n+1) : ℝ)) := by
  rw [← gap]
  obtain ⟨hl, hh⟩ := inside t n
  change min _ _ ≤ _ at hl
  change _ ≤ max _ _ at hh
  rcases le_total (fraction t n) (fraction t (n+1)) with h | h
  · rw [min_eq_left h] at hl
    rw [max_eq_right h] at hh
    rw [abs_of_nonneg (sub_nonneg.mpr hl), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
  · rw [min_eq_right h] at hl
    rw [max_eq_left h] at hh
    rw [abs_of_nonpos (sub_nonpos.mpr hh), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith

lemma lowerGap (t : ℝ) (n : ℕ) :
    (1/2:ℝ) * (1 / ((Q t n : ℝ) * (Q t (n+1) : ℝ))) ≤
      |constructed t - fraction t n| := by
  rw [← gap]
  obtain ⟨hl, hh⟩ := inside t (n+1)
  change min (fraction t (n+1)) (fraction t (n+2)) ≤ constructed t at hl
  change constructed t ≤ max (fraction t (n+1)) (fraction t (n+2)) at hh
  rcases le_total (fraction t n) (fraction t (n+1)) with h | h
  · have hb := (between t n).2
    rw [max_eq_right h] at hb
    rw [min_eq_right hb] at hl
    have hm := mul_le_mul_of_nonneg_right (weight t n).1 (sub_nonneg.mpr h)
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hk : fraction t n ≤ constructed t := by linarith [affine t n]
    rw [abs_of_nonneg (sub_nonneg.mpr hk)]
    linarith [affine t n]
  · have hb := (between t n).1
    rw [min_eq_right h] at hb
    rw [max_eq_right hb] at hh
    have hm := mul_le_mul_of_nonpos_right (weight t n).1 (sub_nonpos.mpr h)
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hk : constructed t ≤ fraction t n := by linarith [affine t n]
    rw [abs_of_nonpos (sub_nonpos.mpr hk)]
    linarith [affine t n]

lemma qone (t : ℝ) (n : ℕ) : (1 : ℝ) ≤ (Q t n : ℝ) := by
  exact_mod_cast (show 1 ≤ Q t n by have := (qmono t n).1; omega)

lemma growth (t : ℝ) (ht : 2 < t) (n : ℕ) :
    (Q t n : ℝ) ^ t ≤ (Q t n : ℝ) * (Q t (n+1) : ℝ) ∧
    (Q t n : ℝ) * (Q t (n+1) : ℝ) ≤ 4 * (Q t n : ℝ) ^ t := by
  cases n with
  | zero =>
    norm_num [show Q t 0 = 1 from rfl, show Q t (0+1) = 2 from rfl]
  | succ n =>
    let x : ℝ := Q t (n+1)
    let y : ℝ := x ^ (t-2)
    have hx : 0 < x := qpos t (n+1)
    have hy : 1 ≤ y := Real.one_le_rpow (qone t (n+1)) (by linarith)
    have ha : (A t (n+1) : ℝ) = 1 + (⌈y⌉₊ : ℝ) := by
      simp [A, x, y]
    have hceil := Nat.le_ceil y
    have hceil' := Nat.ceil_lt_add_one (show 0 ≤ y by linarith)
    have hal : y ≤ (A t (n+1) : ℝ) := by linarith
    have hau : (A t (n+1) : ℝ) + 1 ≤ 4 * y := by linarith
    have hprev : (Q t n : ℝ) ≤ x := by
      change (Q t n : ℝ) ≤ (Q t (n+1) : ℝ)
      exact_mod_cast (qmono t n).2.le
    have hprev0 := qpos t n
    have hrec : (Q t (n+2) : ℝ) = (A t (n+1) : ℝ) * x + (Q t n : ℝ) := qrecR t n
    have he : x ^ t = x * (x * y) := by
      dsimp [y]
      conv_lhs => rw [show t = 2 + (t-2) by ring]
      rw [Real.rpow_add hx, Real.rpow_two]
      ring
    change x ^ t ≤ x * (Q t (n+2) : ℝ) ∧ x * (Q t (n+2) : ℝ) ≤ 4 * x ^ t
    rw [he, hrec]
    have hl := mul_le_mul_of_nonneg_right hal hx.le
    have hu := mul_le_mul_of_nonneg_right hau hx.le
    constructor
    · apply mul_le_mul_of_nonneg_left _ hx.le
      linarith
    · rw [show 4 * (x * (x * y)) = x * (4 * y * x) by ring]
      apply mul_le_mul_of_nonneg_left _ hx.le
      linarith

lemma ratGap (t : ℝ) (n : ℕ) (p q : ℤ) (hq : q ≠ 0)
    (hne : fraction t n ≠ (p : ℝ) / (q : ℝ)) :
    1 / ((Q t n : ℝ) * |(q : ℝ)|) ≤ |fraction t n - (p : ℝ) / (q : ℝ)| := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hn : P t n * q - (Q t n : ℤ) * p ≠ 0 := by
    intro hz
    apply hne
    rw [fdef]
    apply (div_eq_div_iff (qpos t n).ne' hqR).2
    rw [mul_comm (p : ℝ)]
    exact_mod_cast sub_eq_zero.mp hz
  have hab : (1 : ℤ) ≤ |P t n * q - (Q t n : ℤ) * p| := by
    rcases lt_or_gt_of_ne hn with hl | hl
    · rw [abs_of_neg hl]
      omega
    · rw [abs_of_pos hl]
      omega
  have habR : (1 : ℝ) ≤ |(P t n : ℝ) * (q : ℝ) - (Q t n : ℝ) * (p : ℝ)| := by
    exact_mod_cast hab
  rw [fdef, div_sub_div _ _ (qpos t n).ne' hqR, abs_div, abs_mul, abs_of_pos (qpos t n)]
  exact div_le_div_of_nonneg_right habR (mul_nonneg (qpos t n).le (abs_nonneg _))

lemma chooseDen (t : ℝ) (q : ℤ) (hq : q ≠ 0) :
    ∃ n : ℕ, (Q t n : ℝ) < 2 * |(q : ℝ)| ∧ 2 * |(q : ℝ)| ≤ (Q t (n+1) : ℝ) := by
  have hb : (q.natAbs : ℝ) = |(q : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hb1 : (1 : ℝ) ≤ |(q : ℝ)| := by
    rw [← hb]
    exact_mod_cast (show 1 ≤ q.natAbs from Int.natAbs_pos.mpr hq)
  have hx : ∃ n : ℕ, 2 * |(q : ℝ)| ≤ (Q t (n+1) : ℝ) := by
    refine ⟨2 * q.natAbs, ?_⟩
    rw [← hb]
    exact_mod_cast (show 2*q.natAbs ≤ Q t (2*q.natAbs+1) by
      have := (qmono t (2*q.natAbs+1)).1
      omega)
  refine ⟨Nat.find hx, ?_, Nat.find_spec hx⟩
  generalize he : Nat.find hx = n
  cases n with
  | zero =>
    rw [show Q t 0 = 1 from rfl]
    push_cast
    linarith
  | succ n =>
    exact lt_of_not_ge (Nat.find_min hx (by omega : n < Nat.find hx))

lemma lowerUniform (t : ℝ) (ht : 2 < t) (p q : ℤ) (hq : q ≠ 0) :
    1 / (8 * (2 * |(q : ℝ)|) ^ t) ≤ |constructed t - (p : ℝ) / (q : ℝ)| := by
  let b : ℝ := |(q : ℝ)|
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hb : 0 < b := abs_pos.mpr hqR
  have hb1 : 1 ≤ b := by
    have hi : (1:ℤ) ≤ |q| := by
      rcases lt_or_gt_of_ne hq with h | h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    change (1 : ℝ) ≤ |(q : ℝ)|
    exact_mod_cast hi
  obtain ⟨n, hn, hn'⟩ := chooseDen t q hq
  change (Q t n : ℝ) < 2*b at hn
  change 2*b ≤ (Q t (n+1) : ℝ) at hn'
  change 1 / (8 * (2*b)^t) ≤ _
  have hb2 : 0 < 2*b := by positivity
  have hp : 0 < (2*b)^t := Real.rpow_pos_of_pos hb2 _
  by_cases he : fraction t n = (p : ℝ) / (q : ℝ)
  · rw [← he]
    have hd := (growth t ht n).2
    have hr := Real.rpow_le_rpow (qpos t n).le hn.le (show 0 ≤ t by linarith)
    have hh : 2 * ((Q t n : ℝ) * (Q t (n+1) : ℝ)) ≤ 8 * (2*b)^t := by linarith
    have hdenpos : 0 < 2 * ((Q t n : ℝ) * (Q t (n+1) : ℝ)) :=
      mul_pos (by norm_num) (mul_pos (qpos t n) (qpos t (n+1)))
    refine (one_div_le_one_div_of_le hdenpos hh).trans ?_
    have hf : 1 / (2 * ((Q t n : ℝ) * (Q t (n+1) : ℝ))) =
        (1/2:ℝ) * (1 / ((Q t n : ℝ) * (Q t (n+1) : ℝ))) := by
      field_simp [(qpos t n).ne', (qpos t (n+1)).ne']
      <;> ring
    rw [hf]
    exact lowerGap t n
  · have hsep := ratGap t n p q hq he
    change 1 / ((Q t n : ℝ) * b) ≤ _ at hsep
    have hgu := (upperGap t n).trans
      (one_div_le_one_div_of_le (mul_pos (qpos t n) hb2)
        (mul_le_mul_of_nonneg_left hn' (qpos t n).le))
    have htri : |fraction t n - (p : ℝ) / (q : ℝ)| ≤
        |constructed t - fraction t n| + |constructed t - (p : ℝ) / (q : ℝ)| := by
      calc
        _ = |(fraction t n - constructed t) + (constructed t - (p : ℝ) / (q : ℝ))| := by
          congr 1
          ring
        _ ≤ |fraction t n - constructed t| + |constructed t - (p : ℝ) / (q : ℝ)| :=
          abs_add_le _ _
        _ = _ := by rw [abs_sub_comm (fraction t n) (constructed t)]
    have hf : 1 / ((Q t n : ℝ) * b) = 2 * (1 / ((Q t n : ℝ) * (2*b))) := by
      field_simp [(qpos t n).ne', hb.ne']
      <;> ring
    have hl : 1 / ((Q t n : ℝ) * (2*b)) ≤ |constructed t - (p : ℝ) / (q : ℝ)| := by
      linarith [hsep.trans htri]
    have hr : (2*b)^2 ≤ (2*b)^t := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
    have hm := mul_le_mul_of_nonneg_right hn.le hb2.le
    have hh : (Q t n : ℝ) * (2*b) ≤ 8 * (2*b)^t := by linarith
    exact (one_div_le_one_div_of_le (mul_pos (qpos t n) hb2) hh).trans hl

end Mo374999

open Mo374999

theorem OMA.solution : type_of% @OMA.S_mo_374999.main := by
  intro t ht
  refine ⟨1 / (16 * (2:ℝ)^t), 2, by positivity, by norm_num, ?_, ?_⟩
  · intro N
    refine ⟨P t N, Q t N, ?_, ?_⟩
    · exact_mod_cast (show N < Q t N from (qmono t N).1)
    · rw [Int.cast_natCast, ← fdef, Real.rpow_neg (qpos t N).le]
      have h := (upperGap t N).trans
        (one_div_le_one_div_of_le (Real.rpow_pos_of_pos (qpos t N) _) (growth t ht N).1)
      rw [one_div] at h
      linarith [inv_pos.mpr (Real.rpow_pos_of_pos (qpos t N) t)]
  · intro p q hq
    have hb : 0 < |(q : ℝ)| := abs_pos.mpr (by exact_mod_cast hq)
    have h2 : 0 < (2:ℝ)^t := by positivity
    have hp : 0 < |(q : ℝ)|^t := Real.rpow_pos_of_pos hb _
    apply lt_of_lt_of_le _ (lowerUniform t ht p q hq)
    rw [Real.rpow_neg hb.le, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hb.le]
    rw [← one_div, div_mul_div_comm, one_mul]
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith [mul_pos h2 hp]
