import OMAStatements.S_oeis_a065129
import Mathlib

open OMA.S_oeis_a065129

namespace OMA.A065129Proof

lemma rem_irr {s : ℝ} (hs : Irrational s) : ∀ n : ℕ, Irrational (cfRem s n)
  | 0 => hs
  | n + 1 => by
    rw [cfRem]
    apply Irrational.inv
    intro hi
    obtain ⟨r, hr⟩ := hi
    apply rem_irr hs n
    refine ⟨r + ⌊cfRem s n⌋, ?_⟩
    push_cast
    linarith

lemma rem_step (s : ℝ) (n : ℕ) :
    cfRem s n = (cfTerm s n : ℝ) + (cfRem s (n + 1))⁻¹ := by
  rw [cfRem, inv_inv]
  unfold cfTerm
  ring

lemma rem_mul {s : ℝ} (hs : Irrational s) (n : ℕ) :
    cfRem s (n + 1) * (cfRem s n - (cfTerm s n : ℝ)) = 1 := by
  rw [cfRem]
  exact inv_mul_cancel₀ (sub_ne_zero.mpr ((rem_irr hs n).ne_int _))

lemma rem_gt_one {s : ℝ} (hs : Irrational s) {n : ℕ} (hn : 1 ≤ n) :
    1 < cfRem s n := by
  cases n with
  | zero => omega
  | succ k =>
    have hpos : 0 < cfRem s k - (⌊cfRem s k⌋ : ℝ) :=
      sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _) (Ne.symm ((rem_irr hs k).ne_int _)))
    rw [cfRem, ← one_div]
    apply (lt_div_iff₀ hpos).2
    linarith [Int.lt_floor_add_one (cfRem s k)]

lemma rem_pair {s : ℝ} (hs : Irrational s) {n : ℕ} (hn : 1 ≤ n) :
    2 ≤ cfRem s n * cfRem s (n + 1) := by
  have ha : (1 : ℤ) ≤ cfTerm s n :=
    Int.le_floor.mpr (by simpa using (rem_gt_one hs hn).le)
  have ha' : (1 : ℝ) ≤ (cfTerm s n : ℝ) := by exact_mod_cast ha
  have hb := rem_gt_one hs (show 1 ≤ n + 1 by omega)
  calc
    2 ≤ (cfTerm s n : ℝ) * cfRem s (n + 1) + 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb.le)]
    _ = cfRem s n * cfRem s (n + 1) := by
      conv_rhs => rw [rem_step s n]
      rw [add_mul, inv_mul_cancel₀ (by linarith [hb])]

lemma rem_periodic {s : ℝ} (hs : Irrational s) (p : ℕ)
    (hp : ∀ k : ℕ, 1 ≤ k → cfTerm s (k + p) = cfTerm s k)
    (k : ℕ) (hk : 1 ≤ k) : cfRem s (k + p) = cfRem s k := by
  let δ : ℕ → ℝ := fun i => |cfRem s i - cfRem s (i + p)|
  have hsmall (i : ℕ) (hi : 1 ≤ i) : δ i ≤ 1 := by
    have h := hp i hi
    change ⌊cfRem s (i + p)⌋ = ⌊cfRem s i⌋ at h
    have hl := Int.floor_le (cfRem s i)
    have hu := Int.lt_floor_add_one (cfRem s i)
    have hl' := Int.floor_le (cfRem s (i + p))
    have hu' := Int.lt_floor_add_one (cfRem s (i + p))
    rw [h] at hl' hu'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hstep (i : ℕ) (hi : 1 ≤ i) :
      δ i * (cfRem s (i + 1) * cfRem s (i + p + 1)) = δ (i + 1) := by
    have h₁ := lt_trans zero_lt_one (rem_gt_one hs (show 1 ≤ i + 1 by omega))
    have h₂ := lt_trans zero_lt_one (rem_gt_one hs (show 1 ≤ i + p + 1 by omega))
    have he : cfRem s i - cfRem s (i + p) =
        (cfRem s (i + p + 1) - cfRem s (i + 1)) /
          (cfRem s (i + 1) * cfRem s (i + p + 1)) := by
      rw [rem_step s (i + p), rem_step s i, hp i hi]
      field_simp [h₁.ne', h₂.ne'] <;> ring
    dsimp [δ]
    rw [he, abs_div, abs_of_pos (mul_pos h₁ h₂), div_mul_cancel₀ _ (mul_pos h₁ h₂).ne',
      abs_sub_comm (cfRem s (i + p + 1)),
      show i + p + 1 = i + 1 + p by omega]
  have htwo (i : ℕ) (hi : 1 ≤ i) : δ i * 4 ≤ δ (i + 2) := by
    have ha := rem_pair hs (show 1 ≤ i + 1 by omega)
    have hb := rem_pair hs (show 1 ≤ i + p + 1 by omega)
    have hab : 4 ≤ (cfRem s (i + 1) * cfRem s (i + 2)) *
        (cfRem s (i + p + 1) * cfRem s (i + p + 2)) := by
      calc
        (4 : ℝ) = 2 * 2 := by norm_num
        _ ≤ _ := mul_le_mul ha hb (by norm_num) (by linarith)
    calc
      δ i * 4 ≤ δ i * ((cfRem s (i + 1) * cfRem s (i + 2)) *
          (cfRem s (i + p + 1) * cfRem s (i + p + 2))) :=
        mul_le_mul_of_nonneg_left hab (abs_nonneg _)
      _ = (δ i * (cfRem s (i + 1) * cfRem s (i + p + 1))) *
          (cfRem s (i + 1 + 1) * cfRem s (i + 1 + p + 1)) := by
        rw [show i + 1 + p + 1 = i + p + 2 by omega]
        ring
      _ = δ (i + 2) := by rw [hstep i hi, hstep (i + 1) (by omega)]
  have hbound (n : ℕ) : ∀ i : ℕ, 1 ≤ i → ((n : ℝ) + 1) * δ i ≤ 1 := by
    induction n with
    | zero =>
      intro i hi
      simpa using hsmall i hi
    | succ n ih =>
      intro i hi
      have h := ih (i + 2) (by omega)
      have hd : 0 ≤ δ i := abs_nonneg _
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
      have hm := mul_le_mul_of_nonneg_left (htwo i hi) (show 0 ≤ (n : ℝ) + 1 by linarith)
      push_cast
      nlinarith only [h, hm, hd, mul_nonneg hn hd]
  by_contra hne
  have hd : 0 < δ k := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ k)
  nlinarith only [hbound n k hk, (div_lt_iff₀ hd).mp hn, hd]

lemma continuant {s : ℝ} (hs : Irrational s) (n : ℕ) :
    ∃ a b c d : ℤ, a * d - b * c = (-1 : ℤ) ^ n ∧
      cfRem s n * ((c : ℝ) * s + d) = (a : ℝ) * s + b := by
  induction n with
  | zero =>
    exact ⟨1, 0, 0, 1, by norm_num, by simp [cfRem]⟩
  | succ n ih =>
    obtain ⟨a, b, c, d, hdet, he⟩ := ih
    let t := cfTerm s n
    refine ⟨c, d, a - t * c, b - t * d, ?_, ?_⟩
    · rw [pow_succ, ← hdet]
      ring
    · push_cast
      calc
        _ = cfRem s (n + 1) *
            (((a : ℝ) * s + b) - (t : ℝ) * ((c : ℝ) * s + d)) := by ring
        _ = (cfRem s (n + 1) * (cfRem s n - (t : ℝ))) *
            ((c : ℝ) * s + d) := by rw [← he]; ring
        _ = _ := by rw [rem_mul hs n, one_mul]

lemma irrational_coeff {s : ℝ} (hs : Irrational s) (a b : ℤ)
    (h : (a : ℝ) * s + (b : ℝ) = 0) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    by_contra hne
    have hne' : (a : ℝ) ≠ 0 := by exact_mod_cast hne
    apply hs.ne_rat (-(b : ℚ) / (a : ℚ))
    push_cast
    exact (eq_div_iff hne').2 (by linarith)
  subst a
  exact ⟨rfl, by exact_mod_cast (show (b : ℝ) = 0 by simpa using h)⟩

lemma neg_pell {m p : ℕ} (hm : ¬ IsSquare m) (hodd : Odd p)
    (hper : ∀ k : ℕ, 1 ≤ k →
      cfTerm (Real.sqrt m) (k + p) = cfTerm (Real.sqrt m) k) :
    ∃ d c : ℤ, d ^ 2 - (m : ℤ) * c ^ 2 = -1 := by
  let s := Real.sqrt (m : ℝ)
  have hs : Irrational s := irrational_sqrt_natCast_iff.mpr hm
  have hsq : s ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hperiod : cfRem s (p + 1) = cfRem s 1 := by
    simpa [Nat.add_comm] using rem_periodic hs p hper 1 (by omega)
  let t := cfTerm s p - cfTerm s 0
  have ht : cfRem s p = s + (t : ℝ) := by
    rw [rem_step s p, hperiod, ← Nat.zero_add 1, cfRem, inv_inv]
    simp only [t, cfTerm, Int.cast_sub, cfRem]
    ring
  obtain ⟨a, b, c, d, hdet, he⟩ := continuant hs p
  rw [ht] at he
  have hlin : ((d + t * c - a : ℤ) : ℝ) * s +
      ((c * (m : ℤ) + t * d - b : ℤ) : ℝ) = 0 := by
    push_cast
    linear_combination he - (c : ℝ) * hsq
  obtain ⟨ha, hb⟩ := irrational_coeff hs _ _ hlin
  have ha' : a = d + t * c := by omega
  have hb' : b = c * (m : ℤ) + t * d := by omega
  have ho : (-1 : ℤ) ^ p = -1 := hodd.neg_one_pow
  refine ⟨d, c, ?_⟩
  rw [ha', hb', ho] at hdet
  linear_combination hdet

lemma prime_mod_four (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) {m : ℕ}
    (hdvd : q ∣ m) {d c : ℤ} (he : d ^ 2 - (m : ℤ) * c ^ 2 = -1) :
    q % 4 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hm : (m : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff m q).2 hdvd
  have he' : (d : ZMod q) ^ 2 = -1 := by
    have he'' := congrArg (fun x : ℤ => (x : ZMod q)) he
    push_cast at he''
    simpa [hm] using he''
  have hne : (d : ZMod q) ≠ 0 := by
    intro hz
    simp [hz] at he'
  have hqodd := hq.eq_two_or_odd.resolve_left hq2
  by_contra hn
  have hexp : q - 1 = q / 4 * 4 + 2 := by omega
  have hz : (d : ZMod q) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, he']
    norm_num
  have hf := ZMod.pow_card_sub_one_eq_one hne
  rw [hexp, pow_add, Nat.mul_comm (q / 4) 4, pow_mul, hz, one_pow, one_mul, he'] at hf
  have htwo : ((2 : ℕ) : ZMod q) = 0 := by
    push_cast
    linear_combination -hf
  exact hq2 ((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp htwo)
    |>.resolve_left hq.ne_one)

end OMA.A065129Proof

open OMA.A065129Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a065129.main := by
  intro m p hm hperiod hdiv
  rcases hperiod with ⟨_, rfl⟩ | ⟨hs, hp⟩
  · have : m = 0 := by simpa using hdiv
    omega
  obtain ⟨hp0, hper⟩ := hp.1
  have hresult (hodd : Odd p) :
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ m → q % 4 = 1 := by
    obtain ⟨d, c, he⟩ := neg_pell hs hodd hper
    exact fun q hq hq2 hdvd => prime_mod_four q hq hq2 hdvd he
  constructor
  · by_cases hev : Even p
    · exact Or.inl hev
    · have hodd : Odd p := Nat.not_even_iff_odd.mp hev
      exact Or.inr ⟨hp0, fun q hq hdvd =>
        hresult hodd q hq (by rintro rfl; exact hev (even_iff_two_dvd.mpr hdvd))
          (dvd_trans hdvd hdiv)⟩
  · intro hmOdd
    have hpOdd : Odd p := Nat.not_even_iff_odd.mp (by
      intro hpEven
      exact (Nat.not_even_iff_odd.mpr hmOdd)
        (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hpEven) hdiv)))
    exact ⟨hm, fun q hq hdvd => hresult hpOdd q hq (by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hmOdd) (even_iff_two_dvd.mpr hdvd)) hdvd⟩
