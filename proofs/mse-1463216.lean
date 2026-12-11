import OMAStatements.S_mse_1463216
import Mathlib.Tactic

open OMA.S_mse_1463216

namespace OMA.CardBounds

private theorem weighted_shift (R B u v d : ℝ) (hs : 0 < R + B) :
    R / (R + B) * (u + d) + B / (R + B) * (v + d) =
      (R / (R + B) * u + B / (R + B) * v) + d := by
  field_simp
  ring

private theorem shift (d : ℤ) (r b : ℕ) :
    fDelta d r b = fDelta 0 r b + (d : ℝ) := by
  cases r with
  | zero =>
    cases b with
    | zero => simp [fDelta]
    | succ b =>
      rw [fDelta.eq_2, fDelta.eq_2, shift d 0 b]
      push_cast
      simp [max_add_add_right]
  | succ r =>
    cases b with
    | zero =>
      rw [fDelta.eq_3, fDelta.eq_3, shift d r 0]
      push_cast
      simp [max_add_add_right]
    | succ b =>
      rw [fDelta.eq_4, fDelta.eq_4, shift d r (b + 1), shift d (r + 1) b]
      rw [weighted_shift _ _ _ _ _ (by positivity)]
      push_cast
      simp [max_add_add_right]
termination_by r + b
decreasing_by all_goals omega

private theorem stop_bound (r b : ℕ) :
    (b : ℝ) - r ≤ fDelta 0 r b := by
  cases r <;> cases b <;> simp only [fDelta, Int.cast_zero, Nat.cast_zero, sub_zero, zero_sub, add_zero]
  · exact le_rfl
  all_goals push_cast; exact le_max_left _ _

private theorem zero_bound (r b : ℕ) : 0 ≤ fDelta 0 r b := by
  cases r with
  | zero =>
    cases b with
    | zero => simp [fDelta]
    | succ b =>
      rw [fDelta.eq_2]
      exact (by positivity : 0 ≤ (b : ℝ) + 1 + ((0 : ℤ) : ℝ)).trans (le_max_left _ _)
  | succ r =>
    cases b with
    | zero =>
      rw [fDelta.eq_3]
      exact (zero_bound r 0).trans (le_max_right _ _)
    | succ b =>
      rw [fDelta.eq_4]
      apply le_trans _ (le_max_right _ _)
      have := zero_bound r (b + 1)
      have := zero_bound (r + 1) b
      positivity
termination_by r + b
decreasing_by all_goals omega

private noncomputable def upper (r b : ℝ) : ℝ := Real.sqrt ((b - r)^2 + (r + b))

private theorem upper_stop (R B : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B) :
    B - R ≤ upper R B := by
  have hp : 0 ≤ (B - R)^2 + (R + B) := by positivity
  have hsq := Real.sq_sqrt hp
  have hz := Real.sqrt_nonneg ((B - R)^2 + (R + B))
  by_contra! h
  unfold upper at h
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < B - R + Real.sqrt ((B - R)^2 + (R + B)) by linarith)]

private theorem upper_step (R B : ℝ) (hR : 1 ≤ R) (hB : 1 ≤ B) :
    R * upper (R - 1) B + B * upper R (B - 1) ≤ (R + B) * upper R B := by
  have hr : 0 ≤ R := by linarith
  have hb : 0 ≤ B := by linarith
  have hs : 0 ≤ R + B := by positivity
  have hr' : 0 ≤ R - 1 := by linarith
  have hb' : 0 ≤ B - 1 := by linarith
  unfold upper
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  generalize hu : Real.sqrt ((B - (R - 1)) ^ 2 + (R - 1 + B)) = u
  generalize hv : Real.sqrt ((B - 1 - R) ^ 2 + (R + (B - 1))) = v
  have hc := mul_nonneg (mul_nonneg hr hb) (sq_nonneg (u - v))
  calc
    (R * u + B * v)^2 ≤ (R + B) * (R * u^2 + B * v^2) := by
      nlinarith only [hc]
    _ ≤ ((R + B) * Real.sqrt ((B - R)^2 + (R + B)))^2 := by
      rw [← hu, ← hv, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith only [mul_nonneg hs (sq_nonneg (B - R))]

private theorem red_axis (r : ℕ) : fDelta 0 r 0 = 0 := by
  induction r with
  | zero => simp [fDelta]
  | succ r ih =>
    rw [fDelta.eq_3, ih, Int.cast_zero, add_zero, max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) r] : -((r : ℝ) + 1) ≤ 0)]

private theorem black_axis (b : ℕ) : fDelta 0 0 b = b := by
  induction b with
  | zero => simp [fDelta]
  | succ b ih =>
    rw [fDelta.eq_2, ih, Int.cast_zero, add_zero, Nat.cast_succ, max_eq_left (by linarith : (b : ℝ) ≤ b + 1)]

private theorem upper_bound (r b : ℕ) : fDelta 0 r b ≤ upper r b := by
  cases r with
  | zero =>
    rw [black_axis]
    simpa using upper_stop 0 (b : ℝ) le_rfl (Nat.cast_nonneg b)
  | succ r =>
    cases b with
    | zero =>
      rw [red_axis]
      unfold upper
      positivity
    | succ b =>
      rw [fDelta.eq_4, Int.cast_zero, add_zero]
      push_cast
      apply max_le (upper_stop _ _ (by positivity) (by positivity))
      have ih₁ := upper_bound r (b + 1)
      have ih₂ := upper_bound (r + 1) b
      push_cast at ih₁ ih₂
      refine (add_le_add (mul_le_mul_of_nonneg_left ih₁ (by positivity))
        (mul_le_mul_of_nonneg_left ih₂ (by positivity))).trans ?_
      have hs : 0 < (r : ℝ) + 1 + ((b : ℝ) + 1) := by positivity
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hs]
      simpa [add_sub_cancel_right, mul_comm] using
        upper_step ((r : ℝ) + 1) ((b : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) r])
          (by linarith [Nat.cast_nonneg (α := ℝ) b])
termination_by r + b
decreasing_by all_goals omega

/-- A scaled lower bound on states with at most `100 * k^2` cards. -/
private noncomputable def lower (k x s : ℝ) : ℝ := 3 * k * x + x^2 + s / 10 - 9 * k^2

private theorem lower_step (k R B : ℝ) (hk : 0 ≤ k) (hx : |B - R| < k)
    (hs : 80 * k^2 < R + B) :
    lower k (B - R) (R + B) * (R + B) ≤
      R * lower k (B - (R - 1)) (R - 1 + B) +
      B * lower k (B - 1 - R) (R + (B - 1)) := by
  have hx' : (B - R)^2 ≤ k^2 := by
    rw [← sq_abs (B - R)]
    exact (sq_le_sq₀ (abs_nonneg _) hk).mpr hx.le
  have hmul := mul_nonneg hk (sub_nonneg.mpr ((le_abs_self (B - R)).trans hx.le))
  unfold lower
  nlinarith only [hx', hmul, hs, sq_nonneg k]

private theorem lower_bound (k : ℝ) (hk : 1 ≤ k) (r b : ℕ)
    (hs : (r : ℝ) + b ≤ 100 * k^2) (hx : |(b : ℝ) - r| ≤ 2 * k) :
    lower k ((b : ℝ) - r) ((r : ℝ) + b) ≤ 6 * k * fDelta 0 r b := by
  have hk₀ : 0 ≤ k := by linarith
  have hstop := stop_bound r b
  have hzero := zero_bound r b
  have hmax : (b : ℝ) - r + |(b : ℝ) - r| ≤ 2 * fDelta 0 r b := by
    by_cases h : 0 ≤ (b : ℝ) - r
    · rw [abs_of_nonneg h]
      linarith
    · rw [abs_of_neg (lt_of_not_ge h)]
      linarith
  have hst := mul_le_mul_of_nonneg_left hmax (show 0 ≤ 3 * k by positivity)
  by_cases hxk : |(b : ℝ) - r| < k
  · have hsq : ((b : ℝ) - r)^2 ≤ k^2 := by
      rw [← sq_abs ((b : ℝ) - r)]
      exact (sq_le_sq₀ (abs_nonneg _) hk₀).mpr hxk.le
    by_cases hsk : (r : ℝ) + b ≤ 80 * k^2
    · have hpos := mul_nonneg hk₀ (abs_nonneg ((b : ℝ) - r))
      unfold lower
      nlinarith only [hst, hpos, hsq, hsk]
    · have hks : k ≤ 80 * k^2 := by
        nlinarith only [mul_nonneg hk₀ (show 0 ≤ 80 * k - 1 by linarith)]
      have hr : r ≠ 0 := by
        intro hr
        subst r
        simp only [Nat.cast_zero, zero_add, sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b)] at hxk hsk
        exact hsk (hxk.le.trans hks)
      have hb : b ≠ 0 := by
        intro hb
        subst b
        simp only [Nat.cast_zero, add_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)] at hxk hsk
        exact hsk (hxk.le.trans hks)
      cases r with
      | zero => contradiction
      | succ r =>
        cases b with
        | zero => contradiction
        | succ b =>
          push_cast at hs hxk hsk ⊢
          let R : ℝ := (r : ℝ) + 1
          let B : ℝ := (b : ℝ) + 1
          change R + B ≤ 100 * k^2 at hs
          change |B - R| < k at hxk
          change ¬ R + B ≤ 80 * k^2 at hsk
          change lower k (B - R) (R + B) ≤ 6 * k * fDelta 0 (r + 1) (b + 1)
          have hR : 0 ≤ R := by dsimp [R]; positivity
          have hB : 0 ≤ B := by dsimp [B]; positivity
          have hS : 0 < R + B := by dsimp [R, B]; positivity
          have hR' : R - 1 = (r : ℝ) := by simp [R]
          have hB' : B - 1 = (b : ℝ) := by simp [B]
          have hx' := abs_lt.mp hxk
          have ih₁ := lower_bound k hk r (b + 1)
            (by push_cast; change (r : ℝ) + B ≤ _; linarith)
            (by push_cast; change |B - (r : ℝ)| ≤ _; rw [← hR', abs_le]; constructor <;> linarith [hx'.1, hx'.2])
          have ih₂ := lower_bound k hk (r + 1) b
            (by push_cast; change R + (b : ℝ) ≤ _; linarith)
            (by push_cast; change |(b : ℝ) - R| ≤ _; rw [← hB', abs_le]; constructor <;> linarith [hx'.1, hx'.2])
          push_cast at ih₁ ih₂
          change lower k (B - (r : ℝ)) ((r : ℝ) + B) ≤ 6 * k * fDelta 0 r (b + 1) at ih₁
          change lower k ((b : ℝ) - R) (R + (b : ℝ)) ≤ 6 * k * fDelta 0 (r + 1) b at ih₂
          rw [← hR'] at ih₁
          rw [← hB'] at ih₂
          apply (mul_le_mul_iff_left₀ hS).mp
          calc
            lower k (B - R) (R + B) * (R + B) ≤
                R * lower k (B - (R - 1)) (R - 1 + B) +
                  B * lower k (B - 1 - R) (R + (B - 1)) :=
              lower_step k R B hk₀ hxk (lt_of_not_ge hsk)
            _ ≤ R * (6 * k * fDelta 0 r (b + 1)) + B * (6 * k * fDelta 0 (r + 1) b) :=
              add_le_add (mul_le_mul_of_nonneg_left ih₁ hR) (mul_le_mul_of_nonneg_left ih₂ hB)
            _ = (6 * k * (R / (R + B) * fDelta 0 r (b + 1) +
                B / (R + B) * fDelta 0 (r + 1) b)) * (R + B) := by
              field_simp
            _ ≤ (6 * k * fDelta 0 (r + 1) (b + 1)) * (R + B) := by
              apply mul_le_mul_of_nonneg_right _ hS.le
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [fDelta.eq_4]
              exact le_max_right _ _
  · have hp := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hxk)) (sub_nonneg.mpr hx)
    have hsq := sq_abs ((b : ℝ) - r)
    unfold lower
    nlinarith only [hst, hp, hsq, hs]
termination_by r + b
decreasing_by all_goals omega

private theorem asymptotic : type_of% @OMA.S_mse_1463216.main := by
  intro d
  obtain ⟨N, hN⟩ := exists_nat_ge (100 * (1 + 6 * |(d : ℝ)|)^2)
  refine ⟨1 / 120, 3, by norm_num, by norm_num, N, ?_⟩
  intro n hn hd
  let r := ((n : ℤ) + d).toNat
  have hrz : (r : ℤ) = (n : ℤ) + d := Int.toNat_of_nonneg hd
  have hr : (r : ℝ) = (n : ℝ) + (d : ℝ) := by exact_mod_cast hrz
  have hn' : 100 * (1 + 6 * |(d : ℝ)|)^2 ≤ (n : ℝ) :=
    hN.trans (by exact_mod_cast hn)
  have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hr₀ : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have hs : 0 ≤ (r : ℝ) + n := by positivity
  have ha := abs_nonneg (d : ℝ)
  have hda := le_abs_self (d : ℝ)
  have hna : |(d : ℝ)| ≤ (n : ℝ) := by
    nlinarith only [hn', ha, sq_nonneg |(d : ℝ)|]
  have hdsq : (d : ℝ)^2 ≤ (n : ℝ) := by
    nlinarith only [hn', ha, sq_nonneg |(d : ℝ)|, sq_abs (d : ℝ)]
  have he : (n : ℝ) - r = -(d : ℝ) := by linarith
  have hv : gameValue r n = fDelta 0 r n + (d : ℝ) := by
    unfold gameValue
    rw [show (r : ℤ) - (n : ℤ) = d by omega, shift]
  change 1 / 120 * Real.sqrt n ≤ gameValue r n ∧ gameValue r n ≤ 3 * Real.sqrt n
  rw [hv]
  constructor
  · let k := Real.sqrt ((r : ℝ) + n) / 10
    have hk₀ : 0 ≤ k := by dsimp [k]; positivity
    have hk₂ : (r : ℝ) + n = 100 * k^2 := by
      dsimp [k]
      nlinarith only [Real.sq_sqrt hs]
    have hk : 1 + 6 * |(d : ℝ)| ≤ k := by
      apply (sq_le_sq₀ (by positivity) hk₀).mp
      linarith only [hn', hk₂, hr₀]
    have hsmall : |(n : ℝ) - r| ≤ 2 * k := by
      rw [he, abs_neg]
      linarith
    have hl := lower_bound k (by linarith) r n hk₂.le hsmall
    rw [he, hk₂] at hl
    unfold lower at hl
    have hdiv : k / 6 + (d : ℝ) / 2 ≤ fDelta 0 r n + (d : ℝ) := by
      apply (mul_le_mul_iff_left₀ (show 0 < 6 * k by linarith)).mp
      nlinarith only [hl, sq_nonneg (d : ℝ)]
    have hdk : -(k / 6) ≤ (d : ℝ) := by linarith [neg_abs_le (d : ℝ)]
    have hkroot : Real.sqrt n ≤ 10 * k := by
      have hh := Real.sqrt_le_sqrt (show (n : ℝ) ≤ (r : ℝ) + n by linarith)
      dsimp [k]
      linarith
    linarith
  · have hdroot : (d : ℝ) ≤ Real.sqrt n := by
      refine hda.trans ((sq_le_sq₀ ha (Real.sqrt_nonneg _)).mp ?_)
      rwa [sq_abs, Real.sq_sqrt hn₀]
    have hup := upper_bound r n
    unfold upper at hup
    rw [he, neg_sq] at hup
    have hs₂ : (d : ℝ)^2 + ((r : ℝ) + n) ≤ 4 * (n : ℝ) := by linarith
    have hroot : Real.sqrt ((d : ℝ)^2 + ((r : ℝ) + n)) ≤ 2 * Real.sqrt n := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hn₀]
      linarith
    linarith

end OMA.CardBounds

theorem OMA.solution : type_of% @OMA.S_mse_1463216.main :=
  OMA.CardBounds.asymptotic
