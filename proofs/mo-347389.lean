import OMAStatements.S_mo_347389

open OMA.S_mo_347389
open Matrix

namespace OMA.Mo347389

variable {n : ℕ}

def d (A B : Mat n) : ℝ := (A * B.transpose).trace

def q (W A B : Mat n) : ℝ := (W * (A * A - A * B - B * B)).trace

lemma d_sym (A B : Mat n) : d A B = d B A := by
  unfold d
  rw [← Matrix.trace_transpose (A * B.transpose)]
  simp

lemma d_nonneg (A : Mat n) : 0 ≤ d A A := by
  unfold d Matrix.trace
  exact Finset.sum_nonneg fun i _ => by
    change 0 ≤ ∑ j : Fin n, A i j * A i j
    exact Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j)

lemma tr_bound (W A B : Mat n) (hW : orthogonal W) :
    2 * |(W * (A * B)).trace| ≤ d A A + d B B := by
  let C := (B * W).transpose
  have hc : d C C = d B B := by
    dsimp [C, d]
    rw [Matrix.transpose_transpose, Matrix.trace_mul_comm, Matrix.transpose_mul, mul_assoc B W,
      ← mul_assoc W, hW.2, one_mul]
  have ht : (W * (A * B)).trace = d A C := by
    simp only [d, C, Matrix.transpose_transpose]
    rw [Matrix.trace_mul_comm, mul_assoc]
  have hp := d_nonneg (A + C)
  have hm := d_nonneg (A - C)
  simp only [d, Matrix.transpose_add, Matrix.transpose_sub, add_mul, mul_add,
    sub_mul, mul_sub, Matrix.trace_add, Matrix.trace_sub] at hp hm
  change 0 ≤ d A A + d C A + (d A C + d C C) at hp
  change 0 ≤ d A A - d C A - (d A C - d C C) at hm
  rw [d_sym C A, hc] at hp hm
  rw [ht]
  rcases le_total 0 (d A C) with h | h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_nonpos h]; linarith

lemma sqrt_five : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)

lemma q_bound (W A B : Mat n) (hW : orthogonal W) :
    |q W A B| ≤ Real.sqrt 5 / 2 * (d A A + d B B) := by
  let r := Real.sqrt 5
  let b := (r - 1) / 2
  have hr : r ^ 2 = 5 := sqrt_five
  have hrp : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hb : b ^ 2 + b = 1 := by dsimp [b]; nlinarith
  let P := A + b • B
  let R := b • A - B
  have he : r * q W A B =
      (b + 1)^2 * (W * (P * R)).trace + (W * (R * P)).trace := by
    simp only [q, P, R, add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul]
    have h₁ : b * (b + 1)^2 + b = r := by
      have hh := congrArg (fun x : ℝ => x * b) hb
      dsimp [b] at *
      nlinarith only [hb, hh]
    have h₂ : (b + 1)^2 - b^2 = r := by dsimp [b]; ring
    have h₃ : (b + 1)^2 * b^2 = 1 := by
      calc
        _ = (b^2 + b)^2 := by ring
        _ = 1 := by rw [hb]; norm_num
    linear_combination
      ((W * (A * A)).trace - (W * (B * B)).trace) * (-h₁) +
      (W * (A * B)).trace * h₂ - (W * (B * A)).trace * h₃
  have hd : d P P + d R R = (1 + b^2) * (d A A + d B B) := by
    simp only [d, P, R, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
      add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    ring
  have h₄ : ((b + 1)^2 + 1) * (1 + b^2) = r^2 := by
    rw [hr]
    have hh := congrArg (fun x : ℝ => x * (b^2 + 3*b + 4)) hb
    nlinarith only [hb, hh]
  have hh := tr_bound W P R hW
  have hi := tr_bound W R P hW
  have hj := abs_add_le ((b + 1)^2 * (W * (P * R)).trace) ((W * (R * P)).trace)
  rw [← he] at hj
  simp only [abs_mul, abs_of_pos hrp, abs_of_nonneg (sq_nonneg (b + 1))] at hj
  change |q W A B| ≤ r / 2 * _
  apply le_of_not_gt
  intro hlt
  apply (not_lt_of_ge ?_) (mul_lt_mul_of_pos_left hlt hrp)
  calc
    r * |q W A B| ≤ (b + 1)^2 * |(W * (P * R)).trace| + |(W * (R * P)).trace| := hj
    _ ≤ (b + 1)^2 * ((d P P + d R R)/2) + (d P P + d R R)/2 := by
      exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)) (by linarith)
    _ = r * (r / 2 * (d A A + d B B)) := by
      rw [hd]
      linear_combination (d A A + d B B) / 2 * h₄

def gradA (X Y : Mat n) : Mat n := Y - X + X * Y * X.transpose

def gradB (X Y : Mat n) : Mat n := -(Y + X + Y.transpose * X * Y)

set_option maxHeartbeats 2000000 in
lemma grad_values (X Y : Mat n) (hx : orthogonal X) (hy : orthogonal Y) :
    let W := Y.transpose * X.transpose
    let G := gradA X Y
    let H := gradB X Y
    let T := d G G + d H H
    q W X Y = -(n : ℝ) ∧ T ≤ 10 * n ∧ q W G H = -T / 2 := by
  dsimp only
  have xx (M : Mat n) : X * (Xᵀ * M) = M := by rw [← mul_assoc, hx.2, one_mul]
  have XX (M : Mat n) : Xᵀ * (X * M) = M := by rw [← mul_assoc, hx.1, one_mul]
  have yy (M : Mat n) : Y * (Yᵀ * M) = M := by rw [← mul_assoc, hy.2, one_mul]
  have YY (M : Mat n) : Yᵀ * (Y * M) = M := by rw [← mul_assoc, hy.1, one_mul]
  have hw0 : (Y * (Xᵀ)).trace = (Xᵀ * (Y)).trace := by
    simpa only [mul_assoc, hx.1, hx.2, hy.1, hy.2, xx, XX, yy, YY, one_mul, mul_one] using
      (Matrix.trace_mul_comm (Y) (Xᵀ))
  have hw1 : (X * (Yᵀ)).trace = (Xᵀ * (Y)).trace := by
    calc
      _ = (Yᵀ * (X)).trace := by
        simpa only [mul_assoc, hx.1, hx.2, hy.1, hy.2, xx, XX, yy, YY, one_mul, mul_one] using
          (Matrix.trace_mul_comm (X) (Yᵀ))
      _ = _ := by
        simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc] using
          (Matrix.trace_transpose (Xᵀ * (Y)))
  have hw2 : (Yᵀ * (X)).trace = (Xᵀ * (Y)).trace := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc] using
      (Matrix.trace_transpose (Xᵀ * (Y)))
  have hw3 : (Y * (X * (Yᵀ * (Xᵀ)))).trace = (Xᵀ * (Yᵀ * (X * (Y)))).trace := by
    calc
      _ = (Yᵀ * (Xᵀ * (Y * (X)))).trace := by
        simpa only [mul_assoc, hx.1, hx.2, hy.1, hy.2, xx, XX, yy, YY, one_mul, mul_one] using
          (Matrix.trace_mul_comm (Y * (X)) (Yᵀ * (Xᵀ)))
      _ = _ := by
        simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc] using
          (Matrix.trace_transpose (Xᵀ * (Yᵀ * (X * (Y)))))
  have hw4 : (X * (X * (Yᵀ * (Xᵀ)))).trace = (Xᵀ * (Y)).trace := by
    calc
      _ = (Yᵀ * (X)).trace := by
        simpa only [mul_assoc, hx.1, hx.2, hy.1, hy.2, xx, XX, yy, YY, one_mul, mul_one] using
          (Matrix.trace_mul_comm (X * (X)) (Yᵀ * (Xᵀ)))
      _ = _ := by
        simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc] using
          (Matrix.trace_transpose (Xᵀ * (Y)))
  have hw5 : (X * (Y * (Xᵀ * (Yᵀ)))).trace = (Xᵀ * (Yᵀ * (X * (Y)))).trace := by
    simpa only [mul_assoc, hx.1, hx.2, hy.1, hy.2, xx, XX, yy, YY, one_mul, mul_one] using
      (Matrix.trace_mul_comm (X * (Y)) (Xᵀ * (Yᵀ)))
  have hw6 : (X * (Y * (Xᵀ * (Xᵀ)))).trace = (Xᵀ * (Y)).trace := by
    simpa only [mul_assoc, hx.1, hx.2, hy.1, hy.2, xx, XX, yy, YY, one_mul, mul_one] using
      (Matrix.trace_mul_comm (X * (Y)) (Xᵀ * (Xᵀ)))
  have hw7 : (X * (Yᵀ * (Xᵀ * (Y)))).trace = (Xᵀ * (Yᵀ * (X * (Y)))).trace := by
    calc
      _ = (Yᵀ * (Xᵀ * (Y * (X)))).trace := by
        simpa only [mul_assoc, hx.1, hx.2, hy.1, hy.2, xx, XX, yy, YY, one_mul, mul_one] using
          (Matrix.trace_mul_comm (X) (Yᵀ * (Xᵀ * (Y))))
      _ = _ := by
        simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc] using
          (Matrix.trace_transpose (Xᵀ * (Yᵀ * (X * (Y)))))
  have hw8 : (Yᵀ * (X * (Y * (Xᵀ)))).trace = (Xᵀ * (Yᵀ * (X * (Y)))).trace := by
    simpa only [mul_assoc, hx.1, hx.2, hy.1, hy.2, xx, XX, yy, YY, one_mul, mul_one] using
      (Matrix.trace_mul_comm (Yᵀ * (X * (Y))) (Xᵀ))
  have hw9 : (Yᵀ * (Xᵀ * (Y * (Y)))).trace = (Xᵀ * (Y)).trace := by
    simpa only [mul_assoc, hx.1, hx.2, hy.1, hy.2, xx, XX, yy, YY, one_mul, mul_one] using
      (Matrix.trace_mul_comm (Yᵀ) (Xᵀ * (Y * (Y))))
  have hw10 : (Yᵀ * (Xᵀ * (Y * (X)))).trace = (Xᵀ * (Yᵀ * (X * (Y)))).trace := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc] using
      (Matrix.trace_transpose (Xᵀ * (Yᵀ * (X * (Y)))))
  have hw11 : (Yᵀ * (Yᵀ * (X * (Y)))).trace = (Xᵀ * (Y)).trace := by
    calc
      _ = (Yᵀ * (X)).trace := by
        simpa only [mul_assoc, hx.1, hx.2, hy.1, hy.2, xx, XX, yy, YY, one_mul, mul_one] using
          (Matrix.trace_mul_comm (Yᵀ) (Yᵀ * (X * (Y))))
      _ = _ := by
        simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc] using
          (Matrix.trace_transpose (Xᵀ * (Y)))
  have hw12 : (Yᵀ * (Xᵀ * (Y * (X * (Y * (Xᵀ)))))).trace =
      (Xᵀ * (Yᵀ * (Xᵀ * (Y * (X * (Y)))))).trace := by
    simpa only [mul_assoc, hx.1, hx.2, hy.1, hy.2, xx, XX, yy, YY, one_mul, mul_one] using
      (Matrix.trace_mul_comm (Yᵀ * (Xᵀ * (Y * (X * (Y))))) (Xᵀ))
  have hw13 : (Yᵀ * (Xᵀ * (Yᵀ * (X * (Y * (Y)))))).trace =
      (Xᵀ * (Yᵀ * (X * (Y)))).trace := by
    simpa only [mul_assoc, hx.1, hx.2, hy.1, hy.2, xx, XX, yy, YY, one_mul, mul_one] using
      (Matrix.trace_mul_comm (Yᵀ) (Xᵀ * (Yᵀ * (X * (Y * (Y))))))
  have hw14 : (Yᵀ * (Xᵀ * (Yᵀ * (X * (Y * (X)))))).trace =
      (Xᵀ * (Yᵀ * (Xᵀ * (Y * (X * (Y)))))).trace := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc] using
      (Matrix.trace_transpose (Xᵀ * (Yᵀ * (Xᵀ * (Y * (X * (Y)))))))
  have hw15 : (Yᵀ * (Xᵀ * (Yᵀ * (X * (X * (Y)))))).trace = (Xᵀ * (Y)).trace := by
    calc
      _ = (Yᵀ * (X)).trace := by
        simpa only [mul_assoc, hx.1, hx.2, hy.1, hy.2, xx, XX, yy, YY, one_mul, mul_one] using
          (Matrix.trace_mul_comm (Yᵀ * (Xᵀ)) (Yᵀ * (X * (X * (Y)))))
      _ = _ := by
        simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc] using
          (Matrix.trace_transpose (Xᵀ * (Y)))
  have htrace : (1 : Mat n).trace = (n : ℝ) := by simp
  have hb : (Xᵀ * (Yᵀ * (X * Y))).trace ≤ (n : ℝ) := by
    have hu : orthogonal (Xᵀ * Yᵀ) := by
      constructor <;> simp only [Matrix.transpose_mul, Matrix.transpose_transpose] <;>
        simp [mul_assoc, xx, XX, yy, YY, hx.1, hx.2, hy.1, hy.2]
    have h := tr_bound (Xᵀ * Yᵀ) X Y hu
    have hdX : d X X = (n : ℝ) := by simp [d, hx.2, htrace]
    have hdY : d Y Y = (n : ℝ) := by simp [d, hy.2, htrace]
    simp only [hdX, hdY, mul_assoc] at h
    linarith [le_abs_self ((Xᵀ * (Yᵀ * (X * Y))).trace)]
  simp only [q, d, gradA, gradB, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_neg,
    Matrix.transpose_mul, Matrix.transpose_transpose, mul_add, add_mul, sub_mul, mul_sub,
    neg_mul, mul_neg, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg, mul_assoc,
    hx.1, hx.2, hy.1, hy.2, xx, XX, yy, YY, one_mul, mul_one, hw0, hw1, hw2, hw3,
    hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15, htrace]
  exact ⟨by ring, by linarith, by ring⟩

def mix (W A B E F : Mat n) : ℝ :=
  (W * (A * E + E * A - A * F - E * B - B * F - F * B)).trace

lemma trace_rot (A B C : Mat n) : (A * (B * C)).trace = (C * (A * B)).trace := by
  rw [← mul_assoc, Matrix.trace_mul_comm]

lemma expand_q (W A B E F : Mat n) :
    q W (A + E) (B + F) = q W A B + q W E F + mix W A B E F := by
  simp only [q, mix, mul_add, add_mul, sub_mul, mul_sub, Matrix.trace_add, Matrix.trace_sub]
  ring

lemma mix_grad (X Y E F : Mat n) (hx : orthogonal X) (hy : orthogonal Y) :
    mix (Yᵀ * Xᵀ) X Y E F = d E (gradA X Y) + d F (gradB X Y) := by
  set W := Yᵀ * Xᵀ with hW
  have wx : W * X = Yᵀ := by rw [hW, mul_assoc, hx.1, mul_one]
  have yw : Y * W = Xᵀ := by rw [hW, ← mul_assoc, hy.2, one_mul]
  have xw : X * W = (X * Y * Xᵀ)ᵀ := by simp [hW, mul_assoc]
  have wy : W * Y = (Yᵀ * X * Y)ᵀ := by simp [hW, mul_assoc]
  simp only [mix, mul_add, mul_sub, Matrix.trace_add, Matrix.trace_sub]
  rw [trace_rot W X E, trace_rot W X F, trace_rot W Y F]
  rw [show (W * (E * X)).trace = (E * (X * W)).trace by
    rw [trace_rot, ← mul_assoc, Matrix.trace_mul_comm]]
  rw [show (W * (E * Y)).trace = (E * (Y * W)).trace by
    rw [trace_rot, ← mul_assoc, Matrix.trace_mul_comm]]
  rw [show (W * (F * Y)).trace = (F * (Y * W)).trace by
    rw [trace_rot, ← mul_assoc, Matrix.trace_mul_comm]]
  simp only [wx, yw, xw, wy, d, gradA, gradB, Matrix.transpose_add,
    Matrix.transpose_sub, Matrix.transpose_neg, mul_add, mul_sub, mul_neg,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg]
  ring

lemma weighted_bounds (W E F G H : Mat n) (hW : orthogonal W)
    (s k : ℝ) (hs : s = Real.sqrt 5 / 2)
    (hp : 0 ≤ 1 + k*s) (hm : 0 ≤ 1 - k*s) :
    0 ≤ 2*s*(1-k^2*s^2) *
      (d E E + d F F - k*q W E F - k*(d E G + d F H)) +
      (k^2/2)*s*(d G G + d H H + k*q W G H) := by
  let U (a : ℝ) := a • E - (k/2) • G
  let V (a : ℝ) := a • F - (k/2) • H
  have h₁ (a : ℝ) : 0 ≤ s*(d (U a) (U a) + d (V a) (V a)) +
      q W (U a) (V a) := by
    have h := q_bound W (U a) (V a) hW
    rw [← hs] at h
    linarith [neg_abs_le (q W (U a) (V a))]
  have h₂ (a : ℝ) : 0 ≤ s*(d (U a) (U a) + d (V a) (V a)) -
      q W (U a) (V a) := by
    have h := q_bound W (U a) (V a) hW
    rw [← hs] at h
    linarith [le_abs_self (q W (U a) (V a))]
  have h₃ (a : ℝ) :
      d (U a) (U a) + d (V a) (V a) =
      a^2*(d E E + d F F) - a*k*(d E G + d F H) + (k/2)^2*(d G G + d H H) := by
    have he := d_sym G E
    have hf := d_sym H F
    simp only [d, U, V, Matrix.transpose_sub, Matrix.transpose_smul, mul_sub, sub_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul] at *
    rw [he, hf]
    ring
  have h₄ (a : ℝ) : q W (U a) (V a) =
      a^2*q W E F - a*(k/2)*mix W E F G H + (k/2)^2*q W G H := by
    simp only [q, mix, U, V, mul_sub, sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    ring
  have hh := add_nonneg (mul_nonneg hp (h₁ (1-k*s))) (mul_nonneg hm (h₂ (1+k*s)))
  simp only [h₃, h₄] at hh
  linear_combination hh

lemma lower (A B X Y : Mat n) (h : A^2 - A*B - B^2 = 0)
    (hx : orthogonal X) (hy : orthogonal Y) :
    (n : ℝ) * (1 - 2 / Real.sqrt 5) ≤ frobSq (A-X) + frobSq (B-Y) := by
  let r := Real.sqrt 5
  let s := r/2
  let k := 2 - 4*r/5
  have hr : r^2 = 5 := sqrt_five
  have hrp : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hlo : 2 < r := by nlinarith
  have hhi : r < 5/2 := by nlinarith
  have hk : 0 < k := by dsimp [k]; linarith
  have hs : 0 < s := by dsimp [s]; positivity
  have hks : k*s = r-2 := by
    dsimp [k, s]
    linear_combination -(2/5) * hr
  have hplus : 0 < 1+k*s := by rw [hks]; linarith
  have hminus : 0 < 1-k*s := by rw [hks]; linarith
  have hc : 0 < 2*s*(1-k^2*s^2) := by
    rw [show 1-k^2*s^2 = (1+k*s)*(1-k*s) by ring]
    positivity
  have hkr : k/2 = 1 - 2/r := by
    dsimp [k]
    field_simp [ne_of_gt hrp]
    linear_combination -4 * hr
  let W := Yᵀ * Xᵀ
  let E := A-X
  let F := B-Y
  let G := gradA X Y
  let H := gradB X Y
  let T := d G G + d H H
  have hw : orthogonal W := by
    constructor <;> simp only [W, Matrix.transpose_mul, Matrix.transpose_transpose]
    · rw [mul_assoc, ← mul_assoc Y, hy.2, one_mul, hx.2]
    · rw [mul_assoc, ← mul_assoc Xᵀ, hx.1, one_mul, hy.1]
  obtain ⟨hb, ht, hg⟩ := grad_values X Y hx hy
  change q W X Y = -(n : ℝ) at hb
  change T ≤ 10 * n at ht
  change q W G H = -T/2 at hg
  have hz : q W A B = 0 := by
    unfold q
    rw [← pow_two A, ← pow_two B, h, mul_zero, Matrix.trace_zero]
  have hsum : q W E F + (d E G + d F H) = n := by
    have hh := expand_q W X Y E F
    rw [show X + E = A by dsimp [E]; abel, show Y + F = B by dsimp [F]; abel,
      hz, hb, mix_grad X Y E F hx hy] at hh
    linarith
  have hh := weighted_bounds W E F G H hw s k rfl hplus.le hminus.le
  rw [hg] at hh
  have hf : 0 ≤ (k^2/2)*s*(1-k/2) := by
    apply mul_nonneg (mul_nonneg (by positivity) hs.le)
    dsimp [k]
    linarith
  have hi := mul_le_mul_of_nonneg_left ht hf
  have hj : k/2*(10-5*k) = 1-k^2*s^2 := by
    have hss : s^2 = 5/4 := by dsimp [s]; nlinarith only [hr]
    rw [hss]
    dsimp [k]
    linear_combination -(4/5) * hr
  have hh' : 0 ≤ (2*s*(1-k^2*s^2)) * (d E E + d F F - (n : ℝ)*(k/2)) := by
    calc
      0 ≤ 2*s*(1-k^2*s^2) * (d E E + d F F - k*q W E F - k*(d E G+d F H)) +
          (k^2/2)*s*(T+k*(-T/2)) := hh
      _ ≤ 2*s*(1-k^2*s^2) * (d E E + d F F - k*(n : ℝ)) +
          ((k^2/2)*s*(1-k/2))*(10*n) := by
        have hleft : d E E + d F F - k*q W E F - k*(d E G+d F H) =
            d E E + d F F - k*(n : ℝ) := by linear_combination -k * hsum
        rw [hleft]
        apply add_le_add_right
        linear_combination hi
      _ = _ := by linear_combination (k*s*(n : ℝ)) * hj
  change (n : ℝ) * (1 - 2/r) ≤ d E E + d F F
  rw [← hkr]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh' hc)

lemma attain (n : ℕ) :
    ∃ A B X Y : Mat n, A ^ 2 - A*B - B^2 = 0 ∧ orthogonal X ∧ orthogonal Y ∧
      (n : ℝ)*(1 - 2/Real.sqrt 5) = frobSq (A-X) + frobSq (B-Y) := by
  let r := Real.sqrt 5
  have hr : r^2 = 5 := sqrt_five
  have hrp : 0 < r := Real.sqrt_pos.2 (by norm_num)
  let a := (1+3*r/5)/2
  let b := (1+r/5)/2
  have hab : a*a - a*b - b*b = 0 := by
    dsimp [a, b]
    linear_combination hr / 20
  have hone : orthogonal (1 : Mat n) := by simp [orthogonal]
  refine ⟨a • 1, b • 1, 1, 1, ?_, hone, hone, ?_⟩
  · simp only [pow_two, Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, ← sub_smul,
      show a*a - b*a - b*b = 0 by linear_combination hab, zero_smul]
  · have hs (c : ℝ) : c • (1 : Mat n) - 1 = (c-1) • (1 : Mat n) := by
      rw [sub_smul, one_smul]
    have hq : 2/r = 2*r/5 := by
      field_simp [ne_of_gt hrp]
      exact hr.symm
    change (n : ℝ)*(1 - 2/r) = _
    simp only [hs, frobSq, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, mul_one, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul]
    rw [hq]
    dsimp [a, b]
    linear_combination -(n : ℝ) * hr / 10

end OMA.Mo347389

theorem OMA.solution : type_of% @OMA.S_mo_347389.main := by
  intro n hn
  refine ⟨OMA.Mo347389.attain n, ?_⟩
  intro v hv
  obtain ⟨A, B, X, Y, h, hx, hy, rfl⟩ := hv
  exact OMA.Mo347389.lower A B X Y h hx hy
