import OMAStatements.S_mo_47675
open OMA.S_mo_47675
open Finset Filter Matrix
open scoped Topology BigOperators Matrix


private lemma gridDen (m : ℕ) : (m : ℝ) + L + R ≠ 0 := by
  have h : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  unfold L R
  linarith

private lemma gridLeft (m i : ℕ) :
    G m (-1) i = (999/1000 : ℝ) * G m 0 i := by
  have h : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h' : (-1 : ℝ) ≤ i := by linarith
  simp only [G, min_eq_left h, max_eq_right h, min_eq_left h', max_eq_right h', L]
  ring

private lemma gridRight (m i : ℕ) (hi : i ≤ m) :
    G m m i = b * G m (m+1) i := by
  have h : (i : ℝ) ≤ m := by exact_mod_cast hi
  have h' : (i : ℝ) ≤ (m : ℝ)+1 := by linarith
  simp only [G, min_eq_right h, max_eq_left h, min_eq_right h', max_eq_left h', R, b]
  ring

private lemma gridDiff (m k i : ℕ) :
    2 * G m k i - G m ((k : ℝ)-1) i - G m ((k : ℝ)+1) i =
      if i=k then 1 else 0 := by
  rcases lt_trichotomy i k with h | rfl | h
  · have h' : (i : ℝ) + 1 ≤ k := by exact_mod_cast (show i + 1 ≤ k by omega)
    have h₁ : (i : ℝ) ≤ (k : ℝ)-1 := by linarith
    have h₂ : (i : ℝ) ≤ k := by linarith
    have h₃ : (i : ℝ) ≤ (k : ℝ)+1 := by linarith
    simp only [if_neg h.ne, G, min_eq_right h₁, min_eq_right h₂, min_eq_right h₃,
      max_eq_left h₁, max_eq_left h₂, max_eq_left h₃]
    ring
  · have h₁ : (i : ℝ)-1 ≤ i := by linarith
    have h₂ : (i : ℝ) ≤ (i : ℝ)+1 := by linarith
    simp only [if_true, G, min_self, max_self, min_eq_left h₁, max_eq_right h₁,
      min_eq_right h₂, max_eq_left h₂]
    field_simp [gridDen m]
    <;> ring
  · have h' : (k : ℝ) + 1 ≤ i := by exact_mod_cast (show k + 1 ≤ i by omega)
    have h₁ : (k : ℝ)-1 ≤ i := by linarith
    have h₂ : (k : ℝ) ≤ i := by linarith
    simp only [if_neg h.ne', G, min_eq_left h₁, min_eq_left h₂, min_eq_left h',
      max_eq_right h₁, max_eq_right h₂, max_eq_right h']
    ring

private lemma recoverGrid (m : ℕ) (z : ℕ → ℝ) (left right : ℝ) :
    let u := recover m z left right
    (u (-1) - (999/1000 : ℝ)*u 0 = left) ∧ (u m-b*u (m+1) = right) ∧
    ∀ k : ℕ, k ≤ m → 2*u k-u (k-1)-u (k+1) = z k := by
  let w := fun i : ℕ => z i + (if i=0 then left else 0) - (if i=m then right/b else 0)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hb : b ≠ 0 := by norm_num [b]
  have hl : potential m w (-1) = (999/1000 : ℝ) * potential m w 0 := by
    simp only [potential, gridLeft, mul_assoc, mul_sum]
  have hr : potential m w m = b * potential m w (m+1) := by
    unfold potential
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [gridRight m i (by have := mem_range.mp hi; omega), mul_assoc]
  have hd (k : ℕ) (hk : k ≤ m) :
      2 * potential m w k - potential m w ((k : ℝ)-1) -
        potential m w ((k : ℝ)+1) = w k := by
    simp only [potential, mul_sum, ← sum_sub_distrib]
    calc
      _ = ∑ i ∈ range (m+1), (if i=k then w i else 0) := by
        apply sum_congr rfl
        intro i _
        rw [← mul_assoc, ← sub_mul, ← sub_mul, gridDiff]
        split <;> simp
      _ = w k := ?_
    simp [mem_range.mpr (show k < m+1 by omega)]
  change (recover m z left right (-1) - (999/1000 : ℝ)*recover m z left right 0 = left) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · change (potential m w (-1) + _ - _) - _ * (potential m w 0 + _ - _) = left
    simp only [if_true, if_neg (by linarith : (-1 : ℝ) ≠ m+1),
      if_neg (by norm_num : (0 : ℝ) ≠ -1), if_neg (by linarith : (0 : ℝ) ≠ m+1)]
    rw [hl]
    ring
  · change (potential m w m + _ - _) - b * (potential m w (m+1) + _ - _) = right
    simp only [if_true, if_neg (by linarith : (m : ℝ) ≠ -1),
      if_neg (by linarith : (m : ℝ) ≠ m+1), if_neg (by linarith : (m : ℝ)+1 ≠ -1)]
    rw [hr]
    field_simp [hb]
    <;> ring
  · intro k hk
    have hk₀ : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk
    have hz : (k : ℝ)-1 = -1 ↔ k = 0 := by
      constructor
      · intro h
        have h' : (k : ℝ) = 0 := by linarith
        exact_mod_cast h'
      · rintro rfl
        simp
    have he : (k : ℝ)+1 = (m : ℝ)+1 ↔ k = m := by
      simpa only [add_left_inj, Nat.cast_inj]
    change 2 * (potential m w k + _ - _) - (potential m w ((k : ℝ)-1) + _ - _) -
      (potential m w ((k : ℝ)+1) + _ - _) = z k
    simp only [if_neg (by linarith : (k : ℝ) ≠ -1), if_neg (by linarith : (k : ℝ) ≠ m+1),
      if_neg (by linarith : (k : ℝ)-1 ≠ m+1), if_neg (by linarith : (k : ℝ)+1 ≠ -1), hz, he]
    dsimp [w] at hd
    linarith only [hd k hk]

private lemma powerSumRange (a c d : ℝ) (n : ℕ) :
    (∑ i ∈ range n, (a*(i:ℝ)^2+c*i+d)) = powerSum a c d n := by
  induction n with
  | zero => simp [powerSum]
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    unfold powerSum
    ring

private lemma powerSumShift (a c d : ℝ) (n p : ℕ) :
    (∑ i ∈ range p, (a*((n+i:ℕ):ℝ)^2+c*((n+i:ℕ):ℝ)+d)) =
      powerSum a c d (n+p : ℕ) - powerSum a c d n := by
  rw [← powerSumRange, ← powerSumRange, sum_range_add]
  ring

private lemma covFast (m k l : ℕ) (hkl : k ≤ l) (hlm : l ≤ m) :
    cov m k l = fast m k l := by
  let U := (m : ℝ)+R
  let D := (m : ℝ)+L+R
  let g := fun j i : ℕ => (L + min (j : ℝ) i) * (U - max (j : ℝ) i)
  have he (j i : ℕ) : G m j i = g j i / D := rfl
  have h₁ : ∑ i ∈ range (k+1), g k i * g l i =
      (U-k)*(U-l)*powerSum 1 (2*L) (L^2) ((k+1 : ℕ):ℝ) := by
    rw [← powerSumRange, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hik : (i : ℝ) ≤ k := by exact_mod_cast (show i ≤ k by simpa using mem_range.mp hi)
    have hkl' : (k : ℝ) ≤ l := by exact_mod_cast hkl
    have hil := hik.trans hkl'
    simp only [g, min_eq_right hik, max_eq_left hik, min_eq_right hil, max_eq_left hil]
    ring
  have h₂ : ∑ i ∈ range (l-k), g k (k+1+i) * g l (k+1+i) =
      (k+L)*(U-l)*(powerSum (-1) (U-L) (U*L) ((l+1:ℕ):ℝ) -
        powerSum (-1) (U-L) (U*L) ((k+1:ℕ):ℝ)) := by
    conv_rhs => rw [show l+1 = (k+1)+(l-k) by omega, ← powerSumShift, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have hk : (k : ℝ) ≤ ((k+1+i : ℕ):ℝ) := by exact_mod_cast (show k ≤ k+1+i by omega)
    have hl : ((k+1+i : ℕ):ℝ) ≤ l := by exact_mod_cast (show k+1+i ≤ l by omega)
    simp only [g, min_eq_left hk, max_eq_right hk, min_eq_right hl, max_eq_left hl]
    ring
  have h₃ : ∑ i ∈ range (m-l), g k (l+1+i) * g l (l+1+i) =
      (k+L)*(l+L)*(powerSum 1 (-2*U) (U^2) ((m+1:ℕ):ℝ) -
        powerSum 1 (-2*U) (U^2) ((l+1:ℕ):ℝ)) := by
    conv_rhs => rw [show m+1 = (l+1)+(m-l) by omega, ← powerSumShift, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hk : (k : ℝ) ≤ ((l+1+i : ℕ):ℝ) := by exact_mod_cast (show k ≤ l+1+i by omega)
    have hl : (l : ℝ) ≤ ((l+1+i : ℕ):ℝ) := by exact_mod_cast (show l ≤ l+1+i by omega)
    simp only [g, min_eq_left hk, max_eq_right hk, min_eq_left hl, max_eq_right hl]
    ring
  have hs : ∑ i ∈ range (m+1), g k i * g l i =
      (∑ i ∈ range (k+1), g k i * g l i) +
      (∑ i ∈ range (l-k), g k (k+1+i) * g l (k+1+i)) +
      (∑ i ∈ range (m-l), g k (l+1+i) * g l (l+1+i)) := by
    conv_lhs =>
      rw [show m+1 = (l+1)+(m-l) by omega, sum_range_add]
      congr
      · rw [show l+1 = (k+1)+(l-k) by omega, sum_range_add]
  have hk : (k : ℝ) ≤ m := by exact_mod_cast hkl.trans hlm
  have hl : (l : ℝ) ≤ m := by exact_mod_cast hlm
  have h0k : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h0l : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  unfold cov
  simp only [he, div_mul_div_comm, ← pow_two D, ← sum_div]
  rw [hs, h₁, h₂, h₃]
  simp only [G, g, Nat.cast_zero, Nat.cast_add, Nat.cast_one, min_eq_right h0k, min_eq_right h0l,
    max_eq_left h0k, max_eq_left h0l, min_eq_left hk, min_eq_left hl,
    max_eq_right hk, max_eq_right hl, add_zero, fast]
  dsimp [U, D]
  simp only [div_mul_div_comm, ← pow_two]
  ring

private lemma blendCov (m : ℕ) (u v : ℕ → ℝ) :
    blend m u v (cov m) =
      (∑ i ∈ range (m+1), filtered m u i * filtered m v i) +
        filtered m u 0 * filtered m v 0 + filtered m u m * filtered m v m / b^2 := by
  let S := range (m+1)
  have h (i : ℕ) :
      (∑ k ∈ S, u k * ∑ l ∈ S, v l * (G m k i * G m l i)) =
        filtered m u i * filtered m v i := by
    unfold filtered
    rw [sum_mul]
    apply sum_congr rfl
    intro k _
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro l _
    ring
  have hs : (∑ k ∈ S, u k * ∑ l ∈ S, v l * ∑ i ∈ S, G m k i * G m l i) =
      ∑ i ∈ S, filtered m u i * filtered m v i := by
    simp only [← h, mul_sum]
    calc
      _ = ∑ k ∈ S, ∑ i ∈ S, ∑ l ∈ S, u k * (v l * (G m k i * G m l i)) := by
        apply sum_congr rfl
        intro k _
        rw [sum_comm]
      _ = _ := sum_comm
  have hb : (∑ k ∈ S, u k * ∑ l ∈ S, v l * (G m k m * G m l m / b^2)) =
      (∑ k ∈ S, u k * ∑ l ∈ S, v l * (G m k m * G m l m)) / b^2 := by
    simp only [mul_div_assoc, sum_div]
  change (∑ k ∈ S, u k * ∑ l ∈ S, v l * cov m k l) = _
  dsimp only [S] at h hs hb ⊢
  simp only [cov, mul_add, sum_add_distrib, hs, hb, h]
  have h0 := h 0
  simp only [Nat.cast_zero] at h0
  rw [h0]

private noncomputable def gridU (t : ℝ) := 1+R*t
private noncomputable def gridV (t : ℝ) := 1/2+L*t
private noncomputable def gridW (t : ℝ) := 1/2+R*t
private noncomputable def gridQ (a c d t x : ℝ) := a*x*(x-t)*(2*x-t)/6 + c*x*(x-t)/2 + d*x
private noncomputable def gridQ₁ (t x : ℝ) := gridQ 1 (2*L*t) (L^2*t^2) t x
private noncomputable def gridQ₂ (t x : ℝ) := gridQ (-1) (1+(R-L)*t) (gridU t*L*t) t x
private noncomputable def gridQ₃ (t x : ℝ) := gridQ 1 (-2*gridU t) (gridU t^2) t x
private noncomputable def gridD (t : ℝ) := (1+(L+R)*t)^2

private lemma gridInvLimit : Tendsto (fun n : ℕ => (2*(n:ℝ))⁻¹) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  change Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) at h
  simpa only [_root_.mul_inv_rev, zero_mul] using h.mul_const (2:ℝ)⁻¹

private lemma gridRationalLimit (p : ℝ → ℝ) (hp : Continuous p) (a : ℝ → ℝ)
    (h : ∀ x : ℝ, 0 < x → a x = p x⁻¹ / gridD x⁻¹) :
    Tendsto (fun n : ℕ => a (2*(n:ℝ))) atTop (𝓝 (p 0)) := by
  have hc : ContinuousAt (fun t => p t / gridD t) 0 :=
    hp.continuousAt.div (by unfold gridD; fun_prop) (by simp [gridD])
  have ht := hc.tendsto.comp gridInvLimit
  simp only [Function.comp_def, gridD, mul_zero, add_zero, one_pow, div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact (h _ (by positivity)).symm

set_option maxHeartbeats 1500000 in
private lemma covLimitLL :
    Tendsto (fun n : ℕ => cov (2*n) 0 0 / (2*(n:ℝ))^1) atTop (𝓝 (L^2/3)) := by
  let p := fun t : ℝ => 2*t*L^2*gridU t^2 + L^2*(gridQ₃ t (1+t)-gridQ₃ t t) + t^3*L^2*R^2/b^2
  have hp : Continuous p := by
    dsimp [p, gridQ₁, gridQ₂, gridQ₃, gridQ, gridU, gridV, gridW]
    fun_prop
  have hav := gridRationalLimit p hp (fun x => fast x 0 0 / x^1) (by
    intro x hx
    dsimp [p, gridD, gridQ₁, gridQ₂, gridQ₃, gridQ, gridU, gridV, gridW, fast, powerSum]
    have hb : b ≠ 0 := by norm_num [b]
    have hd : x + L + R ≠ 0 := by unfold L R; linarith
    have hh : 1 + (L+R)*x⁻¹ = (x+L+R)/x := by
      field_simp [hx.ne']
      <;> ring
    rw [hh]
    simp only [div_div, div_pow]
    field_simp [hx.ne', hb, hd]
    <;> ring)
  have hp₀ : p 0 = (L^2/3 : ℝ) := by
    norm_num [p, gridQ₁, gridQ₂, gridQ₃, gridQ, gridU, gridV, gridW] <;> ring
  rw [hp₀] at hav
  apply hav.congr
  intro n
  rw [covFast (2*n) 0 0 (by omega) (by omega)]
  push_cast
  ring_nf

set_option maxHeartbeats 1500000 in
private lemma covLimitLR :
    Tendsto (fun n : ℕ => cov (2*n) 0 (2*n) / (2*(n:ℝ))^1) atTop (𝓝 (L*R/6)) := by
  let p := fun t : ℝ => 2*t^2*L^2*gridU t*R + L*R*(gridQ₂ t (1+t)-gridQ₂ t t) + t^2*L*(1+L*t)*R^2/b^2
  have hp : Continuous p := by
    dsimp [p, gridQ₁, gridQ₂, gridQ₃, gridQ, gridU, gridV, gridW]
    fun_prop
  have hav := gridRationalLimit p hp (fun x => fast x 0 x / x^1) (by
    intro x hx
    dsimp [p, gridD, gridQ₁, gridQ₂, gridQ₃, gridQ, gridU, gridV, gridW, fast, powerSum]
    have hb : b ≠ 0 := by norm_num [b]
    have hd : x + L + R ≠ 0 := by unfold L R; linarith
    have hh : 1 + (L+R)*x⁻¹ = (x+L+R)/x := by
      field_simp [hx.ne']
      <;> ring
    rw [hh]
    simp only [div_div, div_pow]
    field_simp [hx.ne', hb, hd]
    <;> ring)
  have hp₀ : p 0 = (L*R/6 : ℝ) := by
    norm_num [p, gridQ₁, gridQ₂, gridQ₃, gridQ, gridU, gridV, gridW] <;> ring
  rw [hp₀] at hav
  apply hav.congr
  intro n
  rw [covFast (2*n) 0 (2*n) (by omega) (by omega)]
  push_cast
  ring_nf

set_option maxHeartbeats 1500000 in
private lemma covLimitRR :
    Tendsto (fun n : ℕ => cov (2*n) (2*n) (2*n) / (2*(n:ℝ))^1) atTop (𝓝 (R^2/3)) := by
  let p := fun t : ℝ => R^2*gridQ₁ t (1+t) + t^3*L^2*R^2 + t*(1+L*t)^2*R^2/b^2
  have hp : Continuous p := by
    dsimp [p, gridQ₁, gridQ₂, gridQ₃, gridQ, gridU, gridV, gridW]
    fun_prop
  have hav := gridRationalLimit p hp (fun x => fast x x x / x^1) (by
    intro x hx
    dsimp [p, gridD, gridQ₁, gridQ₂, gridQ₃, gridQ, gridU, gridV, gridW, fast, powerSum]
    have hb : b ≠ 0 := by norm_num [b]
    have hd : x + L + R ≠ 0 := by unfold L R; linarith
    have hh : 1 + (L+R)*x⁻¹ = (x+L+R)/x := by
      field_simp [hx.ne']
      <;> ring
    rw [hh]
    simp only [div_div, div_pow]
    field_simp [hx.ne', hb, hd]
    <;> ring)
  have hp₀ : p 0 = (R^2/3 : ℝ) := by
    norm_num [p, gridQ₁, gridQ₂, gridQ₃, gridQ, gridU, gridV, gridW] <;> ring
  rw [hp₀] at hav
  apply hav.congr
  intro n
  rw [covFast (2*n) (2*n) (2*n) (by omega) (by omega)]
  push_cast
  ring_nf

set_option maxHeartbeats 1500000 in
private lemma covLimitLM :
    Tendsto (fun n : ℕ => cov (2*n) 0 n / (2*(n:ℝ))^2) atTop (𝓝 (L/16)) := by
  let p := fun t : ℝ => 2*t^2*L^2*gridU t*gridW t + L*gridW t*(gridQ₂ t (1/2+t)-gridQ₂ t t) + L*gridV t*(gridQ₃ t (1+t)-gridQ₃ t (1/2+t)) + t^3*L*gridV t*R^2/b^2
  have hp : Continuous p := by
    dsimp [p, gridQ₁, gridQ₂, gridQ₃, gridQ, gridU, gridV, gridW]
    fun_prop
  have hav := gridRationalLimit p hp (fun x => fast x 0 (x/2) / x^2) (by
    intro x hx
    dsimp [p, gridD, gridQ₁, gridQ₂, gridQ₃, gridQ, gridU, gridV, gridW, fast, powerSum]
    have hb : b ≠ 0 := by norm_num [b]
    have hd : x + L + R ≠ 0 := by unfold L R; linarith
    have hh : 1 + (L+R)*x⁻¹ = (x+L+R)/x := by
      field_simp [hx.ne']
      <;> ring
    rw [hh]
    simp only [div_div, div_pow]
    field_simp [hx.ne', hb, hd]
    <;> ring)
  have hp₀ : p 0 = (L/16 : ℝ) := by
    norm_num [p, gridQ₁, gridQ₂, gridQ₃, gridQ, gridU, gridV, gridW] <;> ring
  rw [hp₀] at hav
  apply hav.congr
  intro n
  rw [covFast (2*n) 0 n (by omega) (by omega)]
  push_cast
  ring_nf

set_option maxHeartbeats 1500000 in
private lemma covLimitMR :
    Tendsto (fun n : ℕ => cov (2*n) n (2*n) / (2*(n:ℝ))^2) atTop (𝓝 (R/16)) := by
  let p := fun t : ℝ => gridW t*R*gridQ₁ t (1/2+t) + gridV t*R*(gridQ₂ t (1+t)-gridQ₂ t (1/2+t)) + t^3*L^2*gridW t*R + t^2*gridV t*(1+L*t)*R^2/b^2
  have hp : Continuous p := by
    dsimp [p, gridQ₁, gridQ₂, gridQ₃, gridQ, gridU, gridV, gridW]
    fun_prop
  have hav := gridRationalLimit p hp (fun x => fast x (x/2) x / x^2) (by
    intro x hx
    dsimp [p, gridD, gridQ₁, gridQ₂, gridQ₃, gridQ, gridU, gridV, gridW, fast, powerSum]
    have hb : b ≠ 0 := by norm_num [b]
    have hd : x + L + R ≠ 0 := by unfold L R; linarith
    have hh : 1 + (L+R)*x⁻¹ = (x+L+R)/x := by
      field_simp [hx.ne']
      <;> ring
    rw [hh]
    simp only [div_div, div_pow]
    field_simp [hx.ne', hb, hd]
    <;> ring)
  have hp₀ : p 0 = (R/16 : ℝ) := by
    norm_num [p, gridQ₁, gridQ₂, gridQ₃, gridQ, gridU, gridV, gridW] <;> ring
  rw [hp₀] at hav
  apply hav.congr
  intro n
  rw [covFast (2*n) n (2*n) (by omega) (by omega)]
  push_cast
  ring_nf

set_option maxHeartbeats 1500000 in
private lemma covLimitMM :
    Tendsto (fun n : ℕ => cov (2*n) n n / (2*(n:ℝ))^3) atTop (𝓝 (1/48)) := by
  let p := fun t : ℝ => gridW t^2*gridQ₁ t (1/2+t) + gridV t^2*(gridQ₃ t (1+t)-gridQ₃ t (1/2+t)) + t^3*(L^2*gridW t^2 + gridV t^2*R^2/b^2)
  have hp : Continuous p := by
    dsimp [p, gridQ₁, gridQ₂, gridQ₃, gridQ, gridU, gridV, gridW]
    fun_prop
  have hav := gridRationalLimit p hp (fun x => fast x (x/2) (x/2) / x^3) (by
    intro x hx
    dsimp [p, gridD, gridQ₁, gridQ₂, gridQ₃, gridQ, gridU, gridV, gridW, fast, powerSum]
    have hb : b ≠ 0 := by norm_num [b]
    have hd : x + L + R ≠ 0 := by unfold L R; linarith
    have hh : 1 + (L+R)*x⁻¹ = (x+L+R)/x := by
      field_simp [hx.ne']
      <;> ring
    rw [hh]
    simp only [div_div, div_pow]
    field_simp [hx.ne', hb, hd]
    <;> ring)
  have hp₀ : p 0 = (1/48 : ℝ) := by
    norm_num [p, gridQ₁, gridQ₂, gridQ₃, gridQ, gridU, gridV, gridW] <;> ring
  rw [hp₀] at hav
  apply hav.congr
  intro n
  rw [covFast (2*n) n n (by omega) (by omega)]
  push_cast
  ring_nf


private lemma pointScaling (x a B d e f j : ℝ) (hx : x ≠ 0) (hD : a*d-B^2 ≠ 0) :
    pointLocation (x*a) (x*B) (x*d) (x^2*e) (x^2*f) / x = pointLocation a B d e f ∧
    pointScaleSq (x*a) (x*B) (x*d) (x^2*e) (x^2*f) (x^3*j) / x^2 =
      pointScaleSq a B d e f j := by
  have he : x*a*(x*d)-(x*B)^2 = x^2*(a*d-B^2) := by ring
  constructor <;> simp only [pointLocation, pointScaleSq] <;> rw [he] <;>
    (try simp only [div_div]) <;> field_simp [hx,hD] <;> ring

private lemma pointAtLeft (x a B d : ℝ) (hx : x ≠ 0) (hD : a*d-B^2 ≠ 0) :
    pointLocation (x*a) (x*B) (x*d) (x*a-1) (x*B) = 1-x⁻¹*((d-B)/(a*d-B^2)) ∧
    pointScaleSq (x*a) (x*B) (x*d) (x*a-1) (x*B) (x*a-1) =
      (x⁻¹*((a+d-2*B)/(a*d-B^2)))*(1-x⁻¹*(d/(a*d-B^2))) := by
  have he : x*a*(x*d)-(x*B)^2 = x^2*(a*d-B^2) := by ring
  constructor <;> simp only [pointLocation, pointScaleSq] <;> rw [he] <;>
    (try simp only [div_div]) <;> field_simp [hx,hD] <;> ring_nf
  have hD' : d*a-B^2 ≠ 0 := by rwa [mul_comm d a]
  field_simp [hD']
  <;> ring

private lemma parametersLimits :
    Tendsto (fun n : ℕ => (parameters (2*n) 0).1) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (parameters (2*n) 0).2) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (parameters (2*n) n).1 / (2*n:ℝ)) atTop (𝓝 ((1/L+1/R)/8)) ∧
    Tendsto (fun n : ℕ => (parameters (2*n) n).2 / (2*n:ℝ)^2) atTop
      (𝓝 ((1/L^2-1/(L*R)+1/R^2)/48)) := by
  let x := fun n : ℕ => 2*(n:ℝ)
  let a := fun n => (cov (2*n) 0 0 + 1)/x n
  let B := fun n => cov (2*n) 0 (2*n)/x n
  let d := fun n => (cov (2*n) (2*n) (2*n) + 1)/x n
  let e := fun n => cov (2*n) 0 n/(x n)^2
  let f := fun n => cov (2*n) n (2*n)/(x n)^2
  let j := fun n => cov (2*n) n n/(x n)^3
  let D := fun n => a n*d n-(B n)^2
  let a₀ := L^2/3
  let B₀ := L*R/6
  let d₀ := R^2/3
  let D₀ := a₀*d₀-B₀^2
  have ha : Tendsto a atTop (𝓝 a₀) := by
    simpa only [a, x, a₀, pow_one, add_div, one_div, add_zero] using covLimitLL.add gridInvLimit
  have hB : Tendsto B atTop (𝓝 B₀) := by simpa only [pow_one] using covLimitLR
  have hd : Tendsto d atTop (𝓝 d₀) := by
    simpa only [d, x, d₀, pow_one, add_div, one_div, add_zero] using covLimitRR.add gridInvLimit
  have he : Tendsto e atTop (𝓝 (L/16)) := covLimitLM
  have hf : Tendsto f atTop (𝓝 (R/16)) := covLimitMR
  have hj : Tendsto j atTop (𝓝 (1/48)) := covLimitMM
  have hD : Tendsto D atTop (𝓝 D₀) := (ha.mul hd).sub (hB.pow 2)
  have hD₀ : D₀ ≠ 0 := by norm_num [D₀,a₀,B₀,d₀,L,R]
  have hgood : ∀ᶠ n in atTop, x n ≠ 0 ∧ D n ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1:ℕ), hD.eventually_ne hD₀] with n hn hDn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨by dsimp [x]; positivity, hDn⟩
  have hmul (n : ℕ) (hx : x n ≠ 0) :
      x n*a n = cov (2*n) 0 0+1 ∧ x n*B n = cov (2*n) 0 (2*n) ∧
      x n*d n = cov (2*n) (2*n) (2*n)+1 ∧
      x n*a n-1 = cov (2*n) 0 0 ∧
      (x n)^2*e n = cov (2*n) 0 n ∧ (x n)^2*f n = cov (2*n) n (2*n) ∧
      (x n)^3*j n = cov (2*n) n n := by
    have cancel (t v : ℝ) (ht : t ≠ 0) : t*(v/t) = v := by
      field_simp [ht]
    simp only [a, B, d, e, f, j, cancel _ _ hx, cancel _ _ (pow_ne_zero 2 hx),
      cancel _ _ (pow_ne_zero 3 hx), add_sub_cancel_right, and_self]
  have hi : Tendsto (fun n => (x n)⁻¹) atTop (𝓝 0) := gridInvLimit
  have h1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hl : Tendsto (fun n => 1-(x n)⁻¹*((d n-B n)/D n)) atTop (𝓝 1) := by
    simpa only [Pi.div_apply, zero_mul, sub_zero] using h1.sub (hi.mul ((hd.sub hB).div hD hD₀))
  have hs : Tendsto (fun n => ((x n)⁻¹*((a n+d n-2*B n)/D n))*
        (1-(x n)⁻¹*(d n/D n))) atTop (𝓝 0) := by
    simpa only [Pi.div_apply, zero_mul, sub_zero] using (hi.mul (((ha.add hd).sub (hB.const_mul 2)).div hD hD₀)).mul
      (h1.sub (hi.mul (hd.div hD hD₀)))
  have hml : Tendsto (fun n => pointLocation (a n) (B n) (d n) (e n) (f n)) atTop
      (𝓝 ((1/L+1/R)/8)) := by
    have ht := (((hd.sub hB).mul he).add ((ha.sub hB).mul hf)).div hD hD₀
    convert ht using 1
    all_goals first | rfl | (apply congrArg nhds; norm_num [D₀,a₀,B₀,d₀,L,R])
  have hms : Tendsto (fun n => pointScaleSq (a n) (B n) (d n) (e n) (f n) (j n)) atTop
      (𝓝 ((1/L^2-1/(L*R)+1/R^2)/48)) := by
    have ht := (((ha.add hd).sub (hB.const_mul 2)).div hD hD₀).mul
      (hj.sub ((((hd.mul (he.pow 2)).sub (((hB.const_mul 2).mul he).mul hf)).add
        (ha.mul (hf.pow 2))).div hD hD₀))
    convert ht using 1
    all_goals first | rfl | (apply congrArg nhds; norm_num [D₀,a₀,B₀,d₀,L,R])
  refine ⟨hl.congr' ?_, hs.congr' ?_, hml.congr' ?_, hms.congr' ?_⟩
  all_goals
    filter_upwards [hgood] with n hn
    obtain ⟨hx, hDn⟩ := hn
    obtain ⟨ha', hB', hd', hc', he', hf', hj'⟩ := hmul n hx
  · have h := (pointAtLeft (x n) (a n) (B n) (d n) hx hDn).1
    rw [hc', ha', hB', hd'] at h
    exact h.symm
  · have h := (pointAtLeft (x n) (a n) (B n) (d n) hx hDn).2
    rw [hc', ha', hB', hd'] at h
    exact h.symm
  · have h := (pointScaling (x n) (a n) (B n) (d n) (e n) (f n) (j n) hx hDn).1
    rw [ha', hB', hd', he', hf'] at h
    exact h.symm
  · have h := (pointScaling (x n) (a n) (B n) (d n) (e n) (f n) (j n) hx hDn).2
    rw [ha', hB', hd', he', hf', hj'] at h
    exact h.symm

private lemma filterScale (N : ℕ) (y c : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (r j s : ℝ) (hs : 0 < s) (hA : (A+r • (1 : Matrix (Fin N) (Fin N) ℝ)).det ≠ 0) :
    filterParameters y (s*r) (s • A) (s • c) (s*j) = filterParameters y r A c j := by
  let M := A+r • (1 : Matrix (Fin N) (Fin N) ℝ)
  have he : s • A + (s*r) • (1 : Matrix (Fin N) (Fin N) ℝ) = s • M := by
    simp [M, smul_add, mul_smul]
  have hi : (s • M)⁻¹ = s⁻¹ • M⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul,
      Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hA)]
  simp only [filterParameters, he, hi, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
    inv_mul_cancel₀ hs.ne', one_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  change (_, _) = (c ⬝ᵥ (M⁻¹ *ᵥ y), (y ⬝ᵥ (M⁻¹ *ᵥ y)) * (j - c ⬝ᵥ (M⁻¹ *ᵥ c)) / _)
  congr 1 <;> field_simp [hs.ne'] <;> ring

private lemma gridContinuousDet (N : ℕ) :
    Continuous (fun A : Matrix (Fin N) (Fin N) ℝ => A.det) := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  fun_prop

private lemma gridContinuousAdj (N : ℕ) :
    Continuous (fun A : Matrix (Fin N) (Fin N) ℝ => A.adjugate) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [Matrix.adjugate_apply]
  apply (gridContinuousDet N).comp
  apply continuous_pi
  intro k
  apply continuous_pi
  intro l
  simp only [Matrix.updateRow_apply]
  split <;> fun_prop

private lemma filterLimit (N : ℕ) (y : Fin N → ℝ) (η j : ℕ → ℝ)
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ) (c : ℕ → Fin N → ℝ)
    (A₀ : Matrix (Fin N) (Fin N) ℝ) (c₀ : Fin N → ℝ) (j₀ : ℝ)
    (hη : Tendsto η atTop (𝓝 0)) (hA : Tendsto A atTop (𝓝 A₀))
    (hc : Tendsto c atTop (𝓝 c₀)) (hj : Tendsto j atTop (𝓝 j₀)) (hd : A₀.det ≠ 0) :
    Tendsto (fun n => filterParameters y (η n) (A n) (c n) (j n)) atTop
      (𝓝 (filterParameters y 0 A₀ c₀ j₀)) := by
  let M := fun n => A n + η n • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hm : Tendsto M atTop (𝓝 A₀) := by
    simpa [M] using hA.add (hη.smul (tendsto_const_nhds (x := (1 : Matrix (Fin N) (Fin N) ℝ))))
  have hi : Tendsto (fun n => (M n)⁻¹) atTop (𝓝 A₀⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (((gridContinuousDet N).continuousAt.tendsto.comp hm).inv₀ hd).smul
      ((gridContinuousAdj N).continuousAt.tendsto.comp hm)
  have hdot {v w : ℕ → Fin N → ℝ} {v₀ w₀ : Fin N → ℝ}
      (hv : Tendsto v atTop (𝓝 v₀)) (hw : Tendsto w atTop (𝓝 w₀)) :
      Tendsto (fun n => v n ⬝ᵥ w n) atTop (𝓝 (v₀ ⬝ᵥ w₀)) := by
    unfold dotProduct
    exact tendsto_finsetSum _ (fun i _ =>
      (tendsto_pi_nhds.mp hv i).mul (tendsto_pi_nhds.mp hw i))
  have hvec {v : ℕ → Fin N → ℝ} {v₀ : Fin N → ℝ} (hv : Tendsto v atTop (𝓝 v₀)) :
      Tendsto (fun n => (M n)⁻¹ *ᵥ v n) atTop (𝓝 (A₀⁻¹ *ᵥ v₀)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact hdot (tendsto_pi_nhds.mp hi i) hv
  simpa only [filterParameters, zero_smul, add_zero, M] using
    (hdot hc (hvec (v := fun _ => y) tendsto_const_nhds)).prodMk_nhds
      (((hdot (v := fun _ => y) tendsto_const_nhds (hvec (v := fun _ => y) tendsto_const_nhds)).mul
        (hj.sub (hdot hc (hvec hc)))).div_const ((N:ℝ)-1))

theorem OMA.solution : type_of% @OMA.S_mo_47675.main := by
  exact ⟨recoverGrid, covFast, blendCov, parametersLimits, filterScale, filterLimit⟩
