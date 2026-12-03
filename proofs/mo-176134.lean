import OMAStatements.S_mo_176134
import Mathlib

open OMA.S_mo_176134

private lemma pointwise_bound (x : ℝ) : 1 + Real.cos (Real.pi * x) ≤ 5 * |x ^ 2 - 1| := by
  have h_nonneg : ∀ y : ℝ, 0 ≤ y → 1 + Real.cos (Real.pi * y) ≤ 5 * |y ^ 2 - 1| := by
    intro y hy
    by_cases h1 : y ≤ 3 / 4
    · have hcos : Real.cos (Real.pi * y) ≤ 1 := Real.cos_le_one _
      have hsq : y ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by nlinarith
      have habs : (7 / 16 : ℝ) ≤ |y ^ 2 - 1| := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      linarith
    · by_cases h2 : 6 / 5 ≤ y
      · have hcos : Real.cos (Real.pi * y) ≤ 1 := Real.cos_le_one _
        have hsq : (6 / 5 : ℝ) ^ 2 ≤ y ^ 2 := by nlinarith
        have habs : (11 / 25 : ℝ) ≤ |y ^ 2 - 1| := by
          rw [abs_of_nonneg (by linarith)]
          linarith
        linarith
      · push Not at h1 h2
        have hcos_eq : 1 + Real.cos (Real.pi * y) =
            2 * Real.sin (Real.pi * (y - 1) / 2) ^ 2 := by
          have hpi : Real.pi * y = Real.pi * (y - 1) + Real.pi := by ring
          rw [hpi, Real.cos_add_pi]
          have h2u : Real.pi * (y - 1) = 2 * (Real.pi * (y - 1) / 2) := by ring
          conv_lhs => rw [h2u, Real.cos_two_mul']
          nlinarith [Real.sin_sq_add_cos_sq (Real.pi * (y - 1) / 2)]
        have hsin : Real.sin (Real.pi * (y - 1) / 2) ^ 2 ≤ (Real.pi * (y - 1) / 2) ^ 2 :=
          sq_le_sq.mpr Real.abs_sin_le_abs
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have hpi0 : 0 < Real.pi := Real.pi_pos
        have hpi_sq : Real.pi ^ 2 / 2 < 8 := by nlinarith
        have hbound1 : 1 + Real.cos (Real.pi * y) ≤ 8 * (y - 1) ^ 2 := by
          rw [hcos_eq]
          have hstep : 2 * Real.sin (Real.pi * (y - 1) / 2) ^ 2 ≤
              2 * (Real.pi * (y - 1) / 2) ^ 2 := by linarith
          have hstep2 : 2 * (Real.pi * (y - 1) / 2) ^ 2 = (Real.pi ^ 2 / 2) * (y - 1) ^ 2 := by
            ring
          nlinarith [sq_nonneg (y - 1)]
        have h_ym1 : |y - 1| ≤ 1 / 4 := by
          rw [abs_le]
          constructor <;> linarith
        have h_yp1 : 7 / 4 ≤ y + 1 := by linarith
        have h_fac : |y ^ 2 - 1| = (y + 1) * |y - 1| := by
          have : y ^ 2 - 1 = (y + 1) * (y - 1) := by ring
          rw [this, abs_mul, abs_of_nonneg (by linarith)]
        have h_sq_abs : (y - 1) ^ 2 = |y - 1| * |y - 1| := by
          rw [← sq, sq_abs]
        nlinarith [abs_nonneg (y - 1)]
  rcases le_total 0 x with hx | hx
  · exact h_nonneg x hx
  · have h := h_nonneg (-x) (by linarith)
    have hcos : Real.cos (Real.pi * (-x)) = Real.cos (Real.pi * x) := by
      have : Real.pi * (-x) = -(Real.pi * x) := by ring
      rw [this, Real.cos_neg]
    have hsq : (-x) ^ 2 = x ^ 2 := by ring
    rwa [hcos, hsq] at h

private def boolFinSuccEquiv (N : ℕ) : (Bool × (Fin N → Bool)) ≃ (Fin (N + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun ω := (ω 0, fun i => ω i.succ)
  left_inv p := by
    rcases p with ⟨b, ω⟩
    exact Prod.ext (by simp) (funext fun i => by simp)
  right_inv ω := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [Fin.cons_zero]
    · intro j; simp [Fin.cons_succ]

private lemma E_const (N : ℕ) (c : ℝ) : E N (fun _ => c) = c := by
  unfold E
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_bool]

private lemma E_add (N : ℕ) (f g : (Fin N → Bool) → ℝ) :
    E N (fun ω => f ω + g ω) = E N f + E N g := by
  unfold E
  rw [Finset.sum_add_distrib, add_div]

private lemma E_mul_const (N : ℕ) (c : ℝ) (f : (Fin N → Bool) → ℝ) :
    E N (fun ω => c * f ω) = c * E N f := by
  unfold E
  rw [← Finset.mul_sum, mul_div_assoc]

private lemma E_mono (N : ℕ) {f g : (Fin N → Bool) → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    E N f ≤ E N g := by
  unfold E
  apply div_le_div_of_nonneg_right
  · exact Finset.sum_le_sum fun ω _ => h ω
  · positivity

private lemma E_succ (N : ℕ) (f : (Fin (N + 1) → Bool) → ℝ) :
    E (N + 1) f = (E N (fun ω => f (Fin.cons true ω)) + E N (fun ω => f (Fin.cons false ω))) / 2 := by
  unfold E
  have hsum : ∑ ω, f ω = ∑ p : Bool × (Fin N → Bool), f (boolFinSuccEquiv N p) :=
    (Equiv.sum_comp (boolFinSuccEquiv N) f).symm
  rw [hsum, Fintype.sum_prod_type]
  simp [boolFinSuccEquiv, pow_succ]
  ring

private lemma S_full (N : ℕ) (ω : Fin N → Bool) : S N ω N = ∑ i : Fin N, X (ω i) := by
  unfold S
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.isLt]

private lemma S_full_cons (N : ℕ) (b : Bool) (ω : Fin N → Bool) :
    S (N + 1) (Fin.cons b ω) (N + 1) = X b + S N ω N := by
  rw [S_full, S_full, Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

private lemma E_S_sq (N : ℕ) : E N (fun ω => S N ω N ^ 2) = N := by
  induction N with
  | zero =>
    unfold E S
    simp
  | succ N ih =>
    rw [E_succ]
    simp only [S_full_cons, X, ↓reduceIte, Bool.false_eq_true]
    rw [← E_add]
    have h_alg : (fun ω : Fin N → Bool => (1 + S N ω N) ^ 2 + (-1 + S N ω N) ^ 2) =
        fun ω => 2 + 2 * S N ω N ^ 2 := by
      ext ω; ring
    rw [h_alg, E_add, E_const, E_mul_const, ih]
    push_cast
    ring

private lemma E_cos_S (N : ℕ) (t : ℝ) :
    E N (fun ω => Real.cos (t * S N ω N)) = Real.cos t ^ N := by
  induction N with
  | zero =>
    unfold E S
    simp
  | succ N ih =>
    rw [E_succ]
    simp only [S_full_cons, X, ↓reduceIte, Bool.false_eq_true]
    rw [← E_add]
    have h_alg : (fun ω : Fin N → Bool =>
        Real.cos (t * (1 + S N ω N)) + Real.cos (t * (-1 + S N ω N))) =
        fun ω => (2 * Real.cos t) * Real.cos (t * S N ω N) := by
      ext ω
      have h1 : t * (1 + S N ω N) = t * S N ω N + t := by ring
      have h2 : t * (-1 + S N ω N) = t * S N ω N - t := by ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]
      ring
    rw [h_alg, E_mul_const, ih, pow_succ']
    ring

private lemma lower_bound (N : ℕ) (hN : 4 ≤ N) : (N : ℝ) / 5 ≤ M N := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hsqrt_ge2 : 2 ≤ Real.sqrt N := by
    have : (2 : ℝ) ^ 2 ≤ N := by exact_mod_cast (by omega : 4 ≤ N)
    exact (Real.le_sqrt_of_sq_le this)
  have ht_pos : 0 < Real.pi / Real.sqrt N := div_pos Real.pi_pos hsqrt_pos
  have ht_le : Real.pi / Real.sqrt N ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hsqrt_ge2
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi / Real.sqrt N) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ht_le⟩
  have hcos_pow_nonneg : 0 ≤ Real.cos (Real.pi / Real.sqrt N) ^ N :=
    pow_nonneg hcos_nonneg N
  have h_pt : ∀ ω : Fin N → Bool,
      (N : ℝ) / 5 * (1 + Real.cos (Real.pi / Real.sqrt N * S N ω N)) ≤
        |S N ω N ^ 2 - E N (fun ω' => S N ω' N ^ 2)| := by
    intro ω
    rw [E_S_sq]
    have hb := pointwise_bound (S N ω N / Real.sqrt N)
    have hmul : Real.pi * (S N ω N / Real.sqrt N) = Real.pi / Real.sqrt N * S N ω N := by ring
    rw [hmul] at hb
    have hsq : |(S N ω N / Real.sqrt N) ^ 2 - 1| = |S N ω N ^ 2 - (N : ℝ)| / N := by
      have h1 : (S N ω N / Real.sqrt N) ^ 2 - 1 = (S N ω N ^ 2 - (N : ℝ)) / N := by
        rw [div_pow, Real.sq_sqrt hN_pos.le]
        field_simp
      rw [h1, abs_div, abs_of_pos hN_pos]
    rw [hsq] at hb
    have hmulN := mul_le_mul_of_nonneg_left hb hN_pos.le
    have hrhs : (N : ℝ) * (5 * (|S N ω N ^ 2 - (N : ℝ)| / N)) = 5 * |S N ω N ^ 2 - (N : ℝ)| := by
      field_simp
    linarith
  have h_exp : (N : ℝ) / 5 ≤ E N (fun ω => |S N ω N ^ 2 - E N (fun ω' => S N ω' N ^ 2)|) := by
    have h1 : (N : ℝ) / 5 ≤ E N (fun ω => (N : ℝ) / 5 * (1 + Real.cos (Real.pi / Real.sqrt N * S N ω N))) := by
      rw [E_mul_const, E_add, E_const, E_cos_S]
      nlinarith
    exact le_trans h1 (E_mono N h_pt)
  refine le_trans h_exp (E_mono N fun ω => ?_)
  exact Finset.le_sup' (fun n => |S N ω n ^ 2 - E N (fun ω' => S N ω' n ^ 2)|)
    (Finset.mem_range.mpr (Nat.lt_succ_self N))

theorem OMA.solution : type_of% @OMA.S_mo_176134.main := by
  refine ⟨lower_bound, ?_⟩
  rintro ⟨C, hC⟩
  set k : ℕ := max 2 (Nat.ceil (5 * |C|) + 1)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hkC : 5 * |C| < k := by
    have h1 : (Nat.ceil (5 * |C|) : ℝ) < Nat.ceil (5 * |C|) + 1 := by linarith
    have h2 : 5 * |C| ≤ Nat.ceil (5 * |C|) := Nat.le_ceil _
    have h3 : (Nat.ceil (5 * |C|) + 1 : ℕ) ≤ k := le_max_right _ _
    have h4 : ((Nat.ceil (5 * |C|) + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast h3
    push_cast at h4
    linarith
  have hN4 : 4 ≤ k ^ 2 := by nlinarith
  have h1 : ((k ^ 2 : ℕ) : ℝ) / 5 ≤ M (k ^ 2) := lower_bound (k ^ 2) hN4
  have h2 : M (k ^ 2) ≤ C * Real.sqrt ((k ^ 2 : ℕ) : ℝ) := hC (k ^ 2)
  have hsqrt : Real.sqrt ((k ^ 2 : ℕ) : ℝ) = k := by
    push_cast
    exact Real.sqrt_sq (by positivity)
  rw [hsqrt] at h2
  have hk_pos : (0 : ℝ) < k := by positivity
  have hC_le : C * (k : ℝ) ≤ |C| * k :=
    mul_le_mul_of_nonneg_right (le_abs_self C) hk_pos.le
  have h3 : (k : ℝ) ^ 2 / 5 ≤ |C| * k := by
    push_cast at h1
    linarith
  have h4 : (k : ℝ) ≤ 5 * |C| := by
    nlinarith
  linarith
