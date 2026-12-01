import OMAStatements.S_mo_360318

/-!
# Convergence of a nonlinear iterative sequence

We prove `(a (n + 1), b (n + 1)) → (s, r * s)` as `n → ∞` by:
1. Constructing a positive-definite quadratic form invariant `q n` comparable to the limit
   form `qStar`, yielding uniform positive upper and lower bounds `s / lam ≤ a (n + 1) ≤ lam * s`.
2. Unrolling `q n` and `qStar` along the linear impulse trajectory `(X k, Y k)` to obtain a
   positive-weight convolution representation `a (n + 1) = q 0 (X n) (Y n) + ∑_{k < n} (L / a (n - k)) * (X k)^2`
   with `∑_{k = 0}^∞ (X k)^2 = s^2 / L` and `q 0 (X n) (Y n) → 0`.
3. Comparing tail infimum `m` and tail supremum `S` of `a` to prove `m * S = s^2` and then
   `m = S = s` via a contractive perturbation argument using positivity of `X 0^2 = 1` and `X 1^2 = γ^2`.
4. Concluding `b (n + 1) → r * s` from the contractive linear update `b (n + 1) = γ * a n - α * b n`.
-/

namespace MO360318

open scoped BigOperators

structure Context where
  α : ℝ
  β : ℝ
  L : ℝ
  a : ℕ → ℝ
  b : ℕ → ℝ
  hα0 : 0 < α
  hα1 : α < 1
  hβ0 : 0 < β
  hβ1 : β < 1
  hL : 0 < L
  ha0 : 0 < a 0
  hab0 : a 0 = b 0
  ha01 : a 0 = a 1
  ha_rec : ∀ n : ℕ, a (n + 2) = (1 + α - β) ^ 2 * a (n + 1)
    - 2 * α * (1 + α - β) * b (n + 1) + α ^ 2 * a n + L / a (n + 1)
  hb_rec : ∀ n : ℕ, b (n + 1) = (1 + α - β) * a n - α * b n

namespace Context

noncomputable def γ (c : Context) : ℝ := 1 + c.α - c.β
noncomputable def r (c : Context) : ℝ := c.γ / (1 + c.α)
noncomputable def s (c : Context) : ℝ := Real.sqrt (c.L / ((1 - c.α ^ 2) * (1 - c.r ^ 2)))

lemma γ_pos (c : Context) : 0 < c.γ := by
  dsimp [γ]; linarith [c.hα0, c.hβ1]

lemma r_pos (c : Context) : 0 < c.r := by
  dsimp [r]; exact div_pos c.γ_pos (by linarith [c.hα0])

lemma r_lt_one (c : Context) : c.r < 1 := by
  dsimp [r, γ]
  rw [div_lt_one (by linarith [c.hα0])]
  linarith [c.hβ0]

lemma den_pos (c : Context) : 0 < (1 - c.α ^ 2) * (1 - c.r ^ 2) := by
  have h1 : c.α ^ 2 < 1 := by nlinarith [c.hα0, c.hα1]
  have h2 : c.r ^ 2 < 1 := by nlinarith [c.r_pos, c.r_lt_one]
  exact mul_pos (by linarith) (by linarith)

lemma s_pos (c : Context) : 0 < c.s :=
  Real.sqrt_pos.mpr (div_pos c.hL c.den_pos)

lemma s_sq (c : Context) : c.s ^ 2 = c.L / ((1 - c.α ^ 2) * (1 - c.r ^ 2)) :=
  Real.sq_sqrt (div_pos c.hL c.den_pos).le

lemma γ_eq (c : Context) : c.γ = (1 + c.α) * c.r := by
  dsimp [r]
  have h1 : 1 + c.α ≠ 0 := by linarith [c.hα0]
  field_simp

lemma γ_sub_αr (c : Context) : c.γ - c.α * c.r = c.r := by
  rw [c.γ_eq]; ring

lemma coeff_id (c : Context) :
    1 - c.γ ^ 2 + 2 * c.α * c.γ * c.r - c.α ^ 2 = (1 - c.α ^ 2) * (1 - c.r ^ 2) := by
  rw [c.γ_eq]; ring

lemma L_div_s (c : Context) : c.L / c.s = c.s * (1 - c.α ^ 2) * (1 - c.r ^ 2) := by
  have hs_ne : c.s ≠ 0 := c.s_pos.ne'
  have hd_ne : (1 - c.α ^ 2) * (1 - c.r ^ 2) ≠ 0 := c.den_pos.ne'
  rw [div_eq_iff hs_ne]
  calc c.L = c.s ^ 2 * ((1 - c.α ^ 2) * (1 - c.r ^ 2)) := by
        rw [c.s_sq, div_mul_cancel₀ _ hd_ne]
    _ = c.s * (1 - c.α ^ 2) * (1 - c.r ^ 2) * c.s := by ring

noncomputable def q (c : Context) (n : ℕ) (x y : ℝ) : ℝ :=
  c.a (n + 1) * x ^ 2 + 2 * c.b (n + 1) * x * y + c.a n * y ^ 2

noncomputable def qStar (c : Context) (x y : ℝ) : ℝ :=
  c.s * (x ^ 2 + 2 * c.r * x * y + y ^ 2)

lemma q_rec (c : Context) (n : ℕ) (x y : ℝ) :
    c.q (n + 1) x y = c.q n (c.γ * x + y) (-c.α * x) + (c.L / c.a (n + 1)) * x ^ 2 := by
  dsimp [q]
  rw [c.ha_rec n, c.hb_rec (n + 1)]
  change (c.γ ^ 2 * c.a (n + 1) - 2 * c.α * c.γ * c.b (n + 1) + c.α ^ 2 * c.a n + c.L / c.a (n + 1)) * x ^ 2 +
      2 * (c.γ * c.a (n + 1) - c.α * c.b (n + 1)) * x * y + c.a (n + 1) * y ^ 2 =
    c.a (n + 1) * (c.γ * x + y) ^ 2 + 2 * c.b (n + 1) * (c.γ * x + y) * (-c.α * x) +
      c.a n * (-c.α * x) ^ 2 + c.L / c.a (n + 1) * x ^ 2
  ring

lemma qStar_rec (c : Context) (x y : ℝ) :
    c.qStar x y = c.qStar (c.γ * x + y) (-c.α * x) + (c.L / c.s) * x ^ 2 := by
  dsimp [qStar]
  rw [c.L_div_s]
  calc c.s * (x ^ 2 + 2 * c.r * x * y + y ^ 2)
      = c.s * ((c.γ * x + y) ^ 2 + 2 * c.r * (c.γ * x + y) * (-c.α * x) + (-c.α * x) ^ 2) +
        c.s * ((1 - c.γ ^ 2 + 2 * c.α * c.γ * c.r - c.α ^ 2) * x ^ 2 +
          2 * (c.r - (c.γ - c.α * c.r)) * x * y) := by ring
    _ = c.s * ((c.γ * x + y) ^ 2 + 2 * c.r * (c.γ * x + y) * (-c.α * x) + (-c.α * x) ^ 2) +
        c.s * (1 - c.α ^ 2) * (1 - c.r ^ 2) * x ^ 2 := by
        rw [c.coeff_id, c.γ_sub_αr]; ring

lemma qStar_bounds (c : Context) (x y : ℝ) :
    c.s * (1 - c.r) * (x ^ 2 + y ^ 2) ≤ c.qStar x y ∧
    c.qStar x y ≤ c.s * (1 + c.r) * (x ^ 2 + y ^ 2) := by
  dsimp [qStar]
  have h1 : 0 ≤ c.s * c.r * (x + y) ^ 2 := mul_nonneg (mul_nonneg c.s_pos.le c.r_pos.le) (sq_nonneg _)
  have h2 : 0 ≤ c.s * c.r * (x - y) ^ 2 := mul_nonneg (mul_nonneg c.s_pos.le c.r_pos.le) (sq_nonneg _)
  constructor <;> linarith

lemma q0_bounds (c : Context) (x y : ℝ) :
    c.a 0 * c.β * (x ^ 2 + y ^ 2) ≤ c.q 0 x y ∧
    c.q 0 x y ≤ c.a 0 * (2 - c.β) * (x ^ 2 + y ^ 2) := by
  have hb1 : c.b 1 = (1 - c.β) * c.a 0 := by
    have h := c.hb_rec 0
    rw [← c.hab0] at h
    linarith
  dsimp [q]
  rw [← c.ha01, hb1]
  have h1β : 0 ≤ 1 - c.β := by linarith [c.hβ1]
  have h1 : 0 ≤ c.a 0 * (1 - c.β) * (x + y) ^ 2 :=
    mul_nonneg (mul_nonneg c.ha0.le h1β) (sq_nonneg _)
  have h2 : 0 ≤ c.a 0 * (1 - c.β) * (x - y) ^ 2 :=
    mul_nonneg (mul_nonneg c.ha0.le h1β) (sq_nonneg _)
  constructor <;> linarith

noncomputable def lam (c : Context) : ℝ :=
  max 1 (max (c.a 0 * (2 - c.β) / (c.s * (1 - c.r))) (c.s * (1 + c.r) / (c.a 0 * c.β)))

lemma lam_ge_one (c : Context) : 1 ≤ c.lam := le_max_left _ _
lemma lam_pos (c : Context) : 0 < c.lam := lt_of_lt_of_le zero_lt_one c.lam_ge_one

lemma q_inv (c : Context) :
    ∀ (n : ℕ) (x y : ℝ),
      c.lam⁻¹ * c.qStar x y ≤ c.q n x y ∧ c.q n x y ≤ c.lam * c.qStar x y := by
  have hlam_top : c.a 0 * (2 - c.β) ≤ c.lam * (c.s * (1 - c.r)) := by
    have h1 : c.a 0 * (2 - c.β) / (c.s * (1 - c.r)) ≤ c.lam :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hden : 0 < c.s * (1 - c.r) := mul_pos c.s_pos (by linarith [c.r_lt_one])
    exact (div_le_iff₀ hden).mp h1
  have hlam_bot : c.lam⁻¹ * (c.s * (1 + c.r)) ≤ c.a 0 * c.β := by
    have h1 : c.s * (1 + c.r) / (c.a 0 * c.β) ≤ c.lam :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have hden : 0 < c.a 0 * c.β := mul_pos c.ha0 c.hβ0
    have h2 : c.s * (1 + c.r) ≤ c.lam * (c.a 0 * c.β) := (div_le_iff₀ hden).mp h1
    rwa [inv_mul_le_iff₀ c.lam_pos]
  intro n
  induction n with
  | zero =>
    intro x y
    have hsB := c.qStar_bounds x y
    have h0B := c.q0_bounds x y
    have hsq : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    constructor
    · calc c.lam⁻¹ * c.qStar x y
          ≤ c.lam⁻¹ * (c.s * (1 + c.r) * (x ^ 2 + y ^ 2)) :=
            mul_le_mul_of_nonneg_left hsB.2 (inv_nonneg.mpr c.lam_pos.le)
        _ = (c.lam⁻¹ * (c.s * (1 + c.r))) * (x ^ 2 + y ^ 2) := by ring
        _ ≤ (c.a 0 * c.β) * (x ^ 2 + y ^ 2) := mul_le_mul_of_nonneg_right hlam_bot hsq
        _ ≤ c.q 0 x y := h0B.1
    · calc c.q 0 x y
          ≤ c.a 0 * (2 - c.β) * (x ^ 2 + y ^ 2) := h0B.2
        _ ≤ c.lam * (c.s * (1 - c.r)) * (x ^ 2 + y ^ 2) := mul_le_mul_of_nonneg_right hlam_top hsq
        _ = c.lam * (c.s * (1 - c.r) * (x ^ 2 + y ^ 2)) := by ring
        _ ≤ c.lam * c.qStar x y := mul_le_mul_of_nonneg_left hsB.1 c.lam_pos.le
  | succ n ih =>
    intro x y
    have ha_n : c.lam⁻¹ * c.s ≤ c.a (n + 1) ∧ c.a (n + 1) ≤ c.lam * c.s := by
      have h := ih 1 0
      simpa [q, qStar] using h
    have ha_n_pos : 0 < c.a (n + 1) :=
      lt_of_lt_of_le (mul_pos (inv_pos.mpr c.lam_pos) c.s_pos) ha_n.1
    have hL_upper : c.L / c.a (n + 1) ≤ c.lam * (c.L / c.s) := by
      have h1 : c.s / c.lam ≤ c.a (n + 1) := by simpa [div_eq_inv_mul] using ha_n.1
      have h2 : (c.a (n + 1))⁻¹ ≤ (c.s / c.lam)⁻¹ := inv_anti₀ (div_pos c.s_pos c.lam_pos) h1
      have h3 : c.L * (c.a (n + 1))⁻¹ ≤ c.L * (c.s / c.lam)⁻¹ := mul_le_mul_of_nonneg_left h2 c.hL.le
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h3
    have hL_lower : c.lam⁻¹ * (c.L / c.s) ≤ c.L / c.a (n + 1) := by
      have h1 : (c.lam * c.s)⁻¹ ≤ (c.a (n + 1))⁻¹ := inv_anti₀ ha_n_pos ha_n.2
      have h2 : c.L * (c.lam * c.s)⁻¹ ≤ c.L * (c.a (n + 1))⁻¹ := mul_le_mul_of_nonneg_left h1 c.hL.le
      simpa [div_eq_mul_inv, mul_inv, mul_comm, mul_left_comm, mul_assoc] using h2
    have ih_step := ih (c.γ * x + y) (-c.α * x)
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    rw [c.q_rec n x y, c.qStar_rec x y]
    constructor
    · have h1 := mul_le_mul_of_nonneg_right hL_lower hx2
      linarith [ih_step.1, h1]
    · have h1 := mul_le_mul_of_nonneg_right hL_upper hx2
      linarith [ih_step.2, h1]

lemma a_bounds (c : Context) (n : ℕ) :
    c.s / c.lam ≤ c.a (n + 1) ∧ c.a (n + 1) ≤ c.lam * c.s := by
  have h := c.q_inv n 1 0
  simp only [q, qStar, one_pow, mul_one, mul_zero, zero_pow two_ne_zero, add_zero] at h
  exact ⟨by simpa [div_eq_inv_mul] using h.1, h.2⟩

lemma a_pos (c : Context) (n : ℕ) : 0 < c.a (n + 1) :=
  lt_of_lt_of_le (div_pos c.s_pos c.lam_pos) (c.a_bounds n).1

lemma q0_nonneg (c : Context) (x y : ℝ) : 0 ≤ c.q 0 x y := by
  have h := (c.q0_bounds x y).1
  have hnn : 0 ≤ c.a 0 * c.β * (x ^ 2 + y ^ 2) :=
    mul_nonneg (mul_nonneg c.ha0.le c.hβ0.le) (by positivity)
  exact hnn.trans h

noncomputable def XY (c : Context) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | k + 1 => (c.γ * (c.XY k).1 + (c.XY k).2, -c.α * (c.XY k).1)

noncomputable def X (c : Context) (k : ℕ) : ℝ := (c.XY k).1
noncomputable def Y (c : Context) (k : ℕ) : ℝ := (c.XY k).2

@[simp] lemma X_zero (c : Context) : c.X 0 = 1 := rfl
@[simp] lemma Y_zero (c : Context) : c.Y 0 = 0 := rfl
lemma X_succ (c : Context) (k : ℕ) : c.X (k + 1) = c.γ * c.X k + c.Y k := rfl
lemma Y_succ (c : Context) (k : ℕ) : c.Y (k + 1) = -c.α * c.X k := rfl
@[simp] lemma X_one (c : Context) : c.X 1 = c.γ := by simp [X, Y, XY]

lemma q_unroll (c : Context) (n m : ℕ) (hm : m ≤ n) :
    c.a (n + 1) = c.q (n - m) (c.X m) (c.Y m) +
      ∑ k ∈ Finset.range m, (c.L / c.a (n - k)) * (c.X k) ^ 2 := by
  induction m with
  | zero =>
    simp [X, XY, q]
  | succ m ih =>
    have hm_le : m ≤ n := Nat.le_of_succ_le hm
    have hsub : n - m = (n - (m + 1)) + 1 := by omega
    have ih' := ih hm_le
    rw [hsub] at ih'
    rw [c.q_rec (n - (m + 1)) (c.X m) (c.Y m)] at ih'
    rw [Finset.sum_range_succ, c.X_succ m, c.Y_succ m, hsub]
    linarith

lemma a_unroll (c : Context) (n : ℕ) :
    c.a (n + 1) = c.q 0 (c.X n) (c.Y n) +
      ∑ k ∈ Finset.range n, (c.L / c.a (n - k)) * (c.X k) ^ 2 := by
  simpa using c.q_unroll n n le_rfl

lemma qStar_unroll (c : Context) (m : ℕ) :
    c.s = c.qStar (c.X m) (c.Y m) + (c.L / c.s) * ∑ k ∈ Finset.range m, (c.X k) ^ 2 := by
  induction m with
  | zero =>
    simp [X, XY, qStar]
  | succ m ih =>
    rw [c.qStar_rec (c.X m) (c.Y m)] at ih
    rw [Finset.sum_range_succ, c.X_succ m, c.Y_succ m]
    linarith

lemma X_sum_bound (c : Context) (m : ℕ) :
    ∑ k ∈ Finset.range m, (c.X k) ^ 2 ≤ c.s ^ 2 / c.L := by
  have hqStar_nn : 0 ≤ c.qStar (c.X m) (c.Y m) := by
    have h := (c.qStar_bounds (c.X m) (c.Y m)).1
    have h1r : 0 ≤ 1 - c.r := by linarith [c.r_lt_one]
    have hnn : 0 ≤ c.s * (1 - c.r) * ((c.X m) ^ 2 + (c.Y m) ^ 2) :=
      mul_nonneg (mul_nonneg c.s_pos.le h1r) (by positivity)
    exact hnn.trans h
  have h1 : (c.L / c.s) * ∑ k ∈ Finset.range m, (c.X k) ^ 2 ≤ c.s := by
    linarith [c.qStar_unroll m]
  have hLs : 0 < c.L / c.s := div_pos c.hL c.s_pos
  have h2 : ∑ k ∈ Finset.range m, (c.X k) ^ 2 ≤ c.s / (c.L / c.s) := (le_div_iff₀' hLs).mpr h1
  have h3 : c.s / (c.L / c.s) = c.s ^ 2 / c.L := by field_simp
  rwa [h3] at h2

lemma X_summable (c : Context) : Summable (fun k : ℕ => (c.X k) ^ 2) :=
  summable_of_sum_range_le (fun _ => sq_nonneg _) c.X_sum_bound

lemma X_tendsto (c : Context) : Filter.Tendsto c.X Filter.atTop (nhds 0) := by
  have hsq := c.X_summable.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at hsq ⊢
  intro ε hε
  rcases hsq (ε ^ 2) (by positivity) with ⟨N, hN⟩
  refine ⟨N, fun k hk => ?_⟩
  have h1 := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
  rw [Real.dist_eq, sub_zero]
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' h1 hε.le)

lemma Y_tendsto (c : Context) : Filter.Tendsto c.Y Filter.atTop (nhds 0) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have h1 : Filter.Tendsto (fun k : ℕ => -c.α * c.X k) Filter.atTop (nhds (-c.α * 0)) :=
    tendsto_const_nhds.mul c.X_tendsto
  rw [mul_zero] at h1
  exact h1.congr fun k => (c.Y_succ k).symm

lemma qStar_tendsto (c : Context) :
    Filter.Tendsto (fun m : ℕ => c.qStar (c.X m) (c.Y m)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto
      (fun m : ℕ => c.s * ((c.X m) ^ 2 + 2 * c.r * c.X m * c.Y m + (c.Y m) ^ 2))
      Filter.atTop (nhds (c.s * (0 ^ 2 + 2 * c.r * 0 * 0 + 0 ^ 2))) := by
    refine tendsto_const_nhds.mul (((c.X_tendsto.pow 2).add
      ((tendsto_const_nhds.mul c.X_tendsto).mul c.Y_tendsto)).add (c.Y_tendsto.pow 2))
  simpa [qStar] using h1

lemma q0_tendsto (c : Context) :
    Filter.Tendsto (fun m : ℕ => c.q 0 (c.X m) (c.Y m)) Filter.atTop (nhds 0) := by
  have htop : Filter.Tendsto (fun m : ℕ => c.lam * c.qStar (c.X m) (c.Y m)) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul c.qStar_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
    (fun m => c.q0_nonneg (c.X m) (c.Y m))
    (fun m => (c.q_inv 0 (c.X m) (c.Y m)).2)

lemma X_tsum (c : Context) : ∑' k : ℕ, (c.X k) ^ 2 = c.s ^ 2 / c.L := by
  have hsum_tend : Filter.Tendsto
      (fun m : ℕ => c.qStar (c.X m) (c.Y m) + (c.L / c.s) * ∑ k ∈ Finset.range m, (c.X k) ^ 2)
      Filter.atTop (nhds (0 + (c.L / c.s) * ∑' k : ℕ, (c.X k) ^ 2)) :=
    c.qStar_tendsto.add (tendsto_const_nhds.mul c.X_summable.hasSum.tendsto_sum_nat)
  have hconst_tend : Filter.Tendsto (fun _ : ℕ => c.s) Filter.atTop (nhds c.s) := tendsto_const_nhds
  have hsum_tend' : Filter.Tendsto (fun _ : ℕ => c.s) Filter.atTop
      (nhds (0 + (c.L / c.s) * ∑' k : ℕ, (c.X k) ^ 2)) :=
    hsum_tend.congr fun m => (c.qStar_unroll m).symm
  have heq := tendsto_nhds_unique hconst_tend hsum_tend'
  have hLs_ne : c.L / c.s ≠ 0 := (div_pos c.hL c.s_pos).ne'
  calc ∑' k : ℕ, (c.X k) ^ 2
      = c.s / (c.L / c.s) := by rw [eq_div_iff hLs_ne]; linarith
    _ = c.s ^ 2 / c.L := by field_simp

noncomputable def mSeq (c : Context) (N : ℕ) : ℝ := ⨅ j : ℕ, c.a (N + 1 + j)
noncomputable def SSeq (c : Context) (N : ℕ) : ℝ := ⨆ j : ℕ, c.a (N + 1 + j)

lemma mSeq_bddBelow (c : Context) (N : ℕ) : BddBelow (Set.range fun j : ℕ => c.a (N + 1 + j)) := by
  refine ⟨c.s / c.lam, ?_⟩
  rintro _ ⟨j, rfl⟩
  have h := (c.a_bounds (N + j)).1
  have hidx : N + 1 + j = N + j + 1 := by omega
  dsimp only
  rwa [hidx]

lemma SSeq_bddAbove (c : Context) (N : ℕ) : BddAbove (Set.range fun j : ℕ => c.a (N + 1 + j)) := by
  refine ⟨c.lam * c.s, ?_⟩
  rintro _ ⟨j, rfl⟩
  have h := (c.a_bounds (N + j)).2
  have hidx : N + 1 + j = N + j + 1 := by omega
  dsimp only
  rwa [hidx]

lemma mSeq_le (c : Context) (N j : ℕ) : c.mSeq N ≤ c.a (N + 1 + j) :=
  ciInf_le (c.mSeq_bddBelow N) j

lemma le_SSeq (c : Context) (N j : ℕ) : c.a (N + 1 + j) ≤ c.SSeq N :=
  le_ciSup (c.SSeq_bddAbove N) j

lemma mSeq_lower (c : Context) (N : ℕ) : c.s / c.lam ≤ c.mSeq N :=
  le_ciInf fun j => by
    have h := (c.a_bounds (N + j)).1
    have hidx : N + 1 + j = N + j + 1 := by omega
    rwa [hidx]

lemma SSeq_upper (c : Context) (N : ℕ) : c.SSeq N ≤ c.lam * c.s :=
  ciSup_le fun j => by
    have h := (c.a_bounds (N + j)).2
    have hidx : N + 1 + j = N + j + 1 := by omega
    rwa [hidx]

lemma mSeq_mono (c : Context) : Monotone c.mSeq := by
  intro N₁ N₂ hN
  refine le_ciInf fun j => ?_
  have h := c.mSeq_le N₁ (N₂ - N₁ + j)
  have hidx : N₁ + 1 + (N₂ - N₁ + j) = N₂ + 1 + j := by omega
  rwa [hidx] at h

lemma SSeq_anti (c : Context) : Antitone c.SSeq := by
  intro N₁ N₂ hN
  refine ciSup_le fun j => ?_
  have h := c.le_SSeq N₁ (N₂ - N₁ + j)
  have hidx : N₁ + 1 + (N₂ - N₁ + j) = N₂ + 1 + j := by omega
  rwa [hidx] at h

lemma mSeq_bddAbove (c : Context) : BddAbove (Set.range c.mSeq) := by
  refine ⟨c.lam * c.s, ?_⟩
  rintro _ ⟨N, rfl⟩
  exact (c.mSeq_le N 0).trans ((c.le_SSeq N 0).trans (c.SSeq_upper N))

lemma SSeq_bddBelow (c : Context) : BddBelow (Set.range c.SSeq) := by
  refine ⟨c.s / c.lam, ?_⟩
  rintro _ ⟨N, rfl⟩
  exact (c.mSeq_lower N).trans ((c.mSeq_le N 0).trans (c.le_SSeq N 0))

noncomputable def mVal (c : Context) : ℝ := ⨆ N : ℕ, c.mSeq N
noncomputable def SVal (c : Context) : ℝ := ⨅ N : ℕ, c.SSeq N

lemma mSeq_tendsto (c : Context) : Filter.Tendsto c.mSeq Filter.atTop (nhds c.mVal) :=
  tendsto_atTop_ciSup c.mSeq_mono c.mSeq_bddAbove

lemma SSeq_tendsto (c : Context) : Filter.Tendsto c.SSeq Filter.atTop (nhds c.SVal) :=
  tendsto_atTop_ciInf c.SSeq_anti c.SSeq_bddBelow

lemma mVal_le_SVal (c : Context) : c.mVal ≤ c.SVal := by
  refine ciSup_le fun N₁ => le_ciInf fun N₂ => ?_
  have h1 := c.mSeq_le N₁ (max N₁ N₂ - N₁)
  have h2 := c.le_SSeq N₂ (max N₁ N₂ - N₂)
  have hidx1 : N₁ + 1 + (max N₁ N₂ - N₁) = max N₁ N₂ + 1 := by omega
  have hidx2 : N₂ + 1 + (max N₁ N₂ - N₂) = max N₁ N₂ + 1 := by omega
  rw [hidx1] at h1
  rw [hidx2] at h2
  exact h1.trans h2

lemma mVal_pos (c : Context) : 0 < c.mVal :=
  lt_of_lt_of_le (div_pos c.s_pos c.lam_pos) ((c.mSeq_lower 0).trans (le_ciSup c.mSeq_bddAbove 0))

lemma SVal_pos (c : Context) : 0 < c.SVal := lt_of_lt_of_le c.mVal_pos c.mVal_le_SVal

lemma tail_bounds (c : Context) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ j ≥ N₀ + 1, c.mVal - ε ≤ c.a j ∧ c.a j ≤ c.SVal + ε := by
  have hmT := Metric.tendsto_atTop.mp c.mSeq_tendsto ε hε
  have hST := Metric.tendsto_atTop.mp c.SSeq_tendsto ε hε
  rcases hmT with ⟨N₁, hN₁⟩
  rcases hST with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun j hj => ?_⟩
  set N₀ := max N₁ N₂
  have h1 := hN₁ N₀ (le_max_left N₁ N₂)
  have h2 := hN₂ N₀ (le_max_right N₁ N₂)
  rw [Real.dist_eq, abs_lt] at h1 h2
  have hm_le : c.mVal - ε ≤ c.mSeq N₀ := by linarith
  have hS_ge : c.SSeq N₀ ≤ c.SVal + ε := by linarith
  have hidx : N₀ + 1 + (j - (N₀ + 1)) = j := by omega
  have hlo : c.mSeq N₀ ≤ c.a j := by simpa [hidx] using c.mSeq_le N₀ (j - (N₀ + 1))
  have hhi : c.a j ≤ c.SSeq N₀ := by simpa [hidx] using c.le_SSeq N₀ (j - (N₀ + 1))
  exact ⟨hm_le.trans hlo, hhi.trans hS_ge⟩

lemma near_sup (c : Context) (N₁ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ≥ N₁, c.SVal - ε < c.a (n + 1) := by
  have hS_le : c.SVal ≤ c.SSeq N₁ := ciInf_le c.SSeq_bddBelow N₁
  have hlt : c.SVal - ε < c.SSeq N₁ := by linarith
  rcases exists_lt_of_lt_ciSup hlt with ⟨j, hj⟩
  refine ⟨N₁ + j, Nat.le_add_right N₁ j, ?_⟩
  simpa [add_assoc, add_comm, add_left_comm] using hj

lemma rem_tendsto_zero (c : Context) :
    Filter.Tendsto (fun K : ℕ => (c.lam * c.L / c.s) *
      ((∑' k : ℕ, (c.X k) ^ 2) - ∑ k ∈ Finset.range K, (c.X k) ^ 2))
      Filter.atTop (nhds 0) := by
  have h1 := (tendsto_const_nhds (x := ∑' k : ℕ, (c.X k) ^ 2)).sub c.X_summable.hasSum.tendsto_sum_nat
  rw [sub_self] at h1
  simpa using tendsto_const_nhds.mul h1

lemma tail_Ico_bound (c : Context) {K n : ℕ} (hKn : K ≤ n) {ε : ℝ}
    (hrem : (c.lam * c.L / c.s) * ((∑' k : ℕ, (c.X k) ^ 2) - ∑ k ∈ Finset.range K, (c.X k) ^ 2) < ε) :
    ∑ k ∈ Finset.Ico K n, (c.L / c.a (n - k)) * (c.X k) ^ 2 ≤ ε := by
  have hle2 : ∑ k ∈ Finset.Ico K n, (c.L / c.a (n - k)) * (c.X k) ^ 2 ≤
      ∑ k ∈ Finset.Ico K n, (c.lam * c.L / c.s) * (c.X k) ^ 2 := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hkn : k < n := (Finset.mem_Ico.mp hk).2
    have ha_lo : c.s / c.lam ≤ c.a (n - k) := by
      have := (c.a_bounds (n - k - 1)).1
      have hidx : n - k - 1 + 1 = n - k := by omega
      rwa [hidx] at this
    have hdiv : c.L / c.a (n - k) ≤ c.lam * c.L / c.s := by
      have h1 := div_le_div_of_nonneg_left c.hL.le (div_pos c.s_pos c.lam_pos) ha_lo
      have h2 : c.L / (c.s / c.lam) = c.lam * c.L / c.s := by field_simp [c.s_pos.ne', c.lam_pos.ne']
      rwa [h2] at h1
    exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
  rw [← Finset.mul_sum] at hle2
  have hIco_le : ∑ k ∈ Finset.Ico K n, (c.X k) ^ 2 ≤
      (∑' k : ℕ, (c.X k) ^ 2) - ∑ k ∈ Finset.range K, (c.X k) ^ 2 := by
    have hadd : ∑ k ∈ Finset.range K, (c.X k) ^ 2 + ∑ k ∈ Finset.Ico K n, (c.X k) ^ 2 =
        ∑ k ∈ Finset.range n, (c.X k) ^ 2 := Finset.sum_range_add_sum_Ico _ hKn
    have hle_n : ∑ k ∈ Finset.range n, (c.X k) ^ 2 ≤ ∑' k : ℕ, (c.X k) ^ 2 :=
      c.X_summable.sum_le_tsum (Finset.range n) (fun _ _ => sq_nonneg _)
    linarith
  have hLam_nn : 0 ≤ c.lam * c.L / c.s := div_nonneg (mul_nonneg c.lam_pos.le c.hL.le) c.s_pos.le
  exact hle2.trans ((mul_le_mul_of_nonneg_left hIco_le hLam_nn).trans hrem.le)

lemma SVal_le_sSq_div_mVal (c : Context) : c.SVal ≤ c.s ^ 2 / c.mVal := by
  have hupper_eps : ∀ ε : ℝ, 0 < ε → ε < c.mVal → c.SVal ≤ c.s ^ 2 / (c.mVal - ε) + 2 * ε := by
    intro ε hε hεm
    rcases c.tail_bounds hε with ⟨N₀, hN₀⟩
    rcases Metric.tendsto_atTop.mp c.rem_tendsto_zero ε hε with ⟨K, hK⟩
    rcases Metric.tendsto_atTop.mp c.q0_tendsto ε hε with ⟨Nq, hNq⟩
    set N₁ := max Nq (N₀ + K + 1)
    have hrem_small : (c.lam * c.L / c.s) *
        ((∑' k : ℕ, (c.X k) ^ 2) - ∑ k ∈ Finset.range K, (c.X k) ^ 2) < ε := by
      have h := hK K le_rfl
      have h1 : ∑ k ∈ Finset.range K, (c.X k) ^ 2 ≤ ∑' k : ℕ, (c.X k) ^ 2 :=
        c.X_summable.sum_le_tsum (Finset.range K) (fun _ _ => sq_nonneg _)
      have hnn : 0 ≤ (c.lam * c.L / c.s) *
          ((∑' k : ℕ, (c.X k) ^ 2) - ∑ k ∈ Finset.range K, (c.X k) ^ 2) :=
        mul_nonneg (div_nonneg (mul_nonneg c.lam_pos.le c.hL.le) c.s_pos.le) (sub_nonneg.mpr h1)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
      exact h
    have hbound_n : ∀ n ≥ N₁, c.a (n + 1) ≤ c.s ^ 2 / (c.mVal - ε) + 2 * ε := by
      intro n hn
      have hq_small : c.q 0 (c.X n) (c.Y n) < ε := by
        have h := hNq n (le_trans (le_max_left _ _) hn)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (c.q0_nonneg _ _)] at h
        exact h
      have hKn : K ≤ n := by omega
      have hpart1 : ∑ k ∈ Finset.range K, (c.L / c.a (n - k)) * (c.X k) ^ 2 ≤ c.s ^ 2 / (c.mVal - ε) := by
        have hmε_pos : 0 < c.mVal - ε := sub_pos.mpr hεm
        have hle1 : ∑ k ∈ Finset.range K, (c.L / c.a (n - k)) * (c.X k) ^ 2 ≤
            ∑ k ∈ Finset.range K, (c.L / (c.mVal - ε)) * (c.X k) ^ 2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkK : k < K := Finset.mem_range.mp hk
          have hnk : N₀ + 1 ≤ n - k := by omega
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left c.hL.le hmε_pos (hN₀ (n - k) hnk).1) (sq_nonneg _)
        rw [← Finset.mul_sum] at hle1
        have hLm : 0 ≤ c.L / (c.mVal - ε) := div_nonneg c.hL.le hmε_pos.le
        calc ∑ k ∈ Finset.range K, (c.L / c.a (n - k)) * (c.X k) ^ 2
            ≤ (c.L / (c.mVal - ε)) * ∑ k ∈ Finset.range K, (c.X k) ^ 2 := hle1
          _ ≤ (c.L / (c.mVal - ε)) * (c.s ^ 2 / c.L) := mul_le_mul_of_nonneg_left (c.X_sum_bound K) hLm
          _ = c.s ^ 2 / (c.mVal - ε) := by field_simp [c.hL.ne', hmε_pos.ne']
      have hpart2 := c.tail_Ico_bound hKn hrem_small
      rw [c.a_unroll n, ← Finset.sum_range_add_sum_Ico _ hKn]
      linarith
    have hSSeq_le : c.SSeq N₁ ≤ c.s ^ 2 / (c.mVal - ε) + 2 * ε := ciSup_le fun j => by
      have h := hbound_n (N₁ + j) (Nat.le_add_right N₁ j)
      simpa [add_assoc, add_comm, add_left_comm] using h
    exact (ciInf_le c.SSeq_bddBelow N₁).trans hSSeq_le
  by_contra hgt
  rw [not_le] at hgt
  set η := c.SVal - c.s ^ 2 / c.mVal
  have hη : 0 < η := sub_pos.mpr hgt
  have hs_pos := c.s_pos
  have hm_pos := c.mVal_pos
  set ε := min (c.mVal / 2) (min (η / 5) (c.mVal ^ 2 * η / (4 * c.s ^ 2)))
  have hε : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by positivity))
  have hεm : ε < c.mVal := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hbound := hupper_eps ε hε hεm
  have hε1 : ε ≤ c.mVal / 2 := min_le_left _ _
  have hε2 : ε ≤ η / 5 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε3 : ε ≤ c.mVal ^ 2 * η / (4 * c.s ^ 2) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hdiff : c.s ^ 2 / (c.mVal - ε) - c.s ^ 2 / c.mVal ≤ η / 2 := by
    have h1 : c.s ^ 2 / (c.mVal - ε) - c.s ^ 2 / c.mVal = c.s ^ 2 * ε / (c.mVal * (c.mVal - ε)) := by
      have hm0 : c.mVal ≠ 0 := hm_pos.ne'
      have hmε0 : c.mVal - ε ≠ 0 := (sub_pos.mpr hεm).ne'
      field_simp; ring
    have h2 : c.mVal ^ 2 / 2 ≤ c.mVal * (c.mVal - ε) := by nlinarith
    have h3 : c.s ^ 2 * ε / (c.mVal * (c.mVal - ε)) ≤ c.s ^ 2 * ε / (c.mVal ^ 2 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h2
    have h4 : c.s ^ 2 * ε / (c.mVal ^ 2 / 2) ≤ η / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * c.s ^ 2)).mp hε3
      nlinarith
    linarith
  linarith

lemma sSq_div_SVal_le_mVal (c : Context) : c.s ^ 2 / c.SVal ≤ c.mVal := by
  have hlower_eps : ∀ ε > 0, (c.s ^ 2 - c.L * ε) / (c.SVal + ε) ≤ c.mVal := by
    intro ε hε
    rcases c.tail_bounds hε with ⟨N₀, hN₀⟩
    rcases Metric.tendsto_atTop.mp c.X_summable.hasSum.tendsto_sum_nat ε hε with ⟨K, hK⟩
    have hK_ge : c.s ^ 2 / c.L - ε ≤ ∑ k ∈ Finset.range K, (c.X k) ^ 2 := by
      have h := hK K le_rfl
      rw [c.X_tsum, Real.dist_eq, abs_lt] at h
      linarith
    set N₁ := N₀ + K + 1
    have hm_n : ∀ j : ℕ, (c.s ^ 2 - c.L * ε) / (c.SVal + ε) ≤ c.a (N₁ + 1 + j) := by
      intro j
      set n := N₁ + j
      have hKn : K ≤ n := by omega
      have h1 : ∑ k ∈ Finset.range K, (c.L / c.a (n - k)) * (c.X k) ^ 2 ≤ c.a (n + 1) := by
        rw [c.a_unroll n]
        have hq0 : 0 ≤ c.q 0 (c.X n) (c.Y n) := c.q0_nonneg _ _
        have hsplit : ∑ k ∈ Finset.range n, (c.L / c.a (n - k)) * (c.X k) ^ 2 =
            ∑ k ∈ Finset.range K, (c.L / c.a (n - k)) * (c.X k) ^ 2 +
            ∑ k ∈ Finset.Ico K n, (c.L / c.a (n - k)) * (c.X k) ^ 2 :=
          (Finset.sum_range_add_sum_Ico _ hKn).symm
        have hnn : 0 ≤ ∑ k ∈ Finset.Ico K n, (c.L / c.a (n - k)) * (c.X k) ^ 2 := by
          refine Finset.sum_nonneg fun k hk => ?_
          have hkn : k < n := (Finset.mem_Ico.mp hk).2
          have hapos : 0 < c.a (n - k) := by
            have := c.a_pos (n - k - 1)
            have hidx : n - k - 1 + 1 = n - k := by omega
            rwa [hidx] at this
          exact mul_nonneg (div_nonneg c.hL.le hapos.le) (sq_nonneg _)
        linarith
      have h2 : (c.L / (c.SVal + ε)) * ∑ k ∈ Finset.range K, (c.X k) ^ 2 ≤
          ∑ k ∈ Finset.range K, (c.L / c.a (n - k)) * (c.X k) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        have hkK : k < K := Finset.mem_range.mp hk
        have hnk : N₀ + 1 ≤ n - k := by omega
        have hapos : 0 < c.a (n - k) := by
          have := c.a_pos (n - k - 1)
          have hidx : n - k - 1 + 1 = n - k := by omega
          rwa [hidx] at this
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left c.hL.le hapos (hN₀ (n - k) hnk).2) (sq_nonneg _)
      have h3 : (c.s ^ 2 - c.L * ε) / (c.SVal + ε) = (c.L / (c.SVal + ε)) * (c.s ^ 2 / c.L - ε) := by
        have hL0 : c.L ≠ 0 := c.hL.ne'
        have hS0 : c.SVal + ε ≠ 0 := (by linarith [c.SVal_pos] : 0 < c.SVal + ε).ne'
        field_simp
      have h4 : (c.L / (c.SVal + ε)) * (c.s ^ 2 / c.L - ε) ≤
          (c.L / (c.SVal + ε)) * ∑ k ∈ Finset.range K, (c.X k) ^ 2 :=
        mul_le_mul_of_nonneg_left hK_ge (div_nonneg c.hL.le (by linarith [c.SVal_pos]))
      have hidx : N₁ + 1 + j = n + 1 := by omega
      rw [hidx]
      linarith
    exact (le_ciInf hm_n).trans (le_ciSup c.mSeq_bddAbove N₁)
  by_contra hlt
  rw [not_le] at hlt
  set η := c.s ^ 2 / c.SVal - c.mVal
  have hη : 0 < η := sub_pos.mpr hlt
  have hS_pos := c.SVal_pos
  have hs_pos := c.s_pos
  have hL_pos := c.hL
  set ε := c.SVal * η / (2 * (c.s ^ 2 / c.SVal + c.L))
  have hε : 0 < ε := by positivity
  have hbound := hlower_eps ε hε
  have hcalc : c.s ^ 2 / c.SVal - (c.s ^ 2 - c.L * ε) / (c.SVal + ε) =
      (c.s ^ 2 / c.SVal + c.L) * ε / (c.SVal + ε) := by
    have hS0 : c.SVal ≠ 0 := hS_pos.ne'
    have hSε0 : c.SVal + ε ≠ 0 := (by linarith : 0 < c.SVal + ε).ne'
    field_simp; ring
  have hdiff : (c.s ^ 2 / c.SVal + c.L) * ε / (c.SVal + ε) ≤ η / 2 := by
    have h1 : (c.s ^ 2 / c.SVal + c.L) * ε / (c.SVal + ε) ≤ (c.s ^ 2 / c.SVal + c.L) * ε / c.SVal :=
      div_le_div_of_nonneg_left (by positivity) hS_pos (by linarith)
    have h2 : (c.s ^ 2 / c.SVal + c.L) * ε / c.SVal = η / 2 := by
      dsimp [ε]
      have hS0 : c.SVal ≠ 0 := hS_pos.ne'
      have hpos : c.s ^ 2 / c.SVal + c.L ≠ 0 := (by positivity : 0 < c.s ^ 2 / c.SVal + c.L).ne'
      field_simp
    linarith
  linarith

lemma mVal_mul_SVal (c : Context) : c.mVal * c.SVal = c.s ^ 2 := by
  have h1' : c.SVal * c.mVal ≤ c.s ^ 2 := (le_div_iff₀ c.mVal_pos).mp c.SVal_le_sSq_div_mVal
  have h1 : c.mVal * c.SVal ≤ c.s ^ 2 := by linarith
  have h2 : c.s ^ 2 ≤ c.mVal * c.SVal := (div_le_iff₀ c.SVal_pos).mp c.sSq_div_SVal_le_mVal
  linarith

lemma mVal_eq_SVal (c : Context) : c.mVal = c.SVal := by
  by_contra hne
  have hmltS : c.mVal < c.SVal := lt_of_le_of_ne c.mVal_le_SVal hne
  have hm_pos := c.mVal_pos
  have hS_pos := c.SVal_pos
  have hL_pos := c.hL
  have hγ_pos := c.γ_pos
  have hmS := c.mVal_mul_SVal
  set m := c.mVal
  set S := c.SVal
  set δ : ℝ := 1 / m - 1 / S
  have hδ : 0 < δ := sub_pos.mpr (one_div_lt_one_div_of_lt hm_pos hmltS)
  set A : ℝ := (3 + 2 * S / m) / c.L
  set B : ℝ := A / c.γ ^ 2
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  set ε : ℝ := min (m / 2)
    (min (c.L * δ / (2 * (c.L * B + (m + c.L) / S)))
      (c.L * δ / (4 * m * A * (m + c.L * δ / 2))))
  have hε : 0 < ε := lt_min (by linarith) (lt_min (by positivity) (by positivity))
  have hε_m2 : ε ≤ m / 2 := min_le_left _ _
  have hεm : ε < m := lt_of_le_of_lt hε_m2 (by linarith)
  have hε_B : (c.L * B + (m + c.L) / S) * ε ≤ c.L * δ / 2 := by
    have h1 : ε ≤ c.L * δ / (2 * (c.L * B + (m + c.L) / S)) :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have hpos : 0 < 2 * (c.L * B + (m + c.L) / S) := by positivity
    linarith [(le_div_iff₀ hpos).mp h1]
  have hε_A : A * ε ≤ c.L * δ / (4 * m * (m + c.L * δ / 2)) := by
    have h1 : ε ≤ c.L * δ / (4 * m * A * (m + c.L * δ / 2)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hpos : 0 < 4 * m * A * (m + c.L * δ / 2) := by positivity
    have h2 := (le_div_iff₀ hpos).mp h1
    rw [le_div_iff₀ (by positivity : 0 < 4 * m * (m + c.L * δ / 2))]
    linarith
  rcases c.tail_bounds hε with ⟨N₀, hN₀⟩
  rcases Metric.tendsto_atTop.mp c.rem_tendsto_zero ε hε with ⟨K₁, hK₁⟩
  rcases Metric.tendsto_atTop.mp c.X_summable.hasSum.tendsto_sum_nat ε hε with ⟨K₂, hK₂⟩
  rcases Metric.tendsto_atTop.mp c.q0_tendsto ε hε with ⟨Nq, hNq⟩
  set K : ℕ := max 2 (max K₁ K₂)
  have hK_ge2 : 2 ≤ K := le_max_left _ _
  have hrem_small : (c.lam * c.L / c.s) *
      ((∑' k : ℕ, (c.X k) ^ 2) - ∑ k ∈ Finset.range K, (c.X k) ^ 2) < ε := by
    have h := hK₁ K (le_trans (le_max_left _ _) (le_max_right _ _))
    have h1 : ∑ k ∈ Finset.range K, (c.X k) ^ 2 ≤ ∑' k : ℕ, (c.X k) ^ 2 :=
      c.X_summable.sum_le_tsum (Finset.range K) (fun _ _ => sq_nonneg _)
    have hnn : 0 ≤ (c.lam * c.L / c.s) *
        ((∑' k : ℕ, (c.X k) ^ 2) - ∑ k ∈ Finset.range K, (c.X k) ^ 2) :=
      mul_nonneg (div_nonneg (mul_nonneg c.lam_pos.le c.hL.le) c.s_pos.le) (sub_nonneg.mpr h1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
    exact h
  have hK_sum_ge : c.s ^ 2 / c.L - ε ≤ ∑ k ∈ Finset.range K, (c.X k) ^ 2 := by
    have h := hK₂ K (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [c.X_tsum, Real.dist_eq, abs_lt] at h
    linarith
  set N₁ : ℕ := max Nq (N₀ + K + 2)
  rcases c.near_sup N₁ hε with ⟨n, hnN₁, hn_sup⟩
  have hn_ge_Nq : Nq ≤ n := le_trans (le_max_left _ _) hnN₁
  have hn_ge_tail : N₀ + K + 2 ≤ n := le_trans (le_max_right _ _) hnN₁
  have hKn : K ≤ n := by omega
  have hq_small : c.q 0 (c.X n) (c.Y n) < ε := by
    have h := hNq n hn_ge_Nq
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (c.q0_nonneg _ _)] at h
    exact h
  have hpart2 := c.tail_Ico_bound hKn hrem_small
  have hsplit_unroll : c.a (n + 1) ≤ 2 * ε + ∑ k ∈ Finset.range K, (c.L / c.a (n - k)) * (c.X k) ^ 2 := by
    rw [c.a_unroll n, ← Finset.sum_range_add_sum_Ico _ hKn]
    linarith
  have hmε_pos : 0 < m - ε := sub_pos.mpr hεm
  have hinv_m_le : 1 / m ≤ 1 / (m - ε) := one_div_le_one_div_of_le hmε_pos (by linarith)
  have hS_diff : c.s ^ 2 / (m - ε) - S ≤ 2 * S / m * ε := by
    rw [← hmS]
    have h1 : m * S / (m - ε) - S = S * ε / (m - ε) := by
      have hmε0 : m - ε ≠ 0 := hmε_pos.ne'
      field_simp; ring
    have h2 : S * ε / (m - ε) ≤ S * ε / (m / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    have h3 : S * ε / (m / 2) = 2 * S / m * ε := by
      have hm0 : m ≠ 0 := hm_pos.ne'
      field_simp
    linarith
  have h0_mem : (0 : ℕ) ∈ Finset.range K := Finset.mem_range.mpr (by omega)
  have h1_mem : (1 : ℕ) ∈ Finset.range K := Finset.mem_range.mpr (by omega)
  have ha_n_inv : 1 / m - 1 / c.a n < A * ε := by
    have hsum0 : ∑ k ∈ Finset.range K, (c.L / c.a (n - k)) * (c.X k) ^ 2 =
        c.L / c.a n + ∑ k ∈ (Finset.range K).erase 0, (c.L / c.a (n - k)) * (c.X k) ^ 2 := by
      have h := Finset.add_sum_erase (Finset.range K) (fun k => (c.L / c.a (n - k)) * (c.X k) ^ 2) h0_mem
      simpa using h.symm
    have herase0 : ∑ k ∈ (Finset.range K).erase 0, (c.L / c.a (n - k)) * (c.X k) ^ 2 ≤
        (c.L / (m - ε)) * (c.s ^ 2 / c.L - 1) := by
      have hle1 : ∑ k ∈ (Finset.range K).erase 0, (c.L / c.a (n - k)) * (c.X k) ^ 2 ≤
          ∑ k ∈ (Finset.range K).erase 0, (c.L / (m - ε)) * (c.X k) ^ 2 := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkK : k < K := Finset.mem_range.mp (Finset.mem_of_mem_erase hk)
        have hnk : N₀ + 1 ≤ n - k := by omega
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left c.hL.le hmε_pos (hN₀ (n - k) hnk).1) (sq_nonneg _)
      rw [← Finset.mul_sum] at hle1
      have hsum_er : ∑ k ∈ (Finset.range K).erase 0, (c.X k) ^ 2 ≤ c.s ^ 2 / c.L - 1 := by
        have hadd := Finset.add_sum_erase (Finset.range K) (fun k => (c.X k) ^ 2) h0_mem
        have hX0 : (c.X 0) ^ 2 = 1 := by simp
        have hleK := c.X_sum_bound K
        linarith
      exact hle1.trans (mul_le_mul_of_nonneg_left hsum_er (div_nonneg c.hL.le hmε_pos.le))
    have hmul_id : (c.L / (m - ε)) * (c.s ^ 2 / c.L - 1) = c.s ^ 2 / (m - ε) - c.L / (m - ε) := by
      have hL0 : c.L ≠ 0 := c.hL.ne'
      have hmε0 : m - ε ≠ 0 := hmε_pos.ne'
      field_simp
    have hL_diff : c.L * (1 / (m - ε) - 1 / c.a n) < 3 * ε + (c.s ^ 2 / (m - ε) - S) := by
      have h1 : S - ε < 2 * ε + c.L / c.a n + (c.s ^ 2 / (m - ε) - c.L / (m - ε)) := by
        linarith
      linarith [show c.L * (1 / (m - ε) - 1 / c.a n) = c.L / (m - ε) - c.L / c.a n from by ring]
    have hL_diff2 : c.L * (1 / m - 1 / c.a n) < (3 + 2 * S / m) * ε := by
      have h1 : c.L * (1 / m - 1 / c.a n) ≤ c.L * (1 / (m - ε) - 1 / c.a n) :=
        mul_le_mul_of_nonneg_left (by linarith) c.hL.le
      linarith
    calc 1 / m - 1 / c.a n
        < (3 + 2 * S / m) * ε / c.L := (lt_div_iff₀' c.hL).mpr hL_diff2
      _ = A * ε := by dsimp [A]; ring
  have ha_nm1_inv : 1 / m - 1 / c.a (n - 1) < B * ε := by
    have hsum1 : ∑ k ∈ Finset.range K, (c.L / c.a (n - k)) * (c.X k) ^ 2 =
        (c.L / c.a (n - 1)) * c.γ ^ 2 +
          ∑ k ∈ (Finset.range K).erase 1, (c.L / c.a (n - k)) * (c.X k) ^ 2 := by
      have h := Finset.add_sum_erase (Finset.range K) (fun k => (c.L / c.a (n - k)) * (c.X k) ^ 2) h1_mem
      simpa using h.symm
    have herase1 : ∑ k ∈ (Finset.range K).erase 1, (c.L / c.a (n - k)) * (c.X k) ^ 2 ≤
        (c.L / (m - ε)) * (c.s ^ 2 / c.L - c.γ ^ 2) := by
      have hle1 : ∑ k ∈ (Finset.range K).erase 1, (c.L / c.a (n - k)) * (c.X k) ^ 2 ≤
          ∑ k ∈ (Finset.range K).erase 1, (c.L / (m - ε)) * (c.X k) ^ 2 := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkK : k < K := Finset.mem_range.mp (Finset.mem_of_mem_erase hk)
        have hnk : N₀ + 1 ≤ n - k := by omega
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left c.hL.le hmε_pos (hN₀ (n - k) hnk).1) (sq_nonneg _)
      rw [← Finset.mul_sum] at hle1
      have hsum_er : ∑ k ∈ (Finset.range K).erase 1, (c.X k) ^ 2 ≤ c.s ^ 2 / c.L - c.γ ^ 2 := by
        have hadd := Finset.add_sum_erase (Finset.range K) (fun k => (c.X k) ^ 2) h1_mem
        have hX1 : (c.X 1) ^ 2 = c.γ ^ 2 := by simp
        have hleK := c.X_sum_bound K
        linarith
      exact hle1.trans (mul_le_mul_of_nonneg_left hsum_er (div_nonneg c.hL.le hmε_pos.le))
    have hmul_id : (c.L / (m - ε)) * (c.s ^ 2 / c.L - c.γ ^ 2) =
        c.s ^ 2 / (m - ε) - c.L * c.γ ^ 2 / (m - ε) := by
      have hL0 : c.L ≠ 0 := c.hL.ne'
      have hmε0 : m - ε ≠ 0 := hmε_pos.ne'
      field_simp
    have hL_diff : c.L * c.γ ^ 2 * (1 / (m - ε) - 1 / c.a (n - 1)) < 3 * ε + (c.s ^ 2 / (m - ε) - S) := by
      have h1 : S - ε < 2 * ε + (c.L / c.a (n - 1)) * c.γ ^ 2 +
          (c.s ^ 2 / (m - ε) - c.L * c.γ ^ 2 / (m - ε)) := by linarith
      linarith [show c.L * c.γ ^ 2 * (1 / (m - ε) - 1 / c.a (n - 1)) =
        c.L * c.γ ^ 2 / (m - ε) - (c.L / c.a (n - 1)) * c.γ ^ 2 from by ring]
    have hL_diff2 : c.L * c.γ ^ 2 * (1 / m - 1 / c.a (n - 1)) < (3 + 2 * S / m) * ε := by
      have h1 : c.L * c.γ ^ 2 * (1 / m - 1 / c.a (n - 1)) ≤
          c.L * c.γ ^ 2 * (1 / (m - ε) - 1 / c.a (n - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    calc 1 / m - 1 / c.a (n - 1)
        < (3 + 2 * S / m) * ε / (c.L * c.γ ^ 2) := (lt_div_iff₀' (by positivity)).mpr hL_diff2
      _ = B * ε := by dsimp [B, A]; ring
  set n' : ℕ := n - 1
  have hn'_eq : n = n' + 1 := by omega
  have hKn' : K ≤ n' := by omega
  have ha_n_lower : m + c.L * δ / 2 < c.a n := by
    have h1 : ∑ k ∈ Finset.range K, (c.L / c.a (n' - k)) * (c.X k) ^ 2 ≤ c.a n := by
      rw [hn'_eq, c.a_unroll n']
      have hq0 : 0 ≤ c.q 0 (c.X n') (c.Y n') := c.q0_nonneg _ _
      have hsplit : ∑ k ∈ Finset.range n', (c.L / c.a (n' - k)) * (c.X k) ^ 2 =
          ∑ k ∈ Finset.range K, (c.L / c.a (n' - k)) * (c.X k) ^ 2 +
          ∑ k ∈ Finset.Ico K n', (c.L / c.a (n' - k)) * (c.X k) ^ 2 :=
        (Finset.sum_range_add_sum_Ico _ hKn').symm
      have hnn : 0 ≤ ∑ k ∈ Finset.Ico K n', (c.L / c.a (n' - k)) * (c.X k) ^ 2 := by
        refine Finset.sum_nonneg fun k hk => ?_
        have hkn : k < n' := (Finset.mem_Ico.mp hk).2
        have hapos : 0 < c.a (n' - k) := by
          have := c.a_pos (n' - k - 1)
          have hidx : n' - k - 1 + 1 = n' - k := by omega
          rwa [hidx] at this
        exact mul_nonneg (div_nonneg c.hL.le hapos.le) (sq_nonneg _)
      linarith
    have hsum0' : ∑ k ∈ Finset.range K, (c.L / c.a (n' - k)) * (c.X k) ^ 2 =
        c.L / c.a n' + ∑ k ∈ (Finset.range K).erase 0, (c.L / c.a (n' - k)) * (c.X k) ^ 2 := by
      have h := Finset.add_sum_erase (Finset.range K) (fun k => (c.L / c.a (n' - k)) * (c.X k) ^ 2) h0_mem
      simpa using h.symm
    have herase0' : (c.L / (S + ε)) * (c.s ^ 2 / c.L - ε - 1) ≤
        ∑ k ∈ (Finset.range K).erase 0, (c.L / c.a (n' - k)) * (c.X k) ^ 2 := by
      have hle1 : ∑ k ∈ (Finset.range K).erase 0, (c.L / (S + ε)) * (c.X k) ^ 2 ≤
          ∑ k ∈ (Finset.range K).erase 0, (c.L / c.a (n' - k)) * (c.X k) ^ 2 := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkK : k < K := Finset.mem_range.mp (Finset.mem_of_mem_erase hk)
        have hnk : N₀ + 1 ≤ n' - k := by omega
        have hapos : 0 < c.a (n' - k) := by
          have := c.a_pos (n' - k - 1)
          have hidx : n' - k - 1 + 1 = n' - k := by omega
          rwa [hidx] at this
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left c.hL.le hapos (hN₀ (n' - k) hnk).2) (sq_nonneg _)
      rw [← Finset.mul_sum] at hle1
      have hsum_er : c.s ^ 2 / c.L - ε - 1 ≤ ∑ k ∈ (Finset.range K).erase 0, (c.X k) ^ 2 := by
        have hadd := Finset.add_sum_erase (Finset.range K) (fun k => (c.X k) ^ 2) h0_mem
        have hX0 : (c.X 0) ^ 2 = 1 := by simp
        linarith
      exact (mul_le_mul_of_nonneg_left hsum_er (div_nonneg c.hL.le (by linarith))).trans hle1
    have hmul_id' : (c.L / (S + ε)) * (c.s ^ 2 / c.L - ε - 1) =
        (m * S - c.L * ε) / (S + ε) - c.L / (S + ε) := by
      have hL0 : c.L ≠ 0 := c.hL.ne'
      have hS0 : S + ε ≠ 0 := (by linarith : 0 < S + ε).ne'
      rw [← hmS]
      field_simp
    have hm_rem : m - ((m + c.L) / S) * ε ≤ (m * S - c.L * ε) / (S + ε) := by
      have h1 : (m * S - c.L * ε) / (S + ε) = m - ((m + c.L) * ε) / (S + ε) := by
        have hS0 : S + ε ≠ 0 := (by linarith : 0 < S + ε).ne'
        field_simp; ring
      have h2 : ((m + c.L) * ε) / (S + ε) ≤ ((m + c.L) * ε) / S :=
        div_le_div_of_nonneg_left (by positivity) hS_pos (by linarith)
      have h3 : ((m + c.L) * ε) / S = ((m + c.L) / S) * ε := by ring
      linarith
    have hinv_S : 1 / (S + ε) < 1 / S := one_div_lt_one_div_of_lt hS_pos (by linarith)
    have hstep : c.L * (δ - B * ε) < c.L / c.a n' - c.L / (S + ε) := by
      have h2 : δ - B * ε < 1 / c.a n' - 1 / (S + ε) := by
        dsimp [δ]
        linarith [ha_nm1_inv]
      have h3 := mul_lt_mul_of_pos_left h2 c.hL
      linarith [show c.L * (1 / c.a n' - 1 / (S + ε)) = c.L / c.a n' - c.L / (S + ε) from by ring]
    linarith
  have ha_n_pos : 0 < c.a n := by
    have := c.a_pos (n - 1)
    have hidx : n - 1 + 1 = n := by omega
    rwa [hidx] at this
  have hinv_an_lower : 1 / m - c.L * δ / (4 * m * (m + c.L * δ / 2)) < 1 / c.a n := by
    linarith [ha_n_inv, hε_A]
  have hprod_right : (m + c.L * δ / 2) * (1 / m - c.L * δ / (4 * m * (m + c.L * δ / 2))) =
      1 + c.L * δ / (4 * m) := by
    have hm0 : m ≠ 0 := hm_pos.ne'
    have hmδ0 : m + c.L * δ / 2 ≠ 0 := (by positivity : 0 < m + c.L * δ / 2).ne'
    field_simp; ring
  have hRHS_pos : 0 < 1 / m - c.L * δ / (4 * m * (m + c.L * δ / 2)) := by
    have h1 : 0 < (m + c.L * δ / 2) * (1 / m - c.L * δ / (4 * m * (m + c.L * δ / 2))) := by
      rw [hprod_right]; positivity
    exact pos_of_mul_pos_right h1 (by positivity : 0 ≤ m + c.L * δ / 2)
  have hmul_lt := mul_lt_mul'' ha_n_lower hinv_an_lower (by positivity) hRHS_pos.le
  have hprod_left : c.a n * (1 / c.a n) = 1 := by field_simp [ha_n_pos.ne']
  rw [hprod_left, hprod_right] at hmul_lt
  have hpos_term : 0 < c.L * δ / (4 * m) := by positivity
  linarith

lemma mVal_eq_s (c : Context) : c.mVal = c.s := by
  have hmS := c.mVal_mul_SVal
  rw [← c.mVal_eq_SVal] at hmS
  nlinarith [c.mVal_pos, c.s_pos]

lemma SVal_eq_s (c : Context) : c.SVal = c.s :=
  c.mVal_eq_SVal.symm.trans c.mVal_eq_s

lemma a_tendsto (c : Context) : Filter.Tendsto (fun n : ℕ => c.a (n + 1)) Filter.atTop (nhds c.s) := by
  have hmT := c.mSeq_tendsto
  have hST := c.SSeq_tendsto
  rw [c.mVal_eq_s] at hmT
  rw [c.SVal_eq_s] at hST
  rw [Metric.tendsto_atTop] at hmT hST ⊢
  intro ε hε
  rcases hmT ε hε with ⟨N₁, hN₁⟩
  rcases hST ε hε with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  set N := max N₁ N₂
  have h1 := hN₁ N (le_max_left _ _)
  have h2 := hN₂ N (le_max_right _ _)
  rw [Real.dist_eq, abs_lt] at h1 h2
  have hidx : N + 1 + (n - N) = n + 1 := by omega
  have hlo : c.s - ε < c.a (n + 1) := by
    have := c.mSeq_le N (n - N)
    rw [hidx] at this
    linarith
  have hhi : c.a (n + 1) < c.s + ε := by
    have := c.le_SSeq N (n - N)
    rw [hidx] at this
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

lemma b_tendsto (c : Context) :
    Filter.Tendsto (fun n : ℕ => c.b (n + 1)) Filter.atTop (nhds (c.r * c.s)) := by
  have hb_step : ∀ n : ℕ, |c.b (n + 1) - c.r * c.s| ≤ c.γ * |c.a n - c.s| + c.α * |c.b n - c.r * c.s| := by
    intro n
    have hrs : c.r * c.s = c.γ * c.s - c.α * (c.r * c.s) := by
      calc c.r * c.s = (c.γ - c.α * c.r) * c.s := by rw [c.γ_sub_αr]
        _ = c.γ * c.s - c.α * (c.r * c.s) := by ring
    have hdiff : c.b (n + 1) - c.r * c.s = c.γ * (c.a n - c.s) - c.α * (c.b n - c.r * c.s) := by
      rw [c.hb_rec n]
      change c.γ * c.a n - c.α * c.b n - c.r * c.s = c.γ * (c.a n - c.s) - c.α * (c.b n - c.r * c.s)
      linarith
    calc |c.b (n + 1) - c.r * c.s|
        = |c.γ * (c.a n - c.s) + -(c.α * (c.b n - c.r * c.s))| := by rw [hdiff]; ring_nf
      _ ≤ |c.γ * (c.a n - c.s)| + |-(c.α * (c.b n - c.r * c.s))| := abs_add_le _ _
      _ = c.γ * |c.a n - c.s| + c.α * |c.b n - c.r * c.s| := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos c.γ_pos, abs_of_pos c.hα0]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1α : 0 < 1 - c.α := by linarith [c.hα1]
  have ha_tend' := Metric.tendsto_atTop.mp c.a_tendsto ((1 - c.α) * ε / (2 * c.γ))
    (div_pos (mul_pos h1α hε) (mul_pos zero_lt_two c.γ_pos))
  rcases ha_tend' with ⟨N₀, hN₀⟩
  set N := N₀ + 1
  have hα_pow : Filter.Tendsto (fun k : ℕ => c.α ^ k * |c.b N - c.r * c.s|) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one c.hα0.le c.hα1).mul tendsto_const_nhds
  rcases Metric.tendsto_atTop.mp hα_pow (ε / 2) (by linarith) with ⟨K, hK⟩
  refine ⟨N + K, fun n hn => ?_⟩
  have hgeom : ∀ k : ℕ, |c.b (N + k) - c.r * c.s| ≤ c.α ^ k * |c.b N - c.r * c.s| + ε / 2 := by
    intro k
    induction k with
    | zero =>
      simp
      linarith
    | succ k ih =>
      have hstep := hb_step (N + k)
      have ha_small : |c.a (N + k) - c.s| < (1 - c.α) * ε / (2 * c.γ) := by
        have h := hN₀ (N₀ + k) (Nat.le_add_right N₀ k)
        have hidx : N + k = N₀ + k + 1 := by omega
        rw [hidx]
        simpa [Real.dist_eq] using h
      have hγa : c.γ * |c.a (N + k) - c.s| ≤ (1 - c.α) * ε / 2 := by
        have h1 := mul_le_mul_of_nonneg_left ha_small.le c.γ_pos.le
        have hγ0 : c.γ ≠ 0 := c.γ_pos.ne'
        calc c.γ * |c.a (N + k) - c.s| ≤ c.γ * ((1 - c.α) * ε / (2 * c.γ)) := h1
          _ = (1 - c.α) * ε / 2 := by field_simp
      have hidx : N + (k + 1) = N + k + 1 := by omega
      rw [hidx]
      calc |c.b (N + k + 1) - c.r * c.s|
          ≤ c.γ * |c.a (N + k) - c.s| + c.α * |c.b (N + k) - c.r * c.s| := hstep
        _ ≤ (1 - c.α) * ε / 2 + c.α * (c.α ^ k * |c.b N - c.r * c.s| + ε / 2) :=
          add_le_add hγa (mul_le_mul_of_nonneg_left ih c.hα0.le)
        _ = c.α ^ (k + 1) * |c.b N - c.r * c.s| + ε / 2 := by rw [pow_succ']; ring
  set k := n + 1 - N
  have hk_ge : K ≤ k := by omega
  have hn_eq : n + 1 = N + k := by omega
  have hpow_small : c.α ^ k * |c.b N - c.r * c.s| < ε / 2 := by
    have h := hK k hk_ge
    have hα_nn : 0 ≤ c.α := c.hα0.le
    have hnn : 0 ≤ c.α ^ k * |c.b N - c.r * c.s| := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
    exact h
  rw [Real.dist_eq, hn_eq]
  linarith [hgeom k]

end Context

end MO360318

theorem OMA.solution : type_of% @OMA.S_mo_360318.main := by
  intro α β L a b hα0 hα1 hβ0 hβ1 hL ha0 hab0 ha01 ha_rec hb_rec
  let c : MO360318.Context := ⟨α, β, L, a, b, hα0, hα1, hβ0, hβ1, hL, ha0, hab0, ha01, ha_rec, hb_rec⟩
  exact c.a_tendsto.prodMk_nhds c.b_tendsto
