import OMAStatements.S_mo_148816

open scoped BigOperators
open OMA.S_mo_148816

private lemma sum_sub_left {p : ℕ} [NeZero p] (f : ZMod p → ℝ) (x : ZMod p) :
    (∑ y, f (x - y)) = ∑ y, f y :=
  (Equiv.subLeft x).sum_comp f

private lemma sum_sub_right {p : ℕ} [NeZero p] (f : ZMod p → ℝ) (y : ZMod p) :
    (∑ x, f (x - y)) = ∑ x, f x :=
  (Equiv.subRight y).sum_comp f

private lemma uniform_mass (p : ℕ) [NeZero p] : ∑ x, unif p x = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp [unif, ZMod.card, hp]

private lemma law_one {p : ℕ} [NeZero p] (μ : ZMod p → ℝ) : lawSum μ 1 = μ := by
  classical
  funext x
  simp [lawSum, conv, Pi.single_apply, ite_mul]

private lemma convolution_mass {p : ℕ} [NeZero p] (f g : ZMod p → ℝ) :
    (∑ x, conv f g x) = (∑ x, f x) * ∑ x, g x := by
  simp only [conv]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_sub_right, ← Finset.sum_mul]

private lemma law_mass {p : ℕ} [NeZero p] (μ : ZMod p → ℝ) (hμ : ∑ x, μ x = 1)
    (n : ℕ) : ∑ x, lawSum μ n x = 1 := by
  induction n with
  | zero => classical simp [lawSum, Pi.single_apply]
  | succ n ih => simp [lawSum, convolution_mass, ih, hμ]

/-- Convolution of two centered laws is the centered convolution, as in Kevin P. Costello's
answer to the two-law problem at https://mathoverflow.net/questions/148779. -/
private lemma centered_convolution {p : ℕ} [NeZero p] (f g : ZMod p → ℝ)
    (hf : ∑ x, f x = 1) (hg : ∑ x, g x = 1) (x : ZMod p) :
    conv f g x - unif p x = conv (fun y => f y - unif p y) (fun y => g y - unif p y) x := by
  let c : ℝ := unif p x
  have hc : ∑ _y : ZMod p, c = 1 := uniform_mass p
  change conv f g x - c = conv (fun y => f y - c) (fun y => g y - c) x
  simp only [conv, sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, sum_sub_left, hf, hg, hc]
  ring

/-- Summing the pointwise triangle inequality gives submultiplicativity of the ℓ¹ norm. -/
private lemma convolution_bound {p : ℕ} [NeZero p] (f g : ZMod p → ℝ) :
    (∑ x, |conv f g x|) ≤ (∑ x, |f x|) * ∑ x, |g x| := by
  calc
    (∑ x, |conv f g x|) ≤ ∑ x, ∑ y, |f y * g (x - y)| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, conv (fun y => |f y|) (fun y => |g y|) x := by simp only [conv, abs_mul]
    _ = _ := convolution_mass _ _

private lemma law_bound {p : ℕ} [NeZero p] (μ : ZMod p → ℝ) (hμ : ∑ x, μ x = 1)
    (n : ℕ) (hn : 1 ≤ n) :
    (∑ x, |lawSum μ n x - unif p x|) ≤ (∑ x, |μ x - unif p x|) ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [law_one]
    | succ n =>
      have h := ih (by omega)
      rw [pow_succ]
      change (∑ x, |conv (lawSum μ (n + 1)) μ x - unif p x|) ≤ _
      simp only [centered_convolution _ _ (law_mass μ hμ (n + 1)) hμ]
      exact (convolution_bound _ _).trans
        (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ => abs_nonneg _))

private lemma sum_two (f : ZMod 2 → ℝ) : ∑ x, f x = f 0 + f 1 := by
  rw [← (ZMod.finEquiv 2).toEquiv.sum_comp f, Fin.sum_univ_two]
  simp

/-- On the two-element group the two deviations are opposite and each step multiplies
them by the difference of the two masses. -/
private lemma law_two (δ : ℝ) (μ : ZMod 2 → ℝ)
    (h₀ : μ 0 = 1 / 2 + δ) (h₁ : μ 1 = 1 / 2 - δ) (n : ℕ) :
    lawSum μ n 0 = 1 / 2 + (2 * δ) ^ n / 2 ∧
    lawSum μ n 1 = 1 / 2 - (2 * δ) ^ n / 2 := by
  have h01 : (0 - 1 : ZMod 2) = 1 := by decide
  induction n with
  | zero =>
    norm_num [lawSum, Pi.single_apply, show (1 : ZMod 2) ≠ 0 by decide]
  | succ n ih =>
    simp only [lawSum, conv, sum_two, sub_zero, h01, sub_self, h₀, h₁, ih.1, ih.2, pow_succ]
    constructor <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_148816.main := by
  constructor
  · intro p _ μ _ hμ n hn
    have h : 2 * tv μ (unif p) = ∑ x, |μ x - unif p x| := by
      unfold tv
      ring
    rw [h]
    exact div_le_div_of_nonneg_right (law_bound μ hμ n hn) (by norm_num)
  · intro δ hδ hhalf
    let μ : ZMod 2 → ℝ := fun x => if x = 0 then 1 / 2 + δ else 1 / 2 - δ
    have h₀ : μ 0 = 1 / 2 + δ := by simp [μ]
    have h₁ : μ 1 = 1 / 2 - δ := by simp [μ, show (1 : ZMod 2) ≠ 0 by decide]
    refine ⟨μ, ?_, ?_, ?_, ?_⟩
    · intro x
      dsimp [μ]
      split <;> linarith
    · rw [sum_two, h₀, h₁]
      ring
    · rw [tv, sum_two]
      simp only [unif, Nat.cast_ofNat, h₀, h₁, add_sub_cancel_left, sub_sub_cancel_left,
        abs_neg, abs_of_nonneg hδ]
      ring
    · intro n
      obtain ⟨hn₀, hn₁⟩ := law_two δ μ h₀ h₁ n
      have hnonneg : 0 ≤ (2 * δ) ^ n / 2 := by positivity
      rw [tv, sum_two]
      simp only [unif, Nat.cast_ofNat, hn₀, hn₁, add_sub_cancel_left, sub_sub_cancel_left,
        abs_neg, abs_of_nonneg hnonneg]
      ring
