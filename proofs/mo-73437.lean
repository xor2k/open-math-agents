import OMAStatements.S_mo_73437
open OMA.S_mo_73437

namespace LatticeCounterexample

noncomputable def step (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => (3 * f 0 + f 1) / 4
  | n + 1 => (2 * f n + f (n + 1) + f (n + 2)) / 4

noncomputable def profile : ℕ → ℕ → ℝ
  | 0 => fun n => if n = 0 then 1 else 0
  | k + 1 => step (profile k)

lemma profile_bounds (k n : ℕ) : 0 ≤ profile k n ∧ profile k n ≤ 1 := by
  induction k generalizing n with
  | zero =>
    simp only [profile]
    split <;> norm_num
  | succ k ih =>
    cases n with
    | zero =>
      simp only [profile, step]
      constructor <;> linarith [(ih 0).1, (ih 0).2, (ih 1).1, (ih 1).2]
    | succ n =>
      simp only [profile, step]
      constructor <;>
        linarith [(ih n).1, (ih n).2, (ih (n+1)).1, (ih (n+1)).2,
          (ih (n+2)).1, (ih (n+2)).2]

lemma profile_zero (k n : ℕ) (h : k < n) : profile k n = 0 := by
  induction k generalizing n with
  | zero => simp [profile, Nat.ne_of_gt h]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [profile, step, ih n (by omega), ih (n+1) (by omega),
        ih (n+2) (by omega)]
      norm_num

lemma profile_decreases (k n : ℕ) : profile k (n+1) ≤ profile k n := by
  induction k generalizing n with
  | zero =>
    cases n <;> simp [profile]
  | succ k ih =>
    cases n with
    | zero =>
      simp only [profile, step]
      linarith [ih 0, ih 1]
    | succ n =>
      simp only [profile, step]
      linarith [ih n, ih (n+1), ih (n+2)]

lemma profile_le_center (k n : ℕ) : profile k n ≤ profile k 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (profile_decreases k n).trans ih

noncomputable def weight (n : ℕ) : ℝ := (1 / 2) ^ n

lemma weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  unfold weight
  positivity

lemma weight_succ (n : ℕ) : weight (n+1) = weight n / 2 := by
  unfold weight
  rw [pow_succ]
  ring

lemma step_mass (f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range (N+1), weight n * step f n) =
      (∑ n ∈ Finset.range (N+1), weight n * f n) +
        weight N / 4 * (f (N+1) - f N) := by
  induction N with
  | zero => (simp [step, weight]; ring)
  | succ N ih =>
    rw [Finset.sum_range_succ, ih,
      Finset.sum_range_succ (f := fun n => weight n * f n) (N+1), weight_succ]
    simp only [step]
    ring

lemma profile_mass (k : ℕ) :
    (∑ n ∈ Finset.range (k+1), weight n * profile k n) = 1 := by
  induction k with
  | zero => norm_num [weight, profile]
  | succ k ih =>
    change (∑ n ∈ Finset.range (k+1+1), weight n * step (profile k) n) = 1
    rw [step_mass, Finset.sum_range_succ, ih, profile_zero k (k+1) (by omega),
      profile_zero k (k+1+1) (by omega)]
    ring

lemma sum_weight (N : ℕ) :
    (∑ n ∈ Finset.range N, weight n) = 2 - 2 * weight N := by
  induction N with
  | zero => norm_num [weight]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, weight_succ]
    ring

lemma profile_center (k : ℕ) : 1 / 2 ≤ profile k 0 := by
  have h : (∑ n ∈ Finset.range (k+1), weight n * profile k n) ≤
      ∑ n ∈ Finset.range (k+1), weight n * profile k 0 :=
    Finset.sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_left (profile_le_center k n) (weight_nonneg n)
  rw [profile_mass, ← Finset.sum_mul, sum_weight] at h
  have hh : (2 - 2 * weight (k+1)) * profile k 0 ≤ 2 * profile k 0 :=
    mul_le_mul_of_nonneg_right (by linarith [weight_nonneg (k+1)])
      (profile_bounds k 0).1
  linarith

noncomputable def term (t : ℝ) (k : ℕ) : ℝ :=
  t ^ k / (k.factorial : ℝ)

lemma term_nonneg {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : 0 ≤ term t k := by
  unfold term
  positivity

lemma term_mono {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) (k : ℕ) :
    term s k ≤ term t k := by
  unfold term
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hs h _) (by positivity)

lemma abs_term (t : ℝ) (k : ℕ) : |term t k| = term |t| k := by
  unfold term
  rw [abs_div, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (k.factorial : ℝ))]

lemma term_summable (t : ℝ) : Summable (term t) :=
  Real.summable_pow_div_factorial t

lemma tsum_term (t : ℝ) : (∑' k, term t k) = Real.exp t := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  simp [term, div_eq_mul_inv, mul_comm, smul_eq_mul]

lemma term_deriv (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s => term s (k+1)) (term t k) t := by
  have h : ((↑(k+1 : ℕ) : ℝ) * t ^ (k+1-1)) / ((k+1).factorial : ℝ) =
      term t k := by
    simp only [term, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    have hk : (0 : ℝ) < k + 1 := by positivity
    have hf : (0 : ℝ) < k.factorial := by positivity
    field_simp
  exact h ▸ (hasDerivAt_pow (k+1) t).div_const ((k+1).factorial : ℝ)

noncomputable def series (t : ℝ) (n : ℕ) : ℝ :=
  ∑' k, profile k n * term t k

lemma series_summable (t : ℝ) (n : ℕ) :
    Summable (fun k => profile k n * term t k) := by
  apply (term_summable |t|).of_norm_bounded
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (profile_bounds k n).1, abs_term]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (profile_bounds k n).2 (term_nonneg (abs_nonneg t) k)

lemma series_bounds {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ series t n ∧ series t n ≤ Real.exp t := by
  have hn (k : ℕ) : 0 ≤ profile k n * term t k :=
    mul_nonneg (profile_bounds k n).1 (term_nonneg ht k)
  constructor
  · exact tsum_nonneg hn
  · rw [← tsum_term]
    exact Summable.tsum_le_tsum (fun k => by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (profile_bounds k n).2 (term_nonneg ht k))
      (series_summable t n) (term_summable t)

lemma series_center {t : ℝ} (ht : 0 ≤ t) :
    1 / 2 * Real.exp t ≤ series t 0 := by
  rw [← tsum_term, ← (term_summable t).tsum_mul_left]
  exact Summable.tsum_le_tsum (fun k =>
    mul_le_mul_of_nonneg_right (profile_center k) (term_nonneg ht k))
    ((term_summable t).mul_left _) (series_summable t 0)

lemma series_deriv_sum (t : ℝ) (n : ℕ) :
    HasDerivAt (fun s => series s n) (∑' k, profile (k+1) n * term t k) t := by
  let R : ℝ := |t| + 1
  have ht : t ∈ Set.Ioo (-R) R := by
    constructor <;> dsimp [R] <;> linarith [le_abs_self t, neg_abs_le t]
  have h0 : (0 : ℝ) ∈ Set.Ioo (-R) R := by
    constructor <;> dsimp [R] <;> linarith [abs_nonneg t]
  have hd : HasDerivAt (fun s => ∑' k, profile (k+1) n * term s (k+1))
      (∑' k, profile (k+1) n * term t k) t := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun k s => profile (k+1) n * term s (k+1))
      (g' := fun k s => profile (k+1) n * term s k)
      (term_summable R) isOpen_Ioo ((convex_Ioo (-R) R).isPreconnected) ?_ ?_ h0 ?_ ht
    · intro k s hs
      exact (term_deriv k s).const_mul _
    · intro k s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (profile_bounds (k+1) n).1, abs_term]
      calc
        profile (k+1) n * term |s| k ≤ 1 * term |s| k :=
          mul_le_mul_of_nonneg_right (profile_bounds (k+1) n).2 (term_nonneg (abs_nonneg s) k)
        _ ≤ term R k := by
          rw [one_mul]
          apply term_mono (abs_nonneg s)
          exact (abs_lt.mpr hs).le
    · exact (summable_nat_add_iff 1).2 (series_summable 0 n)
  have heq : (fun s => series s n) =
      fun s => profile 0 n + (∑' k, profile (k+1) n * term s (k+1)) := by
    funext s
    unfold series
    rw [(series_summable s n).tsum_eq_zero_add]
    simp [term]
  rw [heq]
  exact hd.const_add (profile 0 n)

lemma series_mix (t a b c : ℝ) (i j k : ℕ) :
    (∑' l, (a * profile l i + b * profile l j + c * profile l k) * term t l) =
      a * series t i + b * series t j + c * series t k := by
  let f := fun l => a * (profile l i * term t l)
  let g := fun l => b * (profile l j * term t l)
  let h := fun l => c * (profile l k * term t l)
  have hf : Summable f := (series_summable t i).mul_left a
  have hg : Summable g := (series_summable t j).mul_left b
  have hh : Summable h := (series_summable t k).mul_left c
  calc
    _ = (∑' l, ((f l + g l) + h l)) := by
      apply tsum_congr
      intro l
      dsimp [f, g, h]
      ring
    _ = ((∑' l, f l) + (∑' l, g l)) + ∑' l, h l := by
      rw [(hf.add hg).tsum_add hh, hf.tsum_add hg]
    _ = _ := by
      simp only [f, g, h, (series_summable t i).tsum_mul_left,
        (series_summable t j).tsum_mul_left, (series_summable t k).tsum_mul_left, series]

lemma series_deriv (t : ℝ) (n : ℕ) :
    HasDerivAt (fun s => series s n) (step (series t) n) t := by
  convert series_deriv_sum t n using 1
  cases n with
  | zero =>
    simp only [step, profile]
    calc
      _ = 3/4 * series t 0 + 1/4 * series t 1 + 0 * series t 0 := by ring
      _ = ∑' l, (3/4 * profile l 0 + 1/4 * profile l 1 + 0 * profile l 0) * term t l :=
        (series_mix t (3/4) (1/4) 0 0 1 0).symm
      _ = _ := by
        apply tsum_congr
        intro l
        ring
  | succ n =>
    simp only [step, profile]
    calc
      _ = 1/2 * series t n + 1/4 * series t (n+1) + 1/4 * series t (n+2) := by ring
      _ = ∑' l, (1/2 * profile l n + 1/4 * profile l (n+1) +
        1/4 * profile l (n+2)) * term t l :=
        (series_mix t (1/2) (1/4) (1/4) n (n+1) (n+2)).symm
      _ = _ := by
        apply tsum_congr
        intro l
        ring

noncomputable def right (n : ℤ) : ℝ :=
  if n < 0 then 1 / 2 else if n = 0 then 1 / 8 else 1 / 4

noncomputable def left (n : ℤ) : ℝ := right (-n)

lemma right_bounds (n : ℤ) : (1 / 8 : ℝ) ≤ right n ∧ right n ≤ 1 / 2 := by
  unfold right
  split
  · norm_num
  · split <;> norm_num

lemma step_lattice (f : ℕ → ℝ) (n : ℤ) :
    step f n.natAbs - f n.natAbs =
      right n * (f (n+1).natAbs - f n.natAbs) +
      left n * (f (n-1).natAbs - f n.natAbs) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have h₁ : n.natAbs = (n+1).natAbs + 1 := by omega
    have h₂ : (n-1).natAbs = n.natAbs + 1 := by omega
    simp [right, left, hn, not_lt_of_gt hn, show -n ≠ 0 by omega, h₂, h₁, step]
    ring
  · (norm_num [step, right, left]; ring)
  · have h₁ : n.natAbs = (n-1).natAbs + 1 := by omega
    have h₂ : (n+1).natAbs = n.natAbs + 1 := by omega
    simp [right, left, show ¬ n < 0 by omega, show n ≠ 0 by omega,
      hn, h₂, h₁, step]
    ring

noncomputable def value (t : ℝ) (n : ℤ) : ℝ :=
  Real.exp (-t) * series t n.natAbs

lemma exp_cancel (t : ℝ) : Real.exp (-t) * Real.exp t = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

lemma value_bounds {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    0 ≤ value t n ∧ value t n ≤ 1 := by
  have he := (Real.exp_pos (-t)).le
  obtain ⟨hl, hu⟩ := series_bounds ht n.natAbs
  refine ⟨mul_nonneg he hl, ?_⟩
  unfold value
  have h := mul_le_mul_of_nonneg_left hu he
  rwa [exp_cancel] at h

lemma value_center {t : ℝ} (ht : 0 ≤ t) : (1 / 2 : ℝ) ≤ value t 0 := by
  have h := mul_le_mul_of_nonneg_left (series_center ht) (Real.exp_pos (-t)).le
  calc
    (1 / 2 : ℝ) = Real.exp (-t) * (1 / 2 * Real.exp t) := by
      rw [mul_left_comm, exp_cancel, mul_one]
    _ ≤ value t 0 := h

lemma value_zero (n : ℤ) : value 0 n = if n = 0 then 1 else 0 := by
  unfold value series
  rw [tsum_eq_single 0]
  · simp [term, profile]
  · intro k hk
    simp [term, zero_pow hk]

lemma value_deriv (t : ℝ) (n : ℤ) :
    HasDerivAt (fun s => value s n)
      (right n * (value t (n+1) - value t n) +
        left n * (value t (n-1) - value t n)) t := by
  have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    simp only [mul_neg, mul_one] at h
    exact h
  have hd := he.mul (series_deriv t n.natAbs)
  have heq : -Real.exp (-t) * series t n.natAbs + Real.exp (-t) * step (series t) n.natAbs =
      right n * (value t (n+1) - value t n) +
        left n * (value t (n-1) - value t n) := by
    unfold value
    have hh := congrArg (fun x => Real.exp (-t) * x) (step_lattice (series t) n)
    linear_combination hh
  rw [heq] at hd
  exact hd

noncomputable def solution (t : ℝ) (n m : ℤ) : ℝ := value t n * value t m

lemma parabolic :
    IsUniformlyParabolic (fun n _ => right n) (fun n _ => left n)
      (fun _ m => right m) (fun _ m => left m) := by
  refine ⟨1 / 8, 1 / 2, by norm_num, by norm_num, ?_⟩
  intro n m
  exact ⟨right_bounds n, right_bounds (-n), right_bounds m, right_bounds (-m)⟩

lemma bounded_solution :
    IsBoundedSolution (fun n _ => right n) (fun n _ => left n)
      (fun _ m => right m) (fun _ m => left m) solution := by
  constructor
  · intro n m t _
    have hd := (value_deriv t n).mul (value_deriv t m)
    have heq :
        (right n * (value t (n+1) - value t n) +
          left n * (value t (n-1) - value t n)) * value t m +
        value t n * (right m * (value t (m+1) - value t m) +
          left m * (value t (m-1) - value t m)) =
        latticeRHS (fun n _ => right n) (fun n _ => left n)
          (fun _ m => right m) (fun _ m => left m) (solution t) n m := by
      unfold latticeRHS solution
      ring
    rw [heq] at hd
    exact hd.hasDerivWithinAt
  · refine ⟨1, ?_⟩
    intro t ht n m
    obtain ⟨hn₀, hn₁⟩ := value_bounds ht n
    obtain ⟨hm₀, hm₁⟩ := value_bounds ht m
    unfold solution
    rw [abs_of_nonneg (mul_nonneg hn₀ hm₀)]
    simpa only [one_mul] using mul_le_mul hn₁ hm₁ hm₀ zero_le_one

lemma initial_l1 : InL1 (solution 0) := by
  unfold InL1
  apply summable_of_ne_finset_zero (s := {((0 : ℤ), (0 : ℤ))})
  rintro ⟨n, m⟩ h
  have hn : n ≠ 0 ∨ m ≠ 0 := by
    by_contra! hh
    exact h (by simp [hh.1, hh.2])
  rcases hn with hn | hm
  · simp [solution, value_zero, hn]
  · simp [solution, value_zero, hm]

end LatticeCounterexample

open LatticeCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_73437.main) := by
  intro h
  have hd := h _ _ _ _ parabolic solution bounded_solution initial_l1
  obtain ⟨T, hT⟩ := hd (1 / 4) (by norm_num)
  have he := hT (max T 0) (le_max_left _ _) 0 0
  have ht : (0 : ℝ) ≤ max T 0 := le_max_right _ _
  have hc := value_center ht
  have hv := (value_bounds ht 0).1
  have hq : (1 / 2 : ℝ) * (1 / 2) ≤ value (max T 0) 0 * value (max T 0) 0 :=
    mul_le_mul hc hc (by norm_num) hv
  rw [solution, abs_of_nonneg (mul_nonneg hv hv)] at he
  linarith
