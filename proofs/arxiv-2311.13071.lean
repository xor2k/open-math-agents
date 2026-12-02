import OMAStatements.S_arxiv_2311_13071
import Mathlib

namespace OMA.Help_arxiv_2311_13071
open OMA.S_arxiv_2311_13071

lemma h_zero (t x : ℝ) : h 0 t x = 1 := by simp [h]

lemma h_one (t x : ℝ) : h 1 t x = x := by
  simp [h, Finset.sum_range_succ, Nat.descFactorial]

lemma h_zero_zero (n : ℕ) (hn : 1 ≤ n) : h n 0 0 = 0 := by
  unfold h
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp; omega
  · simp [hk.ne']

lemma hasDeriv_x (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun y => h (n + 1) t y) (((n : ℝ) + 1) * h n t x) x := by
  unfold h
  have hd : ∀ k ∈ Finset.range (n + 1 + 1), HasDerivAt
      (fun y : ℝ => ((n + 1).descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) * (-t / 2) ^ k * y ^ (n + 1 - 2 * k))
      (((n + 1).descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) * (-t / 2) ^ k *
        (((n + 1 - 2 * k : ℕ) : ℝ) * x ^ (n + 1 - 2 * k - 1))) x := fun k _ =>
    (hasDerivAt_pow (n + 1 - 2 * k) x).const_mul _
  refine (HasDerivAt.fun_sum hd).congr_deriv ?_
  rw [Finset.sum_range_succ, Finset.mul_sum]
  have hlast : (((n + 1).descFactorial (2 * (n + 1)) : ℕ) : ℝ) = 0 := by
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
  rw [hlast]
  simp only [zero_div, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h1 : ((n + 1 - 2 * k : ℕ) : ℝ) * (((n + 1).descFactorial (2 * k) : ℕ) : ℝ) =
      ((n : ℝ) + 1) * ((n.descFactorial (2 * k) : ℕ) : ℝ) := by
    have := Nat.succ_descFactorial n (2 * k)
    exact_mod_cast this
  have h2 : n + 1 - 2 * k - 1 = n - 2 * k := by omega
  rw [h2]
  have : ((n + 1 - 2 * k : ℕ) : ℝ) * (((n + 1).descFactorial (2 * k) : ℕ) : ℝ) / (k.factorial : ℝ) =
      ((n : ℝ) + 1) * ((n.descFactorial (2 * k) : ℕ) : ℝ) / (k.factorial : ℝ) := by rw [h1]
  calc ((((n + 1).descFactorial (2 * k) : ℕ) : ℝ) / (k.factorial : ℝ) * (-t / 2) ^ k *
        (((n + 1 - 2 * k : ℕ) : ℝ) * x ^ (n - 2 * k)))
      = (((n + 1 - 2 * k : ℕ) : ℝ) * (((n + 1).descFactorial (2 * k) : ℕ) : ℝ) / (k.factorial : ℝ)) *
        (-t / 2) ^ k * x ^ (n - 2 * k) := by ring
    _ = _ := by rw [this]; ring

lemma hasDeriv_t (m : ℕ) (t x : ℝ) :
    HasDerivAt (fun s => h (m + 2) s x)
      (-(1 / 2) * ((m : ℝ) + 2) * ((m : ℝ) + 1) * h m t x) t := by
  unfold h
  have hk : ∀ k : ℕ, HasDerivAt (fun s : ℝ => (-s / 2) ^ k) ((k : ℝ) * (-t / 2) ^ (k - 1) * (-1 / 2)) t := by
    intro k
    have := ((hasDerivAt_id t).neg.div_const 2).pow k
    refine this.congr_deriv ?_
    simp
  have hd : ∀ k ∈ Finset.range (m + 2 + 1), HasDerivAt
      (fun s : ℝ => ((m + 2).descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) * (-s / 2) ^ k * x ^ (m + 2 - 2 * k))
      (((m + 2).descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) *
        ((k : ℝ) * (-t / 2) ^ (k - 1) * (-1 / 2)) * x ^ (m + 2 - 2 * k)) t := fun k _ =>
    (((hk k).const_mul _).mul_const _)
  refine (HasDerivAt.fun_sum hd).congr_deriv ?_
  rw [Finset.sum_range_succ', Finset.sum_range_succ, Finset.mul_sum]
  have hlast : (((m + 2).descFactorial (2 * (m + 1 + 1)) : ℕ) : ℝ) = 0 := by
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
  rw [hlast]
  simp only [zero_div, zero_mul, add_zero, Nat.cast_zero, mul_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  have e1 : (m + 2).descFactorial (2 * (k + 1)) = (m + 2) * ((m + 1) * m.descFactorial (2 * k)) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.succ_descFactorial_succ,
      Nat.succ_descFactorial_succ]
  have e2 : m + 2 - 2 * (k + 1) = m - 2 * k := by omega
  rw [e1, e2, Nat.factorial_succ]
  push_cast
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma part_d (n : ℕ) (t x : ℝ) (hn : 1 ≤ n) :
    deriv (fun y => h n t y) x = n * h (n - 1) t x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [(hasDeriv_x m t x).deriv]
  simp

lemma part_c (n : ℕ) (t x : ℝ) :
    deriv (fun s => h n s x) t + 1 / 2 * deriv (fun y => deriv (fun z => h n t z) y) x = 0 := by
  rcases n with _ | _ | m
  · simp [h_zero]
  · simp [h_one]
  · have h1 : (fun z => h (m + 2) t z) = fun z => h (m + 1 + 1) t z := rfl
    have e : (fun y => deriv (fun z => h (m + 2) t z) y) = fun y => ((m : ℝ) + 1 + 1) * h (m + 1) t y := by
      funext y
      rw [h1, (hasDeriv_x (m + 1) t y).deriv]; push_cast; ring
    rw [e, deriv_const_mul _ (hasDeriv_x m t x).differentiableAt, (hasDeriv_x m t x).deriv,
      (hasDeriv_t m t x).deriv]
    ring

lemma term_eq (α t x : ℝ) (n : ℕ) :
    α ^ n / (n.factorial : ℝ) * h n t x =
      ∑ k ∈ Finset.range (n / 2 + 1),
        ((-(α ^ 2 * t) / 2) ^ k / (k.factorial : ℝ)) * ((α * x) ^ (n - 2 * k) / ((n - 2 * k).factorial : ℝ)) := by
  unfold h
  have hsub : ∑ k ∈ Finset.range (n / 2 + 1), ((n.descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) *
      (-t / 2) ^ k * x ^ (n - 2 * k)) = ∑ k ∈ Finset.range (n + 1), ((n.descFactorial (2 * k) : ℝ) /
      (k.factorial : ℝ) * (-t / 2) ^ k * x ^ (n - 2 * k)) := by
    apply Finset.sum_subset
    · intro k hk; simp at hk ⊢; omega
    · intro k hk hk'
      simp at hk hk'
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
  rw [← hsub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp at hk
  have h2k : 2 * k ≤ n := by omega
  have hfac := Nat.factorial_mul_descFactorial h2k
  have hfac' : ((n - 2 * k).factorial : ℝ) * (n.descFactorial (2 * k) : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast hfac
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hk0 : (k.factorial : ℝ) ≠ 0 := by positivity
  have hnk : ((n - 2 * k).factorial : ℝ) ≠ 0 := by positivity
  have hpow : α ^ n = α ^ (2 * k) * α ^ (n - 2 * k) := by rw [← pow_add]; congr 1; omega
  have hdesc : (n.descFactorial (2 * k) : ℝ) = (n.factorial : ℝ) / ((n - 2 * k).factorial : ℝ) := by
    rw [eq_div_iff hnk, mul_comm]; exact hfac'.symm ▸ rfl
  rw [hdesc, hpow, pow_mul]
  field_simp
  ring

lemma exp_hasSum (u : ℝ) : HasSum (fun k : ℕ => u ^ k / (k.factorial : ℝ)) (Real.exp u) := by
  have := NormedSpace.expSeries_div_hasSum_exp u
  rwa [← Real.exp_eq_exp_ℝ] at this

lemma gen_hasSum (u v : ℝ) :
    HasSum (fun n : ℕ => ∑ k ∈ Finset.range (n / 2 + 1),
        (u ^ k / (k.factorial : ℝ)) * (v ^ (n - 2 * k) / ((n - 2 * k).factorial : ℝ)))
      (Real.exp u * Real.exp v) := by
  classical
  let A : ℕ → ℝ := fun i => if Even i then u ^ (i / 2) / ((i / 2).factorial : ℝ) else 0
  let B : ℕ → ℝ := fun j => v ^ j / (j.factorial : ℝ)
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by simpa using h
  have hrange : ∀ i ∉ Set.range (fun k : ℕ => 2 * k), A i = 0 := by
    intro i hi
    have : ¬ Even i := by
      rintro ⟨r, hr⟩
      exact hi ⟨r, by simp; omega⟩
    simp [A, this]
  have hAcomp : (A ∘ fun k : ℕ => 2 * k) = fun k => u ^ k / (k.factorial : ℝ) := by
    funext k; simp [A]
  have hA : HasSum A (Real.exp u) := by
    rw [← hinj.hasSum_iff hrange, hAcomp]; exact exp_hasSum u
  have hB : HasSum B (Real.exp v) := exp_hasSum v
  have hAn : Summable (fun i => ‖A i‖) := by
    have h0 : ∀ i ∉ Set.range (fun k : ℕ => 2 * k), ‖A i‖ = 0 := fun i hi => by rw [hrange i hi]; simp
    rw [← hinj.summable_iff h0]
    have : ((fun i => ‖A i‖) ∘ fun k : ℕ => 2 * k) = fun k => |u| ^ k / (k.factorial : ℝ) := by
      funext k; simp [A, abs_div, abs_pow]
    rw [this]; exact Real.summable_pow_div_factorial _
  have hBn : Summable (fun i => ‖B i‖) := by
    have : (fun i => ‖B i‖) = fun k => |v| ^ k / (k.factorial : ℝ) := by
      funext k; simp [B, abs_div, abs_pow]
    rw [this]; exact Real.summable_pow_div_factorial _
  have hC := (summable_norm_sum_mul_antidiagonal_of_summable_norm hAn hBn).of_norm
  have hval := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hAn hBn
  rw [hA.tsum_eq, hB.tsum_eq] at hval
  rw [hval]
  have key : (fun n : ℕ => ∑ k ∈ Finset.range (n / 2 + 1),
        (u ^ k / (k.factorial : ℝ)) * (v ^ (n - 2 * k) / ((n - 2 * k).factorial : ℝ))) =
      fun n => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, A p.1 * B p.2 := by
    funext n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have himg : ∑ k ∈ Finset.range (n / 2 + 1),
        (u ^ k / (k.factorial : ℝ)) * (v ^ (n - 2 * k) / ((n - 2 * k).factorial : ℝ)) =
        ∑ i ∈ (Finset.range (n / 2 + 1)).image (fun k : ℕ => 2 * k), A i * B (n - i) := by
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [A, B]
    rw [himg]
    apply Finset.sum_subset
    · intro i hi
      simp only [Finset.mem_image, Finset.mem_range] at hi ⊢
      obtain ⟨k, hk, rfl⟩ := hi
      omega
    · intro i hi hi'
      have : ¬ Even i := by
        rintro ⟨r, hr⟩
        apply hi'
        simp only [Finset.mem_image, Finset.mem_range] at hi ⊢
        exact ⟨r, by omega, by omega⟩
      simp [A, this]
  rw [key]
  exact hC.hasSum

lemma part_a (α t x : ℝ) : HasSum (fun n : ℕ => α ^ n / (n.factorial : ℝ) * h n t x)
      (Real.exp (α * x - α ^ 2 * t / 2)) := by
  have := gen_hasSum (-(α ^ 2 * t) / 2) (α * x)
  have e : Real.exp (-(α ^ 2 * t) / 2) * Real.exp (α * x) = Real.exp (α * x - α ^ 2 * t / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e] at this
  simpa [term_eq] using this

theorem main' :
    (∀ α t x : ℝ, HasSum (fun n : ℕ => α ^ n / (n.factorial : ℝ) * h n t x)
      (Real.exp (α * x - α ^ 2 * t / 2))) ∧
    (∀ t x : ℝ, h 0 t x = 1 ∧ h 1 t x = x) ∧
    (∀ (n : ℕ) (t x : ℝ),
      deriv (fun s => h n s x) t + 1 / 2 * deriv (fun y => deriv (fun z => h n t z) y) x = 0) ∧
    (∀ (n : ℕ) (t x : ℝ), 1 ≤ n → deriv (fun y => h n t y) x = n * h (n - 1) t x) ∧
    (∀ n : ℕ, 1 ≤ n → h n 0 0 = 0) :=
  ⟨part_a, fun t x => ⟨h_zero t x, h_one t x⟩, part_c, fun n t x hn => part_d n t x hn, h_zero_zero⟩

end OMA.Help_arxiv_2311_13071

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_13071.main := OMA.Help_arxiv_2311_13071.main'
