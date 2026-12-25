import OMAStatements.S_mo_480130
import Mathlib

namespace OMA_Helpers

noncomputable def c (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | (m+2) => -(t * (Real.sqrt ((m:ℝ)+1) / Real.sqrt ((m:ℝ)+2)) * c t m)

lemma c_bound (t : ℝ) : ∀ m, |c t m| ≤ (Real.sqrt |t|) ^ m
  | 0 => by simp [c]
  | 1 => by simp [c]
  | (m+2) => by
    have ih := c_bound t m
    have h1 : Real.sqrt ((m:ℝ)+1) / Real.sqrt ((m:ℝ)+2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact Real.sqrt_le_sqrt (by linarith)
    have h0 : 0 ≤ Real.sqrt ((m:ℝ)+1) / Real.sqrt ((m:ℝ)+2) := by positivity
    rw [c, abs_neg, abs_mul, abs_mul, abs_of_nonneg h0, pow_add, Real.sq_sqrt (abs_nonneg t),
      mul_comm (_ ^ m)]
    have h2 : |t| * (Real.sqrt ((m:ℝ)+1) / Real.sqrt ((m:ℝ)+2)) ≤ |t| :=
      mul_le_of_le_one_right (abs_nonneg t) h1
    exact mul_le_mul h2 ih (abs_nonneg _) (abs_nonneg _)

lemma c_summable (t : ℝ) (ht : |t| < 1) : Summable (fun m => (c t m) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun m => sq_nonneg _) (fun m => ?_)
    (summable_geometric_of_lt_one (abs_nonneg t) ht)
  calc (c t m) ^ 2 = |c t m| ^ 2 := (sq_abs _).symm
    _ ≤ ((Real.sqrt |t|) ^ m) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (c_bound t m) 2
    _ = |t| ^ m := by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (abs_nonneg t)]

lemma prod_summable (N : ℕ) (f : ℕ → ℝ) (h0 : ∀ m, 0 ≤ f m) (hf : Summable f) :
    Summable (fun n : Fin N → ℕ => ∏ k, f (n k)) := by
  classical
  refine summable_of_sum_le (c := ∏ _k : Fin N, ∑' m, f m)
    (fun n => Finset.prod_nonneg fun k _ => h0 _) (fun u => ?_)
  calc ∑ n ∈ u, ∏ k, f (n k)
      ≤ ∑ n ∈ Fintype.piFinset (fun k : Fin N => u.image (fun n => n k)), ∏ k, f (n k) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun n _ _ => Finset.prod_nonneg fun k _ => h0 _)
        intro n hn
        rw [Fintype.mem_piFinset]
        intro k
        exact Finset.mem_image_of_mem _ hn
    _ = ∏ k : Fin N, ∑ m ∈ u.image (fun n => n k), f m := by
        rw [Finset.prod_univ_sum]
    _ ≤ _ := Finset.prod_le_prod (fun k _ => Finset.sum_nonneg fun m _ => h0 m)
        (fun k _ => hf.sum_le_tsum _ (fun m _ => h0 m))

lemma c_rel (θ : ℝ) (m : ℕ) :
    Real.cosh θ * (Real.sqrt ((m:ℝ)+1) * c (Real.tanh θ) (m+1))
      + Real.sinh θ * (Real.sqrt (m:ℝ) * c (Real.tanh θ) (m-1)) = 0 := by
  cases m with
  | zero => simp [c]
  | succ m =>
    have h1 : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
    have h2 : Real.sqrt ((m:ℝ)+2) ≠ 0 := by positivity
    have e : ((m+1 : ℕ):ℝ) + 1 = (m:ℝ) + 2 := by push_cast; ring
    rw [e, Nat.add_sub_cancel, c, Real.tanh_eq_sinh_div_cosh]
    push_cast
    field_simp
    ring

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_480130.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro θ hθ ψ hs h
    funext n
    have hinj : Function.Injective (fun k : ℕ => n + Finsupp.single k 1 + Finsupp.single k 1) := by
      intro a b hab
      have h1 : Finsupp.single a 1 + Finsupp.single a 1
          = Finsupp.single b 1 + Finsupp.single b (1:ℕ) := by
        simpa [add_assoc] using hab
      by_contra hne
      have h2 := DFunLike.congr_fun h1 a
      simp [Finsupp.single_apply, Ne.symm hne] at h2
    have ht := (hs.comp_injective hinj).tendsto_cofinite_zero
    have hev : ∀ᶠ k in Filter.cofinite, (Real.sinh θ) ^ 2 * ‖ψ n‖ ^ 2 =
        (Real.cosh θ) ^ 2 * 2 *
          ((fun n => ‖ψ n‖ ^ 2) ∘ fun k : ℕ => n + Finsupp.single k 1 + Finsupp.single k 1) k := by
      have hfin : ∀ᶠ k in Filter.cofinite, k ∉ n.support := n.support.finite_toSet.compl_mem_cofinite
      filter_upwards [hfin] with k hk
      have hk0 : n k = 0 := by simpa using hk
      have h3 := h k (n + Finsupp.single k 1)
      have e : n + Finsupp.single k 1 - Finsupp.single k 1 = n := add_tsub_cancel_right _ _
      rw [e] at h3
      have e1 : (((n + Finsupp.single k 1 : ℕ →₀ ℕ) k : ℕ) : ℝ) = 1 := by simp [hk0]
      rw [e1, Real.sqrt_one] at h3
      have h4 := congrArg (fun z => ‖z‖ ^ 2) (eq_neg_of_add_eq_zero_right h3)
      simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h4
      rw [Real.sq_sqrt (by norm_num)] at h4
      simp only [Function.comp]
      linarith
    have h5 : Filter.Tendsto (fun _ : ℕ => (Real.sinh θ) ^ 2 * ‖ψ n‖ ^ 2) Filter.cofinite
        (nhds ((Real.cosh θ) ^ 2 * 2 * 0)) :=
      (Filter.tendsto_congr' hev).2 (ht.const_mul _)
    have h6 := tendsto_nhds_unique h5 tendsto_const_nhds
    have h7 : Real.sinh θ ≠ 0 := by simpa using hθ
    simpa [h7] using h6.symm
  · classical
    refine ⟨Pi.single 0 1, ?_, ?_, ?_⟩
    · intro h
      have := congrFun h 0
      simp at this
    · refine summable_of_ne_finset_zero (s := {0}) ?_
      intro n hn
      have : n ≠ 0 := by simpa using hn
      simp [Pi.single_eq_of_ne this]
    · intro k n
      have : n + Finsupp.single k 1 ≠ 0 := by
        intro h
        have := DFunLike.congr_fun h k
        simp at this
      rw [Pi.single_eq_of_ne this, mul_zero]
  · intro N θ
    have ht : |Real.tanh θ| < 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos θ),
        div_lt_one (Real.cosh_pos θ)]
      refine abs_lt_of_sq_lt_sq ?_ (Real.cosh_pos θ).le
      nlinarith [Real.cosh_sq θ]
    refine ⟨fun n => ((∏ k, c (Real.tanh θ) (n k) : ℝ) : ℂ), ?_, ?_, ?_⟩
    · intro h
      have := congrFun h 0
      simp [c] at this
    · refine (prod_summable N _ (fun m => sq_nonneg _) (c_summable _ ht)).congr (fun n => ?_)
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.prod_pow]
    · intro k n
      have e1 : ∏ j, c (Real.tanh θ) ((n + Pi.single k 1 : Fin N → ℕ) j) =
          c (Real.tanh θ) (n k + 1) * ∏ j ∈ Finset.univ.erase k, c (Real.tanh θ) (n j) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
        congr 1
        · simp
        · refine Finset.prod_congr rfl fun j hj => ?_
          simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
      have e2 : ∏ j, c (Real.tanh θ) ((n - Pi.single k 1 : Fin N → ℕ) j) =
          c (Real.tanh θ) (n k - 1) * ∏ j ∈ Finset.univ.erase k, c (Real.tanh θ) (n j) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
        congr 1
        · simp
        · refine Finset.prod_congr rfl fun j hj => ?_
          simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
      simp only [e1, e2]
      have h := c_rel θ (n k)
      norm_cast
      push_cast at h ⊢
      linear_combination (∏ j ∈ Finset.univ.erase k, c (Real.tanh θ) (n j)) * h
