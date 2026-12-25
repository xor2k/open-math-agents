import OMAStatements.S_mo_395428
import Mathlib

namespace OMA.P_mo_395428

open OMA.S_mo_395428

noncomputable def coh (α : ℕ → ℂ) (n : ℕ →₀ ℕ) : ℂ :=
  n.prod fun j k => α j ^ k / (Real.sqrt (k.factorial) : ℂ)

lemma coh_step (α : ℕ → ℂ) (j : ℕ) (n : ℕ →₀ ℕ) :
    annihilate j (coh α) n = α j * coh α n := by
  unfold annihilate coh
  set f : ℕ → ℕ → ℂ := fun j k => α j ^ k / (Real.sqrt (k.factorial) : ℂ) with hf
  have h0 : ∀ i, f i 0 = 1 := by intro i; simp [hf]
  have e : (n + Finsupp.single j 1).erase j = n.erase j := by
    rw [Finsupp.erase_add, Finsupp.erase_single, add_zero]
  rw [← Finsupp.mul_prod_erase' (n + Finsupp.single j 1) j f h0,
    ← Finsupp.mul_prod_erase' n j f h0, e]
  have v : (n + Finsupp.single j 1 : ℕ →₀ ℕ) j = n j + 1 := by simp
  rw [v]
  have key : (Real.sqrt (n j + 1) : ℂ) * f j (n j + 1) = α j * f j (n j) := by
    have hs : (Real.sqrt (((n j + 1).factorial : ℕ) : ℝ) : ℂ)
        = (Real.sqrt (n j + 1) : ℂ) * (Real.sqrt ((n j).factorial : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
      push_cast [Nat.factorial_succ]
      rfl
    have h1 : (Real.sqrt (n j + 1) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero (by positivity)]
      positivity
    have h2 : (Real.sqrt ((n j).factorial : ℝ) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero (by positivity)]
      positivity
    simp only [hf]
    rw [hs, pow_succ]
    field_simp
  rw [← mul_assoc, key, mul_assoc]

lemma norm_coh (α : ℕ → ℂ) (n : ℕ →₀ ℕ) :
    ‖coh α n‖ ^ 2 = n.prod fun j k => (‖α j‖ ^ 2) ^ k / (k.factorial : ℝ) := by
  unfold coh Finsupp.prod
  rw [norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [norm_div, norm_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
    Real.sq_sqrt (by positivity)]
  show _ = (‖α j‖ ^ 2) ^ n j / ((n j).factorial : ℝ)
  rw [← pow_mul, ← pow_mul, mul_comm]

lemma summable_coh (α : ℕ → ℂ) (h : Summable (fun j => ‖α j‖ ^ 2)) :
    Summable (fun n => ‖coh α n‖ ^ 2) := by
  refine summable_of_sum_le (c := Real.exp (∑' j, ‖α j‖ ^ 2)) (fun n => sq_nonneg _) ?_
  intro S
  set N : ℕ := (S.sup fun n => n.support.sup id) + 1 with hN
  set M : ℕ := (S.sup fun n => n.support.sup n) + 1 with hM
  have hsupp : ∀ n ∈ S, n.support ⊆ Finset.range N := by
    intro n hn j hj
    rw [Finset.mem_range, hN, Nat.lt_succ_iff]
    exact le_trans (Finset.le_sup (f := id) hj)
      (Finset.le_sup (f := fun n : ℕ →₀ ℕ => n.support.sup id) hn)
  have hval : ∀ n ∈ S, ∀ j, n j < M := by
    intro n hn j
    rw [hM, Nat.lt_succ_iff]
    by_cases hj : j ∈ n.support
    · exact le_trans (Finset.le_sup (f := n) hj)
        (Finset.le_sup (f := fun n : ℕ →₀ ℕ => n.support.sup n) hn)
    · rw [Finsupp.notMem_support_iff.mp hj]; exact Nat.zero_le _
  set g : ℕ → ℕ → ℝ := fun j k => (‖α j‖ ^ 2) ^ k / (k.factorial : ℝ) with hg
  set r : (ℕ →₀ ℕ) → (Fin N → ℕ) := fun n i => n i with hr
  have hinj : Set.InjOn r S := by
    intro a ha b hb hab
    ext j
    by_cases hj : j < N
    · exact congrFun hab ⟨j, hj⟩
    · have z : ∀ n ∈ S, n j = 0 := fun n hn =>
        Finsupp.notMem_support_iff.mp fun hm => hj (Finset.mem_range.mp (hsupp n hn hm))
      rw [z a ha, z b hb]
  have hterm : ∀ n ∈ S, ‖coh α n‖ ^ 2 = ∏ i : Fin N, g i (r n i) := by
    intro n hn
    rw [norm_coh, Finsupp.prod_of_support_subset n (hsupp n hn) _ (by intro i _; simp),
      ← Fin.prod_univ_eq_prod_range]
  calc ∑ n ∈ S, ‖coh α n‖ ^ 2
      = ∑ n ∈ S, ∏ i : Fin N, g i (r n i) := Finset.sum_congr rfl hterm
    _ = ∑ v ∈ S.image r, ∏ i : Fin N, g i (v i) := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ v ∈ Fintype.piFinset (fun _ : Fin N => Finset.range M), ∏ i : Fin N, g i (v i) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro v hv
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hv
          exact Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (hval n hn i)
        · intro v _ _
          exact Finset.prod_nonneg fun i _ => by simp only [hg]; positivity
    _ = ∏ i : Fin N, ∑ k ∈ Finset.range M, g i k := by
        rw [Finset.prod_univ_sum]
    _ ≤ ∏ i : Fin N, Real.exp (‖α i‖ ^ 2) := by
        refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
        · exact Finset.sum_nonneg fun k _ => by simp only [hg]; positivity
        · exact Real.sum_le_exp_of_nonneg (sq_nonneg _) M
    _ = Real.exp (∑ i ∈ Finset.range N, ‖α i‖ ^ 2) := by
        rw [Real.exp_sum, ← Fin.prod_univ_eq_prod_range (fun i => Real.exp (‖α i‖ ^ 2))]
    _ ≤ Real.exp (∑' j, ‖α j‖ ^ 2) :=
        Real.exp_le_exp.mpr (h.sum_le_tsum _ fun j _ => sq_nonneg _)

end OMA.P_mo_395428

theorem OMA.solution : type_of% @OMA.S_mo_395428.main := by
  intro α
  constructor
  · rintro ⟨ψ, hsum, hne, heig⟩
    have h0 : ψ 0 ≠ 0 := by
      intro h0
      have step : ∀ (j k : ℕ) (n : ℕ →₀ ℕ), ψ n = 0 → ψ (n + Finsupp.single j k) = 0 := by
        intro j k
        induction k with
        | zero => intro n hn; simpa using hn
        | succ k ih =>
          intro n hn
          have h := heig j (n + Finsupp.single j k)
          rw [ih n hn, mul_zero] at h
          unfold OMA.S_mo_395428.annihilate at h
          rcases mul_eq_zero.mp h with h' | h'
          · rw [Complex.ofReal_eq_zero, Real.sqrt_eq_zero (by positivity)] at h'
            have : (0 : ℝ) < ((n + Finsupp.single j k : ℕ →₀ ℕ) j : ℝ) + 1 := by positivity
            exact absurd h' this.ne'
          · rwa [add_assoc, ← Finsupp.single_add] at h'
      apply hne
      funext n
      show ψ n = 0
      induction n using Finsupp.induction with
      | zero => exact h0
      | single_add a b f _ _ ih =>
        rw [add_comm]
        exact step a b f ih
    have h1 : ∀ j, ψ (Finsupp.single j 1) = α j * ψ 0 := by
      intro j
      have h := heig j 0
      simpa [OMA.S_mo_395428.annihilate] using h
    have hinj : Function.Injective (fun j : ℕ => Finsupp.single j (1 : ℕ)) :=
      Finsupp.single_left_injective one_ne_zero
    have h2 := hsum.comp_injective hinj
    have h3 : Summable (fun j => ‖α j‖ ^ 2 * ‖ψ 0‖ ^ 2) := by
      refine h2.congr fun j => ?_
      simp only [Function.comp, h1 j, norm_mul, mul_pow]
    have hz : ‖ψ 0‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr h0)
    exact (summable_mul_right_iff hz).mp h3
  · intro h
    refine ⟨OMA.P_mo_395428.coh α, OMA.P_mo_395428.summable_coh α h, ?_,
      fun j n => OMA.P_mo_395428.coh_step α j n⟩
    intro hc
    have := congrFun hc 0
    simp [OMA.P_mo_395428.coh] at this
