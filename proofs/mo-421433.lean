import OMAStatements.S_mo_421433
open OMA.S_mo_421433
open scoped ContDiff

namespace OMA.Mo421433

noncomputable def forward : P → P := fun p => (Real.tan p.1, Real.tan p.2)

noncomputable def backward : P → P := fun p => (Real.arctan p.1, Real.arctan p.2)

def metric : Tensor := fun i j _ => if i = j then 1 else 0

lemma forward_smooth (p : P) (hp : p ∈ square) : ContDiffAt ℝ ∞ forward p := by
  change p.1 ∈ side ∧ p.2 ∈ side at hp
  have hc₁ : Real.cos p.1 ≠ 0 := (Real.cos_pos_of_mem_Ioo hp.1).ne'
  have hc₂ : Real.cos p.2 ≠ 0 := (Real.cos_pos_of_mem_Ioo hp.2).ne'
  have hf₁ : ContDiffAt ℝ ∞ (Prod.fst : P → ℝ) p := contDiffAt_fst
  have hf₂ : ContDiffAt ℝ ∞ (Prod.snd : P → ℝ) p := contDiffAt_snd
  have ht₁ : ContDiffAt ℝ ∞ (fun q : P => Real.tan q.1) p := by
    simp only [Real.tan_eq_sin_div_cos]
    exact (Real.contDiff_sin.contDiffAt.comp p hf₁).div
        (Real.contDiff_cos.contDiffAt.comp p hf₁) hc₁
  have ht₂ : ContDiffAt ℝ ∞ (fun q : P => Real.tan q.2) p := by
    simp only [Real.tan_eq_sin_div_cos]
    exact (Real.contDiff_sin.contDiffAt.comp p hf₂).div
        (Real.contDiff_cos.contDiffAt.comp p hf₂) hc₂
  exact ht₁.prodMk ht₂

lemma backward_forward (p : P) (hp : p ∈ square) : backward (forward p) = p := by
  change p.1 ∈ side ∧ p.2 ∈ side at hp
  exact Prod.ext (Real.arctan_tan hp.1.1 hp.1.2) (Real.arctan_tan hp.2.1 hp.2.2)

lemma backward_smooth : ContDiff ℝ ∞ backward := by
  exact (Real.contDiff_arctan.comp contDiff_fst).prodMk
    (Real.contDiff_arctan.comp contDiff_snd)

lemma backward_mem (u : P) : backward u ∈ square := by
  exact ⟨⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩,
    ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩⟩

lemma forward_backward (u : P) : forward (backward u) = u := by
  exact Prod.ext (Real.tan_arctan _) (Real.tan_arctan _)

lemma metric_pos (p : P) (v : I → ℝ) (hv : v ≠ 0) :
    0 < ∑ i, ∑ j, v i * metric i j p * v j := by
  simp [Fin.sum_univ_two, metric]
  by_cases h : v 0 = 0
  · have h' : v 1 ≠ 0 := by
      intro h'
      apply hv
      funext i
      fin_cases i
      · exact h
      · exact h'
    nlinarith [sq_pos_of_ne_zero h']
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (v 1)]

@[simp] lemma metric_partial (k i j : I) (p : P) : partialD k (metric i j) p = 0 := by
  change partialD k (fun _ : P => if i = j then (1 : ℝ) else 0) p = 0
  simp [partialD]

@[simp] lemma metric_gamma (k i j : I) (p : P) : gamma metric metric k i j p = 0 := by
  simp [gamma]

lemma metric_scalar (p : P) : scalar metric metric p = 0 := by
  have hd (k a b c : I) : partialD k (gamma metric metric a b c) p = 0 := by
    have hg : gamma metric metric a b c = (fun _ : P => (0 : ℝ)) := by
      funext q
      simp
    rw [hg]
    simp [partialD]
  simp [scalar, hd]

end OMA.Mo421433

open OMA.Mo421433

theorem OMA.solution : type_of% @OMA.S_mo_421433.main := by
  refine ⟨forward, backward, metric, metric, ?_, backward_smooth, ?_, ?_, ?_,
    metric_pos, ?_, ?_, metric_scalar⟩
  · intro p hp
    exact ⟨forward_smooth p hp, backward_forward p hp⟩
  · intro u
    exact ⟨backward_mem u, forward_backward u⟩
  · intro i j
    exact contDiff_const
  · intro i j p
    simp [metric, eq_comm]
  · intro i j p
    fin_cases i <;> fin_cases j <;> simp [metric]
  · intro x hx y hy
    refine ⟨forward y - forward x, ?_, ?_⟩
    · have heq : forward x + (forward y - forward x) = forward y := by abel
      rw [heq]
      exact backward_forward y hy
    · intro i j u
      rfl
