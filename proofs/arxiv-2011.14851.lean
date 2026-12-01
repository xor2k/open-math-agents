import OMAStatements.S_arxiv_2011_14851

open MeasureTheory OMA.S_arxiv_2011_14851

private theorem ae_injective_times (n : ℕ) :
    ∀ᵐ times : Fin (n + 1) → ℝ ∂volume, Function.Injective times := by
  classical
  change ∀ᵐ times : Fin (n + 1) → ℝ ∂volume, ∀ i j, times i = times j → i = j
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ _ => hij
  · let L := LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i - LinearMap.proj j
    have hker : LinearMap.ker L ≠ ⊤ := by
      rw [Ne, LinearMap.ker_eq_top]
      intro hL
      have h := DFunLike.congr_fun hL (fun k => if k = i then 1 else 0)
      simp [L, Ne.symm hij] at h
    rw [ae_iff]
    refine measure_mono_null (fun times ht => ?_) (Measure.addHaar_submodule _ _ hker)
    have heq : times i = times j := by
      by_contra hne
      exact ht fun h => (hne h).elim
    simpa [L, LinearMap.mem_ker, sub_eq_zero] using heq

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_14851.main := by
  classical
  intro n a x₀ t
  filter_upwards [ae_restrict_of_ae (ae_injective_times n)] with times hinj
  let σ₀ := Tuple.sort times
  have hzero (σ : Equiv.Perm (Fin (n + 1))) (hσ : σ ≠ σ₀) :
      orderedTerm a x₀ t times σ = 0 := by
    refine if_neg fun h => hσ (Equiv.ext fun i => ?_)
    exact hinj (congrFun (Tuple.unique_monotone h.1 (Tuple.monotone_sort times)) i)
  rw [Finset.sum_eq_single_of_mem σ₀ (Finset.mem_univ _) fun σ _ hσ => hzero σ hσ,
    Finset.sum_eq_single_of_mem σ₀ (Finset.mem_univ _) fun σ _ hσ => by
      simp [hzero σ hσ]]
