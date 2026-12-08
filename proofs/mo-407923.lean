import OMAStatements.S_mo_407923

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_407923.main := by
  classical
  intro E _ _ A f ε hA hε
  let N := ⌈(‖f‖ / ε)^2⌉₊
  let P (n : ℕ) : Prop :=
    ∃ (S : Finset E) (g : E),
      (S : Set E) ⊆ A ∧ S.card = n ∧ g ∈ Submodule.span ℝ (S : Set E) ∧
      (∀ v ∈ Submodule.span ℝ (S : Set E), inner ℝ (f - g) v = 0) ∧
      (n : ℝ) * ε^2 + ‖f - g‖^2 ≤ ‖f‖^2
  have hzero : P 0 := by
    refine ⟨∅, 0, by simp, by simp, by simp, ?_, by simp⟩
    intro v hv
    have hv0 : v = 0 := by simpa using hv
    simp [hv0]
  have hbound (n : ℕ) (hmul : (n : ℝ) * ε^2 ≤ ‖f‖^2) : n ≤ N := by
    have hdiv : (n : ℝ) ≤ (‖f‖ / ε)^2 := by
      rw [div_pow, le_div_iff₀ (pow_pos hε 2)]
      exact hmul
    exact_mod_cast hdiv.trans (Nat.le_ceil _)
  let n := Nat.findGreatest P N
  have hn : P n := Nat.findGreatest_spec (Nat.zero_le N) hzero
  obtain ⟨S, g, hSA, hcard, hg, hortho, henergy⟩ := hn
  refine ⟨S, g, hSA, hcard.le.trans ?_, hg, hortho, ?_, ?_⟩
  · exact Nat.findGreatest_le N
  · intro a ha
    by_contra! hlarge
    have hnew : a ∉ S := by
      intro hm
      have hz := hortho a (Submodule.subset_span hm)
      rw [hz, abs_zero] at hlarge
      exact hε.not_gt hlarge
    let T := insert a S
    let K := Submodule.span ℝ (T : Set E)
    let : CompleteSpace K := K.complete_of_finiteDimensional.completeSpace_coe
    let p := K.starProjection f
    let t := inner ℝ (f - g) a
    have hp : p ∈ K := K.starProjection_apply_mem f
    have hpo : ∀ v ∈ K, inner ℝ (f - p) v = 0 :=
      (K.mem_orthogonal' _).mp (Submodule.sub_starProjection_mem_orthogonal f)
    have hga : g + t • a ∈ K := by
      refine K.add_mem (Submodule.span_mono ?_ hg) (K.smul_mem t ?_)
      · intro x hx
        exact Finset.mem_insert_of_mem hx
      · exact Submodule.subset_span (Finset.mem_insert_self a S)
    have hmin : ‖f - p‖ ≤ ‖f - (g + t • a)‖ := by
      change ‖f - K.starProjection f‖ ≤ _
      rw [Submodule.starProjection_minimal]
      exact ciInf_le (f := fun x : K => ‖f - (x : E)‖)
        ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩ ⟨_, hga⟩
    have hnorm : ‖t • a‖ ≤ |t| := by
      rw [norm_smul, Real.norm_eq_abs]
      simpa using mul_le_mul_of_nonneg_left (hA a ha) (abs_nonneg t)
    have hsquare : ‖t • a‖^2 ≤ t^2 := by
      simpa only [sq_abs] using
        (sq_le_sq₀ (norm_nonneg _) (abs_nonneg t)).2 hnorm
    have hlarge_sq : ε^2 < t^2 := by
      simpa only [sq_abs] using
        (sq_lt_sq₀ hε.le (abs_nonneg t)).2 hlarge
    have hdrop : ‖f - p‖^2 + ε^2 ≤ ‖f - g‖^2 := by
      have hm := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hmin
      rw [sub_add_eq_sub_sub, norm_sub_sq_real (f - g) (t • a), real_inner_smul_right] at hm
      change ‖f - p‖^2 ≤ ‖f - g‖^2 - 2 * (t * t) + ‖t • a‖^2 at hm
      nlinarith
    have hnext : (↑(n + 1) : ℝ) * ε^2 + ‖f - p‖^2 ≤ ‖f‖^2 := by
      push_cast
      rw [add_mul, one_mul]
      linarith
    have hT : (T : Set E) ⊆ A := by
      intro x hx
      change x ∈ insert a S at hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · exact hSA hx
    have hsucc : P (n + 1) :=
      ⟨T, p, hT, (Finset.card_insert_of_notMem hnew).trans (congrArg (· + 1) hcard),
        hp, hpo, hnext⟩
    have hsucc_le : n + 1 ≤ N := hbound (n + 1) (by linarith [sq_nonneg ‖f - p‖])
    have hmax : n + 1 ≤ n := Nat.le_findGreatest hsucc_le hsucc
    omega
  · calc
      ‖f‖^2 = ‖(f - g) + g‖^2 := by rw [sub_add_cancel]
      _ = ‖f - g‖^2 + ‖g‖^2 :=
        by simpa only [pow_two] using
          norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (f - g) g (hortho g hg)
      _ = ‖g‖^2 + ‖f - g‖^2 := add_comm _ _
