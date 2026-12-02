import OMAStatements.S_mo_330703
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_330703.main := by
  intro m n Y z
  classical
  obtain ⟨K, hK⟩ : ∃ K : Set (OMA.S_mo_330703.V n), K = {x | ∀ i, 0 ≤ Y i x} := ⟨_, rfl⟩
  have hconv : Convex ℝ K := by
    subst hK
    intro x hx y hy a b ha hb hab i
    have h1 := hx i; have h2 := hy i
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    positivity
  have hclosed : IsClosed K := by
    have : K = ⋂ i, (Y i) ⁻¹' Set.Ici 0 := by subst hK; ext x; simp
    rw [this]; exact isClosed_iInter fun i => isClosed_Ici.preimage (Y i).continuous
  have hne : K.Nonempty := ⟨0, by subst hK; intro i; simp⟩
  obtain ⟨p, hpK, hp⟩ := exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv z
  have hvi := (norm_eq_iInf_iff_real_inner_le_zero hconv hpK).1 hp
  have hpK' : ∀ i, 0 ≤ Y i p := by subst hK; exact hpK
  refine ⟨Finset.univ.filter (fun i => Y i p = 0), ?_⟩
  have hcand : OMA.S_mo_330703.candidate Y z (Finset.univ.filter (fun i => Y i p = 0)) = p := by
    unfold OMA.S_mo_330703.candidate
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · rw [Submodule.mem_iInf]
      intro i
      have := i.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      simpa using this
    · intro w hw
      rw [Submodule.mem_iInf] at hw
      have hw' : ∀ i, Y i p = 0 → Y i w = 0 := by
        intro i hi
        have := hw ⟨i, by simp [hi]⟩
        simpa using this
      have hev : ∀ᶠ ε in nhds (0:ℝ), ∀ i, 0 ≤ Y i (p + ε • w) := by
        rw [Filter.eventually_all]
        intro i
        by_cases hi : Y i p = 0
        · exact Filter.Eventually.of_forall fun ε => by simp [hi, hw' i hi]
        · have hpos : 0 < Y i p := lt_of_le_of_ne (hpK' i) (Ne.symm hi)
          have hc : Continuous fun ε : ℝ => Y i (p + ε • w) := by fun_prop
          have := hc.continuousAt (x := 0) |>.eventually (lt_mem_nhds (a := 0) (b := Y i (p + (0:ℝ) • w)) (by simpa using hpos))
          exact this.mono fun ε h => h.le
      obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 hev
      have key : ∀ ε, dist ε 0 < δ → ε * inner ℝ (z - p) w ≤ 0 := by
        intro ε hε
        have := hvi (p + ε • w) (by subst hK; exact hδP hε)
        simpa [inner_smul_right] using this
      have h1 := key (δ/2) (by rw [Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith)
      have h2 := key (-(δ/2)) (by rw [Real.dist_eq]; rw [abs_of_neg (by linarith)]; linarith)
      have : 0 < δ/2 := by linarith
      nlinarith
  rw [hcand]
  refine ⟨hpK', fun x hx => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, hp]
  have : Nonempty K := ⟨⟨p, hpK⟩⟩
  exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨x, by subst hK; exact hx⟩ : K)
