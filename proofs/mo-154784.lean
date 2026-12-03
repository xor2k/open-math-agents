import OMAStatements.S_mo_154784

open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_154784.main := by
  intro L ι _ ℏ hℏ Λ hΛopen hΛcover S hS m hBS
  have hpiℏ : 0 < Real.pi * ℏ / 2 := by positivity
  have hmem : ∀ x : L, ∃ α, x ∈ Λ α := fun x =>
    Set.mem_iUnion.mp (hΛcover ▸ Set.mem_univ x)
  let α₀ : L → ι := fun x => Classical.choose (hmem x)
  have hα₀ : ∀ x, x ∈ Λ (α₀ x) := fun x => Classical.choose_spec (hmem x)
  have hderiv_eq : ∀ α β x t, x ∈ Λ α → x ∈ Λ β →
      deriv (fun s => S α s x) t = deriv (fun s => S β s x) t := by
    intro α β x t hxα hxβ
    let g : ℝ → ℝ := fun s => (S α s x - S β s x) / (Real.pi * ℏ / 2)
    have hg_int : ∀ s, ∃ n : ℤ, g s = n := by
      intro s
      obtain ⟨k, hk⟩ := hBS α β s x hxα hxβ
      refine ⟨m α β s x + 4 * k, ?_⟩
      dsimp only [g]
      rw [hk]
      push_cast
      have hne : Real.pi * ℏ / 2 ≠ 0 := hpiℏ.ne'
      field_simp [hne]
      ring
    have hg_cont : Continuous g := by
      apply Continuous.div_const
      exact (hS α x hxα).continuous.sub (hS β x hxβ).continuous
    have hg_const : ∀ s, g s = g 0 := by
      intro s
      by_contra hne
      obtain ⟨n₀, hn₀⟩ := hg_int 0
      obtain ⟨n₁, hn₁⟩ := hg_int s
      have hne_int : n₀ ≠ n₁ := by
        intro heq
        apply hne
        rw [hn₁, hn₀, heq]
      rcases lt_or_gt_of_ne hne_int with hlt | hlt
      · have hle : (n₀ : ℝ) + 1 ≤ n₁ := by exact_mod_cast hlt
        have hmem_Icc : (n₀ : ℝ) + 1 / 2 ∈ Set.Icc (g 0) (g s) := by
          rw [hn₀, hn₁]
          constructor <;> linarith
        obtain ⟨u, -, hu⟩ :=
          intermediate_value_uIcc (hg_cont.continuousOn) (Set.Icc_subset_uIcc hmem_Icc)
        obtain ⟨nu, hnu⟩ := hg_int u
        rw [hnu] at hu
        have h1 : (n₀ : ℝ) < nu := by linarith
        have h2 : (nu : ℝ) < n₀ + 1 := by linarith
        have h1' : n₀ < nu := by exact_mod_cast h1
        have h2' : nu < n₀ + 1 := by exact_mod_cast h2
        omega
      · have hle : (n₁ : ℝ) + 1 ≤ n₀ := by exact_mod_cast hlt
        have hmem_Icc : (n₁ : ℝ) + 1 / 2 ∈ Set.Icc (g s) (g 0) := by
          rw [hn₀, hn₁]
          constructor <;> linarith
        obtain ⟨u, -, hu⟩ :=
          intermediate_value_uIcc (hg_cont.continuousOn) (Set.Icc_subset_uIcc hmem_Icc)
        obtain ⟨nu, hnu⟩ := hg_int u
        rw [hnu] at hu
        have h1 : (n₁ : ℝ) < nu := by linarith
        have h2 : (nu : ℝ) < n₁ + 1 := by linarith
        have h1' : n₁ < nu := by exact_mod_cast h1
        have h2' : nu < n₁ + 1 := by exact_mod_cast h2
        omega
    have hdiff_const : ∀ s, S α s x - S β s x = S α 0 x - S β 0 x := by
      intro s
      have := hg_const s
      dsimp only [g] at this
      exact (div_left_inj' hpiℏ.ne').mp this
    have hd1 : HasDerivAt (fun s => S α s x) (deriv (fun s => S α s x) t) t :=
      (hS α x hxα t).hasDerivAt
    have hd2 : HasDerivAt (fun s => S β s x) (deriv (fun s => S β s x) t) t :=
      (hS β x hxβ t).hasDerivAt
    have hd_sub : HasDerivAt (fun s => S α s x - S β s x)
        (deriv (fun s => S α s x) t - deriv (fun s => S β s x) t) t := hd1.sub hd2
    have hd_zero : HasDerivAt (fun s => S α s x - S β s x) 0 t := by
      simpa only [hdiff_const] using hasDerivAt_const t (S α 0 x - S β 0 x)
    have heq := hd_sub.unique hd_zero
    linarith
  refine ⟨fun t x => deriv (fun s => S (α₀ x) s x) t, ?_, ?_⟩
  · intro α t x hxα
    dsimp only
    rw [← hderiv_eq α (α₀ x) x t hxα (hα₀ x)]
    exact (hS α x hxα t).hasDerivAt
  · intro hcont
    rw [continuous_iff_continuousAt]
    intro ⟨t, x⟩
    let α := α₀ x
    have hxα : x ∈ Λ α := hα₀ x
    have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Λ α) := isOpen_univ.prod (hΛopen α)
    have hnhds : (Set.univ : Set ℝ) ×ˢ Λ α ∈ 𝓝 (t, x) :=
      hopen.mem_nhds ⟨Set.mem_univ t, hxα⟩
    have hca : ContinuousAt (fun p : ℝ × L => deriv (fun s => S α s p.2) p.1) (t, x) :=
      (hcont α).continuousAt hnhds
    refine hca.congr ?_
    filter_upwards [hnhds] with p hp
    exact hderiv_eq α (α₀ p.2) p.2 p.1 hp.2 (hα₀ p.2)
