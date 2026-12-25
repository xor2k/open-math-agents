import OMAStatements.S_mo_309944

open OMA.S_mo_309944
open unitInterval Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_309944.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    obtain ⟨lim, φ, hφ, h⟩ := CompactSpace.tendsto_subseq g
    exact ⟨φ, hφ, lim, fun k => (tendsto_pi_nhds.mp h) k⟩
  · have hb : ∀ n k : ℕ, (1 / 2 + ((k : ℝ) + 1) / (2 * ((k : ℝ) + 2) * ((n : ℝ) + 1))) ∈ Set.Icc (0 : ℝ) 1 := by
      intro n k
      have h1 : ((k : ℝ) + 1) / (2 * ((k : ℝ) + 2) * ((n : ℝ) + 1)) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith
      have h2 : 0 ≤ ((k : ℝ) + 1) / (2 * ((k : ℝ) + 2) * ((n : ℝ) + 1)) := by positivity
      constructor <;> linarith
    let h : I := ⟨1 / 2, by norm_num, by norm_num⟩
    refine ⟨fun n k => (⟨_, hb n k⟩, h), ?_, (h, h), fun k => ?_⟩
    · intro n a b hab
      have e := congrArg (fun p : Square => (p.1 : ℝ)) hab
      simp only [add_right_inj] at e
      rw [div_eq_div_iff (by positivity) (by positivity)] at e
      have : ((n : ℝ) + 1) * ((a : ℝ) - b) = 0 := by linear_combination e / 2
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 (by positivity)
      · exact_mod_cast (sub_eq_zero.mp h0)
    · refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
      rw [tendsto_subtype_rng]
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (((k : ℝ) + 1) / (2 * ((k : ℝ) + 2)))
      have := this.const_add (1 / 2)
      rw [mul_zero, add_zero] at this
      refine this.congr (fun n => ?_)
      show _ = 1 / 2 + ((k : ℝ) + 1) / (2 * ((k : ℝ) + 2) * ((n : ℝ) + 1))
      rw [div_mul_div_comm, mul_one]
  · rintro m C hC hp ⟨a, ha, b, hb, ha0, hb1⟩
    have hc : (Set.image (fun p : Square => (p.1 : ℝ)) C).Countable :=
      ((Set.countable_range m).mono hC).image _
    have hpc := hp.image (fun p : Square => (p.1 : ℝ)) (by fun_prop)
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.image (fun p : Square => (p.1 : ℝ)) C := by
      apply hpc.Icc_subset
      · exact ⟨a, ha, by simp [ha0]⟩
      · exact ⟨b, hb, by simp [hb1]⟩
    have := Cardinal.Real.Icc_countable_iff.mp (hc.mono hsub)
    norm_num at this
  · have line : ∀ c : ℝ, Dense ((fun x : I => (x : ℝ)) ⁻¹' Set.range (fun q : ℚ => (q : ℝ) + c)) := by
      intro c x
      have d : Dense (Set.range (fun q : ℚ => (q : ℝ) + c)) :=
        (Homeomorph.addRight c).surjective.denseRange.comp Rat.denseRange_cast
          (Homeomorph.addRight c).continuous
      rw [closure_subtype]
      have h1 : Set.Ioo (0 : ℝ) 1 ∩ Set.range (fun q : ℚ => (q : ℝ) + c) ⊆
          (fun x : I => (x : ℝ)) '' ((fun x : I => (x : ℝ)) ⁻¹' Set.range (fun q : ℚ => (q : ℝ) + c)) := by
        rintro y ⟨hy, hr⟩
        exact ⟨⟨y, hy.1.le, hy.2.le⟩, hr, rfl⟩
      have h2 := closure_mono (d.open_subset_closure_inter (isOpen_Ioo (a := (0 : ℝ)) (b := 1)))
      rw [closure_closure, closure_Ioo zero_ne_one] at h2
      exact closure_mono h1 (h2 x.2)
    have cnt : ∀ c : ℝ, ((fun x : I => (x : ℝ)) ⁻¹' Set.range (fun q : ℚ => (q : ℝ) + c)).Countable :=
      fun c => (Set.countable_range _).preimage Subtype.val_injective
    obtain ⟨E, hEc, hEd⟩ := TopologicalSpace.exists_countable_dense I
    set D : ℝ → Set Square := fun c =>
      ((fun x : I => (x : ℝ)) ⁻¹' Set.range (fun q : ℚ => (q : ℝ) + c)) ×ˢ E with hD
    have Dd : ∀ c, Dense (D c) := fun c => (line c).prod hEd
    have Dc : ∀ c, (D c).Countable := fun c => (cnt c).prod hEc
    have Di : ∀ c, (D c).Infinite := by
      intro c hf
      have : D c = Set.univ := by
        rw [← hf.isClosed.closure_eq]; exact (Dd c).closure_eq
      rw [this] at hf
      have : Infinite I := Set.Infinite.to_subtype (Set.Icc_infinite zero_lt_one)
      exact Set.infinite_univ hf
    have dis : Disjoint (D 0) (D (Real.sqrt 2)) := by
      rw [Set.disjoint_left]
      rintro p ⟨⟨q, hq⟩, _⟩ ⟨⟨r, hr⟩, _⟩
      apply irrational_sqrt_two
      refine ⟨q - r, ?_⟩
      simp only at hq hr
      push_cast
      linarith
    have en : ∀ c, ∃ e : ℕ → Square, Function.Injective e ∧ Set.range e = D c := by
      intro c
      have : Countable (D c) := (Dc c).to_subtype
      have : Infinite (D c) := (Di c).to_subtype
      obtain ⟨d⟩ := nonempty_denumerable (D c)
      refine ⟨fun n => ((Denumerable.eqv (D c)).symm n : Square),
        Subtype.val_injective.comp (Denumerable.eqv (D c)).symm.injective, ?_⟩
      rw [show (fun n => ((Denumerable.eqv (D c)).symm n : Square))
          = Subtype.val ∘ (Denumerable.eqv (D c)).symm from rfl,
        (Denumerable.eqv (D c)).symm.surjective.range_comp, Subtype.range_coe]
    obtain ⟨e, ei, er⟩ := en 0
    obtain ⟨f, fi, fr⟩ := en (Real.sqrt 2)
    set m : ℕ → Square := fun n => if n % 2 = 0 then e (n / 2) else f (n / 2) with hm
    have m0 : ∀ k, m (2 * k) = e k := by
      intro k
      have h1 : 2 * k % 2 = 0 := by omega
      have h2 : 2 * k / 2 = k := by omega
      simp only [hm, h1, h2, if_true]
    have m1 : ∀ k, m (2 * k + 1) = f k := by
      intro k
      have h1 : (2 * k + 1) % 2 = 1 := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      simp only [hm, h1, h2, one_ne_zero, if_false]
    have ne : ∀ i j, e i ≠ f j := by
      intro i j h
      exact Set.disjoint_left.mp dis (er ▸ Set.mem_range_self i) (h ▸ fr ▸ Set.mem_range_self j)
    refine ⟨m, ?_, ?_, ?_⟩
    · intro a b h
      rcases Nat.even_or_odd' a with ⟨i, rfl | rfl⟩ <;>
        rcases Nat.even_or_odd' b with ⟨j, rfl | rfl⟩ <;> simp only [m0, m1] at h
      · rw [ei h]
      · exact absurd h (ne _ _)
      · exact absurd h.symm (ne _ _)
      · rw [fi h]
    · simp only [m0, er]; exact (Dd 0).closure_eq
    · simp only [m1, fr]; exact (Dd _).closure_eq
