import OMAStatements.S_mo_308418

open OMA.S_mo_308418

abbrev Mo308418SequenceSpace : Type := ↥(lp (fun _ : ℕ => ℝ) 1)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308418.main) := by
  classical
  intro H
  let single : ℕ → ℝ → Mo308418SequenceSpace :=
    lp.single (E := fun _ : ℕ => ℝ) 1
  let e : ℕ → Mo308418SequenceSpace := fun i => single i 1
  let coordinates : Mo308418SequenceSpace →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun v => ⇑v
      map_add' := fun x y => lp.coeFn_add x y
      map_smul' := fun c x => lp.coeFn_smul c x }
  have he : LinearIndependent ℝ e := by
    refine LinearIndependent.of_comp coordinates ?_
    change LinearIndependent ℝ (fun i : ℕ => ⇑(single i 1))
    simpa only [single, lp.coeFn_single] using (Pi.linearIndependent_single_one ℕ ℝ)
  let D : Submodule ℝ Mo308418SequenceSpace := Submodule.span ℝ (Set.range e)
  have he_mem (i : ℕ) : e i ∈ D := Submodule.subset_span (Set.mem_range_self i)
  let image : ℝ → ℕ → Mo308418SequenceSpace := fun s i =>
    single 0 (match i with
      | 0 => s
      | Nat.succ j => (j : ℝ))
  let A : ℝ → (D →ₗ[ℝ] Mo308418SequenceSpace) :=
    fun s => (Finsupp.linearCombination ℝ (image s)).comp he.repr
  have hA (s : ℝ) (i : ℕ) : A s ⟨e i, he_mem i⟩ = image s i := by
    have hrepr : he.repr (⟨e i, he_mem i⟩ : D) = Finsupp.single i 1 :=
      he.repr_eq_single i (⟨e i, he_mem i⟩ : D) rfl
    change (Finsupp.linearCombination ℝ (image s)) (he.repr ⟨e i, he_mem i⟩) = image s i
    rw [hrepr, Finsupp.linearCombination_single, one_smul]
  have hnorm (i : ℕ) (r : ℝ) : ‖single i r‖ = ‖r‖ :=
    lp.norm_single (E := fun _ : ℕ => ℝ) (zero_lt_one : (0 : ENNReal) < 1) i r
  have hUnbounded (s : ℝ) :
      ¬ ∃ C : ℝ, ∀ v : D, ‖A s v‖ ≤ C * ‖(v : Mo308418SequenceSpace)‖ := by
    rintro ⟨C, hC⟩
    obtain ⟨m, hm⟩ := exists_nat_gt C
    have hle : ‖A s ⟨e m.succ, he_mem m.succ⟩‖ ≤ C * ‖e m.succ‖ :=
      hC ⟨e m.succ, he_mem m.succ⟩
    rw [hA] at hle
    change ‖single 0 (m : ℝ)‖ ≤ C * ‖single m.succ 1‖ at hle
    have hle' : (m : ℝ) ≤ C := by
      simpa only [hnorm, Real.norm_natCast, norm_one, mul_one] using hle
    exact (not_lt_of_ge hle') hm
  obtain ⟨h, hh⟩ := H ℝ Mo308418SequenceSpace (fun _ => D) A hUnbounded
    1 (fun _ => e 0) (fun _ => Set.univ) (fun _ _ => he_mem 0)
    (fun _ => MeasurableSet.univ)
  have heq (s : ℝ) : h s = single 0 s := by
    have hs : h s = A s ⟨e 0, he_mem 0⟩ := by
      simpa only [Fin.sum_univ_one, Set.indicator_univ] using hh s
    exact hs.trans (hA s 0)
  obtain ⟨C, hC⟩ :=
    (MeasureTheory.SimpleFunc.map (fun v : Mo308418SequenceSpace => v 0) h).exists_forall_le
  have hle : C + 1 ≤ C := by
    simpa only [MeasureTheory.SimpleFunc.map_apply, heq, single, lp.single_apply_self]
      using hC (C + 1)
  linarith
