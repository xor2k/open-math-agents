import OMAStatements.S_mo_68623

theorem OMA.solution : type_of% @OMA.S_mo_68623.main := by
  have single_neg_one_ne_zero : ∀ {a : ℤ}, a ≤ -2 →
      (Submodule.Quotient.mk (Finsupp.single (-1 : ℤ) (1 : ℂ)) : OMA.S_mo_68623.H1 a) ≠ 0 := by
    intro a ha
    rw [ne_eq, Submodule.Quotient.mk_eq_zero, OMA.S_mo_68623.leftChart,
      OMA.S_mo_68623.rightChart, ← Finsupp.supported_union, Finsupp.mem_supported']
    intro h
    have hmem : (-1 : ℤ) ∉ Set.Ici (0 : ℤ) ∪ Set.Iic a := by
      simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iic]
      omega
    have h0 := h (-1) hmem
    simp only [Finsupp.single_eq_same, one_ne_zero] at h0
  have h0_neg_one_eq_zero : ∀ u : OMA.S_mo_68623.H0 (-1), u = 0 := by
    intro u
    apply Subtype.ext
    have hu : u.1 ∈ Finsupp.supported ℂ ℂ (Set.Ici (0 : ℤ) ∩ Set.Iic (-1 : ℤ)) := by
      rw [Finsupp.supported_inter]
      exact u.2
    have hemp : Set.Ici (0 : ℤ) ∩ Set.Iic (-1 : ℤ) = ∅ := by
      ext k
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
      omega
    rw [hemp, Finsupp.supported_empty, Submodule.mem_bot] at hu
    exact hu
  refine ⟨?_, single_neg_one_ne_zero (by omega), ?_, ?_⟩
  · intro V _ d val hd hval h3
    have hpt : ∀ v : V, 3 ≤ val v + 3 * d v := fun v => by
      by_cases h : d v = 0
      · have := h3 v h; omega
      · omega
    have hsum : ∑ _v : V, 3 ≤ ∑ v : V, (val v + 3 * d v) :=
      Finset.sum_le_sum fun v _ => hpt v
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hd] at hsum
    omega
  · intro a
    refine ⟨fun hnt => ?_, fun ha => ⟨⟨_, 0, single_neg_one_ne_zero ha⟩⟩⟩
    by_contra ha
    have huniv : Set.Ici (0 : ℤ) ∪ Set.Iic a = Set.univ := by
      ext n
      simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iic, Set.mem_univ, iff_true]
      omega
    have htop : OMA.S_mo_68623.leftChart ⊔ OMA.S_mo_68623.rightChart a = ⊤ := by
      rw [OMA.S_mo_68623.leftChart, OMA.S_mo_68623.rightChart, ← Finsupp.supported_union,
        huniv, Finsupp.supported_univ]
    have hzero : ∀ q : OMA.S_mo_68623.H1 a, q = 0 := by
      intro q
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [Submodule.Quotient.mk_eq_zero, htop]
      trivial
    obtain ⟨x, y, hxy⟩ := hnt
    exact hxy ((hzero x).trans (hzero y).symm)
  · intro f hf
    let e : OMA.S_mo_68623.H0 0 :=
      ⟨Finsupp.single (0 : ℤ) (1 : ℂ),
        Finsupp.single_mem_supported ℂ (1 : ℂ) (by simp),
        Finsupp.single_mem_supported ℂ (1 : ℂ) (by simp)⟩
    obtain ⟨p, hp⟩ := hf e
    have hp0 : p = 0 := Prod.ext (h0_neg_one_eq_zero p.1) (h0_neg_one_eq_zero p.2)
    rw [hp0, map_zero] at hp
    have he : (0 : OMA.S_mo_68623.H0 0).1 0 = e.1 0 := congrArg (fun z => z.1 0) hp
    simp [e] at he
