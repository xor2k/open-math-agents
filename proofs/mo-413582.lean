import OMAStatements.S_mo_413582

open OMA.S_mo_413582

open Projectivization in
lemma line_unique {K V : Type} [Field K] [AddCommGroup V] [Module K V] (v : V) (hv : v ≠ 0)
    (L : Projectivization K V) (h : v ∈ L.submodule) : L = Projectivization.mk K v hv := by
  rw [submodule_eq, Submodule.mem_span_singleton] at h
  obtain ⟨a, ha⟩ := h
  rw [← L.mk_rep, mk_eq_mk_iff']
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hv (by simpa using ha.symm)
  exact ⟨a⁻¹, by rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]⟩

lemma mem_line {K V : Type} [Field K] [AddCommGroup V] [Module K V] (v : V) (hv : v ≠ 0) :
    v ∈ (Projectivization.mk K v hv).submodule := by
  rw [Projectivization.submodule_mk]
  exact Submodule.mem_span_singleton_self v

lemma scalar_of {K V : Type} [Field K] [AddCommGroup V] [Module K V] (g : V →ₗ[K] V)
    (h : ∀ v : V, ∃ a : K, g v = a • v) : ∃ a : K, g = a • LinearMap.id := by
  by_cases htriv : ∀ v : V, v = 0
  · exact ⟨0, LinearMap.ext fun v => by rw [htriv v]; simp⟩
  push Not at htriv
  obtain ⟨u, hu⟩ := htriv
  obtain ⟨a, ha⟩ := h u
  refine ⟨a, LinearMap.ext fun v => ?_⟩
  simp only [LinearMap.smul_apply, LinearMap.id_apply]
  by_cases hv : v ∈ Submodule.span K {u}
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul, ha, smul_comm]
  obtain ⟨b, hb⟩ := h v
  obtain ⟨c, hc⟩ := h (u + v)
  have key : (a - c) • u + (b - c) • v = 0 := by
    rw [map_add, ha, hb, smul_add] at hc
    rw [sub_smul, sub_smul, sub_add_sub_comm, hc, sub_self]
  have hbc : b = c := by
    by_contra hne
    apply hv
    have hne' : b - c ≠ 0 := sub_ne_zero.mpr hne
    have : v = (-(b - c)⁻¹ * (a - c)) • u := by
      have h1 : (b - c) • v = -((a - c) • u) := eq_neg_of_add_eq_zero_right key
      have h2 := congrArg (fun z => (b - c)⁻¹ • z) h1
      simp only [smul_smul, inv_mul_cancel₀ hne', one_smul, smul_neg] at h2
      rw [neg_mul, neg_smul]
      exact h2
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  rw [hbc, sub_self, zero_smul, add_zero] at key
  rcases smul_eq_zero.mp key with h0 | h0
  · rw [hb, hbc, sub_eq_zero.mp h0]
  · exact absurd h0 hu

theorem OMA.solution : type_of% @OMA.S_mo_413582.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K V _ _ _ v hv
    exact ⟨Projectivization.mk K v hv, mem_line v hv, fun L hL => line_unique v hv L hL⟩
  · intro K V _ _ _ g
    have pt : ∀ v : V, v ≠ 0 → ∃ p : Taut K V, p.1.2 = v := fun v hv =>
      ⟨⟨(Projectivization.mk K v hv, v), mem_line v hv⟩, rfl⟩
    refine ⟨⟨fun h => scalar_of g fun v => ?_, ?_⟩, ⟨fun h => LinearMap.ext fun v => ?_, ?_⟩⟩
    · by_cases hv : v = 0
      · exact ⟨0, by simp [hv]⟩
      have hm := h ⟨(Projectivization.mk K v hv, v), mem_line v hv⟩
      simp only [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hm
      obtain ⟨a, ha⟩ := hm
      exact ⟨a, ha.symm⟩
    · rintro ⟨a, rfl⟩ p
      exact Submodule.smul_mem _ a p.2
    · by_cases hv : v = 0
      · simp [hv]
      obtain ⟨p, hp⟩ := pt v hv
      rw [← hp]
      exact h p
    · rintro rfl p
      rfl
  · intro V _ _
    classical
    by_cases htriv : Nonempty (Projectivization ℂ V)
    swap
    · have h0 : ∀ v : V, v = 0 := fun v => by
        by_contra hv
        exact htriv ⟨Projectivization.mk ℂ v hv⟩
      have hT : IsEmpty (Taut ℂ V) := ⟨fun p => htriv ⟨p.1.1⟩⟩
      have F0 : ∀ F : {F : V → ℝ // ∀ (c : ℂ) (v : V), F (c • v) = ‖c‖ ^ 2 * F v}, F.1 = 0 := by
        intro F
        funext v
        have := F.2 0 v
        rw [zero_smul] at this
        rw [h0 v]
        simpa using this
      refine ⟨⟨fun _ => ⟨0, by simp⟩, fun _ => ⟨fun _ => 0, fun p => (hT.false p).elim⟩,
        fun h => Subtype.ext (funext fun p => (hT.false p).elim),
        fun F => Subtype.ext (F0 F).symm⟩, fun _ p => (hT.false p).elim⟩
    obtain ⟨L0⟩ := htriv
    let pt : V → Taut ℂ V := fun v =>
      if hv : v = 0 then ⟨(L0, v), by rw [hv]; exact zero_mem _⟩
      else ⟨(Projectivization.mk ℂ v hv, v), mem_line v hv⟩
    have pt2 : ∀ v, (pt v).1.2 = v := by
      intro v
      simp only [pt]
      split <;> rfl
    have zero : ∀ (h : Taut ℂ V → ℝ), (∀ (p q : Taut ℂ V) (c : ℂ), q.1.1 = p.1.1 → q.1.2 = c • p.1.2 →
        h q = ‖c‖ ^ 2 * h p) → ∀ p : Taut ℂ V, p.1.2 = 0 → h p = 0 := by
      intro h hh p hp
      have := hh p p 0 rfl (by rw [hp, smul_zero])
      simpa using this
    have eq_pt : ∀ (h : Taut ℂ V → ℝ), (∀ (p q : Taut ℂ V) (c : ℂ), q.1.1 = p.1.1 → q.1.2 = c • p.1.2 →
        h q = ‖c‖ ^ 2 * h p) → ∀ p : Taut ℂ V, h (pt p.1.2) = h p := by
      intro h hh p
      by_cases hv : p.1.2 = 0
      · rw [zero h hh p hv, zero h hh _ (by rw [pt2, hv])]
      have hl : (pt p.1.2).1.1 = p.1.1 := by
        have h1 : (pt p.1.2).1.1 = Projectivization.mk ℂ p.1.2 hv := by
          simp only [pt, dif_neg hv]
        rw [h1]
        exact (line_unique _ hv _ p.2).symm
      have := hh p (pt p.1.2) 1 hl (by rw [pt2, one_smul])
      simpa using this
    refine ⟨⟨fun h => ⟨fun v => h.1 (pt v), ?_⟩, fun F => ⟨fun p => F.1 p.1.2, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro c v
      dsimp only
      by_cases hcv : c • v = 0
      · rw [zero h.1 h.2 (pt (c • v)) (by rw [pt2, hcv])]
        rcases smul_eq_zero.mp hcv with hc | hv
        · simp [hc]
        · rw [zero h.1 h.2 (pt v) (by rw [pt2, hv]), mul_zero]
      have hv : v ≠ 0 := fun hv => hcv (by rw [hv, smul_zero])
      let q : Taut ℂ V := ⟨((pt v).1.1, c • v), Submodule.smul_mem _ c (by
        have := (pt v).2
        rwa [pt2] at this)⟩
      have e1 := eq_pt h.1 h.2 q
      have e2 := h.2 (pt v) q c rfl (by rw [pt2])
      exact e1.trans e2
    · intro p q c _ hq
      dsimp only
      rw [hq, F.2]
    · intro h
      exact Subtype.ext (funext fun p => eq_pt h.1 h.2 p)
    · intro F
      refine Subtype.ext (funext fun v => ?_)
      exact congrArg F.1 (pt2 v)
    · intro h p
      exact eq_pt h.1 h.2 p
  · intro A _ _ f hf
    let pb := AdjoinRoot.powerBasis' hf
    have hdim : pb.dim = f.natDegree := AdjoinRoot.powerBasis'_dim hf
    let b := pb.basis.reindex (finCongr hdim)
    have hb : ∀ i, b i = AdjoinRoot.root f ^ (i : ℕ) := by
      intro i
      simp only [b, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
      rfl
    refine ⟨b, hb, ?_⟩
    set M := Algebra.leftMulMatrix b (AdjoinRoot.root f) with hM
    have h1 : Polynomial.aeval (AdjoinRoot.root f) M.charpoly = 0 := by
      apply Algebra.leftMulMatrix_injective b
      rw [map_zero, ← Polynomial.aeval_algHom_apply, ← hM]
      exact Matrix.aeval_self_charpoly M
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at h1
    have hdeg : M.charpoly.natDegree = f.natDegree := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hf M.charpoly_monic h1 hdeg.le
