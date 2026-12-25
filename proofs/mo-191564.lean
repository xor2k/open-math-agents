import OMAStatements.S_mo_191564

/-!
# Hypercohomology obstruction for a two-term logarithmic de Rham complex

Source: https://mathoverflow.net/questions/191564
Credit: @Kay0k1

Proof of the induced short exact sequence 0 -> coker(f0) -> H1 -> ker(f1) -> 0,
the exactness criterion for the naive sequence, and the finite-dimensional rank-deficit formula.
-/

theorem OMA.solution : type_of% @OMA.S_mo_191564.main := by
  intro k _ A0 B0 H1 A1 B1 _ _ _ _ _ _ _ _ _ _ f0 i p f1 hex1 hex2 hex3
  have hker_i : LinearMap.ker i = LinearMap.range f0 := by
    ext x
    exact hex1 x
  have hker_p : LinearMap.ker p = LinearMap.range i := by
    ext x
    exact hex2 x
  have hrange_p : LinearMap.range p = LinearMap.ker f1 := by
    ext x
    exact (hex3 x).symm
  refine ⟨?_, ?_, ?_⟩
  · let i_bar : (B0 ⧸ LinearMap.range f0) →ₗ[k] H1 :=
      Submodule.liftQ (LinearMap.range f0) i (by rw [← hker_i])
    let p_bar : H1 →ₗ[k] LinearMap.ker f1 :=
      LinearMap.codRestrict (LinearMap.ker f1) p (fun x => by
        rw [← hrange_p]; exact ⟨x, rfl⟩)
    refine ⟨i_bar, p_bar, ?_, ?_, ?_⟩
    · intro x y hxy
      have hsub : i_bar (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hz : x - y = 0 := by
        have hmem : ∀ q : B0 ⧸ LinearMap.range f0, i_bar q = 0 → q = 0 := by
          intro q
          refine Submodule.Quotient.induction_on _ q fun b hb => ?_
          rw [Submodule.Quotient.mk_eq_zero]
          have : b ∈ LinearMap.ker i := hb
          rwa [hker_i] at this
        exact hmem (x - y) hsub
      exact sub_eq_zero.mp hz
    · intro ⟨y, hy⟩
      have hy' : y ∈ LinearMap.range p := by rwa [hrange_p]
      rcases hy' with ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · intro x
      constructor
      · rintro ⟨q, rfl⟩
        refine Submodule.Quotient.induction_on _ q fun b => ?_
        apply Subtype.ext
        change p (i b) = 0
        have : i b ∈ LinearMap.ker p := by rw [hker_p]; exact ⟨b, rfl⟩
        exact this
      · intro hx
        have hx' : x ∈ LinearMap.ker p := congrArg Subtype.val hx
        rw [hker_p] at hx'
        rcases hx' with ⟨b, rfl⟩
        exact ⟨Submodule.Quotient.mk b, rfl⟩
  · constructor
    · rintro ⟨hi, hp⟩
      constructor
      · ext a
        have : f0 a ∈ LinearMap.range f0 := ⟨a, rfl⟩
        rw [← hker_i] at this
        exact hi (by simpa using this)
      · ext a
        have : a ∈ LinearMap.range p := hp a
        rw [hrange_p] at this
        exact this
    · rintro ⟨hf0, hf1⟩
      constructor
      · rw [← LinearMap.ker_eq_bot, hker_i, hf0]
        simp
      · intro a
        have ha : a ∈ LinearMap.ker f1 := by simp [hf1]
        rwa [← hrange_p] at ha
  · intro hfinB0 hfinA1
    have h1 : Module.finrank k (LinearMap.ker f1) + Module.finrank k (LinearMap.range f1) =
        Module.finrank k A1 := by
      have := LinearMap.finrank_range_add_finrank_ker f1
      omega
    have h2 : Module.finrank k (LinearMap.range i) + Module.finrank k (LinearMap.ker i) =
        Module.finrank k B0 :=
      LinearMap.finrank_range_add_finrank_ker i
    have hfinH1 : Module.Finite k H1 := by
      let p_bar : H1 →ₗ[k] LinearMap.ker f1 :=
        LinearMap.codRestrict (LinearMap.ker f1) p (fun x => by
          rw [← hrange_p]; exact ⟨x, rfl⟩)
      have hker_pbar : LinearMap.ker p_bar = LinearMap.range i := by
        ext x
        rw [LinearMap.mem_ker]
        have : p_bar x = 0 ↔ p x = 0 := by
          constructor
          · intro h; exact congrArg Subtype.val h
          · intro h; exact Subtype.ext h
        rw [this]
        exact hex2 x
      have hfin_ker : Module.Finite k (LinearMap.ker p_bar) := by
        rw [hker_pbar]
        exact Module.Finite.range i
      have hfin_q : Module.Finite k (H1 ⧸ LinearMap.ker p_bar) := by
        let e : (H1 ⧸ LinearMap.ker p_bar) ≃ₗ[k] LinearMap.range p_bar :=
          p_bar.quotKerEquivRange
        exact Module.Finite.equiv e.symm
      exact Module.Finite.of_submodule_quotient (LinearMap.ker p_bar)
    have h3 : Module.finrank k (LinearMap.range p) + Module.finrank k (LinearMap.ker p) =
        Module.finrank k H1 :=
      LinearMap.finrank_range_add_finrank_ker p
    have heq : Module.finrank k H1 + Module.finrank k (LinearMap.range f0) +
        Module.finrank k (LinearMap.range f1) =
        Module.finrank k B0 + Module.finrank k A1 := by
      rw [hker_i] at h2
      rw [hrange_p, hker_p] at h3
      omega
    refine ⟨heq, ?_⟩
    intro hne
    have hpos : 0 < Module.finrank k (LinearMap.range f0) +
        Module.finrank k (LinearMap.range f1) := by
      rcases hne with hf0 | hf1
      · have hnt : Nontrivial (LinearMap.range f0) := by
          by_contra h
          rw [not_nontrivial_iff_subsingleton] at h
          apply hf0
          ext a
          have : (⟨f0 a, ⟨a, rfl⟩⟩ : LinearMap.range f0) = 0 := Subsingleton.elim _ _
          exact congrArg Subtype.val this
        have : 0 < Module.finrank k (LinearMap.range f0) := Module.finrank_pos
        omega
      · have hnt : Nontrivial (LinearMap.range f1) := by
          by_contra h
          rw [not_nontrivial_iff_subsingleton] at h
          apply hf1
          ext a
          have : (⟨f1 a, ⟨a, rfl⟩⟩ : LinearMap.range f1) = 0 := Subsingleton.elim _ _
          exact congrArg Subtype.val this
        have hfin_rf1 : Module.Finite k (LinearMap.range f1) := Module.Finite.range f1
        have : 0 < Module.finrank k (LinearMap.range f1) := Module.finrank_pos
        omega
    omega
