import OMAStatements.S_mo_185688

open OMA.S_mo_185688 Module

lemma rank_lemma (K X : Type) [Field K] [Nonempty X] (V : Submodule K (X → K))
    [FiniteDimensional K V] (r : ℕ) :
    (∀ q : Fin r → X, ∃ f ∈ V, f ≠ 0 ∧ ∀ i, f (q i) = 0) ↔ r + 1 ≤ finrank K V := by
  let ev : X → Module.Dual K V := fun x => (LinearMap.proj x).comp V.subtype
  have hev : ∀ (x : X) (f : V), ev x f = (f : X → K) x := fun _ _ => rfl
  constructor
  · intro H
    by_contra hc
    have hn : finrank K V ≤ r := by omega
    have hspan : Submodule.span K (Set.range ev) = ⊤ := by
      by_contra hne
      obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
      apply hφ
      obtain ⟨f, hf⟩ := (Module.evalEquiv K V).surjective φ
      have : f = 0 := by
        apply Subtype.ext
        funext x
        have h1 := hle (Submodule.subset_span ⟨x, rfl⟩)
        rw [LinearMap.mem_ker, ← hf, Module.evalEquiv_apply, Module.Dual.eval_apply] at h1
        exact h1
      rw [← hf, this, map_zero]
    obtain ⟨b, hb, hbs, hli⟩ := exists_linearIndependent K (Set.range ev)
    have hfin : b.Finite := hli.setFinite
    have : Fintype b := hfin.fintype
    have hcard : Fintype.card b ≤ r := by
      have h1 := hli.fintype_card_le_finrank
      rw [Subspace.dual_finrank_eq] at h1
      convert h1.trans hn
    have hpt : ∀ φ : b, ∃ x, ev x = φ.1 := fun φ => hb φ.2
    choose pt hpt using hpt
    let e := Fintype.equivFin b
    let q : Fin r → X := fun i =>
      if hi : i.1 < Fintype.card b then pt (e.symm ⟨i.1, hi⟩) else Classical.arbitrary X
    obtain ⟨f, hfV, hf0, hfq⟩ := H q
    apply hf0
    have : ∀ φ : Module.Dual K V, φ ⟨f, hfV⟩ = 0 := by
      intro φ
      have hφ : φ ∈ Submodule.span K b := by rw [hbs, hspan]; trivial
      induction hφ using Submodule.span_induction with
      | mem ψ hψ =>
        have hi : (e ⟨ψ, hψ⟩).1 < r := lt_of_lt_of_le (e ⟨ψ, hψ⟩).2 hcard
        have := hfq ⟨_, hi⟩
        have hq : q ⟨_, hi⟩ = pt ⟨ψ, hψ⟩ := by
          simp only [q]
          rw [dif_pos (e ⟨ψ, hψ⟩).2]
          simp
        rw [hq] at this
        have h2 := LinearMap.congr_fun (hpt ⟨ψ, hψ⟩) ⟨f, hfV⟩
        rw [← h2, hev]
        exact this
      | zero => simp
      | add _ _ _ _ h1 h2 => simp [h1, h2]
      | smul c _ _ h1 => simp [h1]
    have h0 := (Module.forall_dual_apply_eq_zero_iff K (⟨f, hfV⟩ : V)).mp this
    exact congrArg Subtype.val h0
  · intro hr q
    let E : V →ₗ[K] (Fin r → K) := LinearMap.pi fun i => ev (q i)
    have : LinearMap.ker E ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [finrank_fin_fun]; omega
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
    refine ⟨f.1, f.2, fun h => hf0 (Subtype.ext h), fun i => ?_⟩
    exact congrFun (LinearMap.mem_ker.mp hf) i

theorem OMA.solution : type_of% @OMA.S_mo_185688.main := by
  refine ⟨rank_lemma, ?_⟩
  intro Pic X _ _ deg P h K g hP rr eff mono base rank
  have degsum : ∀ (r : ℕ) (q : Fin r → X), deg (∑ i, P (q i)) = r := by
    intro r q
    simp [map_sum, hP]
  have degK : deg K = 2 * g - 2 := by
    have h1 := rr 0
    have h2 := rr K
    simp only [sub_zero, map_zero, sub_self] at h1 h2
    omega
  have Wpts : ∀ (r : ℕ) D, D ∈ W deg h r ↔ ∃ q : Fin r → X, D = ∑ i, P (q i) := by
    intro r D
    constructor
    · rintro ⟨hd, h1⟩
      obtain ⟨s, q, rfl⟩ := (eff D).mp h1
      rw [degsum] at hd
      have : s = r := by exact_mod_cast hd
      subst this
      exact ⟨q, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨degsum r q, (eff _).mpr ⟨r, q, rfl⟩⟩
  refine ⟨?_, ?_⟩
  · intro r hr a b
    set c := a - b with hc
    have e : ∀ D : Pic, D + a - b = D + c := fun D => by rw [hc]; abel
    simp only [e]
    have main : deg c = g - 1 - r →
        ((∀ q : Fin r → X, 1 ≤ h ((∑ i, P (q i)) + c)) ↔ 1 ≤ h c) := by
      intro hd
      have h1 : ∀ q : Fin r → X, h ((∑ i, P (q i)) + c) = h (K - c - ∑ i, P (q i)) := by
        intro q
        have h2 := rr ((∑ i, P (q i)) + c)
        rw [map_add, degsum, hd] at h2
        have : K - ((∑ i, P (q i)) + c) = K - c - ∑ i, P (q i) := by abel
        rw [this] at h2
        omega
      simp only [h1]
      rw [← rank (K - c) r]
      have h3 := rr c
      rw [hd] at h3
      omega
    constructor
    · intro H
      have hd : deg c = g - 1 - r := by
        let q : Fin r → X := fun _ => Classical.arbitrary X
        have := (H _ ((Wpts r _).mpr ⟨q, rfl⟩)).1
        rw [map_add, degsum] at this
        omega
      refine ⟨hd, (main hd).mp fun q => ?_⟩
      exact (H _ ((Wpts r _).mpr ⟨q, rfl⟩)).2
    · rintro ⟨hd, h1⟩ D hD
      obtain ⟨q, rfl⟩ := (Wpts r D).mp hD
      refine ⟨?_, (main hd).mpr h1 q⟩
      rw [map_add, degsum, hd]; ring
  · intro hg x y hxy D
    have e1 : D - (P x - P y) = D + P y - P x := by abel
    rw [e1]
    have dD : ∀ z : X, deg (D - P z) = deg D - 1 := fun z => by rw [map_sub, hP]
    have dE : deg (K - P y - D) = 2 * g - 3 - deg D := by
      rw [map_sub, map_sub, hP, degK]; ring
    have dF : deg (D + P y - P x) = deg D := by
      rw [map_sub, map_add, hP, hP]; ring
    constructor
    · rintro ⟨⟨hd, h1⟩, ⟨_, h2⟩⟩
      by_cases h3 : 1 ≤ h (D - P x)
      · left
        exact ⟨by rw [dD, hd]; ring, h3⟩
      · right
        have h4 : h (D + P y) ≠ h D := by
          intro heq
          have := base D x y hxy heq
          omega
        have h5 := mono D y
        have h6 := rr (D + P y)
        rw [map_add, hP, hd] at h6
        have h7 : K - (D + P y) = K - P y - D := by abel
        rw [h7] at h6
        refine ⟨by rw [dE, hd]; ring, by omega⟩
    · rintro (⟨hd, h1⟩ | ⟨hd, h1⟩)
      · rw [dD] at hd
        have hd' : deg D = g - 1 := by omega
        refine ⟨⟨hd', ?_⟩, ⟨by rw [dF, hd'], ?_⟩⟩
        · have := (mono (D - P x) x).1
          rw [sub_add_cancel] at this
          omega
        · have := (mono (D - P x) y).1
          have e2 : D - P x + P y = D + P y - P x := by abel
          rw [e2] at this
          omega
      · rw [dE] at hd
        have hd' : deg D = g - 1 := by omega
        have key : ∀ z : X, 1 ≤ h (K - (K - P y - D + P z)) := by
          intro z
          have h2 := (mono (K - P y - D) z).1
          have h3 := rr (K - P y - D + P z)
          rw [map_add, hP, dE, hd'] at h3
          omega
        refine ⟨⟨hd', ?_⟩, ⟨by rw [dF, hd'], ?_⟩⟩
        · have := key y
          have e2 : K - (K - P y - D + P y) = D := by abel
          rwa [e2] at this
        · have := key x
          have e2 : K - (K - P y - D + P x) = D + P y - P x := by abel
          rwa [e2] at this
