import OMAStatements.S_mo_417445

open OMA.S_mo_417445 Metric Topology
open scoped unitInterval

namespace OMA.P417445

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] {Y : Type} [TopologicalSpace Y]

theorem nonemptyS : Nonempty (sphere (0 : E) 1) :=
  (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype

theorem extend (g : C(sphere (0 : E) 1, Y)) (h : g.Nullhomotopic) :
    ∃ G : C(closedBall (0 : E) 1, Y), ∀ x : sphere (0 : E) 1,
      G ⟨x, sphere_subset_closedBall x.2⟩ = g x := by
  obtain ⟨y, ⟨H⟩⟩ := h
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have mem : ∀ p : sphere (0 : E) 1 × I, (p.2 : ℝ) • (p.1 : E) ∈ closedBall (0 : E) 1 := by
    intro p
    rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere p.1, mul_one,
      Real.norm_of_nonneg p.2.2.1]
    exact p.2.2.2
  let q : C(sphere (0 : E) 1 × I, closedBall (0 : E) 1) :=
    ⟨fun p => ⟨(p.2 : ℝ) • (p.1 : E), mem p⟩,
      ((continuous_subtype_val.comp continuous_snd).smul
        (continuous_subtype_val.comp continuous_fst)).subtype_mk _⟩
  have surj : Function.Surjective q := by
    rintro ⟨z, hz⟩
    rw [mem_closedBall_zero_iff] at hz
    by_cases h0 : z = 0
    · obtain ⟨x⟩ := nonemptyS (E := E)
      refine ⟨(x, 0), Subtype.ext ?_⟩
      simp [q, h0]
    · have n0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h0
      have hx : ‖z‖⁻¹ • z ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
      refine ⟨(⟨_, hx⟩, ⟨‖z‖, norm_nonneg _, hz⟩), Subtype.ext ?_⟩
      simp [q, smul_smul, mul_inv_cancel₀ n0]
  have quo : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous surj
  let f : C(sphere (0 : E) 1 × I, Y) :=
    ⟨fun p => H (unitInterval.symm p.2, p.1),
      H.continuous.comp ((unitInterval.continuous_symm.comp continuous_snd).prodMk
        continuous_fst)⟩
  have fac : Function.FactorsThrough f q := by
    rintro ⟨x, t⟩ ⟨x', t'⟩ e
    have e' : (t : ℝ) • (x : E) = (t' : ℝ) • (x' : E) := congrArg Subtype.val e
    have tt : (t : ℝ) = t' := by
      have := congrArg norm e'
      rwa [norm_smul, norm_smul, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere x', mul_one,
        mul_one, Real.norm_of_nonneg t.2.1, Real.norm_of_nonneg t'.2.1] at this
    obtain rfl : t = t' := Subtype.ext tt
    by_cases h0 : (t : ℝ) = 0
    · have : t = 0 := Subtype.ext h0
      subst this
      simp [f]
    · have : x = x' := Subtype.ext (smul_right_injective E h0 e')
      rw [this]
  refine ⟨quo.lift f fac, fun x => ?_⟩
  have e : q (x, 1) = ⟨x, sphere_subset_closedBall x.2⟩ := Subtype.ext (by simp [q])
  rw [← e]
  have := DFunLike.congr_fun (quo.lift_comp f fac) (x, 1)
  rw [ContinuousMap.comp_apply] at this
  rw [this]
  simp [f]

theorem restrict (g : C(sphere (0 : E) 1, Y)) (G : C(closedBall (0 : E) 1, Y))
    (hG : ∀ x : sphere (0 : E) 1, G ⟨x, sphere_subset_closedBall x.2⟩ = g x) :
    g.Nullhomotopic := by
  have mem : ∀ p : I × sphere (0 : E) 1,
      (unitInterval.symm p.1 : ℝ) • (p.2 : E) ∈ closedBall (0 : E) 1 := by
    intro p
    rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere p.2, mul_one,
      Real.norm_of_nonneg (unitInterval.symm p.1).2.1]
    exact (unitInterval.symm p.1).2.2
  have c : Continuous fun p : I × sphere (0 : E) 1 =>
      (⟨(unitInterval.symm p.1 : ℝ) • (p.2 : E), mem p⟩ : closedBall (0 : E) 1) :=
    ((continuous_subtype_val.comp (unitInterval.continuous_symm.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  refine ⟨G ⟨0, mem_closedBall_self zero_le_one⟩, ⟨
    { toFun := fun p => G ⟨(unitInterval.symm p.1 : ℝ) • (p.2 : E), mem p⟩
      continuous_toFun := G.continuous.comp c
      map_zero_left := fun x => ?_
      map_one_left := fun x => ?_ }⟩⟩
  · rw [← hG x]
    congr 1
    exact Subtype.ext (by simp)
  · change G _ = G _
    congr 1
    exact Subtype.ext (by simp)

end OMA.P417445

theorem OMA.solution : type_of% @OMA.S_mo_417445.main := by
  intro E _ _ _ _ B _ _ _ A hA J _ Φ cover bdry inner inj Y _ s att hatt
  constructor
  · rintro ⟨t, ht⟩ j
    refine OMA.P417445.restrict _ (t.comp (Φ j)) fun x => ?_
    rw [ContinuousMap.comp_apply, ← hatt, ht]
    rfl
  · intro h
    choose G hG using fun j => OMA.P417445.extend _ (h j)
    have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
    have : CompactSpace (closedBall (0 : E) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    let q : C(A ⊕ (Σ _ : J, closedBall (0 : E) 1), B) :=
      ⟨Sum.elim Subtype.val (fun p => Φ p.1 p.2),
        continuous_subtype_val.sumElim (continuous_sigma fun j => (Φ j).continuous)⟩
    let f : C(A ⊕ (Σ _ : J, closedBall (0 : E) 1), Y) :=
      ⟨Sum.elim s (fun p => G p.1 p.2),
        s.continuous.sumElim (continuous_sigma fun j => (G j).continuous)⟩
    have surj : Function.Surjective q := by
      intro b
      rcases cover b with hb | ⟨j, d, hd⟩
      · exact ⟨Sum.inl ⟨b, hb⟩, rfl⟩
      · exact ⟨Sum.inr ⟨j, d⟩, hd⟩
    have quo : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous surj
    have le1 : ∀ d : closedBall (0 : E) 1, ‖(d : E)‖ ≤ 1 := fun d =>
      mem_closedBall_zero_iff.1 d.2
    have onb : ∀ j (d : closedBall (0 : E) 1), ‖(d : E)‖ = 1 →
        ∀ a : A, (a : B) = Φ j d → G j d = s a := by
      intro j d hd a ha
      have hs : (d : E) ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.2 hd
      have e1 : G j d = s (att j ⟨d, hs⟩) := by
        have := hG j ⟨d, hs⟩
        exact this
      rw [e1]
      congr 1
      apply Subtype.ext
      rw [hatt, ha]
    have mixed : ∀ (a : A) j (d : closedBall (0 : E) 1), (a : B) = Φ j d → s a = G j d := by
      intro a j d e
      rcases (le1 d).lt_or_eq with h1 | h1
      · exact absurd (e ▸ a.2) (inner j d h1)
      · exact (onb j d h1 a e).symm
    have fac : Function.FactorsThrough f q := by
      rintro (a | ⟨j, d⟩) (a' | ⟨j', d'⟩) e
      · have : a = a' := Subtype.ext e
        rw [this]
      · exact mixed a j' d' e
      · exact (mixed a' j d e.symm).symm
      · change Φ j d = Φ j' d' at e
        change G j d = G j' d'
        rcases (le1 d).lt_or_eq with h1 | h1
        · rcases (le1 d').lt_or_eq with h2 | h2
          · obtain ⟨rfl, rfl⟩ := inj j j' d d' h1 h2 e
            rfl
          · exact absurd (e ▸ bdry j' d' h2) (inner j d h1)
        · have m := bdry j d h1
          rw [onb j d h1 ⟨_, m⟩ rfl]
          exact mixed ⟨_, m⟩ j' d' e
    refine ⟨quo.lift f fac, fun a => ?_⟩
    have := DFunLike.congr_fun (quo.lift_comp f fac) (Sum.inl a)
    exact this
