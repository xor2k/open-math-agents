import OMAStatements.S_mo_508027

open Set OMA.S_mo_508027

private theorem smoothOnOpen_continuous {m n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin m))} {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : V → U} (hg : SmoothOnOpen g) : Continuous g := by
  classical
  unfold SmoothOnOpen at hg
  apply continuous_induced_rng.2
  exact hg.continuousOn.domRestrict.congr fun x => dif_pos x.2

private theorem discrete_iff_open_restrictions {X : Type*} (p : Plot X) :
    p ∈ discreteDiffeology X ↔
      ∀ x : p.U, ∃ (V : Set (EuclideanSpace ℝ (Fin p.n))) (_ : IsOpen V)
        (hVU : V ⊆ p.U), x.1 ∈ V ∧ ∀ y : V, p.f ⟨y.1, hVU y.2⟩ = p.f x := by
  constructor
  · intro hp x
    obtain ⟨W, hW, hx, h⟩ := hp x
    refine ⟨Subtype.val '' W, p.isOpen_U.isOpenMap_subtype_val W hW,
      ?_, mem_image_of_mem _ hx, ?_⟩
    · rintro _ ⟨y, _, rfl⟩
      exact y.2
    · rintro ⟨_, y, hy, rfl⟩
      exact h y hy
  · intro hp x
    obtain ⟨V, hV, hVU, hx, h⟩ := hp x
    exact ⟨Subtype.val ⁻¹' V, hV.preimage continuous_subtype_val, hx,
      fun y hy => h ⟨y.1, hy⟩⟩

private theorem discrete_isDiffeology {X : Type*} : IsDiffeology (discreteDiffeology X) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n U hU x y
    exact ⟨univ, isOpen_univ, mem_univ y, fun _ _ => rfl⟩
  · intro p hp m V hV g hg x
    obtain ⟨W, hW, hx, h⟩ := hp (g x)
    exact ⟨g ⁻¹' W, hW.preimage (smoothOnOpen_continuous hg), hx, fun y hy => h (g y) hy⟩
  · intro p hp
    apply (discrete_iff_open_restrictions p).2
    intro x
    obtain ⟨V, hV, hVU, hx, hpV⟩ := hp x
    let q : Plot X := ⟨p.n, V, hV, fun v => p.f ⟨v.1, hVU v.2⟩⟩
    obtain ⟨W, hW, hWV, hxW, h⟩ := (discrete_iff_open_restrictions q).1 hpV ⟨x.1, hx⟩
    exact ⟨W, hW, hWV.trans hVU, hxW, h⟩

private theorem discrete_subset {X : Type*} {D : Set (Plot X)} (hD : IsDiffeology D) :
    discreteDiffeology X ⊆ D := by
  intro p hp
  apply hD.2.2 p
  intro x
  obtain ⟨V, hV, hVU, hx, h⟩ := (discrete_iff_open_restrictions p).1 hp x
  refine ⟨V, hV, hVU, hx, ?_⟩
  rw [show (fun y : V => p.f ⟨y.1, hVU y.2⟩) = (fun _ => p.f x) from funext h]
  exact hD.1 _ _ _ _

private theorem generated_eq_discrete {X : Type*} {F : Set (Plot X)}
    (hF : F ⊆ discreteDiffeology X) : generated F = discreteDiffeology X := by
  apply le_antisymm
  · intro p hp
    exact mem_sInter.mp hp _ ⟨discrete_isDiffeology, hF⟩
  · intro p hp
    exact mem_sInter.mpr fun D hD => discrete_subset hD.1 hp

private theorem gen_self {X : Type*} {D : Set (Plot X)} (hD : IsDiffeology D) : Gen D D := by
  refine ⟨hD, le_antisymm ?_ ?_⟩
  · intro p hp
    exact mem_sInter.mp hp _ ⟨hD, Subset.rfl⟩
  · intro p hp
    exact mem_sInter.mpr fun E hE => hE.2 hp

private theorem plotDim_le_familyDim {X : Type*} {F : Set (Plot X)} {p : Plot X}
    (hp : p ∈ F) : (plotDim p : WithTop ℤ) ≤ familyDim F := by
  classical
  have hF : F.Nonempty := ⟨p, hp⟩
  simp only [familyDim, dif_pos hF]
  exact le_csSup (OrderTop.bddAbove _) (mem_image_of_mem _ hp)

private theorem neg_one_le_familyDim {X : Type*} (F : Set (Plot X)) :
    ((-1 : ℤ) : WithTop ℤ) ≤ familyDim F := by
  classical
  by_cases h : F.Nonempty
  · obtain ⟨p, hp⟩ := h
    apply le_trans _ (plotDim_le_familyDim hp)
    apply WithTop.coe_le_coe.mpr
    unfold plotDim
    split <;> omega
  · simp [familyDim, h]

private theorem zero_le_familyDim {X : Type*} {F : Set (Plot X)} {p : Plot X}
    (hp : p ∈ F) (hU : p.U.Nonempty) : ((0 : ℤ) : WithTop ℤ) ≤ familyDim F := by
  apply le_trans _ (plotDim_le_familyDim hp)
  rw [WithTop.coe_le_coe, plotDim, if_pos hU]
  exact Int.natCast_nonneg _

private theorem plot_mem_discrete_of_dim_lt_one {X : Type*} (p : Plot X)
    (hp : (plotDim p : WithTop ℤ) < ((1 : ℤ) : WithTop ℤ)) : p ∈ discreteDiffeology X := by
  classical
  intro x
  have hU : p.U.Nonempty := ⟨x.1, x.2⟩
  rw [WithTop.coe_lt_coe, plotDim, if_pos hU] at hp
  have hn : p.n = 0 := by omega
  refine ⟨univ, isOpen_univ, mem_univ x, fun y _ => congrArg p.f ?_⟩
  apply Subtype.ext
  apply PiLp.ext
  exact fun i => Fin.elim0 (Fin.cast hn i)

private theorem literalDim_discrete {X : Type*} :
    literalDim (discreteDiffeology X) = ((-1 : ℤ) : WithTop ℤ) := by
  apply IsLeast.csInf_eq
  refine ⟨?_, ?_⟩
  · refine ⟨∅, ⟨discrete_isDiffeology, generated_eq_discrete (empty_subset _)⟩, ?_⟩
    simp [familyDim]
  · rintro _ ⟨F, _, rfl⟩
    exact neg_one_le_familyDim F

private theorem pointPlot_domain_nonempty {X : Type*} (x : X) : (pointPlot x).U.Nonempty :=
  ⟨0, mem_univ _⟩

private theorem familyDim_pointPlots {X : Type*} (x : X) :
    familyDim (pointPlots X) = ((0 : ℤ) : WithTop ℤ) := by
  classical
  have hx : pointPlot x ∈ pointPlots X := ⟨x, rfl⟩
  have hF : (pointPlots X).Nonempty := ⟨_, hx⟩
  have hdim (y : X) : plotDim (pointPlot y) = 0 := by
    rw [plotDim, if_pos (pointPlot_domain_nonempty y)]
    rfl
  simp only [familyDim, dif_pos hF]
  apply IsGreatest.csSup_eq
  refine ⟨⟨pointPlot x, hx, by simp [hdim]⟩, ?_⟩
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  simp [hdim]

private theorem correctedDim_discrete {X : Type*} (x : X) :
    correctedDim (discreteDiffeology X) = ((0 : ℤ) : WithTop ℤ) := by
  have hpoint : pointPlots X ⊆ discreteDiffeology X := by
    rintro _ ⟨y, rfl⟩
    exact discrete_isDiffeology.1 _ _ _ y
  have hgen : Gen (discreteDiffeology X) (pointPlots X) :=
    ⟨discrete_isDiffeology, generated_eq_discrete hpoint⟩
  apply IsLeast.csInf_eq
  refine ⟨⟨pointPlots X, ⟨hgen, pointPlot x, ⟨x, rfl⟩, pointPlot_domain_nonempty x⟩,
    familyDim_pointPlots x⟩, ?_⟩
  rintro _ ⟨F, ⟨_, p, hp, hU⟩, rfl⟩
  exact zero_le_familyDim hp hU

theorem OMA.solution : type_of% @OMA.S_mo_508027.main := by
  intro X hX
  obtain ⟨x⟩ := hX
  refine ⟨discrete_isDiffeology, literalDim_discrete, correctedDim_discrete x, ?_⟩
  intro D hD
  constructor
  · intro hzero
    by_contra hne
    have hlarge : ((1 : ℤ) : WithTop ℤ) ≤ correctedDim D := by
      apply le_csInf
      · exact ⟨familyDim D, D, ⟨gen_self hD, pointPlot x, hD.1 _ _ _ x,
          pointPlot_domain_nonempty x⟩, rfl⟩
      · rintro _ ⟨F, ⟨hF, _⟩, rfl⟩
        by_contra! hsmall
        have hsubset : F ⊆ discreteDiffeology X := fun p hp =>
          plot_mem_discrete_of_dim_lt_one p ((plotDim_le_familyDim hp).trans_lt hsmall)
        exact hne (hF.2.symm.trans (generated_eq_discrete hsubset))
    rw [hzero, WithTop.coe_le_coe] at hlarge
    omega
  · rintro rfl
    exact correctedDim_discrete x
