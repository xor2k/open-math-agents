import OMAStatements.S_mo_60579

open OMA.S_mo_60579

namespace OMA.P60579

open Finset

section
variable {K H E E' G : Type} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
    [AddCommMonoid E] [HasAntidiagonal E] [AddCommMonoid E'] [HasAntidiagonal E'] [Group G] [Fintype G]
    [DistribMulAction G E]

theorem sum_fibres {N : Type} [AddCommMonoid N] (π : E →+ E') (hfin : ∀ β' : E', {β : E | π β = β'}.Finite)
    (f : E × E → N) (β' : E') :
    ∑ x' ∈ antidiagonal β', ∑ w ∈ (hfin x'.1).toFinset ×ˢ (hfin x'.2).toFinset, f w =
      ∑ β ∈ (hfin β').toFinset, ∑ x ∈ antidiagonal β, f x := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun s _ => ⟨s.2.1 + s.2.2, s.2⟩) (fun s _ => ⟨(π s.2.1, π s.2.2), s.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨u, v⟩, ⟨a, b⟩⟩ h
    simp only [mem_sigma, mem_product, Set.Finite.mem_toFinset, Set.mem_setOf_eq, HasAntidiagonal.mem_antidiagonal] at h ⊢
    refine ⟨?_, trivial⟩
    rw [map_add, h.2.1, h.2.2, h.1]
  · rintro ⟨β, ⟨a, b⟩⟩ h
    simp only [mem_sigma, mem_product, Set.Finite.mem_toFinset, Set.mem_setOf_eq, HasAntidiagonal.mem_antidiagonal] at h ⊢
    refine ⟨?_, trivial, trivial⟩
    rw [← map_add, h.2, h.1]
  · rintro ⟨⟨u, v⟩, ⟨a, b⟩⟩ h
    simp only [mem_sigma, mem_product, Set.Finite.mem_toFinset, Set.mem_setOf_eq, HasAntidiagonal.mem_antidiagonal] at h
    obtain ⟨-, rfl, rfl⟩ := h
    rfl
  · rintro ⟨β, ⟨a, b⟩⟩ h
    simp only [mem_sigma, mem_product, Set.Finite.mem_toFinset, Set.mem_setOf_eq, HasAntidiagonal.mem_antidiagonal] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  · intro s _
    rfl

variable (ρ : Representation K G H) (D : QuantumSystem K H E)

theorem eq_of_pairing (x y : H) (h : ∀ c, D.pairing x c = D.pairing y c) : x = y := by
  rw [← sub_eq_zero]
  apply D.pairing_nondeg
  intro b
  rw [map_sub, LinearMap.sub_apply, h b, sub_self]

theorem prod_equiv (h2 : ∀ g a b, D.pairing (ρ g a) (ρ g b) = D.pairing a b)
    (h3 : ∀ g β a b c, D.inv (g • β) (ρ g a) (ρ g b) (ρ g c) = D.inv β a b c) (g : G) (β : E) (a b : H) :
    ρ g (D.prod β a b) = D.prod (g • β) (ρ g a) (ρ g b) := by
  apply eq_of_pairing D
  intro c
  have hc : c = ρ g (ρ g⁻¹ c) := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [hc, h2, D.pairing_prod, D.pairing_prod, h3]

theorem inv_nondeg (h2 : ∀ g a b, D.pairing (ρ g a) (ρ g b) = D.pairing a b) (a : ρ.invariants)
    (h : ∀ b : ρ.invariants, D.pairing (a : H) (b : H) = 0) : a = 0 := by
  apply Subtype.ext
  apply D.pairing_nondeg
  intro c
  have hinv : (∑ g, ρ g c) ∈ ρ.invariants := by
    intro x
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun g => ?_
    rw [Equiv.coe_mulLeft, map_mul, Module.End.mul_apply]
  have h4 := h ⟨_, hinv⟩
  change D.pairing (a : H) (∑ g, ρ g c) = 0 at h4
  rw [map_sum] at h4
  have h5 : ∀ g ∈ (univ : Finset G), D.pairing (a : H) (ρ g c) = D.pairing (a : H) c := by
    intro g _
    conv_lhs => rw [← a.2 g]
    exact h2 g _ _
  rw [Finset.sum_congr rfl h5, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h4
  exact (mul_eq_zero.1 h4).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

variable (π : E →+ E') (hfin : ∀ β' : E', {β : E | π β = β'}.Finite)

theorem fibre_mem (h2 : ∀ g a b, D.pairing (ρ g a) (ρ g b) = D.pairing a b)
    (h3 : ∀ g β a b c, D.inv (g • β) (ρ g a) (ρ g b) (ρ g c) = D.inv β a b c)
    (h4 : ∀ (g : G) (β : E), π (g • β) = π β) (β' : E') (a b : ρ.invariants) :
    ∑ β ∈ (hfin β').toFinset, D.prod β (a : H) (b : H) ∈ ρ.invariants := by
  intro g
  rw [map_sum]
  refine Finset.sum_equiv (MulAction.toPerm g) ?_ ?_
  · intro β
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, MulAction.toPerm_apply, h4]
  · intro β _
    rw [prod_equiv ρ D h2 h3, a.2 g, b.2 g, MulAction.toPerm_apply]

/-- the product on the invariants -/
noncomputable def P (h2 : ∀ g a b, D.pairing (ρ g a) (ρ g b) = D.pairing a b)
    (h3 : ∀ g β a b c, D.inv (g • β) (ρ g a) (ρ g b) (ρ g c) = D.inv β a b c)
    (h4 : ∀ (g : G) (β : E), π (g • β) = π β) (β' : E') : ρ.invariants →ₗ[K] ρ.invariants →ₗ[K] ρ.invariants :=
  LinearMap.mk₂ K (fun a b => ⟨∑ β ∈ (hfin β').toFinset, D.prod β (a : H) (b : H), fibre_mem ρ D π hfin h2 h3 h4 β' a b⟩)
    (fun a a' b => Subtype.ext (by
      simp only [Submodule.coe_add, map_add, LinearMap.add_apply, Finset.sum_add_distrib]))
    (fun c a b => Subtype.ext (by
      simp only [Submodule.coe_smul, map_smul, LinearMap.smul_apply, Finset.smul_sum]))
    (fun a b b' => Subtype.ext (by
      simp only [Submodule.coe_add, map_add, Finset.sum_add_distrib]))
    (fun c a b => Subtype.ext (by
      simp only [Submodule.coe_smul, map_smul, Finset.smul_sum]))

/-- the invariants of the quotient -/
noncomputable def I (β' : E') : ρ.invariants →ₗ[K] ρ.invariants →ₗ[K] ρ.invariants →ₗ[K] K :=
  LinearMap.mk₂ K (fun a b => ((Fintype.card G : K)⁻¹ • ∑ β ∈ (hfin β').toFinset, D.inv β (a : H) (b : H)).comp
      ρ.invariants.subtype)
    (fun a a' b => by
      ext c
      simp only [Submodule.coe_add, map_add, LinearMap.add_apply, Finset.sum_add_distrib, smul_add, LinearMap.comp_apply,
        LinearMap.smul_apply])
    (fun r a b => by
      ext c
      simp only [Submodule.coe_smul, map_smul, LinearMap.smul_apply, ← Finset.smul_sum, LinearMap.comp_apply]
      exact smul_comm _ _ _)
    (fun a b b' => by
      ext c
      simp only [Submodule.coe_add, map_add, Finset.sum_add_distrib, smul_add, LinearMap.comp_apply,
        LinearMap.smul_apply, LinearMap.add_apply])
    (fun r a b => by
      ext c
      simp only [Submodule.coe_smul, map_smul, LinearMap.smul_apply, ← Finset.smul_sum, LinearMap.comp_apply]
      exact smul_comm _ _ _)

theorem I_apply (β' : E') (a b c : ρ.invariants) :
    I ρ D π hfin β' a b c = (Fintype.card G : K)⁻¹ * ∑ β ∈ (hfin β').toFinset, D.inv β (a : H) (b : H) (c : H) := by
  simp only [I, LinearMap.mk₂_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul,
    Submodule.subtype_apply]

noncomputable def Q : ρ.invariants →ₗ[K] ρ.invariants →ₗ[K] K :=
  (Fintype.card G : K)⁻¹ • D.pairing.domRestrict₁₂ ρ.invariants ρ.invariants

theorem Q_apply (a b : ρ.invariants) : Q ρ D a b = (Fintype.card G : K)⁻¹ * D.pairing (a : H) (b : H) := rfl

theorem card_inv_ne : (Fintype.card G : K)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

theorem Q_nondeg (h2 : ∀ g a b, D.pairing (ρ g a) (ρ g b) = D.pairing a b) (a : ρ.invariants)
    (h : ∀ b, Q ρ D a b = 0) : a = 0 := by
  apply inv_nondeg ρ D h2
  intro b
  have := h b
  rw [Q_apply] at this
  exact (mul_eq_zero.1 this).resolve_left (card_inv_ne (K := K) (G := G))

theorem fibre_zero (h5 : ∀ β, π β = 0 → β = 0) : (hfin 0).toFinset = {0} := by
  ext β
  simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, mem_singleton]
  exact ⟨h5 β, fun h => by rw [h, map_zero]⟩

theorem one_fibre (β' : E') (hβ : β' ≠ 0) (a : H) : ∑ β ∈ (hfin β').toFinset, D.prod β D.one a = 0 := by
  apply Finset.sum_eq_zero
  intro β h
  simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at h
  apply D.one_prod_pos
  rintro rfl
  exact hβ (by rw [← h, map_zero])

/-- the system on the invariants -/
noncomputable def sys (h1 : ∀ g, ρ g D.one = D.one) (h2 : ∀ g a b, D.pairing (ρ g a) (ρ g b) = D.pairing a b)
    (h3 : ∀ g β a b c, D.inv (g • β) (ρ g a) (ρ g b) (ρ g c) = D.inv β a b c)
    (h4 : ∀ (g : G) (β : E), π (g • β) = π β) (h5 : ∀ β, π β = 0 → β = 0) : QuantumSystem K ρ.invariants E' where
  pairing := Q ρ D
  inv := I ρ D π hfin
  prod := P ρ D π hfin h2 h3 h4
  one := ⟨D.one, h1⟩
  pairing_symm a b := by rw [Q_apply, Q_apply, D.pairing_symm]
  pairing_nondeg := Q_nondeg ρ D h2
  inv_swap_left β' a b c := by
    rw [I_apply, I_apply]
    exact congrArg _ (Finset.sum_congr rfl fun β _ => D.inv_swap_left β _ _ _)
  inv_swap_right β' a b c := by
    rw [I_apply, I_apply]
    exact congrArg _ (Finset.sum_congr rfl fun β _ => D.inv_swap_right β _ _ _)
  pairing_prod β' a b c := by
    rw [I_apply, Q_apply]
    change _ * D.pairing (∑ β ∈ (hfin β').toFinset, D.prod β (a : H) (b : H)) (c : H) = _
    rw [map_sum, LinearMap.sum_apply]
    exact congrArg _ (Finset.sum_congr rfl fun β _ => D.pairing_prod β _ _ _)
  one_prod a := by
    apply Subtype.ext
    change ∑ β ∈ (hfin 0).toFinset, D.prod β D.one (a : H) = a
    rw [fibre_zero π hfin h5, Finset.sum_singleton, D.one_prod]
  one_prod_pos β' a hβ := by
    apply Subtype.ext
    exact one_fibre D π hfin β' hβ a
  assoc β' a b c := by
    apply Subtype.ext
    rw [Submodule.coe_sum, Submodule.coe_sum]
    have hl := sum_fibres π hfin (fun w => D.prod w.2 (D.prod w.1 (a : H) (b : H)) (c : H)) β'
    have hr := sum_fibres π hfin (fun w => D.prod w.1 (a : H) (D.prod w.2 (b : H) (c : H))) β'
    calc _ = ∑ x' ∈ antidiagonal β', ∑ w ∈ (hfin x'.1).toFinset ×ˢ (hfin x'.2).toFinset,
            D.prod w.2 (D.prod w.1 (a : H) (b : H)) (c : H) := by
          refine Finset.sum_congr rfl fun x' _ => ?_
          change ∑ v ∈ (hfin x'.2).toFinset, D.prod v (∑ u ∈ (hfin x'.1).toFinset, D.prod u (a : H) (b : H)) (c : H) = _
          rw [Finset.sum_product_right]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [map_sum, LinearMap.sum_apply]
      _ = ∑ β ∈ (hfin β').toFinset, ∑ x ∈ antidiagonal β, D.prod x.1 (a : H) (D.prod x.2 (b : H) (c : H)) := by
          rw [hl]
          exact Finset.sum_congr rfl fun β _ => D.assoc β _ _ _
      _ = _ := by
          rw [← hr]
          refine Finset.sum_congr rfl fun x' _ => ?_
          change _ = ∑ u ∈ (hfin x'.1).toFinset, D.prod u (a : H) (∑ v ∈ (hfin x'.2).toFinset, D.prod v (b : H) (c : H))
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [map_sum]

theorem prod_unique (h2 : ∀ g a b, D.pairing (ρ g a) (ρ g b) = D.pairing a b)
    (h3 : ∀ g β a b c, D.inv (g • β) (ρ g a) (ρ g b) (ρ g c) = D.inv β a b c)
    (h4 : ∀ (g : G) (β : E), π (g • β) = π β) (D' : QuantumSystem K ρ.invariants E')
    (k1 : ∀ a b : ρ.invariants, D'.pairing a b = (Fintype.card G : K)⁻¹ * D.pairing a b)
    (k2 : ∀ (β' : E') (a b c : ρ.invariants),
        D'.inv β' a b c = (Fintype.card G : K)⁻¹ * ∑ β ∈ (hfin β').toFinset, D.inv β a b c)
    (β' : E') (a b : ρ.invariants) : D'.prod β' a b = P ρ D π hfin h2 h3 h4 β' a b := by
  apply eq_of_pairing D'
  intro c
  rw [D'.pairing_prod, k1, k2]
  change _ = _ * D.pairing (∑ β ∈ (hfin β').toFinset, D.prod β (a : H) (b : H)) (c : H)
  rw [map_sum, LinearMap.sum_apply]
  exact congrArg _ (Finset.sum_congr rfl fun β _ => (D.pairing_prod β _ _ _).symm)

end

theorem sys_ext {K H E : Type} [Field K] [AddCommGroup H] [Module K H] [AddCommMonoid E]
    [HasAntidiagonal E] (A B : QuantumSystem K H E) (h1 : A.pairing = B.pairing) (h2 : A.inv = B.inv)
    (h3 : A.prod = B.prod) (h4 : A.one = B.one) : A = B := by
  cases A
  cases B
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

end OMA.P60579

open OMA.P60579 in
theorem OMA.solution : type_of% @OMA.S_mo_60579.main := by
  intro K H E E' G _ _ _ _ _ _ _ _ _ _ _ ρ D π hfin h1 h2 h3 h4 h5
  refine ⟨⟨sys ρ D π hfin h1 h2 h3 h4 h5, ⟨rfl, fun a b => rfl, I_apply ρ D π hfin⟩, ?_⟩, ?_⟩
  · rintro D' ⟨k0, k1, k2⟩
    apply sys_ext
    · ext a b
      exact k1 a b
    · funext β'
      ext a b c
      rw [k2]
      exact (I_apply ρ D π hfin β' a b c).symm
    · funext β'
      refine LinearMap.ext₂ fun a b => ?_
      exact prod_unique ρ D π hfin h2 h3 h4 D' k1 k2 β' a b
    · exact Subtype.ext k0
  · intro D' k1 k2
    have hp : ∀ (β' : E') (a b : ρ.invariants), (D'.prod β' a b : H) = ∑ β ∈ (hfin β').toFinset, D.prod β a b := by
      intro β' a b
      rw [prod_unique ρ D π hfin h2 h3 h4 D' k1 k2 β' a b]
      rfl
    refine ⟨hp, fun a b => ?_⟩
    rw [hp, fibre_zero π hfin h5, Finset.sum_singleton]
