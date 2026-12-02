import OMAStatements.S_mo_436269

open Module

namespace OMA.S_mo_436269

private theorem transitive_of_fixedBy_equiv {G X Y : Type}
    [Group G] [Finite G] [Finite X] [Finite Y] [MulAction G X] [MulAction G Y]
    (e : ∀ g : G, MulAction.fixedBy X g ≃ MulAction.fixedBy Y g)
    (hX : ∀ x x' : X, ∃ g : G, g • x = x') :
    ∀ y y' : Y, ∃ g : G, g • y = y' := by
  let eXY := (MulAction.sigmaFixedByEquivOrbitsProdGroup G X).symm.trans
    ((Equiv.sigmaCongrRight e).trans (MulAction.sigmaFixedByEquivOrbitsProdGroup G Y))
  have hcard := Nat.card_congr eXY
  rw [Nat.card_prod, Nat.card_prod] at hcard
  have heq := Nat.mul_right_cancel (Nat.card_pos (α := G)) hcard
  have hsubX : Subsingleton (MulAction.orbitRel.Quotient G X) :=
    ⟨fun q q' => Quotient.inductionOn₂ q q' fun x x' => Quotient.sound (hX x' x)⟩
  have hsubY : Subsingleton (MulAction.orbitRel.Quotient G Y) :=
    Finite.card_le_one_iff_subsingleton.mp
      (heq ▸ Finite.card_le_one_iff_subsingleton.mpr hsubX)
  intro y y'
  exact Quotient.exact (hsubY.elim (⟦y'⟧ : MulAction.orbitRel.Quotient G Y) ⟦y⟧)

private def nonzeroKernelEquiv {P V W : Type} [Field P]
    [AddCommGroup V] [Module P V] [AddCommGroup W] [Module P W] (T : V →ₗ[P] W) :
    {v : T.ker // v ≠ 0} ≃ {v : {v : V // v ≠ 0} // T v = 0} where
  toFun := fun ⟨⟨v, hv⟩, hn⟩ => ⟨⟨v, fun h => hn (Subtype.ext h)⟩, hv⟩
  invFun := fun ⟨⟨v, hn⟩, hv⟩ => ⟨⟨v, hv⟩, fun h => hn (congrArg Subtype.val h)⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Rank–nullity gives the same fixed-point counts for a linear action and its
contragredient, so transitivity on nonzero elements passes to the dual. -/
private theorem linearDual_transitive {P V G : Type} [Field P] [Finite P]
    [AddCommGroup V] [Module P V] [Finite V] [Group G] [Finite G]
    (ρ : G →* (V ≃ₗ[P] V))
    (hρ : ∀ u v : V, u ≠ 0 → v ≠ 0 → ∃ g, ρ g u = v)
    (f h : Dual P V) (hf : f ≠ 0) (hh : h ≠ 0) :
    ∃ g : G, f.comp (ρ g⁻¹).toLinearMap = h := by
  let : FiniteDimensional P V := Module.Finite.of_finite
  let : Finite (Dual P V) :=
    Finite.of_injective (fun d : Dual P V => (d : V → P)) DFunLike.coe_injective
  let X := {v : V // v ≠ 0}
  let Y := {d : Dual P V // d ≠ 0}
  let : MulAction G X := {
    smul g v := ⟨ρ g v, (ρ g).map_ne_zero_iff.mpr v.2⟩
    one_smul v := Subtype.ext (by
      change ρ 1 v = (v : V)
      rw [map_one]
      rfl)
    mul_smul g k v := Subtype.ext (by
      change ρ (g * k) v = ρ g (ρ k v)
      rw [map_mul, LinearEquiv.mul_apply]) }
  let : MulAction G Y := {
    smul g d := ⟨(ρ g⁻¹).dualMap d, (ρ g⁻¹).dualMap.map_ne_zero_iff.mpr d.2⟩
    one_smul d := Subtype.ext (LinearMap.ext fun v => by
      change d.1 (ρ ((1 : G)⁻¹) v) = d.1 v
      rw [inv_one, map_one]
      rfl)
    mul_smul g k d := Subtype.ext (LinearMap.ext fun v => by
      change d.1 (ρ ((g * k)⁻¹) v) = d.1 (ρ k⁻¹ (ρ g⁻¹ v))
      rw [mul_inv_rev, map_mul, LinearEquiv.mul_apply]) }
  have fixedEquiv (g : G) : MulAction.fixedBy X g ≃ MulAction.fixedBy Y g := by
    let T : V →ₗ[P] V := (ρ g⁻¹).toLinearMap - LinearMap.id
    have hdim : finrank P T.ker = finrank P T.dualMap.ker := by
      rw [T.ker_dualMap_eq_dualAnnihilator_range]
      exact Nat.add_left_cancel (T.finrank_range_add_finrank_ker.trans
        (Subspace.finrank_add_finrank_dualAnnihilator_eq T.range).symm)
    let : AddCommGroup T.dualMap.ker := T.dualMap.ker.addCommGroup
    let L := LinearEquiv.ofFinrankEq (R := P) T.ker T.dualMap.ker hdim
    let e := L.toEquiv.subtypeEquiv (p := fun v => v ≠ 0) (q := fun d => d ≠ 0)
      (fun v => by change v ≠ 0 ↔ L v ≠ 0; simp)
    calc
      MulAction.fixedBy X g ≃ {v : X // T v = 0} :=
        (Equiv.refl X).subtypeEquiv fun v => by
          change g • v = v ↔ ((g⁻¹ • v : X) : V) - (v : V) = 0
          rw [sub_eq_zero, ← Subtype.ext_iff, inv_smul_eq_iff, eq_comm]
      _ ≃ {v : T.ker // v ≠ 0} := (nonzeroKernelEquiv T).symm
      _ ≃ {d : T.dualMap.ker // d ≠ 0} := e
      _ ≃ {d : Y // T.dualMap d = 0} := nonzeroKernelEquiv T.dualMap
      _ ≃ MulAction.fixedBy Y g :=
        (Equiv.refl Y).subtypeEquiv fun d => by
          change T.dualMap d = 0 ↔ g • d = d
          rw [Subtype.ext_iff]
          simp only [LinearMap.ext_iff, LinearMap.dualMap_apply, LinearMap.zero_apply]
          change (∀ v, d.1 (ρ g⁻¹ v - v) = 0) ↔ ∀ v, d.1 (ρ g⁻¹ v) = d.1 v
          simp only [map_sub, sub_eq_zero]
  have hX (u v : X) : ∃ g : G, g • u = v := by
    obtain ⟨g, hg⟩ := hρ u v u.2 v.2
    exact ⟨g, Subtype.ext hg⟩
  obtain ⟨g, hg⟩ := transitive_of_fixedBy_equiv fixedEquiv hX (⟨f, hf⟩ : Y) ⟨h, hh⟩
  exact ⟨g, congrArg Subtype.val hg⟩

end OMA.S_mo_436269

open OMA.S_mo_436269

theorem OMA.solution : type_of% @OMA.S_mo_436269.main := by
  intro P K V G _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ σ hσ hρ f h hf hh
  let tr := Algebra.trace P K
  let traceCovector (d : Dual K V) : Dual P V := tr.comp (d.restrictScalars P)
  have trace_injective : Function.Injective traceCovector := by
    intro d e hde
    ext v
    apply sub_eq_zero.mp
    apply (traceForm_nondegenerate P K).1 (d v - e v)
    intro a
    have ha := LinearMap.congr_fun hde (a • v)
    change tr (d (a • v)) = tr (e (a • v)) at ha
    change tr ((d v - e v) * a) = 0
    simpa only [sub_mul, map_sub, sub_eq_zero, map_smul, smul_eq_mul, mul_comm a] using ha
  have trace_zero : traceCovector 0 = 0 := by
    ext v
    change tr 0 = 0
    exact map_zero tr
  obtain ⟨g, hg⟩ := linearDual_transitive ρ hρ (traceCovector f) (traceCovector h)
    (fun hz => hf (trace_injective (hz.trans trace_zero.symm)))
    (fun hz => hh (trace_injective (hz.trans trace_zero.symm)))
  let d : Dual K V := {
    toFun v := σ g (f (ρ g⁻¹ v))
    map_add' v w := by simp only [map_add]
    map_smul' a v := by
      change σ g (f (ρ g⁻¹ (a • v))) = a * σ g (f (ρ g⁻¹ v))
      rw [hσ, map_smul, smul_eq_mul, map_mul]
      rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl }
  have hd : traceCovector d = traceCovector h := by
    ext v
    change tr (σ g (f (ρ g⁻¹ v))) = tr (h v)
    rw [Algebra.trace_eq_of_algEquiv]
    exact LinearMap.congr_fun hg v
  exact ⟨g, fun v => LinearMap.congr_fun (trace_injective hd) v⟩
