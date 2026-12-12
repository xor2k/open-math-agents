import OMAStatements.S_mo_366810

open Representation Module
open scoped DirectSum TensorProduct

namespace OMA.Mo366810

variable {G I W : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I]
  {V : I → Type} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
  [∀ k, FiniteDimensional ℂ (V k)]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

omit [DecidableEq G] in
private theorem card_ne_zero : (Nat.card G : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Nat.card_pos.ne'

private theorem total_finrank (U : ∀ k, Representation ℂ G (V k))
    (table : ∀ g : G, ∑ k, (finrank ℂ (V k) : ℂ) * (U k).character g =
      if g = 1 then (Nat.card G : ℂ) else 0)
    (X : Representation ℂ G W) :
    ∑ k, finrank ℂ (IntertwiningMap X (U k)) * finrank ℂ (V k) = finrank ℂ W := by
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (card_ne_zero (G := G))
  apply Nat.cast_injective (R := ℂ)
  push_cast
  calc
    _ = ∑ k, (Nat.card G : ℂ)⁻¹ *
        ∑ g : G, ((finrank ℂ (V k) : ℂ) * (U k).character g) * X.character g⁻¹ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← card_inv_mul_sum_char_mul_char_eq_finrank X (U k), mul_assoc, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro g _
      ring
    _ = (Nat.card G : ℂ)⁻¹ * ∑ g : G,
        (∑ k, (finrank ℂ (V k) : ℂ) * (U k).character g) * X.character g⁻¹ := by
      simp only [← Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [table, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        inv_one, char_one, ← mul_assoc, inv_mul_cancel₀ (card_ne_zero (G := G)), one_mul]

private theorem separates (U : ∀ k, Representation ℂ G (V k))
    (table : ∀ g : G, ∑ k, (finrank ℂ (V k) : ℂ) * (U k).character g =
      if g = 1 then (Nat.card G : ℂ) else 0)
    (X : Representation ℂ G W) (x : W)
    (hx : ∀ k (f : IntertwiningMap X (U k)), f x = 0) : x = 0 := by
  let : NeZero (Nat.card G : ℂ) := ⟨card_ne_zero (G := G)⟩
  let S : Subrepresentation X :=
    { toSubmodule := ⨅ k, ⨅ f : IntertwiningMap X (U k), LinearMap.ker f.toLinearMap
      apply_mem_toSubmodule := by
        intro g v hv
        simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hv ⊢
        intro k f
        change f (X g v) = 0
        have hf : f v = 0 := hv k f
        rw [f.isIntertwining, hf, map_zero] }
  obtain ⟨T, hT⟩ := exists_isCompl S.asSubmodule
  let p := S.asSubmodule.projectionOnto T hT
  let r : IntertwiningMap X S.toRepresentation :=
    (p.restrictScalars ℂ).intertwiningMap_of_isIntertwiningMap X S.toRepresentation (by
      intro g v
      apply Subtype.ext
      change (p (X g v)).val = X g (p v).val
      let w : X.asModule := X.asModuleEquiv.symm v
      let a := MonoidAlgebra.single g (1 : ℂ)
      have hs (z : X.asModule) :
          a • z = X g (X.asModuleEquiv z) := by
        simpa only [one_smul] using X.single_smul (1 : ℂ) g z
      have hh : (p (a • w)).val = a • (p w).val :=
        congrArg (fun z : S.asSubmodule => z.val) (p.map_smul a w)
      rw [hs w, hs ((p w).val)] at hh
      exact hh)
  have hr (v : S.toSubmodule) : r v.val = v :=
    Submodule.projectionOnto_apply_left hT v
  have hzero (k : I) (f : IntertwiningMap S.toRepresentation (U k)) : f = 0 := by
    have hh (v : S.toSubmodule) : f v = 0 := by
      have h := v.property
      change v.val ∈ ⨅ k, ⨅ a : IntertwiningMap X (U k), LinearMap.ker a.toLinearMap at h
      simp only [Submodule.mem_iInf, LinearMap.mem_ker] at h
      have h' : (f.comp r) v.val = 0 := h k (f.comp r)
      rw [IntertwiningMap.comp_apply, hr] at h'
      exact h'
    exact DFunLike.ext _ _ fun v => hh v
  have hdim := total_finrank U table S.toRepresentation
  have hdimzero (k : I) : finrank ℂ (IntertwiningMap S.toRepresentation (U k)) = 0 := by
    let : Subsingleton (IntertwiningMap S.toRepresentation (U k)) :=
      ⟨fun f f' => (hzero k f).trans (hzero k f').symm⟩
    exact Module.finrank_zero_of_subsingleton
  simp only [hdimzero, zero_mul, Finset.sum_const_zero] at hdim
  have : Subsingleton S.toSubmodule := (Module.finrank_eq_zero_iff_of_free ℂ S.toSubmodule).mp hdim.symm
  have hxS : x ∈ S.toSubmodule := by
    change x ∈ ⨅ k, ⨅ f : IntertwiningMap X (U k), LinearMap.ker f.toLinearMap
    simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    exact hx
  exact congrArg Subtype.val (Subsingleton.elim (⟨x, hxS⟩ : S.toSubmodule) 0)

end OMA.Mo366810

open OMA.Mo366810 in
theorem OMA.solution : type_of% @OMA.S_mo_366810.main := by
  classical
  intro G I _ _ _ _ V _ _ _ U _ table i j X n C
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (card_ne_zero (G := G))
  refine ⟨?_, ⟨fun k => Module.finBasis ℂ _⟩, ?_⟩
  · intro k
    simpa only [X, char_tensor, Pi.mul_apply] using
      (card_inv_mul_sum_char_mul_char_eq_finrank X (U k)).symm
  · intro b
    let E : TensorProduct ℂ (V i) (V j) →ₗ[ℂ] ((k : I) → Fin (n k) → V k) :=
      LinearMap.pi fun k => LinearMap.pi fun a => (b k a).toLinearMap
    have hinj : Function.Injective E := by
      apply LinearMap.ker_eq_bot.mp
      apply le_antisymm _ bot_le
      intro x hx
      change E x = 0 at hx
      change x = 0
      apply separates U table X x
      intro k f
      have ha (a : Fin (n k)) : b k a x = 0 := congrFun (congrFun hx k) a
      rw [← (b k).sum_repr f, IntertwiningMap.sum_apply]
      simp [ha]
    have hdim : finrank ℂ (TensorProduct ℂ (V i) (V j)) =
        finrank ℂ ((k : I) → Fin (n k) → V k) := by
      simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, n] using (total_finrank U table X).symm
    let e := LinearEquiv.ofInjectiveOfFinrankEq E hinj hdim
    refine ⟨e.trans C.symm, ?_, ?_⟩
    · intro x k a
      change C (C.symm (e x)) k a = _
      rw [C.apply_symm_apply]
      rfl
    · intro g x k a
      change C (C.symm (e (X g x))) k a = U k g (C (C.symm (e x)) k a)
      simp only [C.apply_symm_apply]
      change b k a (X g x) = U k g (b k a x)
      exact IntertwiningMap.isIntertwining (ρ := X) (σ := U k) (b k a) g x
