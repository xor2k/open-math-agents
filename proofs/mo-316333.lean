import OMAStatements.S_mo_316333
import Mathlib

open OMA.S_mo_316333

namespace OMAMo316333Proof

/-- Universal Chevalley-Eilenberg `d² = 0` identity on 1-cochains `f : g →ₗ[k] M`. -/
private lemma ce_d2_d1 {k g M : Type} [Field k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M]
    (f : g →ₗ[k] M) (x y z : g) :
    let df : g → g → M := fun a b => ⁅a, f b⁆ - ⁅b, f a⁆ - f ⁅a, b⁆
    ⁅x, df y z⁆ - ⁅y, df x z⁆ + ⁅z, df x y⁆ - df ⁅x, y⁆ z + df ⁅x, z⁆ y - df ⁅y, z⁆ x = 0 := by
  intro df
  simp only [df, lie_sub]
  have h1 : ⁅x, ⁅y, f z⁆⁆ - ⁅y, ⁅x, f z⁆⁆ = ⁅⁅x, y⁆, f z⁆ := by
    rw [leibniz_lie x y (f z)]; abel
  have h2 : -⁅x, ⁅z, f y⁆⁆ + ⁅z, ⁅x, f y⁆⁆ = -⁅⁅x, z⁆, f y⁆ := by
    rw [leibniz_lie x z (f y)]; abel
  have h3 : ⁅y, ⁅z, f x⁆⁆ - ⁅z, ⁅y, f x⁆⁆ = ⁅⁅y, z⁆, f x⁆ := by
    rw [leibniz_lie y z (f x)]; abel
  have hfj : f ⁅⁅x, y⁆, z⁆ - f ⁅⁅x, z⁆, y⁆ + f ⁅⁅y, z⁆, x⁆ = 0 := by
    have h : ⁅⁅x, y⁆, z⁆ - ⁅⁅x, z⁆, y⁆ + ⁅⁅y, z⁆, x⁆ = 0 := by
      have h0 := lie_jacobi x y z
      have s1 : ⁅x, ⁅y, z⁆⁆ = -⁅⁅y, z⁆, x⁆ := (lie_skew _ _).symm
      have s2 : ⁅y, ⁅z, x⁆⁆ = ⁅⁅x, z⁆, y⁆ := by
        calc ⁅y, ⁅z, x⁆⁆ = -⁅⁅z, x⁆, y⁆ := (lie_skew _ _).symm
          _ = -⁅-⁅x, z⁆, y⁆ := by rw [← lie_skew x z, neg_neg]
          _ = ⁅⁅x, z⁆, y⁆ := by rw [neg_lie, neg_neg]
      have s3 : ⁅z, ⁅x, y⁆⁆ = -⁅⁅x, y⁆, z⁆ := (lie_skew _ _).symm
      rw [s1, s2, s3] at h0
      exact neg_eq_zero.mp (by rw [← h0]; abel)
    rw [← map_sub, ← map_add, h, map_zero]
  calc (⁅x, ⁅y, f z⁆⁆ - ⁅x, ⁅z, f y⁆⁆ - ⁅x, f ⁅y, z⁆⁆) -
          (⁅y, ⁅x, f z⁆⁆ - ⁅y, ⁅z, f x⁆⁆ - ⁅y, f ⁅x, z⁆⁆) +
          (⁅z, ⁅x, f y⁆⁆ - ⁅z, ⁅y, f x⁆⁆ - ⁅z, f ⁅x, y⁆⁆) -
          (⁅⁅x, y⁆, f z⁆ - ⁅z, f ⁅x, y⁆⁆ - f ⁅⁅x, y⁆, z⁆) +
          (⁅⁅x, z⁆, f y⁆ - ⁅y, f ⁅x, z⁆⁆ - f ⁅⁅x, z⁆, y⁆) -
          (⁅⁅y, z⁆, f x⁆ - ⁅x, f ⁅y, z⁆⁆ - f ⁅⁅y, z⁆, x⁆)
      = (⁅x, ⁅y, f z⁆⁆ - ⁅y, ⁅x, f z⁆⁆ - ⁅⁅x, y⁆, f z⁆) +
          (-⁅x, ⁅z, f y⁆⁆ + ⁅z, ⁅x, f y⁆⁆ + ⁅⁅x, z⁆, f y⁆) +
          (⁅y, ⁅z, f x⁆⁆ - ⁅z, ⁅y, f x⁆⁆ - ⁅⁅y, z⁆, f x⁆) +
          (f ⁅⁅x, y⁆, z⁆ - f ⁅⁅x, z⁆, y⁆ + f ⁅⁅y, z⁆, x⁆) := by abel
    _ = 0 := by rw [h1, h2, h3, hfj]; abel

private lemma df_skew {k g M : Type} [Field k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M]
    (f : g →ₗ[k] M) (x y : g) :
    (⁅x, f y⁆ - ⁅y, f x⁆ - f ⁅x, y⁆) = -(⁅y, f x⁆ - ⁅x, f y⁆ - f ⁅y, x⁆) := by
  rw [← lie_skew x y, map_neg]; abel

private lemma descend_Z2 {k g M : Type} [Field k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M]
    (u : LieIdeal k g) (f : g →ₗ[k] M)
    (hfu : ∀ (x : g) (y : u), ⁅x, f y.val⁆ - ⁅y.val, f x⁆ - f ⁅x, y.val⁆ = 0) :
    letI : LieRingModule (g ⧸ u) (invU k g M u) := invULieRingModule u
    letI : LieModule k (g ⧸ u) (invU k g M u) := invULieModule u
    ∃ ω : Z2 k (g ⧸ u) (invU k g M u),
      ∀ x y : g, (ω.val (TensorProduct.tmul k (Quotient.mk'' x) (Quotient.mk'' y))).val = ⁅x, f y⁆ - ⁅y, f x⁆ - f ⁅x, y⁆ := by
  let : LieRingModule (g ⧸ u) (invU k g M u) := invULieRingModule u
  let : LieModule k (g ⧸ u) (invU k g M u) := invULieModule u
  let df : g → g → M := fun x y => ⁅x, f y⁆ - ⁅y, f x⁆ - f ⁅x, y⁆
  have hfl : ∀ (y : u) (x : g), df y.val x = 0 := fun y x => by
    rw [show df y.val x = -df x y.val from df_skew f y.val x,
      show df x y.val = ⁅x, f y.val⁆ - ⁅y.val, f x⁆ - f ⁅x, y.val⁆ from rfl, hfu x y, neg_zero]
  have hinv : ∀ x y : g, df x y ∈ invU k g M u := fun x y z => by
    have hd2 := ce_d2_d1 f z.val x y
    change ⁅z.val, df x y⁆ - ⁅x, df z.val y⁆ + ⁅y, df z.val x⁆ -
      df ⁅z.val, x⁆ y + df ⁅z.val, y⁆ x - df ⁅x, y⁆ z.val = 0 at hd2
    have hz1 : ⁅z.val, x⁆ ∈ u := by rw [← lie_skew z.val x]; exact u.neg_mem (u.lie_mem z.prop)
    have hz2 : ⁅z.val, y⁆ ∈ u := by rw [← lie_skew z.val y]; exact u.neg_mem (u.lie_mem z.prop)
    rw [hfl z y, hfl z x, hfl ⟨_, hz1⟩ y, hfl ⟨_, hz2⟩ x,
      show df ⁅x, y⁆ z.val = 0 from hfu ⁅x, y⁆ z] at hd2
    simpa using hd2
  let dfL : g →ₗ[k] g →ₗ[k] invU k g M u :=
    { toFun := fun x =>
        { toFun := fun y => ⟨df x y, hinv x y⟩
          map_add' := fun y₁ y₂ => Subtype.ext <| by
            change df x (y₁ + y₂) = df x y₁ + df x y₂
            simp only [df, map_add, lie_add, add_lie]; abel
          map_smul' := fun c y => Subtype.ext <| by
            change df x (c • y) = c • df x y
            simp only [df, map_smul, lie_smul, smul_lie, smul_sub] }
      map_add' := fun x₁ x₂ => by
        ext y; change df (x₁ + x₂) y = df x₁ y + df x₂ y
        simp only [df, map_add, add_lie, lie_add]; abel
      map_smul' := fun c x => by
        ext y; change df (c • x) y = c • df x y
        simp only [df, map_smul, smul_lie, lie_smul, smul_sub] }
  let inner : g →ₗ[k] (g ⧸ u) →ₗ[k] invU k g M u :=
    { toFun := fun x => u.toSubmodule.liftQ (dfL x) fun y hy => Subtype.ext (hfu x ⟨y, hy⟩)
      map_add' := fun x₁ x₂ => by
        ext q; induction q using Submodule.Quotient.induction_on with
        | H y =>
          change (dfL (x₁ + x₂) y).val = (dfL x₁ y).val + (dfL x₂ y).val
          rw [dfL.map_add]; rfl
      map_smul' := fun c x => by
        ext q; induction q using Submodule.Quotient.induction_on with
        | H y =>
          change (dfL (c • x) y).val = c • (dfL x y).val
          rw [dfL.map_smul]; rfl }
  let ωL : TensorProduct k (g ⧸ u) (g ⧸ u) →ₗ[k] invU k g M u :=
    TensorProduct.lift <| u.toSubmodule.liftQ inner fun x hx => by
      ext q; induction q using Submodule.Quotient.induction_on with
      | H y =>
        change (dfL x y : invU k g M u).val = 0
        exact hfl ⟨x, hx⟩ y
  refine ⟨⟨ωL, ?_, ?_⟩, fun _ _ => rfl⟩
  · intro q; induction q using Submodule.Quotient.induction_on with
    | H x => exact Subtype.ext (by change ⁅x, f x⁆ - ⁅x, f x⁆ - f ⁅x, x⁆ = 0; simp)
  · intro q1 q2 q3
    induction q1 using Submodule.Quotient.induction_on with
    | H x => induction q2 using Submodule.Quotient.induction_on with
      | H y => induction q3 using Submodule.Quotient.induction_on with
        | H z => exact Subtype.ext (ce_d2_d1 f x y z)

private lemma exists_liftC {k g M : Type} [Field k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M]
    (u : LieIdeal k g) :
    ∃ liftC : h1InvSub k g M u →ₗ[k] (g →ₗ[k] M),
      (∀ c : h1InvSub k g M u,
        ∃ f : Z1 k u M, (∀ y : u, f.val y = liftC c y.val) ∧ Submodule.Quotient.mk f = c.val) ∧
      (∀ (c : h1InvSub k g M u) (x : g) (y : u),
        ⁅x, liftC c y.val⁆ - ⁅y.val, liftC c x⁆ - liftC c ⁅x, y.val⁆ = 0) := by
  obtain ⟨S, hcompl⟩ := Submodule.exists_isCompl u.toSubmodule
  let pU : g →ₗ[k] u.toSubmodule := Submodule.projectionOnto u.toSubmodule S hcompl
  let pS : g →ₗ[k] S := Submodule.projectionOnto S u.toSubmodule hcompl.symm
  have hdecomp : ∀ x : g, x = (pU x).val + (pS x).val := fun x => by
    have hx : x ∈ u.toSubmodule ⊔ S := by rw [hcompl.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    have h1 : pU (a + b) = ⟨a, ha⟩ := by
      rw [map_add, Submodule.projectionOnto_apply_of_mem_left hcompl ha,
        Submodule.projectionOnto_apply_of_mem_right hcompl hb, add_zero]
    have h2 : pS (a + b) = ⟨b, hb⟩ := by
      rw [map_add, Submodule.projectionOnto_apply_of_mem_right hcompl.symm ha,
        Submodule.projectionOnto_apply_of_mem_left hcompl.symm hb, zero_add]
    rw [h1, h2]
  let bS := Module.Basis.ofVectorSpace k S
  let bC := Module.Basis.ofVectorSpace k (h1InvSub k g M u)
  have hrep_ex : ∀ i, ∃ f : Z1 k u M, Submodule.Quotient.mk f = (bC i).val :=
    fun i => Quotient.exists_rep (bC i).val
  let fB : _ → Z1 k u M := fun i => Classical.choose (hrep_ex i)
  have hfB : ∀ i, Submodule.Quotient.mk (fB i) = (bC i).val := fun i => Classical.choose_spec (hrep_ex i)
  have hm_ex : ∀ i j, ∃ m : M, ∀ y : u,
      ⁅(bS j).val, (fB i).val y⁆ - (fB i).val ⟨⁅(bS j).val, y.val⁆, u.lie_mem y.prop⟩ = ⁅y, m⁆ :=
    fun i j => (bC i).prop (fB i) (hfB i) (bS j).val
  let mB : _ → _ → M := fun i j => Classical.choose (hm_ex i j)
  have hmB : ∀ i j (y : u),
      ⁅(bS j).val, (fB i).val y⁆ - (fB i).val ⟨⁅(bS j).val, y.val⁆, u.lie_mem y.prop⟩ = ⁅y, mB i j⁆ :=
    fun i j => Classical.choose_spec (hm_ex i j)
  let μB : _ → (S →ₗ[k] M) := fun i => bS.constr k (mB i)
  have hμB : ∀ i (s : S) (y : u),
      ⁅s.val, (fB i).val y⁆ - (fB i).val ⟨⁅s.val, y.val⁆, u.lie_mem y.prop⟩ = ⁅y, μB i s⁆ := by
    intro i s y
    let lhs : S →ₗ[k] M :=
      { toFun := fun t => ⁅t.val, (fB i).val y⁆ - (fB i).val ⟨⁅t.val, y.val⁆, u.lie_mem y.prop⟩
        map_add' := fun t₁ t₂ => by
          simp only [Submodule.coe_add, add_lie]
          rw [show (⟨⁅t₁.val, y.val⁆ + ⁅t₂.val, y.val⁆, _⟩ : u) =
              ⟨⁅t₁.val, y.val⁆, u.lie_mem y.prop⟩ + ⟨⁅t₂.val, y.val⁆, u.lie_mem y.prop⟩ from rfl,
            map_add]
          abel
        map_smul' := fun c t => by
          simp only [SetLike.val_smul, smul_lie, RingHom.id_apply, smul_sub]
          congr 1
          exact (fB i).val.map_smul c ⟨⁅t.val, y.val⁆, u.lie_mem y.prop⟩ }
    let rhs : S →ₗ[k] M :=
      { toFun := fun t => ⁅y, μB i t⁆
        map_add' := fun t₁ t₂ => by rw [map_add, lie_add]
        map_smul' := fun c t => by rw [map_smul, lie_smul]; rfl }
    have heq : lhs = rhs := bS.ext fun j => by
      change _ = ⁅y, bS.constr k (mB i) (bS j)⁆
      rw [Module.Basis.constr_basis]; exact hmB i j y
    exact LinearMap.congr_fun heq s
  let liftB : _ → (g →ₗ[k] M) := fun i => (fB i).val.comp pU + (μB i).comp pS
  let liftC : h1InvSub k g M u →ₗ[k] (g →ₗ[k] M) := bC.constr k liftB
  have hliftC_b : ∀ i, liftC (bC i) = liftB i := fun i => bC.constr_basis k liftB i
  have hres_B : ∀ i (y : u), liftB i y.val = (fB i).val y := fun i y => by
    simp [liftB, pU, pS, Submodule.projectionOnto_apply_left hcompl y,
      Submodule.projectionOnto_apply_right hcompl.symm y]
  refine ⟨liftC, ?_, ?_⟩
  · let fC : h1InvSub k g M u →ₗ[k] Z1 k u M := bC.constr k fB
    let resLM : (g →ₗ[k] M) →ₗ[k] (u →ₗ[k] M) :=
      { toFun := fun φ => φ.comp u.toSubmodule.subtype
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hres_eq : (Z1 k u M).subtype.comp fC = resLM.comp liftC :=
      bC.ext fun i => by
        apply LinearMap.ext; intro y
        change (bC.constr k fB (bC i)).val y = bC.constr k liftB (bC i) y.val
        rw [Module.Basis.constr_basis, Module.Basis.constr_basis, hres_B i y]
    have hmk_eq : (B1 k u M).mkQ.comp fC = (h1InvSub k g M u).subtype :=
      bC.ext fun i => by
        change (B1 k u M).mkQ (bC.constr k fB (bC i)) = (bC i).val
        rw [Module.Basis.constr_basis]; exact hfB i
    intro c
    exact ⟨fC c, fun y => LinearMap.congr_fun (LinearMap.congr_fun hres_eq c) y,
      LinearMap.congr_fun hmk_eq c⟩
  · intro c x y
    have hB : ∀ i, ⁅x, liftB i y.val⁆ - ⁅y.val, liftB i x⁆ - liftB i ⁅x, y.val⁆ = 0 := by
      intro i
      rw [hdecomp x]; simp only [add_lie, map_add, lie_add]; rw [hres_B i y]
      have h1 : ⁅(pU x).val, (fB i).val y⁆ - ⁅y.val, liftB i (pU x).val⁆ -
          liftB i ⁅(pU x).val, y.val⁆ = 0 := by
        rw [hres_B i (pU x), hres_B i ⟨⁅(pU x).val, y.val⁆, u.lie_mem y.prop⟩]
        have := (fB i).prop (pU x) y
        change (fB i).val ⟨⁅(pU x).val, y.val⁆, u.lie_mem y.prop⟩ = ⁅(pU x).val, (fB i).val y⁆ - ⁅y.val, (fB i).val (pU x)⁆ at this
        rw [this]; abel
      have h2 : ⁅(pS x).val, (fB i).val y⁆ - ⁅y.val, liftB i (pS x).val⁆ -
          liftB i ⁅(pS x).val, y.val⁆ = 0 := by
        have hps : liftB i (pS x).val = μB i (pS x) := by
          change (fB i).val (pU (pS x).val) + μB i (pS (pS x).val) = μB i (pS x)
          have hu0 : pU (pS x).val = 0 :=
            Submodule.projectionOnto_apply_of_mem_right hcompl (pS x).prop
          have hs1 : pS (pS x).val = pS x :=
            Submodule.projectionOnto_apply_of_mem_left hcompl.symm (pS x).prop
          rw [hu0, hs1, map_zero, zero_add]
        rw [hps, hres_B i ⟨⁅(pS x).val, y.val⁆, u.lie_mem y.prop⟩]
        have := hμB i (pS x) y
        change ⁅(pS x).val, (fB i).val y⁆ - (fB i).val ⟨⁅(pS x).val, y.val⁆, _⟩ = ⁅y.val, μB i (pS x)⁆ at this
        calc ⁅(pS x).val, (fB i).val y⁆ - ⁅y.val, μB i (pS x)⁆ - (fB i).val ⟨⁅(pS x).val, y.val⁆, _⟩
            = (⁅(pS x).val, (fB i).val y⁆ - (fB i).val ⟨⁅(pS x).val, y.val⁆, _⟩) - ⁅y.val, μB i (pS x)⁆ := by abel
          _ = 0 := by rw [this, sub_self]
      calc (⁅(pU x).val, (fB i).val y⁆ + ⁅(pS x).val, (fB i).val y⁆) -
              (⁅y.val, liftB i (pU x).val⁆ + ⁅y.val, liftB i (pS x).val⁆) -
              (liftB i ⁅(pU x).val, y.val⁆ + liftB i ⁅(pS x).val, y.val⁆)
          = (⁅(pU x).val, (fB i).val y⁆ - ⁅y.val, liftB i (pU x).val⁆ - liftB i ⁅(pU x).val, y.val⁆) +
            (⁅(pS x).val, (fB i).val y⁆ - ⁅y.val, liftB i (pS x).val⁆ - liftB i ⁅(pS x).val, y.val⁆) := by abel
        _ = 0 := by rw [h1, h2, add_zero]
    let D : (g →ₗ[k] M) →ₗ[k] M :=
      { toFun := fun φ => ⁅x, φ y.val⁆ - ⁅y.val, φ x⁆ - φ ⁅x, y.val⁆
        map_add' := fun φ₁ φ₂ => by simp only [LinearMap.add_apply, lie_add]; abel
        map_smul' := fun r φ => by simp only [LinearMap.smul_apply, lie_smul, RingHom.id_apply, smul_sub] }
    have hD0 : D.comp liftC = 0 := bC.ext fun i => by
      change D (bC.constr k liftB (bC i)) = 0
      rw [Module.Basis.constr_basis]; exact hB i
    exact LinearMap.congr_fun hD0 c

private noncomputable def mkInf1Z {k g M Q : Type} [Field k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M]
    [LieRing Q] [LieAlgebra k Q]
    (N : Submodule k M) [LieRingModule Q N] [LieModule k Q N]
    (π : g →ₗ[k] Q)
    (hπ_lie : ∀ x y : g, π ⁅x, y⁆ = ⁅π x, π y⁆)
    (hact_mk : ∀ (x : g) (m : N), (⁅π x, m⁆ : N).val = ⁅x, m.val⁆) :
    Z1 k Q N →ₗ[k] Z1 k g M :=
  { toFun := fun f => ⟨N.subtype.comp (f.val.comp π), fun x y => by
      change (f.val (π ⁅x, y⁆)).val = ⁅x, (f.val (π y)).val⁆ - ⁅y, (f.val (π x)).val⁆
      rw [hπ_lie, f.prop (π x) (π y)]; simp only [Submodule.coe_sub, hact_mk]⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private noncomputable def mkInf1 {k g M Q : Type} [Field k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M]
    [LieRing Q] [LieAlgebra k Q]
    (N : Submodule k M) [LieRingModule Q N] [LieModule k Q N]
    (π : g →ₗ[k] Q)
    (hπ_lie : ∀ x y : g, π ⁅x, y⁆ = ⁅π x, π y⁆)
    (hact_mk : ∀ (x : g) (m : N), (⁅π x, m⁆ : N).val = ⁅x, m.val⁆) :
    H1 k Q N →ₗ[k] H1 k g M :=
  let inf1Z := mkInf1Z N π hπ_lie hact_mk
  have hinf1_ker : ∀ f ∈ B1 k Q N, (B1 k g M).mkQ (inf1Z f) = 0 := by
    rintro f ⟨m, hm⟩
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨m.val, fun x => by have := congr_arg Subtype.val (hm (π x)); rw [hact_mk] at this; exact this⟩
  { toFun := fun c => Quotient.liftOn' c (fun f => (B1 k g M).mkQ (inf1Z f)) fun f₁ f₂ h => by
      have hsub : -f₁ + f₂ ∈ B1 k Q N := QuotientAddGroup.leftRel_apply.mp h
      have hk : (B1 k g M).mkQ (inf1Z (-f₁ + f₂)) = 0 := hinf1_ker _ hsub
      have heq : inf1Z (-f₁ + f₂) = inf1Z f₂ - inf1Z f₁ :=
        Subtype.ext (by ext x; change -((f₁.val (π x)).val) + (f₂.val (π x)).val = (f₂.val (π x)).val - (f₁.val (π x)).val; abel)
      rw [heq, LinearMap.map_sub, sub_eq_zero] at hk
      exact hk.symm
    map_add' := fun c₁ c₂ => by
      induction c₁ using Quotient.inductionOn' with
      | h f₁ => induction c₂ using Quotient.inductionOn' with
        | h f₂ => exact map_add ((B1 k g M).mkQ.comp inf1Z) f₁ f₂
    map_smul' := fun r c => by
      induction c using Quotient.inductionOn' with
      | h f => exact map_smul ((B1 k g M).mkQ.comp inf1Z) r f }

private noncomputable def mkInf2Z {k g M Q : Type} [Field k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M]
    [LieRing Q] [LieAlgebra k Q]
    (N : Submodule k M) [LieRingModule Q N] [LieModule k Q N]
    (π : g →ₗ[k] Q)
    (hπ_lie : ∀ x y : g, π ⁅x, y⁆ = ⁅π x, π y⁆)
    (hact_mk : ∀ (x : g) (m : N), (⁅π x, m⁆ : N).val = ⁅x, m.val⁆) :
    Z2 k Q N →ₗ[k] Z2 k g M :=
  { toFun := fun ω =>
      ⟨TensorProduct.lift
        { toFun := fun x => N.subtype.comp ((TensorProduct.curry ω.val (π x)).comp π)
          map_add' := fun x₁ x₂ => LinearMap.ext fun y => by
            change (ω.val (TensorProduct.tmul k (π (x₁ + x₂)) (π y))).val =
              (ω.val (TensorProduct.tmul k (π x₁) (π y))).val +
              (ω.val (TensorProduct.tmul k (π x₂) (π y))).val
            rw [π.map_add, TensorProduct.add_tmul, ω.val.map_add]; rfl
          map_smul' := fun c x => LinearMap.ext fun y => by
            change (ω.val (TensorProduct.tmul k (π (c • x)) (π y))).val =
              c • (ω.val (TensorProduct.tmul k (π x) (π y))).val
            rw [π.map_smul, ← TensorProduct.smul_tmul', ω.val.map_smul]; rfl },
       ⟨fun x => congr_arg Subtype.val (ω.prop.1 (π x)),
        fun x y z => by
          have := congr_arg Subtype.val (ω.prop.2 (π x) (π y) (π z))
          simp only [Submodule.coe_sub, Submodule.coe_add, hact_mk, ← hπ_lie] at this
          exact this⟩⟩
    map_add' := fun _ _ => Subtype.ext (TensorProduct.ext' fun _ _ => rfl)
    map_smul' := fun _ _ => Subtype.ext (TensorProduct.ext' fun _ _ => rfl) }

private noncomputable def mkInf2 {k g M Q : Type} [Field k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M]
    [LieRing Q] [LieAlgebra k Q]
    (N : Submodule k M) [LieRingModule Q N] [LieModule k Q N]
    (π : g →ₗ[k] Q)
    (hπ_lie : ∀ x y : g, π ⁅x, y⁆ = ⁅π x, π y⁆)
    (hact_mk : ∀ (x : g) (m : N), (⁅π x, m⁆ : N).val = ⁅x, m.val⁆) :
    H2 k Q N →ₗ[k] H2 k g M :=
  let inf2Z := mkInf2Z N π hπ_lie hact_mk
  have hinf2_ker : ∀ ω ∈ B2 k Q N, (B2 k g M).mkQ (inf2Z ω) = 0 := by
    rintro ω ⟨f, hf⟩
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨N.subtype.comp (f.comp π), fun x y => by
      have := congr_arg Subtype.val (hf (π x) (π y))
      simp only [Submodule.coe_sub, hact_mk, ← hπ_lie] at this
      exact this⟩
  { toFun := fun c => Quotient.liftOn' c (fun ω => (B2 k g M).mkQ (inf2Z ω)) fun ω₁ ω₂ h => by
      have hsub : -ω₁ + ω₂ ∈ B2 k Q N := QuotientAddGroup.leftRel_apply.mp h
      have hk : (B2 k g M).mkQ (inf2Z (-ω₁ + ω₂)) = 0 := hinf2_ker _ hsub
      have heq : inf2Z (-ω₁ + ω₂) = inf2Z ω₂ - inf2Z ω₁ :=
        Subtype.ext (TensorProduct.ext' fun x y => by
          change -((ω₁.val (TensorProduct.tmul k (π x) (π y))).val) +
            (ω₂.val (TensorProduct.tmul k (π x) (π y))).val =
            (ω₂.val (TensorProduct.tmul k (π x) (π y))).val -
            (ω₁.val (TensorProduct.tmul k (π x) (π y))).val
          abel)
      rw [heq, LinearMap.map_sub, sub_eq_zero] at hk
      exact hk.symm
    map_add' := fun c₁ c₂ => by
      induction c₁ using Quotient.inductionOn' with
      | h ω₁ => induction c₂ using Quotient.inductionOn' with
        | h ω₂ =>
          change (B2 k g M).mkQ (inf2Z (ω₁ + ω₂)) = (B2 k g M).mkQ (inf2Z ω₁) + (B2 k g M).mkQ (inf2Z ω₂)
          rw [inf2Z.map_add, (B2 k g M).mkQ.map_add]
    map_smul' := fun r c => by
      induction c using Quotient.inductionOn' with
      | h ω =>
          change (B2 k g M).mkQ (inf2Z (r • ω)) = r • (B2 k g M).mkQ (inf2Z ω)
          rw [inf2Z.map_smul, (B2 k g M).mkQ.map_smul] }

private noncomputable def mkTgZ {k g M Q : Type} [Field k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M]
    [LieRing Q] [LieAlgebra k Q]
    (u : LieIdeal k g) (N : Submodule k M) [LieRingModule Q N] [LieModule k Q N]
    (π : g →ₗ[k] Q)
    (hπ_surj : Function.Surjective π)
    (liftC : h1InvSub k g M u →ₗ[k] (g →ₗ[k] M))
    (hlift_df_u : ∀ (c : h1InvSub k g M u) (x : g) (y : u),
      ⁅x, liftC c y.val⁆ - ⁅y.val, liftC c x⁆ - liftC c ⁅x, y.val⁆ = 0)
    (hdescend : ∀ (f : g →ₗ[k] M),
      (∀ (x : g) (y : u), ⁅x, f y.val⁆ - ⁅y.val, f x⁆ - f ⁅x, y.val⁆ = 0) →
      ∃ ω : Z2 k Q N, ∀ x y : g, (ω.val (TensorProduct.tmul k (π x) (π y))).val = ⁅x, f y⁆ - ⁅y, f x⁆ - f ⁅x, y⁆) :
    h1InvSub k g M u →ₗ[k] Z2 k Q N :=
  { toFun := fun c => Classical.choose (hdescend (liftC c) (hlift_df_u c))
    map_add' := fun c₁ c₂ => by
      apply Subtype.ext; apply TensorProduct.ext'; intro q1 q2
      obtain ⟨x, rfl⟩ := hπ_surj q1; obtain ⟨y, rfl⟩ := hπ_surj q2
      apply Subtype.ext
      have h0 := Classical.choose_spec (hdescend (liftC (c₁ + c₂)) (hlift_df_u (c₁ + c₂))) x y
      have h1 := Classical.choose_spec (hdescend (liftC c₁) (hlift_df_u c₁)) x y
      have h2 := Classical.choose_spec (hdescend (liftC c₂) (hlift_df_u c₂)) x y
      rw [h0]
      change _ = ((Classical.choose (hdescend (liftC c₁) (hlift_df_u c₁))).val (TensorProduct.tmul k (π x) (π y))).val +
        ((Classical.choose (hdescend (liftC c₂) (hlift_df_u c₂))).val (TensorProduct.tmul k (π x) (π y))).val
      rw [h1, h2, map_add]
      simp only [LinearMap.add_apply, lie_add]; abel
    map_smul' := fun r c => by
      apply Subtype.ext; apply TensorProduct.ext'; intro q1 q2
      obtain ⟨x, rfl⟩ := hπ_surj q1; obtain ⟨y, rfl⟩ := hπ_surj q2
      apply Subtype.ext
      have h0 := Classical.choose_spec (hdescend (liftC (r • c)) (hlift_df_u (r • c))) x y
      have h1 := Classical.choose_spec (hdescend (liftC c) (hlift_df_u c)) x y
      rw [h0]
      change _ = r • ((Classical.choose (hdescend (liftC c) (hlift_df_u c))).val (TensorProduct.tmul k (π x) (π y))).val
      rw [h1, map_smul]
      simp only [LinearMap.smul_apply, lie_smul, smul_sub] }

private noncomputable def mkTg {k g M Q : Type} [Field k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M]
    [LieRing Q] [LieAlgebra k Q]
    (u : LieIdeal k g) (N : Submodule k M) [LieRingModule Q N] [LieModule k Q N]
    (tgZ : h1InvSub k g M u →ₗ[k] Z2 k Q N) :
    h1InvSub k g M u →ₗ[k] H2 k Q N :=
  { toFun := fun c => Quotient.mk'' (tgZ c)
    map_add' := fun c₁ c₂ => by rw [tgZ.map_add]; rfl
    map_smul' := fun r c => by rw [tgZ.map_smul]; rfl }

set_option maxHeartbeats 600000 in
private lemma lhs_five_term_gen {k g M Q : Type} [Field k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M]
    [LieRing Q] [LieAlgebra k Q]
    (u : LieIdeal k g) (N : Submodule k M)
    [LieRingModule Q N] [LieModule k Q N]
    (hN_mem : ∀ m : M, m ∈ N ↔ ∀ y : u, ⁅y.val, m⁆ = 0)
    (π : g →ₗ[k] Q)
    (hπ_surj : Function.Surjective π)
    (hπ_ker : ∀ x : g, π x = 0 ↔ x ∈ u)
    (hπ_lie : ∀ x y : g, π ⁅x, y⁆ = ⁅π x, π y⁆)
    (hact_mk : ∀ (x : g) (m : N), (⁅π x, m⁆ : N).val = ⁅x, m.val⁆)
    (hfactor : ∀ (δ : g →ₗ[k] M),
      (∀ y : u, δ y.val = 0) → (∀ x : g, δ x ∈ N) →
      ∃ h : Q →ₗ[k] N, ∀ x : g, (h (π x)).val = δ x)
    (liftC : h1InvSub k g M u →ₗ[k] (g →ₗ[k] M))
    (hlift_res : ∀ c : h1InvSub k g M u,
      ∃ f : Z1 k u M, (∀ y : u, f.val y = liftC c y.val) ∧ Submodule.Quotient.mk f = c.val)
    (hlift_df_u : ∀ (c : h1InvSub k g M u) (x : g) (y : u),
      ⁅x, liftC c y.val⁆ - ⁅y.val, liftC c x⁆ - liftC c ⁅x, y.val⁆ = 0)
    (hdescend : ∀ (f : g →ₗ[k] M),
      (∀ (x : g) (y : u), ⁅x, f y.val⁆ - ⁅y.val, f x⁆ - f ⁅x, y.val⁆ = 0) →
      ∃ ω : Z2 k Q N, ∀ x y : g, (ω.val (TensorProduct.tmul k (π x) (π y))).val = ⁅x, f y⁆ - ⁅y, f x⁆ - f ⁅x, y⁆) :
    ∃ (inf1 : H1 k Q N →ₗ[k] H1 k g M)
      (inf2 : H2 k Q N →ₗ[k] H2 k g M)
      (tg : h1InvSub k g M u →ₗ[k] H2 k Q N),
      Function.Injective inf1 ∧
      (∀ c : H1 k g M, res1 u c ∈ h1InvSub k g M u) ∧
      (∀ c : H1 k g M, res1 u c = 0 ↔ c ∈ LinearMap.range inf1) ∧
      (∀ (c : h1InvSub k g M u), tg c = 0 ↔ ∃ c' : H1 k g M, res1 u c' = c.val) ∧
      (∀ c : H2 k Q N, inf2 c = 0 ↔ c ∈ LinearMap.range tg) ∧
      (Subsingleton (H1 k u M) → Function.Bijective inf1 ∧ Function.Injective inf2) := by
  let inf1Z := mkInf1Z N π hπ_lie hact_mk
  let inf1 := mkInf1 N π hπ_lie hact_mk
  let inf2Z := mkInf2Z N π hπ_lie hact_mk
  let inf2 := mkInf2 N π hπ_lie hact_mk
  let tgZ := mkTgZ u N π hπ_surj liftC hlift_df_u hdescend
  let tg := mkTg u N tgZ
  have htg_eval : ∀ c x y, ((tgZ c).val (TensorProduct.tmul k (π x) (π y))).val =
      ⁅x, liftC c y⁆ - ⁅y, liftC c x⁆ - liftC c ⁅x, y⁆ :=
    fun c x y => Classical.choose_spec (hdescend (liftC c) (hlift_df_u c)) x y
  -- Assemble all 6 properties!
  refine ⟨inf1, inf2, tg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- inf1 injective
    rw [injective_iff_map_eq_zero]
    intro c hc
    induction c using Submodule.Quotient.induction_on with
    | H f =>
      have hmem : inf1Z f ∈ B1 k g M := (Submodule.Quotient.mk_eq_zero _).mp hc
      obtain ⟨m, hm⟩ := hmem
      have hm_inv : m ∈ N := (hN_mem m).mpr fun y => by
        have := hm y.val
        change (f.val (π y.val)).val = ⁅y.val, m⁆ at this
        rw [(hπ_ker y.val).mpr y.prop, map_zero] at this
        exact this.symm
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨⟨m, hm_inv⟩, fun q => Subtype.ext ?_⟩
      obtain ⟨x, rfl⟩ := hπ_surj q
      rw [hact_mk]; exact hm x
  · -- range res1 ⊆ h1InvSub
    intro c
    induction c using Submodule.Quotient.induction_on with
    | H f =>
      intro fu hfu x
      have hsub : fu - ⟨f.val.comp u.toSubmodule.subtype, fun a b => f.prop a.val b.val⟩ ∈ B1 k u M := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub,
          Submodule.mkQ_apply, Submodule.mkQ_apply, hfu]; exact sub_self _
      obtain ⟨m₀, hm₀⟩ := hsub
      refine ⟨f.val x + ⁅x, m₀⁆, fun y => ?_⟩
      have hfe : ∀ z : u, fu.val z = f.val z.val + ⁅z, m₀⁆ := fun z => by
        have := hm₀ z; change fu.val z - f.val z.val = ⁅z, m₀⁆ at this
        exact eq_add_of_sub_eq' this
      have hcoc := f.prop x y.val
      have hj : ⁅x, ⁅y.val, m₀⁆⁆ = ⁅⁅x, y.val⁆, m₀⁆ + ⁅y.val, ⁅x, m₀⁆⁆ := leibniz_lie x y.val m₀
      rw [hfe y, hfe _, lie_add, lie_add]
      change (⁅x, f.val y.val⁆ + ⁅x, ⁅y.val, m₀⁆⁆) - (f.val ⁅x, y.val⁆ + ⁅⁅x, y.val⁆, m₀⁆) =
        ⁅y.val, f.val x⁆ + ⁅y.val, ⁅x, m₀⁆⁆
      rw [hcoc, hj]; abel
  · -- ker res1 = range inf1
    intro c
    induction c using Submodule.Quotient.induction_on with
    | H f =>
      constructor
      · intro hres
        have hmem : (⟨f.val.comp u.toSubmodule.subtype, fun a b => f.prop a.val b.val⟩ : Z1 k u M) ∈ B1 k u M :=
          (Submodule.Quotient.mk_eq_zero _).mp hres
        obtain ⟨m, hm⟩ := hmem
        let f' : g →ₗ[k] M := f.val - { toFun := fun x => ⁅x, m⁆
                                        map_add' := fun x₁ x₂ => add_lie x₁ x₂ m
                                        map_smul' := fun r x => smul_lie r x m }
        have hf'_coc : ∀ x y : g, f' ⁅x, y⁆ = ⁅x, f' y⁆ - ⁅y, f' x⁆ := fun x y => by
          change f.val ⁅x, y⁆ - ⁅⁅x, y⁆, m⁆ = ⁅x, f.val y - ⁅y, m⁆⁆ - ⁅y, f.val x - ⁅x, m⁆⁆
          rw [f.prop x y, lie_sub, lie_sub, leibniz_lie x y m]; abel
        have hf'_u : ∀ y : u, f' y.val = 0 := fun y => sub_eq_zero.mpr (hm y)
        have hf'_inv : ∀ x : g, f' x ∈ N := fun x => (hN_mem (f' x)).mpr fun y => by
          have := hf'_coc y.val x
          have hmem_l : ⁅y.val, x⁆ ∈ u := by rw [← lie_skew y.val x]; exact u.neg_mem (u.lie_mem y.prop)
          rw [hf'_u ⟨_, hmem_l⟩, hf'_u y, lie_zero, sub_zero] at this
          exact this.symm
        obtain ⟨h, hh⟩ := hfactor f' hf'_u hf'_inv
        have hZ : ∀ q₁ q₂ : Q, h ⁅q₁, q₂⁆ = ⁅q₁, h q₂⁆ - ⁅q₂, h q₁⁆ := fun q₁ q₂ => by
          obtain ⟨x, rfl⟩ := hπ_surj q₁; obtain ⟨y, rfl⟩ := hπ_surj q₂
          apply Subtype.ext
          simp only [Submodule.coe_sub, hact_mk, ← hπ_lie]; rw [hh, hh, hh]; exact hf'_coc x y
        let hZ1 : Z1 k Q N := ⟨h, hZ⟩
        refine ⟨Submodule.Quotient.mk hZ1, ?_⟩
        change Submodule.Quotient.mk (p := B1 k g M) (inf1Z hZ1) = Submodule.Quotient.mk f
        rw [← sub_eq_zero,
          show (Submodule.Quotient.mk (p := B1 k g M) (inf1Z hZ1) - Submodule.Quotient.mk f) =
            Submodule.Quotient.mk (p := B1 k g M) (inf1Z hZ1 - f) from rfl,
          Submodule.Quotient.mk_eq_zero]
        exact ⟨-m, fun x => by
          change (h (π x)).val - f.val x = ⁅x, -m⁆
          rw [hh x, lie_neg]; change (f.val x - ⁅x, m⁆) - f.val x = -⁅x, m⁆; abel⟩
      · rintro ⟨c₀, hc₀⟩; rw [← hc₀]
        induction c₀ using Submodule.Quotient.induction_on with
        | H f =>
          change Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨0, fun y => by
            change (f.val (π y.val)).val = ⁅y.val, 0⁆
            rw [(hπ_ker y.val).mpr y.prop, map_zero, lie_zero]; exact Submodule.coe_zero⟩
  · -- ker tg = range res1
    intro c
    obtain ⟨fc, hfc_eq, hfc_mk⟩ := hlift_res c
    constructor
    · intro htg
      have hmem : tgZ c ∈ B2 k (Q) (N) := (Submodule.Quotient.mk_eq_zero _).mp htg
      obtain ⟨h, hh⟩ := hmem
      let f' : g →ₗ[k] M := liftC c - (N).subtype.comp (h.comp π)
      have hf'_coc : ∀ x y : g, f' ⁅x, y⁆ = ⁅x, f' y⁆ - ⁅y, f' x⁆ := fun x y => by
        have h1 := htg_eval c x y
        have h2 := congr_arg Subtype.val (hh (π x) (π y))
        rw [h1] at h2
        simp only [Submodule.coe_sub, hact_mk, ← hπ_lie] at h2
        change liftC c ⁅x, y⁆ - (h (π ⁅x, y⁆)).val =
          ⁅x, liftC c y - (h (π y)).val⁆ - ⁅y, liftC c x - (h (π x)).val⁆
        rw [lie_sub, lie_sub]
        have h2' : ⁅x, liftC c y⁆ - ⁅y, liftC c x⁆ - liftC c ⁅x, y⁆ =
            ⁅x, (h (π y)).val⁆ - ⁅y, (h (π x)).val⁆ - (h (π ⁅x, y⁆)).val := h2
        calc liftC c ⁅x, y⁆ - (h (π ⁅x, y⁆)).val
            = (⁅x, liftC c y⁆ - ⁅y, liftC c x⁆) - (⁅x, liftC c y⁆ - ⁅y, liftC c x⁆ - liftC c ⁅x, y⁆) -
                (h (π ⁅x, y⁆)).val := by abel
          _ = _ := by rw [h2']; abel
      refine ⟨Submodule.Quotient.mk ⟨f', hf'_coc⟩, ?_⟩
      change Submodule.Quotient.mk _ = c.val
      rw [← hfc_mk]
      have hEq : (⟨f'.comp u.toSubmodule.subtype, fun a b => hf'_coc a.val b.val⟩ : Z1 k u M) = fc := by
        apply Subtype.ext; ext y
        change liftC c y.val - (h (π y.val)).val = fc.val y
        rw [(hπ_ker y.val).mpr y.prop, map_zero, Submodule.coe_zero, sub_zero, hfc_eq y]
      rw [hEq]
    · rintro ⟨c', hc'⟩
      induction c' using Submodule.Quotient.induction_on with
      | H f =>
        have hsub : fc - ⟨f.val.comp u.toSubmodule.subtype, fun a b => f.prop a.val b.val⟩ ∈ B1 k u M := by
          rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub,
            Submodule.mkQ_apply, Submodule.mkQ_apply, hfc_mk]
          change c.val - res1 u (Submodule.Quotient.mk f) = 0
          rw [hc', sub_self]
        obtain ⟨m₀, hm₀⟩ := hsub
        let g' : g →ₗ[k] M := f.val + { toFun := fun x => ⁅x, m₀⁆
                                        map_add' := fun x₁ x₂ => add_lie x₁ x₂ m₀
                                        map_smul' := fun r x => smul_lie r x m₀ }
        have hg'_coc : ∀ x y : g, g' ⁅x, y⁆ = ⁅x, g' y⁆ - ⁅y, g' x⁆ := fun x y => by
          change f.val ⁅x, y⁆ + ⁅⁅x, y⁆, m₀⁆ = ⁅x, f.val y + ⁅y, m₀⁆⁆ - ⁅y, f.val x + ⁅x, m₀⁆⁆
          rw [f.prop x y, lie_add, lie_add, leibniz_lie x y m₀]; abel
        let δ : g →ₗ[k] M := liftC c - g'
        have hδ_u : ∀ y : u, δ y.val = 0 := fun y => by
          change liftC c y.val - (f.val y.val + ⁅y.val, m₀⁆) = 0
          rw [← hfc_eq y]
          have := hm₀ y; change fc.val y - f.val y.val = ⁅y.val, m₀⁆ at this
          rw [← this]; abel
        have hδ_inv : ∀ x : g, δ x ∈ N := fun x => (hN_mem (δ x)).mpr fun y => by
          have h1 := hlift_df_u c x y
          have h2 : ⁅x, g' y.val⁆ - ⁅y.val, g' x⁆ - g' ⁅x, y.val⁆ = 0 := by rw [hg'_coc x y.val]; abel
          have hd : ⁅x, δ y.val⁆ - ⁅y.val, δ x⁆ - δ ⁅x, y.val⁆ = 0 := by
            simp only [δ, LinearMap.sub_apply, lie_sub]
            calc _ = (⁅x, liftC c y.val⁆ - ⁅y.val, liftC c x⁆ - liftC c ⁅x, y.val⁆) -
                    (⁅x, g' y.val⁆ - ⁅y.val, g' x⁆ - g' ⁅x, y.val⁆) := by abel
              _ = 0 := by rw [h1, h2, sub_self]
          rw [hδ_u y, hδ_u ⟨⁅x, y.val⁆, u.lie_mem y.prop⟩, lie_zero, zero_sub, sub_zero, neg_eq_zero] at hd
          exact hd
        obtain ⟨h, hh⟩ := hfactor δ hδ_u hδ_inv
        change Submodule.Quotient.mk (tgZ c) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨h, fun q1 q2 => Subtype.ext ?_⟩
        obtain ⟨x, rfl⟩ := hπ_surj q1; obtain ⟨y, rfl⟩ := hπ_surj q2
        rw [htg_eval c x y]
        simp only [Submodule.coe_sub, hact_mk, ← hπ_lie]
        rw [hh y, hh x, hh ⁅x, y⁆]
        simp only [δ, LinearMap.sub_apply, lie_sub]
        have hg0 : ⁅x, g' y⁆ - ⁅y, g' x⁆ - g' ⁅x, y⁆ = 0 := by rw [hg'_coc x y]; abel
        calc ⁅x, liftC c y⁆ - ⁅y, liftC c x⁆ - liftC c ⁅x, y⁆
            = (⁅x, liftC c y⁆ - ⁅y, liftC c x⁆ - liftC c ⁅x, y⁆) -
                (⁅x, g' y⁆ - ⁅y, g' x⁆ - g' ⁅x, y⁆) := by rw [hg0, sub_zero]
          _ = _ := by abel
  · -- ker inf2 = range tg
    intro c
    induction c using Submodule.Quotient.induction_on with
    | H ω =>
      constructor
      · intro hinf
        have hmem : inf2Z ω ∈ B2 k g M := (Submodule.Quotient.mk_eq_zero _).mp hinf
        obtain ⟨f, hf⟩ := hmem
        have hfu : ∀ (x : g) (y : u), ⁅x, f y.val⁆ - ⁅y.val, f x⁆ - f ⁅x, y.val⁆ = 0 := fun x y => by
          have := hf x y.val
          change (ω.val (TensorProduct.tmul k (π x) (π y.val))).val = _ at this
          rw [(hπ_ker y.val).mpr y.prop, TensorProduct.tmul_zero, map_zero, Submodule.coe_zero] at this
          exact this.symm
        let fu : Z1 k u M := ⟨f.comp u.toSubmodule.subtype, fun x y => by
          have := hfu x.val y; rw [← sub_eq_zero]; exact by
            calc f ⁅x.val, y.val⁆ - (⁅x.val, f y.val⁆ - ⁅y.val, f x.val⁆)
                = -(⁅x.val, f y.val⁆ - ⁅y.val, f x.val⁆ - f ⁅x.val, y.val⁆) := by abel
              _ = 0 := by rw [this, neg_zero]⟩
        have hinv : Submodule.Quotient.mk fu ∈ h1InvSub k g M u := by
          intro fu' hfu' x
          have hsub : fu' - fu ∈ B1 k u M := by
            rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub,
              Submodule.mkQ_apply, Submodule.mkQ_apply, hfu', sub_self]
          obtain ⟨m₀, hm₀⟩ := hsub
          refine ⟨f x + ⁅x, m₀⁆, fun y => ?_⟩
          have hfe : ∀ z : u, fu'.val z = f z.val + ⁅z, m₀⁆ := fun z => by
            have := hm₀ z; change fu'.val z - f z.val = ⁅z, m₀⁆ at this
            exact eq_add_of_sub_eq' this
          have h1 := hfu x y
          have hj : ⁅x, ⁅y.val, m₀⁆⁆ = ⁅⁅x, y.val⁆, m₀⁆ + ⁅y.val, ⁅x, m₀⁆⁆ := leibniz_lie x y.val m₀
          rw [hfe y, hfe _, lie_add, lie_add]
          change (⁅x, f y.val⁆ + ⁅x, ⁅y.val, m₀⁆⁆) - (f ⁅x, y.val⁆ + ⁅⁅x, y.val⁆, m₀⁆) =
            ⁅y.val, f x⁆ + ⁅y.val, ⁅x, m₀⁆⁆
          rw [hj]
          calc ⁅x, f y.val⁆ + (⁅⁅x, y.val⁆, m₀⁆ + ⁅y.val, ⁅x, m₀⁆⁆) - (f ⁅x, y.val⁆ + ⁅⁅x, y.val⁆, m₀⁆)
              = (⁅x, f y.val⁆ - ⁅y.val, f x⁆ - f ⁅x, y.val⁆) + ⁅y.val, f x⁆ + ⁅y.val, ⁅x, m₀⁆⁆ := by abel
            _ = ⁅y.val, f x⁆ + ⁅y.val, ⁅x, m₀⁆⁆ := by rw [h1, zero_add]
        let c1 : h1InvSub k g M u := ⟨Submodule.Quotient.mk fu, hinv⟩
        obtain ⟨fc, hfc_eq, hfc_mk⟩ := hlift_res c1
        have hsub : fc - fu ∈ B1 k u M := by
          rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub,
            Submodule.mkQ_apply, Submodule.mkQ_apply, hfc_mk, sub_self]
        obtain ⟨m₀, hm₀⟩ := hsub
        let f' : g →ₗ[k] M := f + { toFun := fun x => ⁅x, m₀⁆
                                    map_add' := fun x₁ x₂ => add_lie x₁ x₂ m₀
                                    map_smul' := fun r x => smul_lie r x m₀ }
        let δ : g →ₗ[k] M := f' - liftC c1
        have hδ_u : ∀ y : u, δ y.val = 0 := fun y => by
          change (f y.val + ⁅y.val, m₀⁆) - liftC c1 y.val = 0
          rw [← hfc_eq y]
          have := hm₀ y; change fc.val y - f y.val = ⁅y.val, m₀⁆ at this
          rw [← this]; abel
        have hδ_inv : ∀ x : g, δ x ∈ N := fun x => (hN_mem (δ x)).mpr fun y => by
          have h1 : ⁅x, f' y.val⁆ - ⁅y.val, f' x⁆ - f' ⁅x, y.val⁆ = 0 := by
            have := hfu x y
            simp only [f', LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, lie_add]
            rw [leibniz_lie x y.val m₀]
            calc _ = (⁅x, f y.val⁆ - ⁅y.val, f x⁆ - f ⁅x, y.val⁆) + 0 := by abel
              _ = 0 := by rw [this, add_zero]
          have h2 := hlift_df_u c1 x y
          have hd : ⁅x, δ y.val⁆ - ⁅y.val, δ x⁆ - δ ⁅x, y.val⁆ = 0 := by
            simp only [δ, LinearMap.sub_apply, lie_sub]
            calc _ = (⁅x, f' y.val⁆ - ⁅y.val, f' x⁆ - f' ⁅x, y.val⁆) -
                    (⁅x, liftC c1 y.val⁆ - ⁅y.val, liftC c1 x⁆ - liftC c1 ⁅x, y.val⁆) := by abel
              _ = 0 := by rw [h1, h2, sub_self]
          rw [hδ_u y, hδ_u ⟨⁅x, y.val⁆, u.lie_mem y.prop⟩, lie_zero, zero_sub, sub_zero, neg_eq_zero] at hd
          exact hd
        obtain ⟨h, hh⟩ := hfactor δ hδ_u hδ_inv
        refine ⟨c1, ?_⟩
        change Submodule.Quotient.mk (p := B2 k Q N) (tgZ c1) = Submodule.Quotient.mk ω
        rw [← sub_eq_zero,
          show (Submodule.Quotient.mk (p := B2 k Q N) (tgZ c1) - Submodule.Quotient.mk ω) =
            Submodule.Quotient.mk (p := B2 k Q N) (tgZ c1 - ω) from rfl,
          Submodule.Quotient.mk_eq_zero]
        refine ⟨-h, fun q1 q2 => Subtype.ext ?_⟩
        obtain ⟨x, rfl⟩ := hπ_surj q1; obtain ⟨y, rfl⟩ := hπ_surj q2
        have hfy := hf x y
        change (ω.val (TensorProduct.tmul k (π x) (π y))).val = _ at hfy
        simp only [Submodule.coe_sub, LinearMap.sub_apply, LinearMap.neg_apply, Submodule.coe_neg, hact_mk, ← hπ_lie]
        rw [htg_eval c1 x y, hfy, lie_neg, lie_neg, hh y, hh x, hh ⁅x, y⁆]
        simp only [δ, LinearMap.sub_apply, f', LinearMap.add_apply, LinearMap.coe_mk,
          AddHom.coe_mk, lie_sub, lie_add]
        rw [leibniz_lie x y m₀]; abel
      · rintro ⟨c1, hc1⟩; rw [← hc1]
        change Submodule.Quotient.mk (inf2Z (tgZ c1)) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨liftC c1, fun x y => htg_eval c1 x y⟩
  · -- Vanishing corollary when Subsingleton (H¹(u, M))
    intro hsub
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · -- inf1 injective
      rw [injective_iff_map_eq_zero]
      intro c hc
      induction c using Submodule.Quotient.induction_on with
      | H f =>
        obtain ⟨m, hm⟩ := (Submodule.Quotient.mk_eq_zero _).mp hc
        have hm_inv : m ∈ N := (hN_mem m).mpr fun y => by
          have := hm y.val; change (f.val (π y.val)).val = ⁅y.val, m⁆ at this
          rw [(hπ_ker y.val).mpr y.prop, map_zero] at this; exact this.symm
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨⟨m, hm_inv⟩, fun q => Subtype.ext (by obtain ⟨x, rfl⟩ := hπ_surj q; rw [hact_mk]; exact hm x)⟩
    · -- inf1 surjective
      intro c
      have hres : res1 u c = 0 := @Subsingleton.elim (H1 k u M) hsub (res1 u c) 0
      induction c using Submodule.Quotient.induction_on with
      | H f =>
        obtain ⟨m, hm⟩ := (Submodule.Quotient.mk_eq_zero _).mp hres
        let f' : g →ₗ[k] M := f.val - { toFun := fun x => ⁅x, m⁆
                                        map_add' := fun x₁ x₂ => add_lie x₁ x₂ m
                                        map_smul' := fun r x => smul_lie r x m }
        have hf'_coc : ∀ x y : g, f' ⁅x, y⁆ = ⁅x, f' y⁆ - ⁅y, f' x⁆ := fun x y => by
          change f.val ⁅x, y⁆ - ⁅⁅x, y⁆, m⁆ = ⁅x, f.val y - ⁅y, m⁆⁆ - ⁅y, f.val x - ⁅x, m⁆⁆
          rw [f.prop x y, lie_sub, lie_sub, leibniz_lie x y m]; abel
        have hf'_u : ∀ y : u, f' y.val = 0 := fun y => sub_eq_zero.mpr (hm y)
        have hf'_inv : ∀ x : g, f' x ∈ N := fun x => (hN_mem (f' x)).mpr fun y => by
          have := hf'_coc y.val x
          have hmem_l : ⁅y.val, x⁆ ∈ u := by rw [← lie_skew y.val x]; exact u.neg_mem (u.lie_mem y.prop)
          rw [hf'_u ⟨_, hmem_l⟩, hf'_u y, lie_zero, sub_zero] at this; exact this.symm
        obtain ⟨h, hh⟩ := hfactor f' hf'_u hf'_inv
        have hZ : ∀ q₁ q₂ : Q, h ⁅q₁, q₂⁆ = ⁅q₁, h q₂⁆ - ⁅q₂, h q₁⁆ := fun q₁ q₂ => by
          obtain ⟨x, rfl⟩ := hπ_surj q₁; obtain ⟨y, rfl⟩ := hπ_surj q₂
          apply Subtype.ext
          simp only [Submodule.coe_sub, hact_mk, ← hπ_lie]; rw [hh, hh, hh]; exact hf'_coc x y
        let hZ1 : Z1 k Q N := ⟨h, hZ⟩
        refine ⟨Submodule.Quotient.mk hZ1, ?_⟩
        change Submodule.Quotient.mk (p := B1 k g M) (inf1Z hZ1) = Submodule.Quotient.mk f
        rw [← sub_eq_zero,
          show (Submodule.Quotient.mk (p := B1 k g M) (inf1Z hZ1) - Submodule.Quotient.mk f) =
            Submodule.Quotient.mk (p := B1 k g M) (inf1Z hZ1 - f) from rfl,
          Submodule.Quotient.mk_eq_zero]
        exact ⟨-m, fun x => by
          change (h (π x)).val - f.val x = ⁅x, -m⁆
          rw [hh x, lie_neg]; change (f.val x - ⁅x, m⁆) - f.val x = -⁅x, m⁆; abel⟩
    · -- inf2 injective
      rw [injective_iff_map_eq_zero]
      intro c hc
      induction c using Submodule.Quotient.induction_on with
      | H ω =>
        obtain ⟨f, hf⟩ := (Submodule.Quotient.mk_eq_zero _).mp hc
        have hfu : ∀ (x : g) (y : u), ⁅x, f y.val⁆ - ⁅y.val, f x⁆ - f ⁅x, y.val⁆ = 0 := fun x y => by
          have := hf x y.val
          change (ω.val (TensorProduct.tmul k (π x) (π y.val))).val = _ at this
          rw [(hπ_ker y.val).mpr y.prop, TensorProduct.tmul_zero, map_zero, Submodule.coe_zero] at this
          exact this.symm
        let fu : Z1 k u M := ⟨f.comp u.toSubmodule.subtype, fun x y => by
          have := hfu x.val y
          exact eq_of_sub_eq_zero (by
            calc f ⁅x.val, y.val⁆ - (⁅x.val, f y.val⁆ - ⁅y.val, f x.val⁆)
                = -(⁅x.val, f y.val⁆ - ⁅y.val, f x.val⁆ - f ⁅x.val, y.val⁆) := by abel
              _ = 0 := by rw [this, neg_zero])⟩
        have hfu0 : Submodule.Quotient.mk fu = (0 : H1 k u M) := Subsingleton.elim _ _
        obtain ⟨m, hm⟩ := (Submodule.Quotient.mk_eq_zero _).mp hfu0
        let f' : g →ₗ[k] M := f - { toFun := fun x => ⁅x, m⁆
                                    map_add' := fun x₁ x₂ => add_lie x₁ x₂ m
                                    map_smul' := fun r x => smul_lie r x m }
        have hf'_u : ∀ y : u, f' y.val = 0 := fun y => sub_eq_zero.mpr (hm y)
        have hf'_inv : ∀ x : g, f' x ∈ N := fun x => (hN_mem (f' x)).mpr fun y => by
          have h1 := hfu x y
          have h2 : ⁅x, f' y.val⁆ - ⁅y.val, f' x⁆ - f' ⁅x, y.val⁆ = 0 := by
            simp only [f', LinearMap.sub_apply, LinearMap.coe_mk, AddHom.coe_mk, lie_sub]
            rw [leibniz_lie x y.val m]
            calc _ = (⁅x, f y.val⁆ - ⁅y.val, f x⁆ - f ⁅x, y.val⁆) + 0 := by abel
              _ = 0 := by rw [h1, add_zero]
          rw [hf'_u y, hf'_u ⟨⁅x, y.val⁆, u.lie_mem y.prop⟩, lie_zero, zero_sub, sub_zero, neg_eq_zero] at h2
          exact h2
        obtain ⟨h, hh⟩ := hfactor f' hf'_u hf'_inv
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨h, fun q1 q2 => Subtype.ext ?_⟩
        obtain ⟨x, rfl⟩ := hπ_surj q1; obtain ⟨y, rfl⟩ := hπ_surj q2
        have hfy := hf x y
        change (ω.val (TensorProduct.tmul k (π x) (π y))).val = _ at hfy
        simp only [Submodule.coe_sub, hact_mk, ← hπ_lie]
        rw [hfy, hh y, hh x, hh ⁅x, y⁆]
        simp only [f', LinearMap.sub_apply, LinearMap.coe_mk, AddHom.coe_mk, lie_sub]
        rw [leibniz_lie x y m]; abel


private lemma lhs_five_term (k g M : Type) [Field k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M]
    (u : LieIdeal k g) :
    letI : LieRingModule (g ⧸ u) (invU k g M u) := invULieRingModule u
    letI : LieModule k (g ⧸ u) (invU k g M u) := invULieModule u
    ∃ (inf1 : H1 k (g ⧸ u) (invU k g M u) →ₗ[k] H1 k g M)
      (inf2 : H2 k (g ⧸ u) (invU k g M u) →ₗ[k] H2 k g M)
      (tg : h1InvSub k g M u →ₗ[k] H2 k (g ⧸ u) (invU k g M u)),
      Function.Injective inf1 ∧
      (∀ c : H1 k g M, res1 u c ∈ h1InvSub k g M u) ∧
      (∀ c : H1 k g M, res1 u c = 0 ↔ c ∈ LinearMap.range inf1) ∧
      (∀ (c : h1InvSub k g M u), tg c = 0 ↔ ∃ c' : H1 k g M, res1 u c' = c.val) ∧
      (∀ c : H2 k (g ⧸ u) (invU k g M u), inf2 c = 0 ↔ c ∈ LinearMap.range tg) ∧
      (Subsingleton (H1 k u M) → Function.Bijective inf1 ∧ Function.Injective inf2) := by
  let : LieRingModule (g ⧸ u) (invU k g M u) := invULieRingModule u
  let : LieModule k (g ⧸ u) (invU k g M u) := invULieModule u
  obtain ⟨liftC, hlift_res, hlift_df_u⟩ := exists_liftC (k := k) (g := g) (M := M) u
  let π : g →ₗ[k] g ⧸ u :=
    { toFun := fun x => Quotient.mk'' x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact lhs_five_term_gen u (invU k g M u) (fun _ => Iff.rfl) π
    (fun q => Quotient.inductionOn' q fun x => ⟨x, rfl⟩)
    (fun x => Submodule.Quotient.mk_eq_zero u.toSubmodule)
    (fun _ _ => rfl)
    (fun _ _ => rfl)
    (fun δ h0 hi => ⟨u.toSubmodule.liftQ
      { toFun := fun x => ⟨δ x, hi x⟩
        map_add' := fun x₁ x₂ => Subtype.ext (δ.map_add x₁ x₂)
        map_smul' := fun c x => Subtype.ext (δ.map_smul c x) }
      fun y hy => Subtype.ext (h0 ⟨y, hy⟩), fun _ => rfl⟩)
    liftC hlift_res hlift_df_u
    (fun f hfu => descend_Z2 u f hfu)

end OMAMo316333Proof

theorem OMA.solution : type_of% @OMA.S_mo_316333.main := by
  refine ⟨OMAMo316333Proof.lhs_five_term, ?_, ?_⟩
  · intro A _ I M N _ _ _ _ hann IM
    constructor
    · refine ⟨{ toFun := fun g => g.comp IM.mkQ
                invFun := fun f => IM.liftQ f fun m hm => by
                  induction hm using Submodule.span_induction with
                  | mem x hx =>
                    rcases hx with ⟨a, ha, m₀, rfl⟩
                    change f (a • m₀) = 0
                    rw [map_smul]; exact hann a ha (f m₀)
                  | zero => exact map_zero f
                  | add u v _ _ hu hv =>
                    change f (u + v) = 0; rw [map_add, hu, hv, add_zero]
                  | smul r u _ hu =>
                    change f (r • u) = 0; rw [map_smul, hu, smul_zero]
                map_add' := fun _ _ => rfl
                left_inv := fun g => by
                  apply LinearMap.ext; intro q; induction q using Submodule.Quotient.induction_on with
                  | H m => rfl
                right_inv := fun _ => rfl }⟩
    · intro E _ _ ι π hι hπ hex
      have hsec : ∀ m : M ⧸ IM, ∃ e : E, π e = m := fun m => hπ m
      have hwell : ∀ (a : I) (e₁ e₂ : E), π e₁ = π e₂ → a.val • e₁ = a.val • e₂ := by
        intro a e₁ e₂ heq
        have hker : e₁ - e₂ ∈ LinearMap.ker π := by
          rw [LinearMap.mem_ker, map_sub, heq, sub_self]
        rw [← hex] at hker
        obtain ⟨n, hn⟩ := hker
        have : a.val • (e₁ - e₂) = 0 := by rw [← hn, ← map_smul, hann a.val a.prop n, map_zero]
        rw [smul_sub] at this; exact sub_eq_zero.mp this
      have hmem_range : ∀ (a : I) (e : E), a.val • e ∈ LinearMap.range ι := by
        intro a e; rw [hex, LinearMap.mem_ker, map_smul]
        induction π e using Submodule.Quotient.induction_on with
        | H m =>
          change Submodule.Quotient.mk (a.val • m) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact Submodule.subset_span ⟨a.val, a.prop, m, rfl⟩
      let φfun (a : I) (m : M ⧸ IM) : N :=
        Classical.choose (hmem_range a (Classical.choose (hsec m)))
      have hφ_spec : ∀ (a : I) (e : E), ι (φfun a (π e)) = a.val • e := fun a e => by
        have h1 := Classical.choose_spec (hmem_range a (Classical.choose (hsec (π e))))
        rw [h1]
        exact hwell a _ e (Classical.choose_spec (hsec (π e)))
      let φ : I → (M ⧸ IM) →+ N := fun a =>
        { toFun := φfun a
          map_zero' := hι <| by
            have := hφ_spec a 0; rw [map_zero, smul_zero] at this; simpa using this
          map_add' := fun m₁ m₂ => hι <| by
            obtain ⟨e₁, rfl⟩ := hπ m₁; obtain ⟨e₂, rfl⟩ := hπ m₂
            rw [← map_add π, hφ_spec a (e₁ + e₂), map_add ι, hφ_spec a e₁, hφ_spec a e₂, smul_add] }
      refine ⟨φ, hφ_spec, ?_, ?_⟩
      · intro r a m; obtain ⟨e, rfl⟩ := hπ m
        apply hι
        change ι (φfun ⟨r * a.val, I.mul_mem_left r a.val a.prop⟩ (π e)) = ι (r • φfun a (π e))
        rw [hφ_spec ⟨r * a.val, I.mul_mem_left r a.val a.prop⟩ e, map_smul, hφ_spec a e, mul_smul]
      · constructor
        · intro h a; ext m; obtain ⟨e, rfl⟩ := hπ m
          apply hι
          change ι (φfun a (π e)) = ι 0
          rw [map_zero]; exact (hφ_spec a e).trans (h a.val a.prop e)
        · intro h a ha e
          have h1 := hφ_spec ⟨a, ha⟩ e
          have h2 : φfun ⟨a, ha⟩ (π e) = 0 := congr_arg (fun f => f (π e)) (h ⟨a, ha⟩)
          rw [h2, map_zero] at h1
          exact h1.symm
  · intro μ h01 h12 s1 s2 act SWJ
    refine ⟨?_, ?_, ?_⟩
    · intro y hy; simp only [SWJ, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;>
        (simp only [act, s1, s2]; constructor <;>
          (simp only [mul_inv_rev, inv_one, Equiv.swap_inv, Equiv.Perm.mul_apply,
            Equiv.Perm.one_apply, Equiv.swap_apply_def, Fin.reduceEq, ite_true, ite_false]; omega))
    · intro y hy w hw heq
      simp only [SWJ, Finset.mem_insert, Finset.mem_singleton] at hy hw
      rcases hy with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
        (have h0 := congr_fun heq 0; have h1 := congr_fun heq 1; have h2 := congr_fun heq 2
         simp only [act, s1, s2, mul_inv_rev, inv_one, Equiv.swap_inv, Equiv.Perm.mul_apply,
           Equiv.Perm.one_apply, Equiv.swap_apply_def, Fin.reduceEq, ite_true, ite_false] at h0 h1 h2
         omega)
    · intro w
      have : w ∈ SWJ ∨ s1 * w ∈ SWJ := by
        simp only [SWJ, s1, s2, Finset.mem_insert, Finset.mem_singleton]
        revert w; decide
      exact this
