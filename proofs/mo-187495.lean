import OMAStatements.S_mo_187495

open OMA.S_mo_187495
open scoped TensorProduct

universe u v w

namespace OMA187495

variable {K : Type u} [Field K]
variable {L : Type v} [LieRing L] [LieAlgebra K L]
variable {V : Type w} [AddCommGroup V] [Module K V]

noncomputable def tensorToHom :
    L ⊗[K] V →ₗ[K] (L →ₗ[K] V) :=
  TensorProduct.lift (LinearMap.smulRightₗ.comp (killingForm K L))

lemma tensorToHom_tmul (x z : L) (y : V) :
    tensorToHom (x ⊗ₜ[K] y) z = killingForm K L x z • y := by
  rfl

lemma tensorToHom_lie [LieRingModule L V] [LieModule K L V] (a : L) (t : L ⊗[K] V) (z : L) :
    tensorToHom ⁅a, t⁆ z = ⁅a, tensorToHom t z⁆ - tensorToHom t ⁅a, z⁆ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [TensorProduct.LieModule.lie_tmul_right]
    simp only [map_add, LinearMap.add_apply, tensorToHom_tmul, lie_smul,
      LieModule.traceForm_apply_lie_apply' K L L a x z, neg_smul]
    abel
  | add s t hs ht =>
    simp only [lie_add, map_add, LinearMap.add_apply, hs, ht]
    abel

lemma tensorToHom_bijective [CharZero K] [FiniteDimensional K L] [LieAlgebra.IsSimple K L] :
    Function.Bijective (tensorToHom (K := K) (L := L) (V := V)) := by
  classical
  let d := Module.finBasis K L
  let e := (killingForm K L).toDual (LieAlgebra.IsKilling.killingForm_nondegenerate K L)
  let b := d.dualBasis.map e.symm
  have hp (i : Fin (Module.finrank K L)) (z : L) :
      killingForm K L (b i) z = d.repr z i := by
    change e (b i) z = _
    simp [b, Module.Basis.map_apply]
  have hb (x : L) (i : Fin (Module.finrank K L)) :
      killingForm K L x (d i) = b.repr x i := by
    calc
      killingForm K L x (d i) =
          ∑ j, b.repr x j * killingForm K L (b j) (d i) := by
        conv_lhs => rw [← b.sum_repr x]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      _ = b.repr x i := by
        rw [Finset.sum_eq_single i]
        · simp [hp, Module.Basis.repr_self]
        · intro j hj hji
          simp [hp, Module.Basis.repr_self, hji]
        · simp
  let g (f : L →ₗ[K] V) : L ⊗[K] V := ∑ i, b i ⊗ₜ[K] f (d i)
  have hl : Function.LeftInverse g (tensorToHom (K := K) (L := L) (V := V)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp [g]
    | tmul x y =>
      simp only [g, tensorToHom_tmul, hb, ← TensorProduct.smul_tmul,
        ← TensorProduct.sum_tmul, b.sum_repr]
    | add s t hs ht =>
      simpa only [g, map_add, LinearMap.add_apply, TensorProduct.tmul_add,
        Finset.sum_add_distrib] using congrArg₂ (· + ·) hs ht
  have hr : Function.RightInverse g (tensorToHom (K := K) (L := L) (V := V)) := by
    intro f
    ext z
    simpa only [g, map_sum, LinearMap.sum_apply, tensorToHom_tmul, hp, map_smul]
      using congrArg f (d.sum_repr z)
  exact ⟨hl.injective, hr.surjective⟩

lemma line_fixed [LieAlgebra.IsSimple K L] {M : Type w}
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (h : Module.finrank K M = 1) (x : L) (m : M) : ⁅x, m⁆ = 0 := by
  obtain ⟨b⟩ := (finrank_eq_one_iff (K := K) (V := M) (PUnit : Type)).mp h
  have hspan (n : M) : ∃ c : K, c • b PUnit.unit = n := by
    exact ⟨b.repr n PUnit.unit, by simpa using b.sum_repr n⟩
  let I : LieIdeal K L :=
    { toSubmodule :=
        { carrier := {a | ∀ n : M, ⁅a, n⁆ = 0}
          zero_mem' := by simp
          add_mem' := by
            intro a c ha hc n
            rw [add_lie, ha n, hc n, add_zero]
          smul_mem' := by
            intro r a ha n
            rw [smul_lie, ha n, smul_zero] }
      lie_mem := by
        intro a c hc n
        rw [lie_lie, hc n, lie_zero, hc _, sub_zero] }
  have hbr (a c : L) : ⁅a, c⁆ ∈ I := by
    change ∀ n : M, ⁅⁅a, c⁆, n⁆ = 0
    intro n
    obtain ⟨r, hr⟩ := hspan n
    obtain ⟨s, hs⟩ := hspan (⁅a, b PUnit.unit⁆)
    obtain ⟨t, ht⟩ := hspan (⁅c, b PUnit.unit⁆)
    rw [lie_lie, sub_eq_zero]
    simp only [← hr, lie_smul, ← hs, ← ht, smul_smul]
    congr 1
    ring
  have htop : I = ⊤ := by
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top I with hb | ht
    · exfalso
      apply LieAlgebra.IsSimple.non_abelian K (L := L)
      constructor
      intro a c
      have hh := hbr a c
      rw [hb] at hh
      exact (LieSubmodule.mem_bot _).mp hh
    · exact ht
  have hx : x ∈ I := by rw [htop]; exact LieSubmodule.mem_top x
  exact hx m

lemma equiv_of_nonzero [LieRingModule L V] [LieModule K L V]
    [LieModule.IsIrreducible K L L] [LieModule.IsIrreducible K L V]
    (f : L →ₗ⁅K,L⁆ V) (hf : ∃ z, f z ≠ 0) : Nonempty (L ≃ₗ⁅K,L⁆ V) := by
  obtain ⟨z, hz⟩ := hf
  have hk : f.ker = ⊥ := by
    rcases eq_bot_or_eq_top f.ker with hb | ht
    · exact hb
    · exfalso
      apply hz
      apply LieModuleHom.mem_ker.mp
      rw [ht]
      exact LieSubmodule.mem_top z
  have hr : f.range = ⊤ := by
    rcases eq_bot_or_eq_top f.range with hb | ht
    · exfalso
      apply hz
      apply (LieSubmodule.mem_bot (R := K) (L := L) (f z)).mp
      rw [← hb]
      exact (LieModuleHom.mem_range f _).mpr ⟨z, rfl⟩
    · exact ht
  let e := LinearEquiv.ofBijective f.toLinearMap
    ⟨(LieModuleHom.ker_eq_bot f).mp hk, (LieModuleHom.range_eq_top f).mp hr⟩
  exact ⟨{
    toLieModuleHom := f
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
  }⟩

end OMA187495

open OMA187495

theorem OMA.solution : type_of% @OMA.S_mo_187495.main := by
  classical
  intro K _ _ _ L _ _ _ _ V _ _ _ _ _
  have hΦ := tensorToHom_bijective (K := K) (L := L) (V := V)
  constructor
  · rintro ⟨N, hN⟩
    obtain ⟨b⟩ := (finrank_eq_one_iff (K := K) (V := N) (PUnit : Type)).mp hN
    let n : N := b PUnit.unit
    let t : L ⊗[K] V := n
    have ht : t ≠ 0 := by
      intro he
      exact b.ne_zero PUnit.unit (Subtype.ext he)
    have hfixed (a : L) : ⁅a, t⁆ = 0 :=
      congrArg Subtype.val (line_fixed hN a n)
    let f : L →ₗ⁅K,L⁆ V :=
      { toLinearMap := tensorToHom t
        map_lie' := by
          intro a z
          have h := tensorToHom_lie a t z
          rw [hfixed a, map_zero, LinearMap.zero_apply] at h
          exact (sub_eq_zero.mp h.symm).symm }
    have hf : ∃ z, f z ≠ 0 := by
      by_contra! h
      apply ht
      apply hΦ.1
      ext z
      exact h z
    obtain ⟨e⟩ := equiv_of_nonzero f hf
    exact ⟨e.symm⟩
  · rintro ⟨e⟩
    obtain ⟨t, ht⟩ := hΦ.2 e.symm.toLieModuleHom.toLinearMap
    have hfixed (a : L) : ⁅a, t⁆ = 0 := by
      apply hΦ.1
      ext z
      rw [tensorToHom_lie, ht]
      change ⁅a, e.symm z⁆ - e.symm ⁅a, z⁆ = 0
      apply sub_eq_zero.mpr
      exact (LieModuleHom.map_lie e.symm.toLieModuleHom a z).symm
    have ht0 : t ≠ 0 := by
      have : Nontrivial L := LieAlgebra.IsSimple.nontrivial K L
      obtain ⟨z, hz⟩ := exists_ne (0 : L)
      intro he
      rw [he, map_zero] at ht
      apply hz
      apply e.symm.injective
      simpa using (DFunLike.congr_fun ht z).symm
    refine ⟨{ toSubmodule := K ∙ t, lie_mem := ?_ }, ?_⟩
    · intro a y hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [lie_smul, hfixed, smul_zero]
      exact Submodule.zero_mem _
    · exact finrank_span_singleton ht0
