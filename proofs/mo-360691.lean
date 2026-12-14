import OMAStatements.S_mo_360691
import Mathlib

open OMA.S_mo_360691
namespace ScissorProof

variable {X : Type*} [TopologicalSpace X]

lemma splitClass : IsScissorAdditive (scissorClass (X := X)) := by
  intro A C hC
  rw [← sub_eq_zero, ← sub_sub]
  unfold scissorClass
  rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub]
  exact (QuotientAddGroup.eq_zero_iff _).2
    (AddSubgroup.subset_closure ⟨A, C, hC, rfl⟩)

lemma universal {M : Type*} [AddCommGroup M] (μ : LocallyClosed X → M) :
    IsScissorAdditive μ ↔ ∃! φ : GrothendieckScissorGroup X →+ M,
      ∀ A, φ (scissorClass A) = μ A := by
  constructor
  · intro h
    have hk : scissorRel X ≤ (FreeAbelianGroup.lift μ).ker := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨A, C, hC, rfl⟩
      apply AddMonoidHom.mem_ker.mpr
      rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of]
      rw [h A C hC]
      abel
    refine ⟨QuotientAddGroup.lift _ _ hk, fun A => FreeAbelianGroup.lift_apply_of μ A, ?_⟩
    intro ψ hψ
    apply QuotientAddGroup.addMonoidHom_ext (scissorRel X)
    apply FreeAbelianGroup.lift.symm.injective
    funext A
    exact (hψ A).trans (FreeAbelianGroup.lift_apply_of μ A).symm
  · rintro ⟨φ, hφ, _⟩ A C hC
    rw [← hφ, ← hφ, ← hφ, splitClass A C hC, map_add]

lemma emptyClass :
    scissorClass (⟨∅, isClosed_empty.isLocallyClosed⟩ : LocallyClosed X) = 0 := by
  have h := splitClass (⟨∅, isClosed_empty.isLocallyClosed⟩ : LocallyClosed X)
    ∅ isClosed_empty
  simpa using h.symm

lemma telescope {G : Type*} [AddCommGroup G] {n : ℕ} (f : Fin (n+1) → G)
    (h : f 0 = 0) : f (Fin.last n) = ∑ i : Fin n, (f i.succ - f i.castSucc) := by
  have e := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  rw [h, zero_add] at e
  rw [Finset.sum_sub_distrib, e]
  abel

end ScissorProof

open ScissorProof

theorem OMA.solution : type_of% @OMA.S_mo_360691.main := by
  refine ⟨fun _ _ _ _ μ => universal μ, ?_, ?_, ?_, ?_⟩
  · intro X t
    refine ⟨emptyClass, ?_, ?_⟩
    · intro A B ha hb
      have e := splitClass ⟨A ∪ B, (ha.union hb).isLocallyClosed⟩ B hb
      have d : (A ∪ B) \ B = A \ B := by grind
      have i : (A ∪ B) ∩ B = B := by grind
      simp only [d, i] at e
      rw [e, splitClass ⟨A, ha.isLocallyClosed⟩ B hb]
      abel
    · intro n Z hz h0 h
      let f := fun i => scissorClass (⟨Z i, (hz i).isLocallyClosed⟩ : LocallyClosed X)
      have hf : f 0 = 0 := by
        change Z 0 = ∅ at h0
        simpa [f, h0] using (emptyClass (X := X))
      refine (telescope f hf).trans (Finset.sum_congr rfl ?_)
      intro i _
      have e := splitClass ⟨Z i.succ, (hz _).isLocallyClosed⟩ _ (hz i.castSucc)
      simp only [Set.inter_eq_self_of_subset_right (h i)] at e
      exact sub_eq_of_eq_add e
  · intro X t fin
    apply (universal (fun A : LocallyClosed X => (Nat.card A.1 : ℤ))).mp
    intro A C hc
    have e := Set.ncard_sdiff_add_ncard_of_subset (Set.inter_subset_left (s := A.1) (t := C))
    rw [Set.inter_comm, Set.sdiff_inter_self_eq_sdiff, Set.inter_comm C] at e
    simp only [Nat.card_coe_set_eq]
    exact_mod_cast e.symm
  · intro X Y tx ty fx fy A B
    refine ⟨(A.2.preimage continuous_fst).inter (B.2.preimage continuous_snd), ?_⟩
    simp [Set.ncard_prod]
  · intro K k n
    cases n with
    | zero =>
      intros
      simp [eulerChar]
    | succ n =>
      intro U X Z au mu fu ax mx fx az mz fz α β δ hi hs hab hbd hda
      let r := fun i => (Module.finrank K (LinearMap.ker (α i)) : ℤ)
      let s := fun i => (Module.finrank K (Z i) : ℤ) - Module.finrank K (LinearMap.range (β i))
      have hr : r 0 = 0 := by
        have h : Function.Injective (α 0) := hi (Nat.succ_pos n)
        simp [r, LinearMap.ker_eq_bot.mpr h]
      have hs' : s (Fin.last n) = 0 := by
        have h : Function.Surjective (β (Fin.last n)) := hs (Nat.succ_pos n)
        unfold s
        rw [LinearMap.range_eq_top.mpr h, finrank_top, sub_self]
      have step (i : Fin n) : r i.succ = s i.castSucc := by
        have h : i.castSucc.val + 1 < n+1 := i.succ.isLt
        have e := (δ i.castSucc h).finrank_range_add_finrank_ker
        rw [(hbd _ h).linearMap_ker_eq, ← (hda _ h).linearMap_ker_eq] at e
        unfold r s
        apply eq_sub_of_add_eq
        exact_mod_cast e
      have cancel :
          (∑ i : Fin (n+1), (-1 : ℤ) ^ i.val * r i) +
          (∑ i : Fin (n+1), (-1 : ℤ) ^ i.val * s i) = 0 := by
        rw [Fin.sum_univ_succ,
          Fin.sum_univ_castSucc (fun i : Fin (n+1) => (-1 : ℤ) ^ i.val * s i)]
        simp only [hr, hs', mul_zero, zero_add, add_zero, ← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro i _
        rw [step, Fin.val_succ, Fin.val_castSucc, pow_succ]
        ring
      have term (i : Fin (n+1)) :
          (Module.finrank K (U i) : ℤ) + Module.finrank K (Z i) - Module.finrank K (X i)
            = r i + s i := by
        have a := (α i).finrank_range_add_finrank_ker
        have b := (β i).finrank_range_add_finrank_ker
        rw [(hab i).linearMap_ker_eq] at b
        unfold r s
        omega
      symm
      apply sub_eq_zero.mp
      unfold eulerChar
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      simp_rw [← mul_add, ← mul_sub, term, mul_add]
      rw [Finset.sum_add_distrib]
      exact cancel
