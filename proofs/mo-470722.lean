import OMAStatements.S_mo_470722
import Mathlib

namespace OMA.P_mo_470722

open Set Cardinal

variable {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Hahn-Banach separation of a point from the closure of a subspace. -/
lemma sep (F : Submodule 𝕜 X) (x : X) (hx : x ∉ F.topologicalClosure) :
    ∃ f : StrongDual 𝕜 X, f x ≠ 0 ∧ ∀ y ∈ F, f y = 0 := by
  set G := F.topologicalClosure
  have : IsClosed (G : Set X) := F.isClosed_topologicalClosure
  have hq : (Submodule.Quotient.mk x : X ⧸ G) ≠ 0 := by
    rwa [Ne, Submodule.Quotient.mk_eq_zero]
  obtain ⟨g, -, hg⟩ := exists_dual_vector 𝕜 (Submodule.Quotient.mk x : X ⧸ G)
    (norm_ne_zero_iff.mpr hq)
  refine ⟨g.comp G.mkQL, ?_, ?_⟩
  · simp only [ContinuousLinearMap.comp_apply]
    change g (Submodule.Quotient.mk x) ≠ 0
    rw [hg]
    exact_mod_cast norm_ne_zero_iff.mpr hq
  · intro y hy
    simp only [ContinuousLinearMap.comp_apply]
    have : (Submodule.Quotient.mk y : X ⧸ G) = 0 :=
      (Submodule.Quotient.mk_eq_zero G).mpr (F.le_topologicalClosure hy)
    change g (Submodule.Quotient.mk y) = 0
    rw [this, map_zero]

/-- A set of fewer than dens X points does not span a dense subspace. -/
lemma key (T : Set X) (hT : #T < OMA.S_mo_470722.dens X) (hinf : ¬ FiniteDimensional 𝕜 X) :
    ∃ x, x ∉ (Submodule.span 𝕜 T).topologicalClosure := by
  by_contra! h
  rcases T.finite_or_infinite with hf | hi
  · have : FiniteDimensional 𝕜 (Submodule.span 𝕜 T) := FiniteDimensional.span_of_finite 𝕜 hf
    have hc := Submodule.closed_of_finiteDimensional (Submodule.span 𝕜 T)
    have htop : Submodule.span 𝕜 T = ⊤ := by
      ext x
      simp only [Submodule.mem_top, iff_true]
      have := h x
      rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe, hc.closure_eq] at this
    exact hinf ⟨htop ▸ Submodule.fg_span hf⟩
  · have : Infinite T := hi.to_subtype
    obtain ⟨C, hCc, hCd⟩ := TopologicalSpace.exists_countable_dense 𝕜
    have : Countable C := hCc.to_subtype
    let φ : List (C × T) → X := fun l => (l.map fun p => ((p.1 : 𝕜) • (p.2 : X))).sum
    have hD : Dense (range φ) := by
      intro x
      have hspan : (Submodule.span 𝕜 T : Set X) ⊆ closure (range φ) := by
        intro m hm
        obtain ⟨n, f, g, rfl⟩ := Submodule.mem_span_set'.mp hm
        let ψ : (Fin n → 𝕜) → X := fun c => ∑ i, c i • (g i : X)
        have hψ : Continuous ψ := by
          fun_prop
        have hf : f ∈ closure (Set.univ.pi fun _ : Fin n => C) :=
          (dense_pi Set.univ fun _ _ => hCd) f
        refine map_mem_closure (f := ψ) hψ hf ?_
        intro c hc
        refine ⟨List.ofFn fun i => ((⟨c i, hc i (Set.mem_univ i)⟩ : C), g i), ?_⟩
        simp [φ, ψ, List.sum_ofFn]
      have hx := h x
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx
      exact closure_minimal hspan isClosed_closure hx
    have h1 : OMA.S_mo_470722.dens X ≤ #(range φ) := csInf_le' ⟨range φ, hD, rfl⟩
    have h2 : #(range φ) ≤ #T := by
      refine mk_range_le.trans ?_
      refine (mk_list_le_max _).trans ?_
      have hT0 : ℵ₀ ≤ #T := infinite_iff.mp inferInstance
      have hC : #C ≤ ℵ₀ := mk_le_aleph0
      refine max_le hT0 ?_
      rw [mk_prod, lift_id, lift_id]
      calc #C * #T ≤ ℵ₀ * #T := by gcongr
        _ = #T := aleph0_mul_eq hT0
    exact absurd (h1.trans h2) (not_le.mpr hT)

end OMA.P_mo_470722

open OMA.P_mo_470722 Set Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_470722.main := by
  intro 𝕜 _ X _ _ _ hinf
  let ι := (OMA.S_mo_470722.dens X).ord.ToType
  have hex : ∀ i : ι, ∀ g : Iio i → X,
      ∃ x, x ∉ (Submodule.span 𝕜 (range g)).topologicalClosure := fun i g =>
    key (range g) (lt_of_le_of_lt mk_range_le (mk_Iio_toType_ord_lt i)) hinf
  let x : ι → X := wellFounded_lt.fix fun i rec => Classical.choose (hex i fun j => rec j.1 j.2)
  have hx : ∀ i : ι, x i ∉ (Submodule.span 𝕜 (range fun j : Iio i => x j)).topologicalClosure := by
    intro i
    have e : x i = Classical.choose (hex i fun j => x j.1) := wellFounded_lt.fix_eq _ i
    rw [e]
    exact Classical.choose_spec (hex i fun j => x j.1)
  let A : ι → Submodule 𝕜 (WeakDual 𝕜 X) := fun i =>
    { carrier := {f | ∀ j < i, f (x j) = 0}
      add_mem' := by
        intro f g hf hg j hj
        change f (x j) + g (x j) = 0
        rw [hf j hj, hg j hj, add_zero]
      zero_mem' := by
        intro j _
        rfl
      smul_mem' := by
        intro c f hf j hj
        change c • f (x j) = 0
        rw [hf j hj, smul_zero] }
  have hanti : ∀ i i' : ι, i ≤ i' → A i' ≤ A i := by
    intro i i' hii f hf j hj
    exact hf j (lt_of_lt_of_le hj hii)
  have hstrict : ∀ i i' : ι, i < i' → A i ≠ A i' := by
    intro i i' hii he
    obtain ⟨f, hf1, hf2⟩ := sep _ (x i) (hx i)
    have hmem : (StrongDual.toWeakDual f) ∈ A i := by
      intro j hj
      exact hf2 _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    rw [he] at hmem
    exact hf1 (hmem i hii)
  have hinj : Function.Injective A := by
    intro i i' he
    rcases lt_trichotomy i i' with h | h | h
    · exact absurd he (hstrict i i' h)
    · exact h
    · exact absurd he.symm (hstrict i' i h)
  refine ⟨range A, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨i', rfl⟩ _
    rcases le_total i i' with h | h
    · exact Or.inr (hanti i i' h)
    · exact Or.inl (hanti i' i h)
  · rintro _ ⟨i, rfl⟩
    have e : ((A i : Submodule 𝕜 (WeakDual 𝕜 X)) : Set (WeakDual 𝕜 X)) =
        ⋂ j ∈ Iio i, (fun f : WeakDual 𝕜 X => f (x j)) ⁻¹' {0} := by
      ext f
      simp only [mem_iInter, mem_preimage, mem_singleton_iff, mem_Iio]
      rfl
    rw [e]
    exact isClosed_biInter fun j _ => isClosed_eq (WeakDual.eval_continuous _) continuous_const
  · rw [mk_range_eq A hinj]
    exact mk_ord_toType _
