import OMAStatements.S_mo_322251
open OMA.S_mo_322251
open Matrix

lemma oma322251_bilin_symm {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hA : A.IsSymm) (x y : Fin n → K) :
    A.toBilin' x y = A.toBilin' y x := by
  simp only [Matrix.toBilin'_apply']
  rw [Matrix.dotProduct_mulVec x A y, ← hA.eq, Matrix.vecMul_transpose,
    hA.eq, dotProduct_comm]

lemma oma322251_adjoin {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hA : A.IsSymm)
    (U : Submodule K (Fin n → K)) (hU : Isotropic A U)
    (v : Fin n → K) (hv : CanAdjoin A U v) :
    Isotropic A (U ⊔ Submodule.span K {v}) ∧ U < U ⊔ Submodule.span K {v} := by
  rcases hv with ⟨hv, hvv, hUv⟩
  have hvU (x : Fin n → K) (hx : x ∈ U) : A.toBilin' v x = 0 :=
    (oma322251_bilin_symm A hA v x).trans (hUv x hx)
  constructor
  · intro x hx y hy
    rcases Submodule.mem_sup.mp hx with ⟨x₀, hx₀, x₁, hx₁, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨y₀, hy₀, y₁, hy₁, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    simp [hU x₀ hx₀ y₀ hy₀, hUv x₀ hx₀, hvU y₀ hy₀, hvv]
  · apply lt_of_le_of_ne le_sup_left
    intro heq
    apply hv
    rw [heq]
    have hspan : v ∈ Submodule.span K {v} :=
      Submodule.subset_span (Set.mem_singleton v)
    exact (show Submodule.span K {v} ≤ U ⊔ Submodule.span K {v} from le_sup_right) hspan

lemma oma322251_maximal {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (U W : Submodule K (Fin n → K))
    (hmax : ¬ ∃ v, CanAdjoin A U v) (hW : Isotropic A W) :
    Module.finrank K W ≤ Module.finrank K U := by
  classical
  let I := U ⊓ W
  let P := I.comap U.subtype
  let Q := I.comap W.subtype
  obtain ⟨S, hPS⟩ := P.exists_isCompl
  let f : W →ₗ[K] Module.Dual K S :=
    (((A.toBilin'.domRestrict U).domRestrict S).flip).domRestrict W
  have hker : f.ker ≤ Q := by
    intro w hw
    have hwzero : f w = 0 := LinearMap.mem_ker.mp hw
    have hwU : (w : Fin n → K) ∈ U := by
      by_contra hn
      apply hmax
      refine ⟨(w : Fin n → K), hn, hW w w.property w w.property, ?_⟩
      intro x hx
      have hx' : (⟨x, hx⟩ : U) ∈ P ⊔ S := by
        rw [hPS.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨p, hp, s, hs, hps⟩ := Submodule.mem_sup.mp hx'
      have hpW : (p : Fin n → K) ∈ W := (show (p : Fin n → K) ∈ I from hp).2
      have hs0 : A.toBilin' (s : Fin n → K) w = 0 := by
        have h := LinearMap.congr_fun hwzero (⟨s, hs⟩ : S)
        exact h
      have hpx : (p : Fin n → K) + (s : Fin n → K) = x :=
        congrArg (fun u : U => (u : Fin n → K)) hps
      rw [← hpx, map_add, LinearMap.add_apply, hW p hpW w w.property, hs0, add_zero]
    exact ⟨hwU, w.property⟩
  have hP : Module.finrank K P = Module.finrank K I :=
    (Submodule.comapSubtypeEquivOfLe (show I ≤ U from inf_le_left)).finrank_eq
  have hQ : Module.finrank K Q = Module.finrank K I :=
    (Submodule.comapSubtypeEquivOfLe (show I ≤ W from inf_le_right)).finrank_eq
  have hrange : Module.finrank K f.range ≤ Module.finrank K S := by
    rw [← Subspace.dual_finrank_eq (K := K) (V := S)]
    exact Submodule.finrank_le f.range
  have hk := Submodule.finrank_mono hker
  have hw := LinearMap.finrank_range_add_finrank_ker f
  have hu := Submodule.finrank_add_eq_of_isCompl hPS
  omega

lemma oma322251_rank {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    A.rank = n - Nat.log (Fintype.card K)
      ((Finset.univ.filter (fun v => A *ᵥ v = 0)).card) := by
  let s := Finset.univ.filter (fun v => A *ᵥ v = 0)
  let f := A.mulVecLin
  let _ : Fintype f.ker := Fintype.ofFinite _
  let e : ↥s ≃ ↥f.ker :=
    { toFun := fun v => ⟨v.val, by
        have hv := (Finset.mem_filter.mp v.property).2
        exact LinearMap.mem_ker.mpr hv⟩
      invFun := fun v => ⟨v.val, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, LinearMap.mem_ker.mp v.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc : s.card = Fintype.card K ^ Module.finrank K f.ker := by
    rw [← Fintype.card_coe s, Fintype.card_congr e, Module.card_eq_pow_finrank (K := K)]
  have hd := LinearMap.finrank_range_add_finrank_ker f
  rw [Module.finrank_pi, Fintype.card_fin] at hd
  change Module.finrank K f.range = n - Nat.log (Fintype.card K) s.card
  rw [hc, Nat.log_pow Fintype.one_lt_card]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_322251.main := by
  intro K _ _ _ n A hA
  exact ⟨oma322251_adjoin A hA,
    fun U _ hmax W hW => oma322251_maximal A U W hmax hW,
    oma322251_rank A⟩
