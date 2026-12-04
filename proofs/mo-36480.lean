import OMAStatements.S_mo_36480
open OMA.S_mo_36480

lemma jetSpan_lt_iff {n d : ℕ} (S : Set (Fin n → K)) (f : Fin n → K) :
    jetRank d S < jetRank d (insert f S) ↔
      jet d f ∉ Submodule.span K (jet d '' S) := by
  let U := Submodule.span K (jet d '' S)
  let W := Submodule.span K (jet d '' insert f S)
  have hUW : U ≤ W := Submodule.span_mono (Set.image_mono (Set.subset_insert f S))
  have hfW : jet d f ∈ W :=
    Submodule.subset_span ⟨f, Set.mem_insert f S, rfl⟩
  change Module.finrank K U < Module.finrank K W ↔ jet d f ∉ U
  constructor
  · intro h hfU
    have hWU : W ≤ U := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g, hg, rfl⟩
      rcases Set.mem_insert_iff.mp hg with rfl | hg
      · exact hfU
      · exact Submodule.subset_span ⟨g, hg, rfl⟩
    exact (ne_of_lt h) (congrArg (fun T : Submodule K (J n d) =>
      Module.finrank K T) (le_antisymm hUW hWU))
  · intro h
    apply Submodule.finrank_lt_finrank_of_lt
    exact lt_of_le_of_ne hUW (fun he => h (he ▸ hfW))

noncomputable def jetRow {P : Type*} [Fintype P] (a : P → K) : (P → K) →ₗ[K] K where
  toFun x := ∑ p, a p * x p
  map_add' x y := by
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp [Finset.mul_sum, mul_left_comm]

theorem OMA.solution : type_of% @OMA.S_mo_36480.main := by
  intro n V
  constructor
  · rintro ⟨m, d, a, ha⟩
    refine ⟨d, fun f hf => (jetSpan_lt_iff (↑V : Set (Fin n → K)) f).mpr ?_⟩
    intro h
    apply hf
    apply (ha f).mpr
    intro i
    have hle : Submodule.span K (jet d '' (↑V : Set (Fin n → K))) ≤
        (jetRow (a i)).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g, hg, rfl⟩
      exact (ha g).mp hg i
    exact hle h
  · rintro ⟨d, hd⟩
    classical
    let W := Submodule.span K (jet d '' (↑V : Set (Fin n → K)))
    let m := Module.finrank K (J n d ⧸ W)
    let b := Module.finBasis K (J n d ⧸ W)
    let L : J n d →ₗ[K] (Fin m → K) := b.equivFun.toLinearMap.comp W.mkQ
    have hmem (x : J n d) : L x = 0 ↔ x ∈ W := by
      change b.equivFun (W.mkQ x) = 0 ↔ x ∈ W
      rw [← map_zero b.equivFun, b.equivFun.injective.eq_iff]
      exact Submodule.Quotient.mk_eq_zero W
    have hsum (x : J n d) : ∑ p : Fin n × Fin d, x p • Pi.single p (1 : K) = x := by
      ext q
      simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
    have hcoord (x : J n d) (i : Fin m) :
        (∑ p, L (Pi.single p (1 : K)) i * x p) = L x i := by
      conv_rhs => rw [← hsum x]
      simp [map_sum, map_smul, Finset.sum_apply, smul_eq_mul, mul_comm]
    refine ⟨m, d, fun i p => L (Pi.single p (1 : K)) i, fun f => ?_⟩
    simp only [hcoord]
    have hz : (∀ i, L (jet d f) i = 0) ↔ L (jet d f) = 0 :=
      ⟨fun h => funext h, fun h i => congrFun h i⟩
    rw [hz, hmem]
    constructor
    · intro hf
      exact Submodule.subset_span ⟨f, hf, rfl⟩
    · intro hf
      by_contra hn
      exact (jetSpan_lt_iff (↑V : Set (Fin n → K)) f).mp (hd f hn) hf
