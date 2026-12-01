import OMAStatements.S_mo_252331

open scoped TensorProduct
open Module

namespace OMA.Mo252331

open OMA.S_mo_252331

private abbrev Triple (A : Type*) := A × A × A

private def tuple (A : Type*) : Triple A ≃ (Fin 3 → A) where
  toFun x := ![x.1, x.2.1, x.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv := by
    rintro ⟨a, b, c⟩
    rfl
  right_inv v := by
    funext i
    fin_cases i <;> rfl

section Tensor

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private noncomputable def youngMap : (⨂[K]^3 V) →ₗ[K] (⨂[K]^3 V) :=
  let s := (PiTensorProduct.reindex K (fun _ : Fin 3 ↦ V) (Equiv.swap 0 1)).toLinearMap
  let t := (PiTensorProduct.reindex K (fun _ : Fin 3 ↦ V) (Equiv.swap 0 2)).toLinearMap
  LinearMap.id + s - t - t.comp s

private theorem youngMap_tprod (a b c : V) :
    youngMap (PiTensorProduct.tprod K ![a, b, c]) = youngTensor K a b c := by
  have swap01 (x y z : V) : (fun i : Fin 3 ↦ ![x, y, z] (Equiv.swap 0 1 i)) = ![y, x, z] := by
    funext i
    fin_cases i <;> rfl
  have swap02 (x y z : V) : (fun i : Fin 3 ↦ ![x, y, z] (Equiv.swap 0 2 i)) = ![z, y, x] := by
    funext i
    fin_cases i <;> rfl
  simp only [youngMap, youngTensor, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.reindex_tprod, Equiv.symm_swap, swap01, swap02]

private theorem youngSpace_eq_range : youngSpace K V = LinearMap.range (youngMap (K := K) (V := V)) := by
  rw [youngSpace, LinearMap.range_eq_map, ← PiTensorProduct.span_tprod_eq_top, Submodule.map_span,
    ← Set.range_comp]
  congr 1
  ext w
  constructor
  · rintro ⟨a, b, c, rfl⟩
    exact ⟨![a, b, c], youngMap_tprod a b c⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨⟨a, b, c⟩, rfl⟩ := (tuple V).surjective v
    exact ⟨a, b, c, youngMap_tprod a b c⟩

private theorem young_symm (a b c : V) : youngTensor K a b c = youngTensor K b a c := by
  unfold youngTensor
  abel

private theorem young_cyclic (a b c : V) :
    youngTensor K a b c = -(youngTensor K b c a + youngTensor K c a b) := by
  unfold youngTensor
  abel

private theorem young_diag (a : V) : youngTensor K a a a = 0 := by
  unfold youngTensor
  abel

private noncomputable def tensorBasis {I : Type*} (e : Basis I K V) :
    Basis (Triple I) K (⨂[K]^3 V) :=
  (Basis.piTensorProduct (fun _ : Fin 3 ↦ e)).reindex (tuple I).symm

private theorem tensorBasis_apply {I : Type*} (e : Basis I K V) (a b c : I) :
    tensorBasis e (a, b, c) = PiTensorProduct.tprod K ![e a, e b, e c] := by
  rw [tensorBasis, Basis.reindex_apply, Equiv.symm_symm, Basis.piTensorProduct_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem youngSpace_span_basis {I : Type*} (e : Basis I K V) :
    youngSpace K V = Submodule.span K (Set.range fun x : Triple I ↦
      youngTensor K (e x.1) (e x.2.1) (e x.2.2)) := by
  rw [youngSpace_eq_range, LinearMap.range_eq_map, ← (tensorBasis e).span_eq,
    Submodule.map_span, ← Set.range_comp]
  congr 1
  apply congrArg Set.range
  funext x
  obtain ⟨a, b, c⟩ := x
  exact (congrArg youngMap (tensorBasis_apply e a b c)).trans (youngMap_tprod _ _ _)

end Tensor

/-- Put the singleton index first when two indices coincide, and the least index first
when all three are distinct. -/
private def IsPivot {n : ℕ} (x : Triple (Fin n)) : Prop :=
  (x.2.1 = x.2.2 ∧ x.1 ≠ x.2.1) ∨ (x.1 < x.2.1 ∧ x.1 < x.2.2 ∧ x.2.1 ≠ x.2.2)

private abbrev Pivots (n : ℕ) := {x : Triple (Fin n) // IsPivot x}

section Basis

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

private noncomputable def generator (e : Basis (Fin n) K V) (x : Pivots n) : ⨂[K]^3 V :=
  let (a, b, c) := x.val
  if b = c then youngTensor K (e b) (e a) (e b) else youngTensor K (e a) (e b) (e c)

private theorem generators_span (e : Basis (Fin n) K V) :
    youngSpace K V = Submodule.span K (Set.range (generator e)) := by
  classical
  apply le_antisymm
  · rw [youngSpace_span_basis e]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, b, c⟩, rfl⟩
    let S := Submodule.span K (Set.range (generator e))
    have repeated (x y : Fin n) (h : x ≠ y) : youngTensor K (e y) (e x) (e y) ∈ S := by
      let p : Pivots n := ⟨(x, y, y), Or.inl ⟨rfl, h⟩⟩
      have hp : generator e p ∈ S := Submodule.subset_span (Set.mem_range_self p)
      simpa [generator, p] using hp
    have distinct (x y z : Fin n) (hxy : x < y) (hxz : x < z) (hyz : y ≠ z) :
        youngTensor K (e x) (e y) (e z) ∈ S := by
      let p : Pivots n := ⟨(x, y, z), Or.inr ⟨hxy, hxz, hyz⟩⟩
      have hp : generator e p ∈ S := Submodule.subset_span (Set.mem_range_self p)
      simpa [generator, p, hyz] using hp
    change youngTensor K (e a) (e b) (e c) ∈ S
    by_cases hab : a = b
    · subst b
      by_cases hac : a = c
      · subst c
        rw [young_diag]
        exact S.zero_mem
      · rw [young_cyclic, young_symm (K := K) (e c) (e a) (e a)]
        exact S.neg_mem (S.add_mem (repeated c a (Ne.symm hac)) (repeated c a (Ne.symm hac)))
    by_cases hac : a = c
    · subst c
      exact repeated b a (Ne.symm hab)
    by_cases hbc : b = c
    · subst c
      rw [young_symm]
      exact repeated a b hab
    by_cases hmin : a < b ∧ a < c
    · exact distinct a b c hmin.1 hmin.2 hbc
    by_cases hmin' : b < a ∧ b < c
    · rw [young_symm]
      exact distinct b a c hmin'.1 hmin'.2 hac
    have hca : c < a := by omega
    have hcb : c < b := by omega
    rw [young_cyclic, young_symm (K := K) (e b) (e c) (e a)]
    exact S.neg_mem (S.add_mem (distinct c b a hcb hca (Ne.symm hab)) (distinct c a b hca hcb hab))
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨⟨a, b, c⟩, _⟩, rfl⟩
    simp only [generator]
    split <;> exact Submodule.subset_span ⟨_, _, _, rfl⟩

private theorem generator_coord (e : Basis (Fin n) K V) (p q : Pivots n) :
    ((tensorBasis e).coord q.val) (generator e p) = if p = q then 1 else 0 := by
  classical
  let E := tensorBasis e
  let coord := E.coord q.val
  have atPivot : coord (E p.val) = if p = q then 1 else 0 := by
    simp only [coord, Basis.coord_apply, Basis.repr_self_apply, Subtype.ext_iff]
  have offPivot (x : Triple (Fin n)) (hx : ¬ IsPivot x) : coord (E x) = 0 := by
    rw [Basis.coord_apply, Basis.repr_self_apply, if_neg]
    intro h
    exact hx (h.symm ▸ q.property)
  change coord (generator e p) = _
  obtain ⟨⟨a, b, c⟩, hp⟩ := p
  simp only [IsPivot] at hp
  rcases hp with ⟨rfl, hab⟩ | ⟨hab, hac, hbc⟩
  · have hg : generator e ⟨(a, b, b), Or.inl ⟨rfl, hab⟩⟩ = E (a, b, b) - E (b, b, a) := by
      simp [generator, youngTensor, E, tensorBasis_apply]
    rw [hg, map_sub, atPivot, offPivot (b, b, a), sub_zero]
    simp [IsPivot, Ne.symm hab]
  · have hg : generator e ⟨(a, b, c), Or.inr ⟨hab, hac, hbc⟩⟩ =
        E (a, b, c) + E (b, a, c) - E (c, b, a) - E (c, a, b) := by
      simp [generator, youngTensor, E, tensorBasis_apply, hbc]
    have h₁ : ¬ IsPivot (b, a, c) := by
      simp only [IsPivot]
      omega
    have h₂ : ¬ IsPivot (c, b, a) := by
      simp only [IsPivot]
      omega
    have h₃ : ¬ IsPivot (c, a, b) := by
      simp only [IsPivot]
      omega
    simp only [hg, map_sub, map_add, atPivot, offPivot _ h₁, offPivot _ h₂, offPivot _ h₃,
      add_zero, sub_zero]

private theorem generators_independent (e : Basis (Fin n) K V) :
    LinearIndependent K (generator e) := by
  classical
  let read : (⨂[K]^3 V) →ₗ[K] (Pivots n → K) :=
    LinearMap.pi fun q : Pivots n ↦ (tensorBasis e).coord q.val
  apply LinearIndependent.of_comp read
  convert (Pi.basisFun K (Pivots n)).linearIndependent using 1
  funext p q
  change ((tensorBasis e).coord q.val) (generator e p) = (Pi.basisFun K (Pivots n)) p q
  rw [generator_coord]
  simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]

end Basis

private instance {n : ℕ} : DecidablePred (@IsPivot n) := fun x ↦ by
  unfold IsPivot
  infer_instance

private def rotate {A : Type*} (x : Triple A) : Triple A := (x.2.1, x.2.2, x.1)

private def IsDiagonal {n : ℕ} (x : Triple (Fin n)) : Prop := x.1 = x.2.1 ∧ x.2.1 = x.2.2

private instance {n : ℕ} : DecidablePred (@IsDiagonal n) := fun x ↦ by
  unfold IsDiagonal
  infer_instance

private theorem rotation_has_pivot {n : ℕ} {x : Triple (Fin n)} (h : ¬ IsDiagonal x) :
    IsPivot x ∨ IsPivot (rotate x) ∨ IsPivot (rotate (rotate x)) := by
  obtain ⟨a, b, c⟩ := x
  simp only [IsPivot, IsDiagonal, rotate] at *
  omega

private theorem pivot_excludes_rotations {n : ℕ} {x : Triple (Fin n)} (h : IsPivot x) :
    ¬ IsPivot (rotate x) ∧ ¬ IsPivot (rotate (rotate x)) := by
  obtain ⟨a, b, c⟩ := x
  simp only [IsPivot, rotate] at *
  omega

private theorem pivot_excludes_diagonal {n : ℕ} {x : Triple (Fin n)} (h : IsPivot x) :
    ¬ IsDiagonal x ∧ ¬ IsDiagonal (rotate x) ∧ ¬ IsDiagonal (rotate (rotate x)) := by
  obtain ⟨a, b, c⟩ := x
  simp only [IsPivot, IsDiagonal, rotate] at *
  omega

private def classifyTriple {n : ℕ} (x : Triple (Fin n)) : Fin n ⊕ (Pivots n × Fin 3) :=
  if h : IsDiagonal x then .inl x.1
  else if h₀ : IsPivot x then .inr (⟨x, h₀⟩, 0)
  else if h₁ : IsPivot (rotate x) then .inr (⟨rotate x, h₁⟩, 1)
  else .inr (⟨rotate (rotate x), (rotation_has_pivot h).resolve_left h₀ |>.resolve_left h₁⟩, 2)

private def reconstructTriple {n : ℕ} : Fin n ⊕ (Pivots n × Fin 3) → Triple (Fin n)
  | .inl a => (a, a, a)
  | .inr (p, i) => ![p.val, rotate (rotate p.val), rotate p.val] i

/-- Each nonconstant ordered triple has a unique pivot among its cyclic rotations. -/
private def tripleEquiv (n : ℕ) : Fin n ⊕ (Pivots n × Fin 3) ≃ Triple (Fin n) where
  toFun := reconstructTriple
  invFun := classifyTriple
  left_inv := by
    rintro (a | ⟨⟨⟨a, b, c⟩, hp⟩, i⟩)
    · simp [classifyTriple, reconstructTriple, IsDiagonal]
    · obtain ⟨h₁, h₂⟩ := pivot_excludes_rotations hp
      obtain ⟨hd₀, hd₁, hd₂⟩ := pivot_excludes_diagonal hp
      simp only [rotate] at h₁ h₂ hd₁ hd₂
      fin_cases i <;> simp [classifyTriple, reconstructTriple, rotate, hp, h₁, h₂, hd₀, hd₁, hd₂]
  right_inv := by
    rintro ⟨a, b, c⟩
    by_cases hd : IsDiagonal (a, b, c)
    · change a = b ∧ b = c at hd
      obtain ⟨rfl, rfl⟩ := hd
      simp [classifyTriple, reconstructTriple, IsDiagonal]
    · by_cases hp : IsPivot (a, b, c)
      · simp [classifyTriple, reconstructTriple, hd, hp]
      · by_cases hr : IsPivot (rotate (a, b, c))
        · rw [classifyTriple, dif_neg hd, dif_neg hp, dif_pos hr]
          rfl
        · rw [classifyTriple, dif_neg hd, dif_neg hp, dif_neg hr]
          rfl

private theorem card_pivots (n : ℕ) : n + Fintype.card (Pivots n) * 3 = n * (n * n) := by
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_congr (tripleEquiv n)

end OMA.Mo252331

open OMA.Mo252331 in
theorem OMA.solution : type_of% @OMA.S_mo_252331.main := by
  intro K _ V _ _ _
  let n := Module.finrank K V
  let e : Basis (Fin n) K V := Module.finBasis K V
  rw [generators_span e, finrank_span_eq_card (generators_independent e)]
  change (Fintype.card (Pivots n) : ℚ) = ((n : ℚ) + 1) * n * ((n : ℚ) - 1) / 3
  have h : (n : ℚ) + (Fintype.card (Pivots n) : ℚ) * 3 = n * (n * n) := by
    exact_mod_cast card_pivots n
  apply (eq_div_iff (by norm_num : (3 : ℚ) ≠ 0)).2
  linear_combination h
