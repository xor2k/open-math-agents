import OMAStatements.S_mo_447117

open OMA.S_mo_447117

namespace OMA.Mo447117

universe u

private abbrev K := ULift.{u} (ZMod 2)
private abbrev A := AlgebraicClosure K.{u}
private abbrev V := Space K.{u} 3

private def initial (i : Fin 4) : Finset (Fin 3) :=
  Finset.univ.filter (fun p => p.val < i.val)

private lemma mem_initial {i : Fin 4} {p : Fin 3} :
    p ∈ initial i ↔ p.val < i.val := by
  simp [initial]

private lemma card_initial (i : Fin 4) : (initial i).card = i.val := by
  fin_cases i <;> decide

private noncomputable def coordinateFlag : FullFlag K.{u} 3 where
  space i := Pi.spanSubset A.{u} (initial i : Set (Fin 3))
  increasing := by
    intro i j hij
    apply Submodule.span_mono
    apply Set.image_mono
    intro p hp
    exact mem_initial.mpr (lt_of_lt_of_le (mem_initial.mp hp) hij)
  dimension i := by
    rw [Pi.dim_spanSubset, Set.ncard_coe_finset, card_initial]

private lemma diagonal_position :
    InRelativePosition coordinateFlag.{u} coordinateFlag 1 := by
  intro i j
  change Module.finrank A.{u} ↥(coordinateFlag.space i ⊓ coordinateFlag.space j) =
    (Finset.univ.filter (fun p : Fin 3 => p.val < j.val ∧ p.val < i.val)).card
  rcases le_total i j with hij | hji
  · rw [inf_eq_left.mpr (coordinateFlag.increasing hij), coordinateFlag.dimension]
    refine (card_initial i).symm.trans ?_
    congr 1
    ext p
    simp only [mem_initial, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨lt_of_lt_of_le h hij, h⟩, And.right⟩
  · rw [inf_eq_right.mpr (coordinateFlag.increasing hji), coordinateFlag.dimension]
    refine (card_initial j).symm.trans ?_
    congr 1
    ext p
    simp only [mem_initial, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h, lt_of_lt_of_le h hji⟩, And.left⟩

private noncomputable def N : Module.End A.{u} V.{u} :=
  (LinearMap.single A.{u} (fun _ : Fin 3 => A.{u}) 0).comp (LinearMap.proj 1)

private lemma N_apply (x : V.{u}) : N x = Pi.single (0 : Fin 3) (x 1) := rfl

private lemma N_sq : N.{u} ^ 2 = 0 := by
  apply LinearMap.ext
  intro x
  rw [pow_two, Module.End.mul_apply, N_apply, N_apply]
  simp

private noncomputable def transvection : V.{u} ≃ₗ[A.{u}] V.{u} :=
  LinearEquiv.ofLinearMap (1 + N) (1 - N)
    (by
      change (1 + N) * (1 - N) = 1
      rw [add_mul, one_mul, mul_sub, mul_one, ← pow_two, N_sq, sub_zero, sub_add_cancel])
    (by
      change (1 - N) * (1 + N) = 1
      rw [sub_mul, one_mul, mul_add, mul_one, ← pow_two, N_sq, add_zero,
        add_sub_cancel_right])

private lemma nilpotent_part : transvection.{u}.toLinearMap - 1 = N := by
  change 1 + N - 1 = N
  abel

private lemma N_mem (i : Fin 4) {x : V.{u}} (hx : x ∈ coordinateFlag.space i) :
    N x ∈ coordinateFlag.space i := by
  change _ ∈ Pi.spanSubset _ _ at hx ⊢
  rw [Pi.mem_spanSubset_iff] at hx ⊢
  intro p hp
  rw [N_apply]
  by_cases he : p = 0
  · subst p
    rw [Pi.single_eq_same]
    apply hx
    change (0 : Fin 3) ∉ initial i at hp
    change (1 : Fin 3) ∉ initial i
    rw [mem_initial] at hp ⊢
    change ¬ 0 < i.val at hp
    change ¬ 1 < i.val
    omega
  · exact Pi.single_eq_of_ne he _

private lemma fixed_coordinateFlag : FixedBy coordinateFlag.{u} transvection := by
  intro i
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    intro x hx
    change x + N x ∈ coordinateFlag.space i
    exact Submodule.add_mem _ hx (N_mem i hx)
  · intro x hx
    rw [Submodule.mem_map_equiv]
    change x - N x ∈ coordinateFlag.space i
    exact Submodule.sub_mem _ hx (N_mem i hx)

private def tableau : Tableau := [[1, 2], [3]]

private lemma tableau_standard : IsStandard 3 tableau := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · simp [tableau, List.pairwise_cons]
  · intro a
    simp [tableau]
    omega

private lemma coordinateFlag_inf_ker (i : Fin 4) :
    coordinateFlag.{u}.space i ⊓ LinearMap.ker N =
      Pi.spanSubset A.{u} ((initial i).erase 1 : Set (Fin 3)) := by
  ext x
  have hker : x ∈ LinearMap.ker N ↔ x 1 = 0 := by
    rw [LinearMap.mem_ker, N_apply]
    constructor
    · intro h
      simpa using congrFun h 0
    · intro h
      simp [h]
  change x ∈ Pi.spanSubset A.{u} (initial i : Set (Fin 3)) ∧ x ∈ LinearMap.ker N ↔ _
  simp only [Pi.mem_spanSubset_iff, Finset.mem_coe, Finset.mem_erase, hker]
  constructor
  · rintro ⟨hx, h1⟩ p hp
    by_cases he : p = 1
    · simpa [he] using h1
    · exact hx p (fun hm => hp ⟨he, hm⟩)
  · intro hx
    exact ⟨fun p hp => hx p (fun hm => hp hm.2), hx 1 (by simp)⟩

private lemma coordinate_tableau : HasTableau coordinateFlag.{u} N tableau := by
  refine ⟨tableau_standard, ?_⟩
  intro i k
  rcases k with _ | _ | k
  · simp [Module.End.one_eq_id, tableau]
  · rw [pow_one, coordinateFlag_inf_ker, Pi.dim_spanSubset, Set.ncard_coe_finset]
    fin_cases i <;> decide
  · rw [pow_eq_zero_of_le (by omega : 2 ≤ k + 1 + 1) N_sq, LinearMap.ker_zero, inf_top_eq,
      coordinateFlag.dimension]
    fin_cases i <;> simp [tableau]

end OMA.Mo447117

open OMA.Mo447117 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447117.main) := by
  intro h
  have ht := coordinate_tableau
  rw [← nilpotent_part] at ht
  have hrs := (h _ 3 ⟨MulEquiv.refl _⟩ transvection
    (nilpotent_part.symm ▸ ⟨2, N_sq⟩)
    coordinateFlag coordinateFlag fixed_coordinateFlag fixed_coordinateFlag
    tableau tableau ht ht 1).mp diagonal_position
  exact (by decide : robinsonSchensted (1 : Equiv.Perm (Fin 3)) ≠ (tableau, tableau)) hrs
