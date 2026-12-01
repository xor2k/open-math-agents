import OMAStatements.S_mo_90115
import Mathlib

namespace OMA.P_mo_90115

open S_mo_90115

private abbrev Perm6 := Equiv.Perm (Fin 6)

private def matching (a b c d e f : Fin 6) : Perm6 :=
  Equiv.swap a b * Equiv.swap c d * Equiv.swap e f

/-- The perfect matchings of the complete graph, expressed as fixed-point-free involutions. -/
private def matchings : Fin 15 → Perm6 :=
  ![matching 0 1 2 3 4 5, matching 0 1 2 4 3 5, matching 0 1 2 5 3 4,
    matching 0 2 1 3 4 5, matching 0 2 1 4 3 5, matching 0 2 1 5 3 4,
    matching 0 3 1 2 4 5, matching 0 3 1 4 2 5, matching 0 3 1 5 2 4,
    matching 0 4 1 2 3 5, matching 0 4 1 3 2 5, matching 0 4 1 5 2 3,
    matching 0 5 1 2 3 4, matching 0 5 1 3 2 4, matching 0 5 1 4 2 3]

/-- Six factorizations of the edges of the complete graph into perfect matchings. -/
private def factors : Fin 6 → Finset Perm6 :=
  ![{matchings 0, matchings 4, matchings 8, matchings 10, matchings 12},
    {matchings 0, matchings 5, matchings 7, matchings 9, matchings 13},
    {matchings 2, matchings 3, matchings 8, matchings 9, matchings 14},
    {matchings 2, matchings 4, matchings 6, matchings 11, matchings 13},
    {matchings 1, matchings 3, matchings 7, matchings 11, matchings 12},
    {matchings 1, matchings 5, matchings 6, matchings 10, matchings 14}]

private theorem factors_injective : Function.Injective factors := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private def relabel (g : Perm6) (s : Finset Perm6) : Finset Perm6 :=
  s.map (MulAut.conj g).toEquiv.toEmbedding

private theorem relabel_one (s : Finset Perm6) : relabel 1 s = s := by
  rw [relabel, map_one]
  change s.map (Equiv.refl Perm6).toEmbedding = s
  simp

private theorem relabel_mul (g h : Perm6) (s : Finset Perm6) :
    relabel (g * h) s = relabel g (relabel h s) := by
  simp only [relabel, map_mul, Finset.map_map]
  rfl

private def adjacent (i : Fin 5) : Perm6 := Equiv.swap i.castSucc i.succ

private def adjacentImage : Fin 5 → Perm6 :=
  ![matchings 0, matchings 9, matchings 2, matchings 11, matchings 1]

private theorem relabel_adjacent (i : Fin 5) (j : Fin 6) :
    relabel (adjacent i) (factors j) = factors (adjacentImage i j) := by
  fin_cases i <;> fin_cases j <;> decide

private theorem relabel_adjacentImage (i : Fin 5) (j : Fin 6) :
    relabel (adjacentImage i) (factors j) = factors (adjacent i j) := by
  fin_cases i <;> fin_cases j <;> decide

private theorem mem_closure_adjacent (g : Perm6) :
    g ∈ Submonoid.closure (Set.range adjacent) := by
  rw [show Submonoid.closure (Set.range adjacent) = ⊤ from
    Equiv.Perm.mclosure_swap_castSucc_succ 5]
  trivial

private theorem relabel_exists (g : Perm6) (i : Fin 6) :
    ∃ j, factors j = relabel g (factors i) := by
  revert i
  induction mem_closure_adjacent g using Submonoid.closure_induction with
  | mem g hg =>
    obtain ⟨k, rfl⟩ := hg
    exact fun i => ⟨adjacentImage k i, (relabel_adjacent k i).symm⟩
  | one => exact fun i => ⟨i, (relabel_one _).symm⟩
  | mul g h _ _ hg hh =>
    intro i
    obtain ⟨j, hj⟩ := hh i
    obtain ⟨k, hk⟩ := hg j
    exact ⟨k, by rw [relabel_mul, ← hj, hk]⟩

private noncomputable def act (g : Perm6) (i : Fin 6) : Fin 6 :=
  (relabel_exists g i).choose

private theorem factors_act (g : Perm6) (i : Fin 6) :
    factors (act g i) = relabel g (factors i) :=
  (relabel_exists g i).choose_spec

private theorem act_one (i : Fin 6) : act 1 i = i :=
  factors_injective (by rw [factors_act, relabel_one])

private theorem act_mul (g h : Perm6) (i : Fin 6) : act (g * h) i = act g (act h i) :=
  factors_injective (by rw [factors_act, factors_act, factors_act, relabel_mul])

private noncomputable def outerHom : Perm6 →* Perm6 where
  toFun g :=
    { toFun := act g
      invFun := act g⁻¹
      left_inv := fun i => by rw [← act_mul, inv_mul_cancel, act_one]
      right_inv := fun i => by rw [← act_mul, mul_inv_cancel, act_one] }
  map_one' := Equiv.ext act_one
  map_mul' g h := Equiv.ext (act_mul g h)

private theorem outerHom_adjacent (i : Fin 5) : outerHom (adjacent i) = adjacentImage i :=
  Equiv.ext fun j => factors_injective ((factors_act _ j).trans (relabel_adjacent i j))

private theorem outerHom_adjacentImage (i : Fin 5) : outerHom (adjacentImage i) = adjacent i :=
  Equiv.ext fun j => factors_injective ((factors_act _ j).trans (relabel_adjacentImage i j))

private theorem outerHom_involutive : Function.Involutive outerHom := by
  intro g
  induction mem_closure_adjacent g using Submonoid.closure_induction with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    rw [outerHom_adjacent, outerHom_adjacentImage]
  | one => simp
  | mul g h _ _ hg hh => simp only [map_mul, hg, hh]

private noncomputable def outer : Perm6 ≃* Perm6 where
  toFun := outerHom
  invFun := outerHom
  left_inv := outerHom_involutive
  right_inv := outerHom_involutive
  map_mul' := outerHom.map_mul

private noncomputable def classEquiv {n : ℕ} (f : Equiv.Perm (Fin n) ≃* Equiv.Perm (Fin n)) :
    Class n ≃ Class n where
  toFun := ConjClasses.map f.toMonoidHom
  invFun := ConjClasses.map f.symm.toMonoidHom
  left_inv := ConjClasses.forall_isConj.mpr fun g => congrArg ConjClasses.mk (f.symm_apply_apply g)
  right_inv := ConjClasses.forall_isConj.mpr fun g => congrArg ConjClasses.mk (f.apply_symm_apply g)

private theorem classEquiv_mk {n : ℕ} (f : Equiv.Perm (Fin n) ≃* Equiv.Perm (Fin n))
    (g : Equiv.Perm (Fin n)) : classEquiv f (ConjClasses.mk g) = ConjClasses.mk (f g) :=
  rfl

section ClassAlgebra

variable {n : ℕ} (f : Equiv.Perm (Fin n) ≃* Equiv.Perm (Fin n))

private theorem classSize_invariant (a : Class n) : classSize n (classEquiv f a) = classSize n a := by
  unfold classSize
  symm
  apply Finset.card_equiv f.toEquiv
  intro g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change _ ↔ ConjClasses.mk (f g) = classEquiv f a
  rw [← classEquiv_mk f, Equiv.apply_eq_iff_eq]

private theorem coefficient_invariant (a b c : Class n) :
    coefficient n (classEquiv f a) (classEquiv f b) (classEquiv f c) = coefficient n a b c := by
  unfold coefficient
  rw [classSize_invariant]
  congr 1
  symm
  apply Finset.card_equiv (f.toEquiv.prodCongr f.toEquiv)
  intro gh
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change _ ↔ ConjClasses.mk (f gh.1) = classEquiv f a ∧
    ConjClasses.mk (f gh.2) = classEquiv f b ∧
    ConjClasses.mk (f gh.1 * f gh.2) = classEquiv f c
  simp only [← map_mul f, ← classEquiv_mk f, Equiv.apply_eq_iff_eq]

private theorem classTrace_invariant (a : Class n) : classTrace n (classEquiv f a) = classTrace n a := by
  have hOne : classEquiv f 1 = 1 := congrArg ConjClasses.mk (map_one f)
  have h : classEquiv f a = 1 ↔ a = 1 := calc
    _ ↔ classEquiv f a = classEquiv f 1 := by rw [hOne]
    _ ↔ _ := Equiv.apply_eq_iff_eq _
  simp only [classTrace, h]

end ClassAlgebra

private theorem parts_of_cycleType (g : Perm6) (m : Multiset ℕ) (hm : g.cycleType = m) :
    parts 6 (ConjClasses.mk g) = m + Multiset.replicate (6 - m.sum) 1 := by
  change g.partition.parts = _
  rw [Equiv.Perm.parts_partition, ← Equiv.Perm.sum_cycleType, hm, Fintype.card_fin]

private theorem parts_adjacent : parts 6 (ConjClasses.mk (adjacent 0)) = {2, 1, 1, 1, 1} := by
  have h : (adjacent 0).IsSwap := ⟨0, 1, by decide, rfl⟩
  rw [parts_of_cycleType _ _ (Equiv.Perm.isSwap_iff_cycleType.mp h)]
  decide

private theorem parts_adjacentImage : parts 6 (ConjClasses.mk (adjacentImage 0)) = {2, 2, 2} := by
  let s : Perm6 := Equiv.swap 0 1 * Equiv.swap 2 3
  let t : Perm6 := Equiv.swap 4 5
  have hd : s.Disjoint t := by
    rw [Equiv.Perm.disjoint_iff_eq_or_eq]
    decide
  have hs : s.cycleType = {2, 2} :=
    Equiv.Perm.cycleType_swap_mul_swap_of_nodup (by decide)
  have ht : t.cycleType = {2} :=
    Equiv.Perm.isSwap_iff_cycleType.mp ⟨4, 5, by decide, rfl⟩
  have h : (adjacentImage 0).cycleType = {2, 2, 2} := by
    change (s * t).cycleType = _
    rw [hd.cycleType_mul, hs, ht]
    decide
  rw [parts_of_cycleType _ _ h]
  decide

private theorem refines_forward : Refines {2, 1, 1, 1, 1} {2, 2, 2} := by
  refine ⟨{({2} : Multiset ℕ), {1, 1}, {1, 1}}, ?_, ?_⟩ <;> decide

private theorem not_refines_backward : ¬ Refines {2, 2, 2} {2, 1, 1, 1, 1} := by
  rintro ⟨blocks, hjoin, hsum⟩
  have hOne : 1 ∈ blocks.map Multiset.sum := by rw [hsum]; decide
  obtain ⟨block, hblock, hblockSum⟩ := Multiset.mem_map.mp hOne
  have hne : block ≠ 0 := by
    rintro rfl
    simp at hblockSum
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  have hxJoin : x ∈ blocks.join := Multiset.mem_join.mpr ⟨block, hblock, hx⟩
  have hxTwo : x = 2 := by simpa [hjoin] using hxJoin
  have hle := Multiset.le_sum_of_mem hx
  omega

end OMA.P_mo_90115

open OMA.P_mo_90115 OMA.S_mo_90115 in
/-- The outer automorphism of the symmetric group on six letters reverses a strict refinement. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_90115.main) := by
  intro h
  let e := classEquiv outer
  let a := ConjClasses.mk (adjacent 0)
  let b := ConjClasses.mk (adjacentImage 0)
  have hea : e a = b := congrArg ConjClasses.mk (outerHom_adjacent 0)
  have heb : e b = a := congrArg ConjClasses.mk (outerHom_adjacentImage 0)
  have hrefines := h 6 e (coefficient_invariant outer) (classTrace_invariant outer) a b
  rw [hea, heb, show parts 6 a = _ from parts_adjacent,
    show parts 6 b = _ from parts_adjacentImage] at hrefines
  exact not_refines_backward (hrefines.mpr refines_forward)
