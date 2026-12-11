import OMAStatements.S_mo_410079

namespace OMA.Mo410079Helper

open OMA.S_mo_410079 Polynomial

private theorem expand_product (x : V) :
    (∏ i : Fin 4, (X - C (x i))) =
      X ^ 4 - C (E x 0) * X ^ 3 + C (E x 1) * X ^ 2 -
        C (E x 2) * X + C (E x 3) := by
  rw [Fin.prod_univ_four]
  simp [E, Matrix.vecHead, Matrix.vecTail]
  <;> ring

private theorem tuple_roots (x : V) :
    (∏ i : Fin 4, (X - C (x i))).roots = (List.ofFn x : Multiset ℝ) := by
  simpa only [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn,
    Function.comp_apply] using
    (Polynomial.roots_multiset_prod_X_sub_C (List.ofFn x : Multiset ℝ))

theorem constant_on_fibers {f : V → ℝ}
    (hf : ∀ (p : Equiv.Perm (Fin 4)) x, f (x ∘ p) = f x)
    {x y : V} (h : E x = E y) : f x = f y := by
  have hp : (∏ i : Fin 4, (X - C (x i))) = ∏ i : Fin 4, (X - C (y i)) := by
    rw [expand_product, expand_product, h]
  have hl : (List.ofFn x).Perm (List.ofFn y) := Multiset.coe_eq_coe.mp <| by
    rw [← tuple_roots, ← tuple_roots, hp]
  have hs : x ∘ Tuple.sort x = y ∘ Tuple.sort y := by
    apply List.ofFn_injective
    exact (((Tuple.sort x).ofFn_comp_perm x).trans
      (hl.trans ((Tuple.sort y).ofFn_comp_perm y).symm)).eq_of_pairwise'
        (Tuple.monotone_sort x).sortedLE_ofFn.pairwise
        (Tuple.monotone_sort y).sortedLE_ofFn.pairwise
  rw [← hf (Tuple.sort x) x, ← hf (Tuple.sort y) y, hs]

theorem continuous_E : Continuous E := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [E] <;> fun_prop

end OMA.Mo410079Helper

theorem OMA.solution : type_of% @OMA.S_mo_410079.main := by
  classical
  intro f hf hp K hK
  let q : K → (OMA.S_mo_410079.E '' K) :=
    fun x => ⟨OMA.S_mo_410079.E x, Set.mem_image_of_mem OMA.S_mo_410079.E x.property⟩
  have hq : Function.Surjective q := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hc : Continuous q :=
    (OMA.Mo410079Helper.continuous_E.comp continuous_subtype_val).subtype_mk _
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hquot : Topology.IsQuotientMap q := hc.isClosedMap.isQuotientMap hc hq
  let g : (OMA.S_mo_410079.E '' K) → ℝ := fun y => f (Function.surjInv hq y).val
  have hg (x : K) : g (q x) = f x :=
    OMA.Mo410079Helper.constant_on_fibers hp
      (congrArg (fun z : OMA.S_mo_410079.E '' K => z.val) (Function.surjInv_eq hq (q x)))
  refine ⟨g, hquot.continuous_iff.mpr ?_, fun x hx => hg ⟨x, hx⟩⟩
  have heq : g ∘ q = fun x : K => f x := funext hg
  rw [heq]
  exact hf.comp continuous_subtype_val
