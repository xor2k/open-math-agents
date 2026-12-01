import OMAStatements.S_mo_161038

open scoped BigOperators
open OMA.S_mo_161038

namespace OMA.Mo161038

open Classical in
private theorem image_single {V : Type} (K : AbstractSimplicialComplex V) (s : K.faces) :
    I K (Finsupp.single s 1) =
      ∑ u ∈ s.1.powerset.subtype (· ∈ K.faces),
        Finsupp.single u ((-1 : ℤ) ^ (u.1.card - 1)) := by
  rw [I, Finsupp.linearCombination_single, one_smul]

open Classical in
private theorem coefficient {V : Type} (K : AbstractSimplicialComplex V) (s t : K.faces) :
    I K (Finsupp.single s 1) t =
      if t.1 ⊆ s.1 then (-1 : ℤ) ^ (t.1.card - 1) else 0 := by
  rw [image_single, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_subtype, Finset.mem_powerset]

open Classical in
private theorem square_coefficient {V : Type} (K : AbstractSimplicialComplex V)
    (s t : K.faces) :
    I K (I K (Finsupp.single s 1)) t =
      ∑ u ∈ (s.1.powerset.subtype (· ∈ K.faces)).filter (fun u => t.1 ⊆ u.1),
        (-1 : ℤ) ^ (u.1.card - 1) * (-1 : ℤ) ^ (t.1.card - 1) := by
  rw [image_single, map_sum, Finsupp.finsetSum_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, coefficient, smul_eq_mul, mul_ite, mul_zero]

-- Removing the lower face identifies the interval of faces with a powerset.
open Classical in
private theorem interval_sum {V : Type} (K : AbstractSimplicialComplex V) (s t : K.faces)
    (hts : t.1 ⊆ s.1) :
    (∑ u ∈ (s.1.powerset.subtype (· ∈ K.faces)).filter (fun u => t.1 ⊆ u.1),
      (-1 : ℤ) ^ (u.1.card - 1) * (-1 : ℤ) ^ (t.1.card - 1)) =
    ∑ d ∈ (s.1 \ t.1).powerset, (-1 : ℤ) ^ d.card := by
  have ht : t.1.Nonempty := K.isRelLowerSet_faces.prop_of_mem t.2
  have subset_s (d : Finset V) (hd : d ∈ (s.1 \ t.1).powerset) : d ∪ t.1 ⊆ s.1 :=
    Finset.union_subset ((Finset.mem_powerset.mp hd).trans Finset.sdiff_subset) hts
  let extend (d : Finset V) (hd : d ∈ (s.1 \ t.1).powerset) : K.faces :=
    ⟨d ∪ t.1, K.isRelLowerSet_faces.mem_of_le s.2 (subset_s d hd)
      (ht.mono Finset.subset_union_right)⟩
  refine Finset.sum_bij' (fun u _ => u.1 \ t.1) extend ?_ ?_ ?_ ?_ ?_
  · intro u hu
    have hus := Finset.mem_powerset.mp (Finset.mem_subtype.mp (Finset.mem_filter.mp hu).1)
    exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff_left t.1 hus)
  · intro d hd
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_subtype.mpr (Finset.mem_powerset.mpr (subset_s d hd)),
        Finset.subset_union_right⟩
  · intro u hu
    exact Subtype.ext (Finset.sdiff_union_of_subset (Finset.mem_filter.mp hu).2)
  · intro d hd
    exact Finset.union_sdiff_cancel_right
      (Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hd) Finset.sdiff_disjoint)
  · intro u hu
    have hcard := Finset.card_sdiff_add_card_eq_card (Finset.mem_filter.mp hu).2
    have htpos := ht.card_pos
    rw [← pow_add, show u.1.card - 1 + (t.1.card - 1) =
        (u.1 \ t.1).card + 2 * (t.1.card - 1) by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private theorem square_single {V : Type} (K : AbstractSimplicialComplex V) (s : K.faces) :
    I K (I K (Finsupp.single s 1)) = Finsupp.single s 1 := by
  classical
  ext t
  rw [square_coefficient, Finsupp.single_apply]
  by_cases hts : t.1 ⊆ s.1
  · rw [interval_sum K s t hts, Finset.sum_powerset_neg_one_pow_card]
    simp only [Finset.sdiff_eq_empty_iff_subset]
    by_cases hst : s.1 ⊆ t.1
    · have h : s = t := Subtype.ext (Finset.Subset.antisymm hst hts)
      rw [if_pos hst, if_pos h]
    · have h : s ≠ t := fun heq => hst (heq ▸ Finset.Subset.rfl)
      rw [if_neg hst, if_neg h]
  · have h : s ≠ t := fun heq => hts (heq ▸ Finset.Subset.rfl)
    rw [if_neg h]
    apply Finset.sum_eq_zero
    intro u hu
    obtain ⟨hus, htu⟩ := Finset.mem_filter.mp hu
    exact (hts (htu.trans (Finset.mem_powerset.mp (Finset.mem_subtype.mp hus)))).elim

end OMA.Mo161038

theorem OMA.solution : type_of% @OMA.S_mo_161038.main := by
  intro V K x
  have h : (I K).comp (I K) = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro s a
    rw [← Finsupp.smul_single_one, map_smul, LinearMap.id_apply, LinearMap.comp_apply, OMA.Mo161038.square_single]
  exact LinearMap.congr_fun h x
