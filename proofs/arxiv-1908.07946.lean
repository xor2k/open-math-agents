import OMAStatements.S_arxiv_1908_07946

open OMA.S_arxiv_1908_07946

namespace OMA_arxiv_1908_07946_aux

lemma l1_nonneg {X : Type*} (x : X →₀ ℚ) : 0 ≤ l1 x := by
  unfold l1
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma l1_smul {X : Type*} (c : ℚ) (x : X →₀ ℚ) : l1 (c • x) = |c| * l1 x := by
  unfold l1
  by_cases hc : c = 0
  · subst hc
    simp
  · rw [Finsupp.sum_of_support_subset _ (Finsupp.support_smul (b := c) (g := x)) _ (fun _ _ => by simp)]
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
    rw [← Finset.mul_sum]
    rfl

lemma l1_add_le {X : Type*} (x y : X →₀ ℚ) : l1 (x + y) ≤ l1 x + l1 y := by
  classical
  unfold l1
  have hxy : (x + y).support ⊆ x.support ∪ y.support := Finsupp.support_add
  calc (x + y).sum (fun _ q => |q|)
      ≤ ∑ a ∈ x.support ∪ y.support, |x a + y a| := by
        rw [Finsupp.sum_of_support_subset _ hxy _ (fun _ _ => by simp)]
        rfl
    _ ≤ ∑ a ∈ x.support ∪ y.support, (|x a| + |y a|) := by
        exact Finset.sum_le_sum fun a _ => abs_add_le (x a) (y a)
    _ = (∑ a ∈ x.support ∪ y.support, |x a|) + ∑ a ∈ x.support ∪ y.support, |y a| :=
        Finset.sum_add_distrib
    _ = (x.sum fun _ q => |q|) + y.sum fun _ q => |q| := by
        congr 1
        · exact (Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (fun _ _ => by simp)).symm
        · exact (Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (fun _ _ => by simp)).symm

lemma l1_sum_le {ι X : Type*} (s : Finset ι) (f : ι → X →₀ ℚ) :
    l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [l1]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1_add_le _ _).trans (add_le_add_right ih _)

lemma l1_equivMapDomain {X Y : Type*} (e : X ≃ Y) (x : X →₀ ℚ) :
    l1 (x.equivMapDomain e) = l1 x := by
  unfold l1
  simp only [Finsupp.sum]
  symm
  refine Finset.sum_bij (fun a _ => e a) ?_ ?_ ?_ ?_
  · intro a ha
    simpa [Finsupp.mem_support_iff] using ha
  · intro a₁ _ a₂ _ h
    exact e.injective h
  · intro b hb
    refine ⟨e.symm b, ?_, by simp⟩
    simpa [Finsupp.mem_support_iff] using hb
  · intro a _
    simp

end OMA_arxiv_1908_07946_aux

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_07946.main := by
  intro G X Y _ _ _ R S hR _ φ hφ
  refine ⟨1 + ∑ r ∈ R, l1 (φ (Finsupp.single r 1)), ?_, ?_⟩
  · have hsum : 0 ≤ ∑ r ∈ R, l1 (φ (Finsupp.single r 1)) :=
      Finset.sum_nonneg fun _ _ => OMA_arxiv_1908_07946_aux.l1_nonneg _
    linarith
  · intro x
    have hx : x = ∑ a ∈ x.support, x a • Finsupp.single a (1 : ℚ) := by
      conv_lhs => rw [← Finsupp.sum_single x]
      simp [Finsupp.sum, Finsupp.smul_single]
    have hφx : φ x = ∑ a ∈ x.support, x a • φ (Finsupp.single a 1) := by
      conv_lhs => rw [hx]
      simp only [map_sum, map_smul]
    calc l1 (φ x)
        = l1 (∑ a ∈ x.support, x a • φ (Finsupp.single a 1)) := by rw [hφx]
      _ ≤ ∑ a ∈ x.support, l1 (x a • φ (Finsupp.single a 1)) :=
          OMA_arxiv_1908_07946_aux.l1_sum_le _ _
      _ = ∑ a ∈ x.support, |x a| * l1 (φ (Finsupp.single a 1)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          exact OMA_arxiv_1908_07946_aux.l1_smul _ _
      _ ≤ ∑ a ∈ x.support, |x a| * (1 + ∑ r ∈ R, l1 (φ (Finsupp.single r 1))) := by
          refine Finset.sum_le_sum fun a _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          obtain ⟨r, hr, g, hg⟩ := hR a
          have hsingle : (Finsupp.single r (1 : ℚ)).equivMapDomain (MulAction.toPerm g) =
              Finsupp.single a 1 := by
            rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.mapDomain_single]
            simp [MulAction.toPerm_apply, hg]
          rw [← hsingle, hφ, OMA_arxiv_1908_07946_aux.l1_equivMapDomain]
          have hle : l1 (φ (Finsupp.single r 1)) ≤ ∑ r' ∈ R, l1 (φ (Finsupp.single r' 1)) :=
            Finset.single_le_sum (fun r' _ => OMA_arxiv_1908_07946_aux.l1_nonneg _) hr
          linarith
      _ = (1 + ∑ r ∈ R, l1 (φ (Finsupp.single r 1))) * l1 x := by
          rw [← Finset.sum_mul, mul_comm]
          rfl
