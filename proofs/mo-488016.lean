import OMAStatements.S_mo_488016
import Mathlib

noncomputable section
namespace OMA_Helpers
open MeasureTheory OMA.S_mo_488016
open scoped InnerProductSpace lp ComplexConjugate

lemma sub_e {I : Type} (n : Occ I) (j : I) (hj : n j ≠ 0) : n - e j + e j = n :=
  tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))

lemma w_mul (k : ℕ) : w k * w k = (k : ℂ) := by
  unfold w
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg k)]
  simp

lemma w_zero : w 0 = 0 := by simp [w]

lemma key {I : Type} [DecidableEq I] (n m : Occ I) (i j : I) (hj : n j ≠ 0) :
    cre i (ann j (ket n)) m = if m - e i = n - e j then w (m i) * w (n j) else 0 := by
  simp only [cre, ann, ket]
  rw [Finsupp.single_apply]
  by_cases h : m - e i = n - e j
  · have h2 : (n - e j) j + 1 = n j := by
      simp [e]; omega
    rw [if_pos h, h, sub_e n j hj, if_pos rfl, h2, mul_one]
  · have h2 : ¬ (n = m - e i + e j) := by
      intro h3
      apply h
      rw [h3]
      simp
    rw [if_neg h, if_neg h2]; simp

lemma ccr {I : Type} [DecidableEq I] (i j : I) (f : Occ I → ℂ) (n : Occ I) :
    (ann i (cre j f) n - cre j (ann i f) n = if i = j then f n else 0) ∧
    ann i (ann j f) n = ann j (ann i f) n ∧
    cre i (cre j f) n = cre j (cre i f) n := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [ann, cre]
    by_cases hij : i = j
    · subst hij
      have h1 : (n + e i) i = n i + 1 := by simp [e]
      have h2 : n + e i - e i = n := by simp
      rw [if_pos rfl, h1, h2, ← mul_assoc, w_mul]
      by_cases h0 : n i = 0
      · rw [h0, w_zero]; simp
      · have h3 : (n - e i) i + 1 = n i := by simp [e]; omega
        rw [h3, sub_e n i h0, ← mul_assoc, w_mul]
        push_cast; ring
    · have h1 : (n + e i) j = n j := by simp [e, hij]
      have h3 : (n - e j) i = n i := by simp [e, Ne.symm hij]
      rw [if_neg hij, h1, h3]
      by_cases h0 : n j = 0
      · rw [h0, w_zero]; simp
      · have h4 : n + e i - e j = n - e j + e i := by
          conv_lhs => rw [← sub_e n j h0, add_right_comm]
          simp
        rw [h4]; ring
  · simp only [ann]
    by_cases hij : i = j
    · subst hij; rfl
    · have h1 : (n + e i) j = n j := by simp [e, hij]
      have h3 : (n + e j) i = n i := by simp [e, Ne.symm hij]
      rw [h1, h3, add_right_comm]; ring
  · simp only [cre]
    by_cases hij : i = j
    · subst hij; rfl
    · have h1 : (n - e i) j = n j := by simp [e, hij]
      have h3 : (n - e j) i = n i := by simp [e, Ne.symm hij]
      rw [h1, h3, tsub_right_comm]; ring

lemma col_mem {I : Type} (t : I → ℂ) (ht : Memℓp t 2) (n : Occ I) (j : I) (hj : n j ≠ 0) :
    Memℓp (fun m : Occ I => ∑ i ∈ m.support, t i * cre i (ann j (ket n)) m) 2 := by
  classical
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff h2] at ht ⊢
  have ginj : Function.Injective (fun i : I => n - e j + e i) := by
    intro a b h
    have := add_left_cancel h
    exact Finsupp.single_left_injective one_ne_zero this
  rw [← ginj.summable_iff]
  · refine Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (norm_nonneg _) _) (fun i => ?_)
      (ht.mul_left (((n.sum fun _ k => k) + 1 : ℕ) * (n j : ℝ)))
    have hs : ∑ i' ∈ (n - e j + e i).support, t i' * cre i' (ann j (ket n)) (n - e j + e i)
        = t i * (w ((n - e j + e i) i) * w (n j)) := by
      rw [Finset.sum_eq_single i]
      · rw [key _ _ _ _ hj, if_pos (add_tsub_cancel_right _ _)]
      · intro b hb hbi
        rw [key _ _ _ _ hj, if_neg, mul_zero]
        intro h
        apply hbi
        apply ginj
        exact (congrArg (fun z => z + e b) h).symm.trans
          (sub_e _ _ (Finsupp.mem_support_iff.1 hb))
      · intro h
        exact absurd (Finsupp.mem_support_iff.2 (by simp [e])) h
    have hle : (n - e j + e i) i ≤ (n.sum fun _ k => k) + 1 := by
      have : n i ≤ n.sum fun _ k => k := by
        by_cases h : i ∈ n.support
        · exact Finset.single_le_sum (f := fun k => n k) (fun _ _ => Nat.zero_le _) h
        · rw [Finsupp.notMem_support_iff.1 h]; exact Nat.zero_le _
      simp only [e, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    have hw : ∀ k : ℕ, ‖w k‖ ^ 2 = (k : ℝ) := by
      intro k
      simp [w, Real.sq_sqrt]
    simp only [Function.comp_apply]
    rw [hs]
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
    rw [norm_mul, norm_mul, mul_pow, mul_pow, hw, hw, mul_comm]
    gcongr
  · intro m hm
    rw [Finset.sum_eq_zero]
    · simp
    · intro i hi
      rw [key _ _ _ _ hj, if_neg, mul_zero]
      intro h
      apply hm
      exact ⟨i, (congrArg (fun z => z + e i) h).symm.trans
          (sub_e _ _ (Finsupp.mem_support_iff.1 hi))⟩

lemma exB {I : Type} (t : I → I → ℂ) (ht : ∀ j, Memℓp (fun i => t i j) 2) :
    ∃ B : Core I →ₗ[ℂ] Fock I, ∀ n m : Occ I, B (ket n) m =
      ∑ j ∈ n.support, ∑ i ∈ m.support, t i j * cre i (ann j (ket n)) m := by
  have hc : ∀ n : Occ I, Memℓp (fun m : Occ I =>
      ∑ j ∈ n.support, ∑ i ∈ m.support, t i j * cre i (ann j (ket n)) m) 2 := fun n =>
    Memℓp.finset_sum _ fun j hj => col_mem _ (ht j) n j (Finsupp.mem_support_iff.1 hj)
  refine ⟨Finsupp.linearCombination ℂ (fun n => (⟨_, hc n⟩ : Fock I)), fun n m => ?_⟩
  unfold ket
  rw [Finsupp.linearCombination_single, one_smul]

lemma exBasis (T : OneBody) (hT : IsSelfAdjoint T) :
    ∃ (I : Type) (_ : DecidableEq I) (b : HilbertBasis I ℂ H) (hb : ∀ i, b i ∈ T.domain),
      (Submodule.span ℂ (Set.range fun j =>
        ((b j, T ⟨b j, hb j⟩) : H × H))).topologicalClosure = T.graph := by
  have hd : Dense (T.domain : Set H) := hT.dense_domain
  have hcl : IsClosed (T.graph : Set (H × H)) := hT.isClosed
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  haveI : SecondCountableTopology H := inferInstance
  let s : ℕ → T.graph := TopologicalSpace.denseSeq T.graph
  have hs : DenseRange s := TopologicalSpace.denseRange_denseSeq _
  let x : ℕ → H := fun n => (s n : H × H).1
  have hx : ∀ n, x n ∈ T.domain := fun n => LinearPMap.mem_domain_of_mem_graph (s n).2
  let g := InnerProductSpace.gramSchmidtNormed ℂ x
  have hspan : Submodule.span ℂ (Set.range g) = Submodule.span ℂ (Set.range x) := by
    rw [InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt]
  let I := {i : ℕ | g i ≠ 0}
  let v : I → H := fun i => g i
  have hv : Orthonormal ℂ v := InnerProductSpace.gramSchmidtNormed_orthonormal' x
  have hvs : Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range x) := by
    rw [← hspan]
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨i, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases h : g i = 0
      · rw [h]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨i, h⟩, rfl⟩
  have hdense : ∀ p ∈ T.graph, p ∈ closure (Set.range fun n => (s n : H × H)) := by
    intro p hp
    have h1 := hs ⟨p, hp⟩
    have h2 := image_closure_subset_closure_image (continuous_subtype_val)
      (Set.mem_image_of_mem Subtype.val h1)
    rwa [← Set.range_comp] at h2
  have htop : ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
    rw [hvs]
    intro y _
    have hsub : (T.domain : Set H) ⊆ closure (Set.range x) := by
      intro u hu
      have h1 := hdense _ (T.mem_graph ⟨u, hu⟩)
      have h2 := image_closure_subset_closure_image (continuous_fst)
        (Set.mem_image_of_mem Prod.fst h1)
      rwa [← Set.range_comp] at h2
    have h3 : y ∈ closure (Set.range x) := closure_minimal hsub isClosed_closure (hd y)
    exact closure_mono Submodule.subset_span h3
  have hvd : ∀ i, v i ∈ T.domain := by
    intro i
    have h1 : v i ∈ Submodule.span ℂ (Set.range x) := by
      rw [← hvs]; exact Submodule.subset_span ⟨i, rfl⟩
    refine (Submodule.span_le.2 ?_) h1
    rintro _ ⟨n, rfl⟩
    exact hx n
  have hbv : ∀ i, HilbertBasis.mk hv htop i = v i := fun i => by rw [HilbertBasis.coe_mk]
  have hb : ∀ i, HilbertBasis.mk hv htop i ∈ T.domain := fun i => by rw [hbv]; exact hvd i
  refine ⟨I, Classical.decEq _, HilbertBasis.mk hv htop, hb, ?_⟩
  set S := Submodule.span ℂ (Set.range fun j =>
        ((HilbertBasis.mk hv htop j, T ⟨HilbertBasis.mk hv htop j, hb j⟩) : H × H)) with hS
  have hSg : S ≤ T.graph := by
    rw [hS, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact T.mem_graph ⟨_, hb j⟩
  apply le_antisymm
  · exact Submodule.topologicalClosure_minimal _ hSg hcl
  · have h1 : Submodule.span ℂ (Set.range x) ≤ S.map (LinearMap.fst ℂ H H) := by
      rw [← hvs, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨_, Submodule.subset_span ⟨i, rfl⟩, hbv i⟩
    intro p hp
    refine closure_mono ?_ (hdense p hp)
    rintro _ ⟨n, rfl⟩
    obtain ⟨q, hq, hqx⟩ := h1 (Submodule.subset_span ⟨n, rfl⟩)
    have h2 : q = (s n : H × H) :=
      Prod.ext hqx (LinearPMap.mem_graph_snd_inj T (hSg hq) (s n).2 hqx)
    show (s n : H × H) ∈ S
    rw [← h2]; exact hq

end OMA_Helpers

open MeasureTheory OMA.S_mo_488016 OMA_Helpers in
open scoped InnerProductSpace lp ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_488016.main := by
  intro T hT
  obtain ⟨I, dI, b, hb, hcore⟩ := exBasis T hT
  have hd : Dense (T.domain : Set H) := hT.dense_domain
  have hsym : ∀ i j, ⟪b i, T ⟨b j, hb j⟩⟫_ℂ = conj ⟪b j, T ⟨b i, hb i⟩⟫_ℂ := by
    intro i j
    have h1 : T.adjoint.IsFormalAdjoint T := LinearPMap.adjoint_isFormalAdjoint hd
    have h2 : T.adjoint = T := hT
    rw [h2] at h1
    rw [inner_conj_symm]
    exact (h1 ⟨b i, hb i⟩ ⟨b j, hb j⟩).symm
  have hrepr : ∀ j, (fun i => ⟪b i, T ⟨b j, hb j⟩⟫_ℂ) = b.repr (T ⟨b j, hb j⟩) := by
    intro j; funext i; rw [HilbertBasis.repr_apply_apply]
  obtain ⟨B, hB⟩ := exB (fun i j => ⟪b i, T ⟨b j, hb j⟩⟫_ℂ)
    (fun j => by rw [hrepr j]; exact lp.memℓp _)
  have hone : ∀ i j, B (ket (e j)) (e i) = ⟪b i, T ⟨b j, hb j⟩⟫_ℂ := by
    intro i j
    have hsup : ∀ k : I, (e k).support = {k} := fun k =>
      Finsupp.support_single_ne_zero k one_ne_zero
    rw [hB, hsup, hsup, Finset.sum_singleton, Finset.sum_singleton,
      key _ _ _ _ (by simp [e])]
    simp [e, w]
  have hsum : ∀ j, ∑' i, B (ket (e j)) (e i) • b i = T ⟨b j, hb j⟩ := by
    intro j
    rw [← (b.hasSum_repr (T ⟨b j, hb j⟩)).tsum_eq]
    refine tsum_congr fun i => ?_
    rw [hone, HilbertBasis.repr_apply_apply]
  refine ⟨I, dI, b, hb, B, ⟨fun i j f n => ccr i j f n, hB, hone, ?_⟩, ?_, ?_⟩
  · intro n m
    rw [hB, hB, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_mul, ← hsym i j, key _ _ _ _ (Finsupp.mem_support_iff.1 hj),
      key _ _ _ _ (Finsupp.mem_support_iff.1 hi)]
    by_cases h : m - e i = n - e j
    · rw [if_pos h, if_pos h.symm]
      simp [w, mul_comm]
    · rw [if_neg h, if_neg (Ne.symm h)]; simp
  · simp_rw [hsum]
    exact hcore
  · intro a Z _ _ hw j
    rw [hsum]
    exact hw ⟨b j, hb j⟩
