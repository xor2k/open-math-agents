import OMAStatements.S_mse_380216

namespace OMA.S_mse_380216.Proof

open unitInterval
open scoped Topology

variable {G B P E : Type} [Group G] [TopologicalSpace P] [MulAction G P]
  [TopologicalSpace E] [MulAction G E]

-- At time one the value is independent of the last argument over s.
private def Compress (G E : Type) [Group G] [MulAction G P]
    [TopologicalSpace E] [MulAction G E] (s : Set P) : Prop :=
  ∃ D : C(I × P × E, E),
    (∀ p x, D (0, p, x) = x) ∧
    (∀ (t : I) (g : G) (p : P) (x : E), D (t, g • p, g • x) = g • D (t, p, x)) ∧
    (∀ p ∈ s, ∀ x y, D (1, p, x) = D (1, p, y))

private lemma combine {s u : Set P} (hs : Compress G E s) (hu : Compress G E u) :
    Compress G E (s ∪ u) := by
  obtain ⟨D, hD0, hDg, hD1⟩ := hs
  obtain ⟨F, hF0, hFg, hF1⟩ := hu
  refine ⟨⟨fun q => F (q.1, q.2.1, D q), by fun_prop⟩, ?_, ?_, ?_⟩
  · intro p x
    simp only [ContinuousMap.coe_mk, hF0, hD0]
  · intro t g p x
    simp only [ContinuousMap.coe_mk, hDg, hFg]
  · intro p hp x y
    change F (1, p, D (1, p, x)) = F (1, p, D (1, p, y))
    rcases hp with hp | hp
    · rw [hD1 p hp x y]
    · exact hF1 p hp _ _

section

variable [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G E]
  [TopologicalSpace B] [CompactSpace B] [T2Space B] {π : P → B}

private lemma chart (hπ : IsPrincipal (G := G) π) (x₀ : E)
    (H : ContinuousMap.Homotopy (ContinuousMap.id E) (ContinuousMap.const E x₀))
    (b : B) : ∃ V : Set B, b ∈ V ∧ IsOpen V ∧ Compress G E (π ⁻¹' V) := by
  obtain ⟨e, hb, he⟩ := hπ.charts b
  obtain ⟨U, hU, hbu, hu⟩ := normal_exists_closure_subset isClosed_singleton
    e.open_baseSet (Set.singleton_subset_iff.mpr hb)
  obtain ⟨V, hV, hbv, hv⟩ := normal_exists_closure_subset isClosed_singleton hU hbu
  obtain ⟨f, hf0, hf1, hf⟩ := exists_continuous_zero_one_of_isClosed
    hU.isClosed_compl isClosed_closure (Set.disjoint_left.mpr fun _ h h' => h (hv h'))
  let φ : C(B, I) := ⟨fun a => ⟨f a, hf a⟩, f.continuous.subtype_mk hf⟩
  have hφ0 : ∀ a ∉ U, φ a = 0 := fun _ ha => Subtype.ext (hf0 ha)
  have hφ1 : ∀ a ∈ V, φ a = 1 := fun _ ha => Subtype.ext (hf1 (subset_closure ha))
  let D (q : I × P × E) : E :=
    (e q.2.1).2 • H (q.1 * φ (π q.2.1), (e q.2.1).2⁻¹ • q.2.2)
  have hoff (q : I × P × E) (hq : π q.2.1 ∉ U) : D q = q.2.2 := by
    simp [D, hφ0 _ hq]
  have hc : Continuous D := by
    apply continuous_iff_continuousAt.mpr
    intro q
    have hproj : Continuous (fun z : I × P × E => π z.2.1) :=
      hπ.continuous_proj.comp continuous_snd.fst
    by_cases h : π q.2.1 ∈ e.baseSet
    · have hec : ContinuousAt (fun z : I × P × E => (e z.2.1).2) q :=
        (e.toOpenPartialHomeomorph.continuousAt (e.mem_source.mpr h)
          |>.comp (f := fun z : I × P × E => z.2.1) continuous_snd.fst.continuousAt).snd
      have ht : Continuous (fun z : I × P × E => z.1 * φ (π z.2.1)) :=
        continuous_fst.mul (φ.continuous.comp hproj)
      exact hec.smul (H.continuous.continuousAt.comp
        (ht.continuousAt.prodMk (hec.inv.smul continuous_snd.snd.continuousAt)))
    · refine (continuous_snd.snd.continuousAt : ContinuousAt
        (fun z : I × P × E => z.2.2) q).congr ?_
      filter_upwards [hproj.continuousAt.preimage_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds (show π q.2.1 ∈ (closure U)ᶜ from
          fun hq => h (hu hq)))] with z hz
      exact (hoff z fun hz' => hz (subset_closure hz')).symm
  refine ⟨V, hbv rfl, hV, ⟨D, hc⟩, ?_, ?_, ?_⟩
  · intro p x
    simp [D]
  · intro t g p x
    change D (t, g • p, g • x) = g • D (t, p, x)
    by_cases h : π p ∈ e.baseSet
    · simp only [D, hπ.invariant, he g p (e.mem_source.mpr h), mul_inv_rev, mul_smul,
        inv_smul_smul]
    · have hp : π p ∉ U := fun hp => h (hu (subset_closure hp))
      rw [hoff _ (show π (g • p) ∉ U by rw [hπ.invariant]; exact hp), hoff _ hp]
  · intro p hp x y
    simp [D, hφ1 (π p) hp]

private lemma globalCompression (hπ : IsPrincipal (G := G) π) (x₀ : E)
    (H : ContinuousMap.Homotopy (ContinuousMap.id E) (ContinuousMap.const E x₀)) :
    Compress G E (Set.univ : Set P) := by
  classical
  choose V hb ho hV using chart hπ x₀ H
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V ho
    (fun b _ => Set.mem_iUnion.mpr ⟨b, hb b⟩)
  have aux (t : Finset B) : Compress G E (π ⁻¹' (⋃ b ∈ t, V b)) := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.preimage_empty]
      exact ⟨⟨fun q => q.2.2, continuous_snd.snd⟩, fun _ _ => rfl,
        fun _ _ _ _ => rfl, fun _ hp => hp.elim⟩
    | @insert b t _ ih =>
      rw [Finset.set_biUnion_insert, Set.preimage_union]
      exact combine (hV b) ih
  have heq : (⋃ b ∈ s, V b) = Set.univ := Set.eq_univ_of_univ_subset hs
  simpa only [heq, Set.preimage_univ] using aux s

end

private lemma finish [LocallyCompactSpace P] (x₀ : E)
    (h : Compress G E (Set.univ : Set P)) : ContractibleSpace (EquivariantMaps G P E) := by
  obtain ⟨D, h0, hg, h1⟩ := h
  let c : EquivariantMaps G P E :=
    ⟨⟨fun p => D (1, p, x₀), by fun_prop⟩, by
      intro g p
      exact (h1 (g • p) trivial x₀ (g • x₀)).trans (hg 1 g p x₀)⟩
  let F (q : I × EquivariantMaps G P E) : EquivariantMaps G P E :=
    ⟨⟨fun p => D (q.1, p, q.2.1 p), by fun_prop⟩, by
      intro g p
      change D (q.1, g • p, q.2.1 (g • p)) = g • D (q.1, p, q.2.1 p)
      rw [q.2.2 g p, hg]⟩
  have hc : Continuous F := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : (I × EquivariantMaps G P E) × P =>
      D (z.1.1, z.2, z.1.2.1 z.2))
    have ev : Continuous (fun z : (I × EquivariantMaps G P E) × P => z.1.2.1 z.2) :=
      continuous_eval.comp ((continuous_subtype_val.comp continuous_fst.snd).prodMk continuous_snd)
    exact D.continuous.comp (continuous_fst.fst.prodMk (continuous_snd.prodMk ev))
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨c, ⟨{
    toContinuousMap := ⟨F, hc⟩
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro f
    exact Subtype.ext (ContinuousMap.ext fun p => h0 p (f.1 p))
  · intro f
    exact Subtype.ext (ContinuousMap.ext fun p => h1 p trivial (f.1 p) x₀)

end OMA.S_mse_380216.Proof

theorem OMA.solution : type_of% @OMA.S_mse_380216.main := by
  intro G B P E _ _ _ _ _ _ _ _ _ _ _ _ _ π hπ
  obtain ⟨x₀, ⟨H⟩⟩ := id_nullhomotopic E
  exact OMA.S_mse_380216.Proof.finish x₀ (OMA.S_mse_380216.Proof.globalCompression hπ x₀ H)
