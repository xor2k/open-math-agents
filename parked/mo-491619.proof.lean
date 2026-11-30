import OMAStatements.S_mo_491619
import Mathlib

namespace OMA.P_mo_491619

open Set Topology

/-- `A` is the image of an injective lower semicontinuous map on a second countable,
locally compact Hausdorff space. -/
def Good (A : Set ℝ) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y), SecondCountableTopology Y ∧ LocallyCompactSpace Y ∧
    T2Space Y ∧ ∃ g : Y → ℝ, Function.Injective g ∧ range g = A ∧ LowerSemicontinuous g

theorem transport (A : Set ℝ) (hA : Good A) :
    ∃ t : TopologicalSpace A, t ≤ OMA.S_mo_491619.rightOrderTop A ∧
      @SecondCountableTopology A t ∧ @LocallyCompactSpace A t ∧ @T2Space A t := by
  obtain ⟨Y, τ, h1, h2, h3, g, hinj, hrange, hlsc⟩ := hA
  let e : Y → A := fun y => ⟨g y, hrange ▸ ⟨y, rfl⟩⟩
  have he : Function.Bijective e := by
    refine ⟨fun y y' h => hinj (congrArg Subtype.val h), fun a => ?_⟩
    obtain ⟨y, hy⟩ : a.1 ∈ range g := hrange ▸ a.2
    exact ⟨y, Subtype.ext hy⟩
  let E := Equiv.ofBijective e he
  let t : TopologicalSpace A := TopologicalSpace.induced E.symm τ
  let H : @Homeomorph A Y t τ :=
    @Equiv.toHomeomorphOfIsInducing A Y t τ E.symm (IsInducing.induced _)
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · apply le_generateFrom
    rintro s ⟨a, rfl⟩
    refine ⟨g ⁻¹' Ioi a.1, hlsc.isOpen_preimage a.1, ?_⟩
    ext x
    have : g (E.symm x) = x.1 := congrArg Subtype.val (E.apply_symm_apply x)
    simp [this]
  · exact @Homeomorph.secondCountableTopology A Y t τ h1 H
  · exact @IsOpenEmbedding.locallyCompactSpace A Y t τ h2 _ (@Homeomorph.isOpenEmbedding A Y t τ H)
  · exact @IsEmbedding.t2Space A Y t τ h3 _ (@Homeomorph.isEmbedding A Y t τ H)

theorem good_of_countable (A : Set ℝ) (hA : A.Countable) : Good A := by
  have : Countable A := hA.to_subtype
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, Subtype.val,
    Subtype.val_injective, Subtype.range_coe, continuous_of_discreteTopology.lowerSemicontinuous⟩

theorem lc_sum {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [LocallyCompactSpace X]
    [LocallyCompactSpace Y] : LocallyCompactSpace (X ⊕ Y) := by
  refine ⟨?_⟩
  rintro (x | y) n hn
  · rw [nhds_inl] at hn
    obtain ⟨s, hs, hsn, hsc⟩ := local_compact_nhds hn
    exact ⟨Sum.inl '' s, IsOpenEmbedding.inl.image_mem_nhds.2 hs,
      by rintro _ ⟨z, hz, rfl⟩; exact hsn hz, hsc.image continuous_inl⟩
  · rw [nhds_inr] at hn
    obtain ⟨s, hs, hsn, hsc⟩ := local_compact_nhds hn
    exact ⟨Sum.inr '' s, IsOpenEmbedding.inr.image_mem_nhds.2 hs,
      by rintro _ ⟨z, hz, rfl⟩; exact hsn hz, hsc.image continuous_inr⟩

theorem good_union (A B : Set ℝ) (hAB : Disjoint A B) (hA : Good A) (hB : Good B) :
    Good (A ∪ B) := by
  obtain ⟨Y, τ, h1, h2, h3, g, hinj, hrange, hlsc⟩ := hA
  obtain ⟨Y', τ', h1', h2', h3', g', hinj', hrange', hlsc'⟩ := hB
  refine ⟨Y ⊕ Y', inferInstance, inferInstance, lc_sum, inferInstance, Sum.elim g g',
    ?_, ?_, ?_⟩
  · refine hinj.sumElim hinj' fun a b h => ?_
    have ha : g a ∈ A := hrange ▸ ⟨a, rfl⟩
    have hb : g' b ∈ B := hrange' ▸ ⟨b, rfl⟩
    exact Set.disjoint_left.1 hAB ha (h ▸ hb)
  · rw [Set.Sum.elim_range, hrange, hrange']
  · rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro y
    rw [isOpen_sum_iff]
    exact ⟨hlsc.isOpen_preimage y, hlsc'.isOpen_preimage y⟩

/-- Points of `A` that are not condensation points of `A` from the left. -/
def leftBad (A : Set ℝ) : Set ℝ := {a ∈ A | ∃ ε > 0, (A ∩ Ioo (a - ε) a).Countable}

theorem leftBad_countable (A : Set ℝ) : (leftBad A).Countable := by
  have hsub : leftBad A ⊆ ⋃ q : ℚ, {a ∈ A | (q : ℝ) < a ∧ (A ∩ Ioo (q : ℝ) a).Countable} := by
    rintro a ⟨ha, ε, hε, hc⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a - ε < a by linarith)
    refine mem_iUnion.2 ⟨q, ha, hq2, hc.mono ?_⟩
    exact inter_subset_inter_right _ (Ioo_subset_Ioo_left hq1.le)
  refine Countable.mono hsub (countable_iUnion fun q => ?_)
  set S := {a ∈ A | (q : ℝ) < a ∧ (A ∩ Ioo (q : ℝ) a).Countable}
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun a : S => Ioo (q : ℝ) a.1) (fun _ => isOpen_Ioo)
  have h1 : S ⊆ (⋃ a ∈ T, A ∩ Ioo (q : ℝ) (a : S).1) ∪ {a ∈ S | ∀ b ∈ S, b ≤ a} := by
    intro a ha
    by_cases hmax : ∀ b ∈ S, b ≤ a
    · exact Or.inr ⟨ha, hmax⟩
    · push Not at hmax
      obtain ⟨b, hb, hab⟩ := hmax
      left
      have : a ∈ ⋃ i : S, Ioo (q : ℝ) i.1 := mem_iUnion.2 ⟨⟨b, hb⟩, ha.2.1, hab⟩
      rw [← hT] at this
      obtain ⟨i, hi, hai⟩ := mem_iUnion₂.1 this
      exact mem_iUnion₂.2 ⟨i, hi, ha.1, hai⟩
  refine Countable.mono h1 (Countable.union ?_ ?_)
  · exact hTc.biUnion fun i _ => i.2.2.2
  · refine Subsingleton.countable fun a ha b hb => le_antisymm (hb.2 a ha.1) (ha.2 b hb.1)

/-- Sub-lemma (NOT PROVED HERE, standard descriptive set theory): a refinement of the
Lusin–Souslin representation (Kechris, Classical DST 7.9 and 13.7). Every Borel set `B ⊆ ℝ` is the
continuous injective image of a closed subset `F` of Baire space, and the construction can be
arranged so that the image of every nonempty cylinder of positive length has a least element
(when building the Lusin scheme of `F_σ` pieces, split each piece `P` without minimum along a
sequence `s_k ∈ P` decreasing to `inf P` into the pieces `P ∩ [s_(k+1), s_k)` and `P ∩ [s_0, ∞)`). -/
theorem lusin_souslin_min (B : Set ℝ) (hB : MeasurableSet B) :
    ∃ (F : Set (ℕ → ℕ)) (π : (ℕ → ℕ) → ℝ), IsClosed F ∧ ContinuousOn π F ∧ InjOn π F ∧
      π '' F = B ∧ ∀ n, 0 < n → ∀ x ∈ F, ∃ y ∈ F, (∀ i < n, y i = x i) ∧
        ∀ z ∈ F, (∀ i < n, z i = x i) → π y ≤ π z := by
  sorry

/-- Sub-lemma (NOT PROVED HERE): the compactification-with-lower-labels step. Code each
first-level subtree of `F` into Cantor space by `(n_0, n_1, ...) ↦ 0^(n_0) 1 0^(n_1) 1 ...`; its
closure `K` adds one point `e_t` for each node `t` with infinitely many children. Give `e_t` a
label `ℓ t ∈ D` with `m_t - 2^(-|t|) < ℓ t < m_t` (where `m_t` is the minimum of `π` on the
cylinder of `t`, which lies in `B`), strictly increasing along the tree and injective
(possible since `D` accumulates from the left at every point of `B`). Then `π` extended by `ℓ`
is injective and lower semicontinuous on the compact metrizable `K`; the unused points of `D`
are added as isolated points. -/
theorem coding (B D : Set ℝ) (hBD : Disjoint B D) (hD : D.Countable)
    (hdense : ∀ b ∈ B, ∀ ε > 0, (D ∩ Ioo (b - ε) b).Nonempty)
    (F : Set (ℕ → ℕ)) (π : (ℕ → ℕ) → ℝ) (hF : IsClosed F) (hπ : ContinuousOn π F)
    (hinj : InjOn π F) (himg : π '' F = B)
    (hmin : ∀ n, 0 < n → ∀ x ∈ F, ∃ y ∈ F, (∀ i < n, y i = x i) ∧
        ∀ z ∈ F, (∀ i < n, z i = x i) → π y ≤ π z) :
    Good (B ∪ D) := by
  sorry

theorem core (A : Set ℝ) (hA : MeasurableSet A)
    (hcond : ∀ a ∈ A, ∀ ε > 0, ¬ (A ∩ Ioo (a - ε) a).Countable) : Good A := by
  classical
  let pick : ℚ × ℚ → Set ℝ := fun pq =>
    if h : (A ∩ Ioo (pq.1 : ℝ) pq.2).Nonempty then {h.some} else ∅
  let D : Set ℝ := ⋃ pq, pick pq
  have hDc : D.Countable := by
    refine countable_iUnion fun pq => ?_
    by_cases h : (A ∩ Ioo (pq.1 : ℝ) pq.2).Nonempty
    · simp only [pick, dif_pos h, countable_singleton]
    · simp only [pick, dif_neg h, countable_empty]
  have hpick : ∀ pq, pick pq ⊆ A ∩ Ioo (pq.1 : ℝ) pq.2 := by
    intro pq
    by_cases h : (A ∩ Ioo (pq.1 : ℝ) pq.2).Nonempty
    · simp only [pick, dif_pos h, singleton_subset_iff]
      exact h.some_mem
    · simp only [pick, dif_neg h, empty_subset]
  have hDA : D ⊆ A := iUnion_subset fun pq => (hpick pq).trans inter_subset_left
  have hdense : ∀ b ∈ A \ D, ∀ ε > 0, (D ∩ Ioo (b - ε) b).Nonempty := by
    intro b hb ε hε
    have hne0 : (A ∩ Ioo (b - ε) b).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      exact hcond b hb.1 ε hε (h ▸ countable_empty)
    obtain ⟨c, hcA, hc1, hc2⟩ := hne0
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hc1
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hc2
    have hne : (A ∩ Ioo ((p, q).1 : ℝ) (p, q).2).Nonempty := ⟨c, hcA, hp2, hq1⟩
    have hmem : hne.some ∈ pick (p, q) := by simp only [pick, dif_pos hne, mem_singleton_iff]
    have h2 := hpick (p, q) hmem
    exact ⟨hne.some, mem_iUnion.2 ⟨(p, q), hmem⟩, hp1.trans h2.2.1, h2.2.2.trans hq2⟩
  obtain ⟨F, π, hF, hπ, hinj, himg, hmin⟩ := lusin_souslin_min (A \ D) (hA.diff hDc.measurableSet)
  have h := coding (A \ D) D disjoint_sdiff_left hDc hdense F π hF hπ hinj himg hmin
  rwa [sdiff_union_self, union_eq_left.2 hDA] at h

theorem good_of_measurable (A : Set ℝ) (hA : MeasurableSet A) : Good A := by
  have hc := leftBad_countable A
  have hsplit : A = (A \ leftBad A) ∪ leftBad A := by
    rw [sdiff_union_self, union_eq_left.2 (fun x hx => hx.1)]
  rw [hsplit]
  refine good_union _ _ disjoint_sdiff_left ?_ (good_of_countable _ hc)
  refine core _ (hA.diff hc.measurableSet) ?_
  intro a ha ε hε hcount
  apply ha.2
  refine ⟨ha.1, ε, hε, ?_⟩
  refine (hcount.union (hc.mono (inter_subset_left (t := Ioo (a - ε) a)))).mono ?_
  intro x hx
  by_cases hxb : x ∈ leftBad A
  · exact Or.inr ⟨hxb, hx.2⟩
  · exact Or.inl ⟨⟨hx.1, hxb⟩, hx.2⟩

end OMA.P_mo_491619

theorem OMA.solution : type_of% @OMA.S_mo_491619.main := fun A hA =>
  OMA.P_mo_491619.transport A (OMA.P_mo_491619.good_of_measurable A hA)
