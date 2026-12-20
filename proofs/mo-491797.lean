import OMAStatements.S_mo_491797

open Set Filter Topology OMA.S_mo_491797
open scoped ContDiff
noncomputable section
namespace OMA_Helpers

abbrev T := AddCircle (1 : ℝ)
abbrev M := T × ℝ
abbrev V := Fin 1 → ℝ

def e : V ≃L[ℝ] ℝ := ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ)

def arc (a : ℝ) : OpenPartialHomeomorph ℝ T :=
  AddCircle.openPartialHomeomorphCoe (1 : ℝ) a

def chart (a : ℝ) : OpenPartialHomeomorph M (Coord 1) :=
  ((arc a).symm.trans e.symm.toHomeomorph.toOpenPartialHomeomorph).prod
    (OpenPartialHomeomorph.refl ℝ)

lemma common (x y : M) : ∃ a, x ∈ (chart a).source ∧ y ∈ (chart a).source := by
  have : Infinite (Ico (0 : ℝ) (0 + 1)) :=
    infinite_coe_iff.mpr (Ico_infinite (by norm_num))
  have : Infinite T := Infinite.of_injective _ (AddCircle.equivIco (1 : ℝ) 0).symm.injective
  obtain ⟨z, hz⟩ := (Set.finite_singleton y.1).insert x.1 |>.exists_notMem
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective z
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hz
  exact ⟨a, ⟨⟨Ne.symm hz.1, trivial⟩, trivial⟩, ⟨⟨Ne.symm hz.2, trivial⟩, trivial⟩⟩

lemma circleInf (x : T) : Infinite (FundamentalGroup T x) := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective x
  let f := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).fundamentalGroupEquiv
    (x := x) ⟨a, ha⟩
  have : Infinite (AddSubgroup.zmultiples (1 : ℝ)) := by
    exact Infinite.of_injective (fun n : ℤ => (⟨n • (1 : ℝ), n, rfl⟩ :
      AddSubgroup.zmultiples (1 : ℝ))) (by
        intro n m h
        simpa using congrArg Subtype.val h)
  exact Infinite.of_injective _ (f.symm.injective.comp
    (MulOpposite.op_injective.comp Multiplicative.ofAdd.injective))

lemma smooth (i j : ℝ) : ContDiffOn ℝ ∞ ((chart i).symm.trans (chart j))
    ((chart i).symm.trans (chart j)).source := by
  intro z hz
  have h : (↑(e z.1) : T) ∈ (arc j).target := hz.2.1.1
  let d := (arc j).symm (↑(e z.1) : T) - e z.1
  have hd : (↑d : T) = 0 := by
    rw [show d = _ - e z.1 from rfl, AddCircle.coe_sub, sub_eq_zero]
    exact (arc j).right_inv h
  let g : Coord 1 → ℝ := fun w => e w.1 + d
  have hg : ContDiff ℝ ∞ g := (e.contDiff.comp contDiff_fst).add contDiff_const
  have hz' : g z ∈ (arc j).source := by
    simpa [g, d] using (arc j).map_target h
  have hs : ContDiff ℝ ∞ (fun w : Coord 1 => (e.symm (g w), w.2)) :=
    (e.symm.contDiff.comp hg).prodMk contDiff_snd
  apply ContDiffAt.contDiffWithinAt
  apply hs.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hg.continuous.continuousAt.preimage_mem_nhds
    ((arc j).open_source.mem_nhds hz')] with w hw
  change (e.symm ((arc j).symm (↑(e w.1) : T)), w.2) = (e.symm (g w), w.2)
  have he : (arc j) (g w) = (↑(e w.1) : T) := by
    change (↑(e w.1 + d) : T) = _
    rw [AddCircle.coe_add, hd, add_zero]
  rw [← he, (arc j).left_inv hw]

def F : OrientedFoliation 1 M where
  Index := ℝ
  chart := chart
  covers x := (common x x).imp fun _ h => h.1
  box a := by
    refine ⟨e ⁻¹' Ioo a (a + 1), univ, (convex_Ioo a (a + 1)).linear_preimage e.toLinearMap, ?_⟩
    ext z
    change ((z.1 ∈ (univ : Set V) ∧ e z.1 ∈ Ioo a (a+1)) ∧ z.2 ∈ (univ : Set ℝ)) ↔ _
    simp
  smooth := smooth
  transverse _ _ _ _ := ⟨univ, id, univ_mem, strictMono_id.strictMonoOn _, fun _ _ => rfl⟩

lemma mem (x y : M) : y ∈ F.leaf x ↔ x.2 = y.2 := by
  constructor
  · intro h
    change Relation.EqvGen F.SamePlaque x y at h
    induction h with
    | rel _ _ h => obtain ⟨_, _, _, he⟩ := h; exact he
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h k => exact h.trans k
  · intro h
    obtain ⟨a, ha, hb⟩ := common x y
    exact Relation.EqvGen.rel _ _ ⟨a, ha, hb, h⟩

lemma compact (x : M) : F.IsCompactLeaf x := by
  constructor
  · have he : F.leaf x = Set.range (fun t : T => (t, x.2)) := by
      ext y
      rw [mem]
      exact ⟨fun h => ⟨y.1, Prod.ext rfl h⟩, by rintro ⟨t, rfl⟩; rfl⟩
    rw [he]
    exact isCompact_range (continuous_id.prodMk continuous_const)
  · intro y hy
    obtain ⟨i, hi⟩ := F.covers y
    refine ⟨i, _, (F.chart i).open_source.mem_nhds hi, Subset.rfl, fun z _ => ?_⟩
    change z ∈ F.leaf x ↔ z.2 = y.2
    rw [mem, (mem x y).mp hy, eq_comm]

lemma leafInf (x : M) : Infinite (FundamentalGroup (F.leaf x)
    (⟨x, Relation.EqvGen.refl x⟩ : F.leaf x)) := by
  let s : C(T, F.leaf x) := ⟨fun t => ⟨(t, x.2), (mem _ _).mpr rfl⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩
  let p : C(F.leaf x, T) := ⟨fun y => y.val.1, continuous_subtype_val.fst⟩
  have := circleInf x.1
  apply Infinite.of_injective (FundamentalGroup.map s x.1)
  apply Function.LeftInverse.injective (g := FundamentalGroup.map p (s x.1))
  intro q
  induction q using Quotient.inductionOn
  rfl

end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491797.main) := by
  intro h
  obtain ⟨x, _, hf⟩ := h 1 M F compact
  exact (leafInf x).not_finite hf
