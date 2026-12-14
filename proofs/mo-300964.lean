import OMAStatements.S_mo_300964

open Set TopologicalSpace OMA.S_mo_300964
namespace CoverProof

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma sigmaMenger {S : Set Y} (h : OMA.S_mo_300964.IsSigmaCompact S) : IsMenger S := by
  classical
  obtain ⟨K, hk, rfl⟩ := h
  intro U hu
  have aux (n : ℕ) : ∃ t : Finset (Set Y), (t : Set (Set Y)) ⊆ U n ∧
      K n ⊆ ⋃ V ∈ t, V := by
    obtain ⟨b, hb, hfin, hc⟩ := (hk n).elim_finite_subcover_image
      (b := U n) (c := fun V => V) (hu n).1 ((subset_iUnion K n).trans (hu n).2)
    exact ⟨hfin.toFinset, by simpa using hb, by simpa using hc⟩
  choose F hf hc using aux
  exact ⟨F, hf, iUnion_mono hc⟩

lemma mengerLindelof {S : Set Y} (h : IsMenger S) : IsLindelof S := by
  apply isLindelof_iff_countable_subcover.mpr
  intro ι U ho hc
  obtain ⟨F, hf, hcov⟩ := h (fun _ => range U) (by
    intro n
    constructor
    · rintro _ ⟨i, rfl⟩
      exact ho i
    · simpa using hc)
  let A := ⋃ n, (F n : Set (Set Y))
  have ha : A.Countable := countable_iUnion fun n => (F n).countable_toSet
  have aux (v : A) : ∃ i, U i = v.val := by
    obtain ⟨n, hn⟩ := mem_iUnion.mp v.property
    exact hf n hn
  choose g hg using aux
  let := ha.to_subtype
  refine ⟨range g, countable_range g, ?_⟩
  intro y hy
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hcov hy)
  obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.mp hn
  let a : A := ⟨v, mem_iUnion.mpr ⟨n, hv⟩⟩
  exact mem_iUnion₂.mpr ⟨g a, mem_range_self a, by rw [hg a]; exact hyv⟩

lemma pull {f : X → Y} {S : Set X} (hf : Continuous f) {U : ℕ → Set (Set Y)}
    (hu : ∀ n, (∀ V ∈ U n, IsOpen V) ∧ f '' S ⊆ ⋃ V ∈ U n, V) (n : ℕ) :
    (∀ W ∈ (fun V => f ⁻¹' V) '' U n, IsOpen W) ∧
      S ⊆ ⋃ W ∈ (fun V => f ⁻¹' V) '' U n, W := by
  constructor
  · rintro _ ⟨V, hv, rfl⟩
    exact ((hu n).1 V hv).preimage hf
  · intro x hx
    obtain ⟨V, hv, hm⟩ := mem_iUnion₂.mp ((hu n).2 (mem_image_of_mem f hx))
    exact mem_iUnion₂.mpr ⟨_, ⟨V, hv, rfl⟩, hm⟩

lemma imageMenger {f : X → Y} {S : Set X} (hf : Continuous f) (h : IsMenger S) :
    IsMenger (f '' S) := by
  classical
  intro U hu
  obtain ⟨F, hF, hc⟩ := h _ (pull hf hu)
  have aux (n : ℕ) (W : Set X) (hw : W ∈ F n) :
      ∃ V ∈ U n, f ⁻¹' V = W := hF n hw
  choose! g hg he using aux
  refine ⟨fun n => (F n).image (g n), ?_, ?_⟩
  · intro n V hv
    obtain ⟨W, hw, rfl⟩ := Finset.mem_image.mp hv
    exact hg n W hw
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hc hx)
    obtain ⟨W, hw, hm⟩ := mem_iUnion₂.mp hn
    refine mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨g n W, Finset.mem_image_of_mem _ hw, ?_⟩⟩
    change x ∈ f ⁻¹' g n W
    rwa [he n W hw]

variable {T : Type} [Preorder T]

lemma thin (hccc : HasCCC T) (D : Set T) :
    ∃ A : Set T, A.Countable ∧ A ⊆ D ∧ ∀ p ∈ D, ∃ a ∈ A, ∃ r, r ≤ p ∧ r ≤ a := by
  let C := {A : Set T | A ⊆ D ∧ IsForcingAntichain A}
  have bound : ∀ c ⊆ C, IsChain (· ⊆ ·) c → ∃ ub ∈ C, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨sUnion_subset fun s hs => (hc hs).1, ?_⟩,
      fun s hs => subset_sUnion_of_mem hs⟩
    intro p hp q hq hne
    obtain ⟨s, hs, hps⟩ := mem_sUnion.mp hp
    obtain ⟨t, ht, hqt⟩ := mem_sUnion.mp hq
    rcases hch.directedOn s hs t ht with ⟨u, hu, hsu, htu⟩
    exact (hc hu).2 p (hsu hps) q (htu hqt) hne
  obtain ⟨A, ⟨had, ha⟩, hmax⟩ := zorn_subset C bound
  refine ⟨A, hccc A ha, had, ?_⟩
  intro p hp
  by_contra hn
  have hins : insert p A ∈ C := by
    refine ⟨insert_subset hp had, ?_⟩
    intro x hx y hy hne h
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact hne rfl
    · exact hn ⟨y, hy, h⟩
    · obtain ⟨r, hr, hr'⟩ := h
      exact hn ⟨x, hx, r, hr', hr⟩
    · exact ha x hx y hy hne h
  have hpA : p ∈ A := hmax hins (subset_insert p A) (mem_insert p A)
  exact hn ⟨p, hpA, p, le_rfl, le_rfl⟩

omit [TopologicalSpace Y] in
lemma select {ι : Type} (V : ι → Set Y) (cond : ι → T) (hccc : HasCCC T)
    (B : Set Y) : ∃ J : Set ι, J.Countable ∧
      ∀ p : T, (∃ i, p ≤ cond i ∧ B ⊆ V i) →
        ∃ r, r ≤ p ∧ ∃ j ∈ J, r ≤ cond j ∧ B ⊆ V j := by
  obtain ⟨A, ha, had, hc⟩ := thin hccc {p | ∃ i, p ≤ cond i ∧ B ⊆ V i}
  have aux (a : A) : ∃ i, a.val ≤ cond i ∧ B ⊆ V i := had a.property
  choose g hg hb using aux
  let := ha.to_subtype
  refine ⟨range g, countable_range g, ?_⟩
  intro p hp
  obtain ⟨a, ha', r, hr, hra⟩ := hc p hp
  let b : A := ⟨a, ha'⟩
  exact ⟨r, hr, g b, mem_range_self b, hra.trans (hg b), hb b⟩

end CoverProof

open CoverProof

theorem OMA.solution : type_of% @OMA.S_mo_300964.main := by
  classical
  refine ⟨?_, ?_, fun _ _ _ S => HereditarilyLindelofSpace.isLindelof S, ?_⟩
  · intro Y _ S
    refine ⟨fun h => sigmaMenger ⟨fun _ => S, fun _ => h, (iUnion_const (ι := ℕ) S).symm⟩,
      sigmaMenger, ?_, mengerLindelof⟩
    intro h U hu
    obtain ⟨V, hv, hc⟩ := h U hu
    refine ⟨fun n => {V n}, ?_, by simpa using hc⟩
    intro n W hw
    have e : W = V n := Finset.mem_singleton.mp hw
    exact e.symm ▸ hv n
  · intro X Y _ _ f S hf
    refine ⟨?_, ?_, imageMenger hf, fun hs => hs.image hf⟩
    · rintro ⟨K, hk, rfl⟩
      exact ⟨fun n => f '' K n, fun n => (hk n).image hf, image_iUnion⟩
    · intro h U hu
      obtain ⟨W, hw, hc⟩ := h _ (pull hf hu)
      have aux (n : ℕ) : ∃ V ∈ U n, f ⁻¹' V = W n := hw n
      choose V hv he using aux
      refine ⟨V, hv, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hc hx)
      refine mem_iUnion.mpr ⟨n, ?_⟩
      change x ∈ f ⁻¹' V n
      rwa [he n]
  · intro T _ Y _ _ S ι V cond hccc ho hd
    choose J hj hs using CoverProof.select V cond hccc
    refine ⟨⋃ B ∈ countableBasis Y, J B,
      (countable_countableBasis Y).biUnion (fun B _ => hj B), ?_⟩
    intro y hy q
    obtain ⟨p, hp, i, hi, hiy⟩ := hd y hy q
    obtain ⟨B, hb, hyb, hbi⟩ :=
      (isBasis_countableBasis Y).exists_subset_of_mem_open hiy (ho i)
    obtain ⟨r, hr, j, hjb, hrj, hbj⟩ := hs B p ⟨i, hi, hbi⟩
    exact ⟨r, hr.trans hp, j, mem_iUnion₂.mpr ⟨B, hb, hjb⟩, hrj, hbj hyb⟩
