import OMAStatements.S_mo_227120

open OMA.S_mo_227120

private theorem product_mem_rectangles {A B : Type*} [DecidableEq A] [DecidableEq B]
    {points : Finset (A × B)} {a : Finset A} {b : Finset B}
    (hne : (a ×ˢ b).Nonempty) (hsub : a ×ˢ b ⊆ points) :
    a ×ˢ b ∈ rectangles points := by
  have ha : a ⊆ points.image Prod.fst := by
    rw [← Finset.product_image_fst (s := a) hne.snd]
    exact Finset.image_subset_image hsub
  have hb : b ⊆ points.image Prod.snd := by
    rw [← Finset.product_image_snd (t := b) hne.fst]
    exact Finset.image_subset_image hsub
  unfold rectangles
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr
      ⟨(a, b), Finset.mk_mem_product (Finset.mem_powerset.mpr ha) (Finset.mem_powerset.mpr hb),
        rfl⟩, hne, hsub⟩

private theorem singleton_partition {A B : Type*} [DecidableEq A] [DecidableEq B]
    (points : Finset (A × B)) (partition : Bool) :
    ∃ family ⊆ rectangles points, feasible points partition family := by
  let family := points.image (fun p => ({p} : Finset (A × B)))
  refine ⟨family, ?_, ?_⟩
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
    -- adapted from `single` in proofs/mo-152058.lean
    have hprod : ({p.1} : Finset A) ×ˢ ({p.2} : Finset B) = {p} :=
      Finset.singleton_product_singleton
    rw [← hprod]
    apply product_mem_rectangles <;> rw [hprod] <;> simp [hp]
  · refine ⟨?_, ?_⟩
    · change (points.image fun p => ({p} : Finset (A × B))).biUnion id = points
      rw [Finset.image_biUnion]
      exact Finset.biUnion_singleton_eq_self
    · intro _ r hr s hs hrs
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.disjoint_singleton.mpr
        (fun h => hrs (congrArg (fun x => ({x} : Finset (A × B))) h))

private theorem mem_sizes_iff {A B : Type*} [DecidableEq A] [DecidableEq B]
    {points : Finset (A × B)} {partition : Bool} {n : ℕ} :
    n ∈ sizes points partition ↔
      ∃ family ⊆ rectangles points, feasible points partition family ∧ family.card = n := by
  simp only [sizes, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset, and_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_227120.main := by
  intro A B _ _ points partition
  obtain ⟨singletons, hsingletons, hfeasible⟩ := singleton_partition points partition
  have hne : (sizes points partition).Nonempty :=
    ⟨singletons.card, mem_sizes_iff.mpr ⟨singletons, hsingletons, hfeasible, rfl⟩⟩
  constructor
  · rw [minimum, dif_pos hne]
    exact mem_sizes_iff.mp (Finset.min'_mem _ hne)
  · intro family hproducts hfeas
    have hsub : family ⊆ rectangles points := by
      intro r hr
      obtain ⟨hrne, a, b, rfl⟩ := hproducts r hr
      apply product_mem_rectangles hrne
      intro p hp
      rw [← hfeas.1]
      exact Finset.mem_biUnion.mpr ⟨a ×ˢ b, hr, hp⟩
    have hmem : family.card ∈ sizes points partition :=
      mem_sizes_iff.mpr ⟨family, hsub, hfeas, rfl⟩
    rw [minimum, dif_pos hne]
    exact Finset.min'_le _ _ hmem
