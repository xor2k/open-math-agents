import OMAStatements.S_mo_23734

open Set OMA.S_mo_23734
open scoped Function

private theorem mem_transported_pair {X : Type} [TopologicalSpace X]
    (h : X ≃ₜ X) {E : Set (X × X)} {x y : X} :
    (h x, h y) ∈ (h.prodCongr h) '' E ↔ (x, y) ∈ E :=
  (h.prodCongr h).injective.mem_set_image (a := (x, y))

private theorem mem_transported_plaque {X : Type} [TopologicalSpace X]
    {T T' h : X ≃ₜ X} (hc : Function.Semiconj h T T')
    {E : Set (X × X)} {s : Set X} {x y : X} :
    h y ∈ plaque T' ((h.prodCongr h) '' E) (h '' s) (h x) ↔ y ∈ plaque T E s x := by
  change (h y ∈ h '' s ∧ _) ↔ (y ∈ s ∧ _)
  refine and_congr h.injective.mem_set_image (forall_congr' fun n ↦ ?_)
  rw [← hc.iterate_right n x, ← hc.iterate_right n y]
  exact mem_transported_pair h

theorem OMA.solution : type_of% @OMA.S_mo_23734.main := by
  intro X _ T T' h hc k E R hScale hPartition
  have hcInv : Function.Semiconj h T.symm T'.symm :=
    hc.inverses_right T.apply_symm_apply T'.symm_apply_apply
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hOpen, hDiag, hSymm, hExp⟩ := hScale
    refine ⟨(h.prodCongr h).isOpen_image.2 hOpen, ?_, ?_, ?_⟩
    · intro x
      obtain ⟨a, rfl⟩ := h.surjective x
      exact (mem_transported_pair h).2 (hDiag a)
    · intro x y
      obtain ⟨a, rfl⟩ := h.surjective x
      obtain ⟨b, rfl⟩ := h.surjective y
      intro hab
      exact (mem_transported_pair h).2 (hSymm a b ((mem_transported_pair h).1 hab))
    · intro x y
      obtain ⟨a, rfl⟩ := h.surjective x
      obtain ⟨b, rfl⟩ := h.surjective y
      rw [← image_univ_of_surjective h.surjective]
      intro hs hu
      exact congrArg h (hExp a b ((mem_transported_plaque hc).1 hs)
        ((mem_transported_plaque hcInv).1 hu))
  · obtain ⟨hCover, hRegular, hDisjoint, hRectangle, hMarkov⟩ := hPartition
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x
      obtain ⟨a, rfl⟩ := h.surjective x
      obtain ⟨i, hi⟩ := hCover a
      exact ⟨i, mem_image_of_mem h hi⟩
    · intro i
      obtain ⟨hne, hreg⟩ := hRegular i
      refine ⟨hne.image h, ?_⟩
      rw [← h.image_interior, ← h.image_closure, hreg]
    · intro i j hij
      rw [← h.image_interior, ← h.image_interior]
      exact disjoint_image_of_injective h.injective (hDisjoint i j hij)
    · rintro i _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      obtain ⟨hxy, hBracket⟩ := hRectangle i x hx y hy
      refine ⟨(mem_transported_pair h).2 hxy, ?_⟩
      exact (h.toEquiv.existsUnique_congr fun _ ↦
        (and_congr (mem_transported_plaque hc) (mem_transported_plaque hcInv)).symm).1 hBracket
    · intro i j x hx hTx
      obtain ⟨a, rfl⟩ := h.surjective x
      rw [← h.image_interior] at hx hTx
      rw [← hc a] at hTx ⊢
      obtain ⟨hStable, hUnstable⟩ := hMarkov i j a
        (h.injective.mem_set_image.1 hx) (h.injective.mem_set_image.1 hTx)
      constructor
      · intro y hy
        obtain ⟨b, rfl⟩ := h.surjective y
        rw [← hc b]
        exact (mem_transported_plaque hc).2 (hStable b ((mem_transported_plaque hc).1 hy))
      · intro y hy
        obtain ⟨b, rfl⟩ := h.surjective y
        rw [← hcInv b]
        exact (mem_transported_plaque hcInv).2 (hUnstable b ((mem_transported_plaque hcInv).1 hy))
  · intro δ hδ hclose i
    apply Metric.hausdorffDist_le_of_mem_dist hδ
    · intro x hx
      exact ⟨h x, mem_image_of_mem h hx, hclose x⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, (dist_comm (h x) x).trans_le (hclose x)⟩
