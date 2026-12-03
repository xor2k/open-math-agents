import OMAStatements.S_mo_131787
import Mathlib

open OMA.S_mo_131787 in
theorem OMA.solution : type_of% @OMA.S_mo_131787.main := by
  intro α _ _ _ hchain S hS m
  classical
  have tri : ∀ x y z : α, x ⊓ y ⊓ z = x ⊓ y ∨ x ⊓ y ⊓ z = x ⊓ z := by
    intro x y z
    rcases hchain x |>.total (show x ⊓ y ∈ Set.Iic x from inf_le_left) (show x ⊓ z ∈ Set.Iic x from inf_le_left) with h | h
    · left; exact inf_eq_left.2 (h.trans inf_le_right)
    · right
      exact le_antisymm (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (le_inf h inf_le_right)
  have memT : ∀ (T : Finset α) (a b : α), a ∈ T → b ∈ T → a ⊓ b ∈ lcaStep T := by
    intro T a b ha hb
    simp only [lcaStep, Finset.mem_union, Finset.mem_image, Finset.mem_product]
    exact Or.inr ⟨(a, b), ⟨ha, hb⟩, rfl⟩
  have subT : ∀ (T : Finset α), T ⊆ lcaStep T := fun T => Finset.subset_union_left
  have memL : ∀ (T : Finset α) (u : α), u ∈ lcaStep T → u ∈ T ∨ ∃ a ∈ T, ∃ b ∈ T, u = a ⊓ b := by
    intro T u hu
    simp only [lcaStep, Finset.mem_union, Finset.mem_image, Finset.mem_product] at hu
    rcases hu with hu | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    · exact Or.inl hu
    · exact Or.inr ⟨a, ha, b, hb, rfl⟩
  have m2 : ∀ (T : Finset α) (u v : α), u ∈ lcaStep T → v ∈ T → u ⊓ v ∈ lcaStep T := by
    intro T u v hu hv
    rcases memL T u hu with h | ⟨a, ha, b, hb, rfl⟩
    · exact memT T u v h hv
    · rcases tri a b v with h | h
      · rw [h]; exact memT T a b ha hb
      · rw [h]; exact memT T a v ha hv
  have m3 : ∀ (T : Finset α) (u v : α), u ∈ lcaStep T → v ∈ lcaStep T → u ⊓ v ∈ lcaStep T := by
    intro T u v hu hv
    rcases memL T v hv with h | ⟨c, hc, d, hd, rfl⟩
    · exact m2 T u v hu h
    · rw [← inf_assoc]; exact m2 T _ d (m2 T u c hu hc) hd
  have closed : ∀ T : Finset α, lcaStep (lcaStep T) = lcaStep T := by
    intro T
    apply Finset.Subset.antisymm _ (subT _)
    intro z hz
    rcases memL _ z hz with h | ⟨a, ha, b, hb, rfl⟩
    · exact h
    · exact m3 T a b ha hb
  have bound : ∀ T : Finset α, T.Nonempty → (lcaStep T).card + 1 ≤ 2 * T.card := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp at hT
    | insert x T hx ih =>
      rcases T.eq_empty_or_nonempty with rfl | hTn
      · simp [lcaStep]
      · have ih := ih hTn
        obtain ⟨m, hmem, hmax⟩ := Finset.exists_maximal (hTn.image (fun s => x ⊓ s))
        obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.1 hmem
        have hle : ∀ s ∈ T, x ⊓ s ≤ x ⊓ s0 := by
          intro s hs
          rcases hchain x |>.total (show x ⊓ s ∈ Set.Iic x from inf_le_left) (show x ⊓ s0 ∈ Set.Iic x from inf_le_left) with h | h
          · exact h
          · exact hmax (Finset.mem_image_of_mem _ hs) h
        have claim : ∀ s ∈ T, x ⊓ s = x ⊓ s0 ∨ x ⊓ s ∈ lcaStep T := by
          intro s hs
          rcases hchain s0 |>.total (show x ⊓ s0 ∈ Set.Iic s0 from inf_le_right) (show s0 ⊓ s ∈ Set.Iic s0 from inf_le_left) with h | h
          · left
            exact le_antisymm (hle s hs) (le_inf inf_le_left (h.trans inf_le_right))
          · right
            have : x ⊓ s = s0 ⊓ s := le_antisymm (le_inf ((hle s hs).trans inf_le_right) inf_le_right)
              (le_inf (h.trans inf_le_left) inf_le_right)
            rw [this]; exact memT T s0 s hs0 hs
        have hsub : lcaStep (insert x T) ⊆ lcaStep T ∪ {x, x ⊓ s0} := by
          intro z hz
          rcases memL _ z hz with h | ⟨a, ha, b, hb, rfl⟩
          · rcases Finset.mem_insert.1 h with rfl | h
            · simp
            · exact Finset.mem_union_left _ (subT T h)
          · rcases Finset.mem_insert.1 ha with hax | ha' <;> rcases Finset.mem_insert.1 hb with hbx | hb'
            · rw [hax, hbx, inf_idem]; simp
            · rw [hax]
              rcases claim b hb' with h | h
              · simp [h]
              · exact Finset.mem_union_left _ h
            · rw [hbx, inf_comm a x]
              rcases claim a ha' with h | h
              · simp [h]
              · exact Finset.mem_union_left _ h
            · exact Finset.mem_union_left _ (memT T a b ha' hb')
        have := Finset.card_le_card hsub
        have h2 := Finset.card_union_le (lcaStep T) {x, x ⊓ s0}
        have h3 : ({x, x ⊓ s0} : Finset α).card ≤ 2 := Finset.card_le_two
        rw [Finset.card_insert_of_notMem hx]
        omega
  rcases m with _ | m
  · simp; have := hS.card_pos; omega
  · have : lcaStep^[m+1] S = lcaStep S := by
      induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply', ih, closed]
    rw [this]; have := bound S hS; omega
