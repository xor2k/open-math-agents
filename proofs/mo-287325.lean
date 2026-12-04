import OMAStatements.S_mo_287325

open OMA.S_mo_287325

theorem OMA.solution : type_of% @OMA.S_mo_287325.main := by
  classical
  intro n hn
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro f hf
  have hm : (models f).card = 2 ^ n - 1 := by
    simpa [outputs] using hf
  let bad : Finset (Fin n → Bool) := Finset.univ \ models f
  have ht : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    simp
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  have hb : bad.card = 1 := by
    change (Finset.univ \ models f).card = 1
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), ht, hm]
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hb
  have hxb : x ∈ bad := by simp [hx]
  have hxm : x ∉ models f := (Finset.mem_sdiff.mp hxb).2
  simp only [models, Finset.mem_filter, Finset.mem_univ, true_and] at hxm
  push Not at hxm
  obtain ⟨c, hc, hfalse⟩ := hxm
  let vars : Finset (Fin n) := c.val.image Prod.fst
  have hvars : vars.card ≤ 3 := Finset.card_image_le.trans c.property
  obtain ⟨i, hi⟩ : ∃ i : Fin n, i ∉ vars := by
    by_contra! h
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ vars := fun j _ => h j
    have hcard := Finset.card_le_card hsub
    simp at hcard
    omega
  let y : Fin n → Bool := fun j => if j = i then !(x j) else x j
  have hy : y ∉ models f := by
    intro hym
    have hall := (Finset.mem_filter.mp hym).2
    obtain ⟨l, hl, heq⟩ := hall c hc
    have hli : l.1 ≠ i := by
      intro h
      exact hi (Finset.mem_image.mpr ⟨l, hl, h⟩)
    exact hfalse l hl (by simpa [y, hli] using heq)
  have hyb : y ∈ bad := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩
  have hyx : y = x := by simpa [hx] using hyb
  have hval := congrFun hyx i
  cases hxi : x i <;> simp [y, hxi] at hval
