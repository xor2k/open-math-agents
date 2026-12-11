import OMAStatements.S_mo_454455

theorem OMA.solution : type_of% @OMA.S_mo_454455.main := by
  intro H E A hA
  constructor
  · intro hsub
    by_contra hinf
    have hB : (E.std ⁻¹' A).Infinite := by
      intro hfin
      apply hinf
      have : A ⊆ E.std '' (E.std ⁻¹' A) := by
        intro a ha
        obtain ⟨r, rfl⟩ := hsub ha
        exact ⟨r, ha, rfl⟩
      exact (hfin.image _).subset this
    let e := hB.natEmbedding
    let r : ℕ → ℝ := fun k => (e k : ℝ)
    have hr : Function.Injective r := fun a b h => e.injective (Subtype.ext h)
    obtain ⟨x, hx⟩ := E.saturation (fun n => A ∩ E.star {y | ∃ k, n < k ∧ y = r k})
      (fun n => E.interInternal _ _ hA (E.starInternal _))
      (fun k => ⟨E.std (r (k+1)), fun n hn =>
        ⟨(e (k+1)).2, (E.transferMem _ _).2 ⟨k+1, by omega, rfl⟩⟩⟩)
    obtain ⟨s, rfl⟩ := hsub (hx 0).1
    obtain ⟨k, -, rfl⟩ := (E.transferMem _ _).1 (hx 0).2
    obtain ⟨j, hj, hjk⟩ := (E.transferMem _ _).1 (hx k).2
    have := hr hjk
    omega
  · intro p hp
    obtain ⟨y, hy⟩ := E.saturation (fun n => A ∩ E.star (OMA.S_mo_454455.punctured p n))
      (fun n => E.interInternal _ _ hA (E.starInternal _)) (fun k => by
        obtain ⟨x, hx, hxA⟩ := hp k
        refine ⟨E.std x, fun n hn => ⟨hxA, (E.transferMem _ _).2 ⟨hx.1, lt_of_lt_of_le hx.2 ?_⟩⟩⟩
        apply one_div_le_one_div_of_le (by positivity)
        have : (n:ℝ) ≤ k := by exact_mod_cast hn
        linarith)
    refine ⟨y, (hy 0).1, ?_, fun n => (hy n).2⟩
    rintro rfl
    exact ((E.transferMem _ _).1 (hy 0).2).1 rfl
