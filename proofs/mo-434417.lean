import OMAStatements.S_mo_434417

open OMA.S_mo_434417

theorem OMA.solution : type_of% @OMA.S_mo_434417.main := by
  intro n G
  classical
  constructor
  · rintro ⟨l, r, hnonempty, hadj⟩
    -- Sort the left endpoints (adapted from `exists_antitone_perm` in
    -- ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.variants.pokrovskiy.lean).
    let e := Tuple.sort l
    have hsorted : Monotone (l ∘ e) := Tuple.monotone_sort l
    -- The last left endpoint at or before the right endpoint gives the cutoff.
    let candidates (i : Fin n) := Finset.univ.filter (fun j => l (e j) ≤ r (e i))
    have hi (i : Fin n) : i ∈ candidates i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnonempty (e i)⟩
    let cutoff (i : Fin n) := (candidates i).max' ⟨i, hi i⟩
    refine ⟨e, cutoff, fun i => Finset.le_max' _ _ (hi i), ?_⟩
    intro i j hij
    have hleft : l (e i) ≤ r (e j) := (hsorted hij.le).trans (hnonempty (e j))
    rw [hadj _ _ (fun h => hij.ne (e.injective h)), and_iff_right hleft]
    constructor
    · intro hj
      exact Finset.le_max' (candidates i) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    · intro hj
      have hcutoff : cutoff i ∈ candidates i := Finset.max'_mem _ _
      exact (hsorted hj).trans (Finset.mem_filter.mp hcutoff).2
  · rintro ⟨e, cutoff, hnonempty, hrows⟩
    -- Give vertex e i the closed interval from i to its cutoff.
    let index (i : Fin n) : ℝ := (i.val : ℝ)
    have index_le (i j : Fin n) : index i ≤ index j ↔ i ≤ j :=
      Nat.cast_le.trans Fin.val_fin_le
    have hordered (i j : Fin n) (hij : i < j) :
        G.Adj (e i) (e j) ↔ index i ≤ index (cutoff j) ∧ index j ≤ index (cutoff i) := by
      rw [index_le, index_le, and_iff_right (hij.le.trans (hnonempty j)), hrows i j hij]
    refine ⟨fun v => index (e.symm v), fun v => index (cutoff (e.symm v)),
      fun v => (index_le _ _).mpr (hnonempty (e.symm v)), ?_⟩
    intro x y hxy
    have hne : e.symm x ≠ e.symm y := fun h => hxy (e.symm.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simpa only [Equiv.apply_symm_apply] using hordered _ _ hlt
    · rw [G.adj_comm x y, and_comm]
      simpa only [Equiv.apply_symm_apply] using hordered _ _ hgt
