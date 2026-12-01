import OMAStatements.S_mo_442871

open OMA.S_mo_442871

private def restrictWord (N : ℕ) (x : ℕ → Fin 3) : Fin N → Fin 3 :=
  fun k => x k

private def HasBlockPair {N : ℕ} (x : Fin N → Fin 3) : Prop :=
  ∃ i j : ℕ, ∃ (_hi : 0 < i) (hij : i < j) (hjN : 2 * j < N),
    (block x i (by omega)).Sublist (block x j hjN)

private def streamBlock (x : ℕ → Fin 3) (i : ℕ) : List (Fin 3) :=
  List.ofFn (fun k : Fin (i + 1) => x (i + k))

private lemma infinite_pair (x : ℕ → Fin 3) :
    ∃ i j : ℕ, 0 < i ∧ i < j ∧ (streamBlock x i).Sublist (streamBlock x j) := by
  have alphabet : (Set.univ : Set (Fin 3)).PartiallyWellOrderedOn (· = ·) :=
    Set.finite_univ.partiallyWellOrderedOn
  have words := alphabet.partiallyWellOrderedOn_sublistForall₂ (· = ·)
  obtain ⟨i, j, hij, h⟩ := words.exists_lt (f := fun n => streamBlock x (n + 1)) (by simp)
  obtain ⟨l, hl, hsub⟩ := List.sublistForall₂_iff.mp h
  rw [List.forall₂_eq_eq_eq] at hl
  exact ⟨i + 1, j + 1, Nat.succ_pos _, Nat.succ_lt_succ hij, hl.symm ▸ hsub⟩

theorem OMA.solution : type_of% @OMA.S_mo_442871.main := by
  let U (N : ℕ) : Set (ℕ → Fin 3) := restrictWord N ⁻¹' {w | HasBlockPair w}
  have hopen (N : ℕ) : IsOpen (U N) := by
    have hcont : Continuous (restrictWord N) :=
      continuous_pi fun (k : Fin N) => continuous_apply (k : ℕ)
    exact (isOpen_discrete {w : Fin N → Fin 3 | HasBlockPair w}).preimage hcont
  have hcover : Set.univ ⊆ ⋃ N, U N := by
    intro x _
    obtain ⟨i, j, hi, hij, hsub⟩ := infinite_pair x
    exact Set.mem_iUnion.mpr ⟨2 * j + 1, i, j, hi, hij, Nat.lt_succ_self _, hsub⟩
  have hmono : Monotone U := by
    intro m n hmn x hx
    obtain ⟨i, j, hi, hij, hjm, hsub⟩ := hx
    exact ⟨i, j, hi, hij, hjm.trans_le hmn, hsub⟩
  obtain ⟨N, hN⟩ := isCompact_univ.elim_directed_cover U hopen hcover
    (fun m n => ⟨max m n, hmono (le_max_left _ _), hmono (le_max_right _ _)⟩)
  refine ⟨N, fun x => ?_⟩
  let y (k : ℕ) : Fin 3 := if hk : k < N then x ⟨k, hk⟩ else 0
  have hy : restrictWord N y = x := funext fun k => dif_pos k.isLt
  have hg : HasBlockPair (restrictWord N y) := hN (Set.mem_univ y)
  rw [hy] at hg
  exact hg
