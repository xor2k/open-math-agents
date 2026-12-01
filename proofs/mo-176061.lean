import OMAStatements.S_mo_176061

open Finset Relation OMA.S_mo_176061

namespace OMA.P_mo_176061

private theorem mem_inversions {n : ℕ} (p : Equiv.Perm (Fin n)) (a b : Fin n) :
    (a, b) ∈ inversions p ↔ a < b ∧ p.symm b < p.symm a := by
  simp [inversions]

private theorem adjacent_swap_lt {n : ℕ} {i j x y : Fin n}
    (hadj : j.val = i.val + 1) (hrev : ¬ (x = j ∧ y = i)) :
    Equiv.swap i j y < Equiv.swap i j x ↔ y < x ∨ (x = i ∧ y = j) := by
  have hij : i < j := Fin.lt_def.mpr (by omega)
  have hne := hij.ne
  have hne' := hij.ne'
  by_cases hxi : x = i <;> by_cases hxj : x = j <;>
    by_cases hyi : y = i <;> by_cases hyj : y = j <;>
    simp_all [Equiv.swap_apply_def] <;>
    simp only [Fin.lt_def, ← Fin.val_inj] at * <;> omega

/-- Swapping an increasing adjacent pair adds exactly its inversion. -/
private theorem inversions_swap {n : ℕ} (p : Equiv.Perm (Fin n)) {i j : Fin n}
    (hadj : j.val = i.val + 1) (hinc : p i < p j) :
    inversions ((Equiv.swap i j).trans p) = insert (p i, p j) (inversions p) := by
  ext ⟨a, b⟩
  simp only [mem_inversions, mem_insert, Prod.mk.injEq, Equiv.symm_trans,
    Equiv.trans_apply, Equiv.symm_swap]
  by_cases hab : a < b
  · have hrev : ¬ (p.symm a = j ∧ p.symm b = i) := by
      rintro ⟨ha, hb⟩
      have ha' := congrArg p ha
      have hb' := congrArg p hb
      simp only [Equiv.apply_symm_apply] at ha' hb'
      rw [ha', hb'] at hab
      exact hinc.not_gt hab
    rw [adjacent_swap_lt hadj hrev]
    simp only [hab, true_and, Equiv.symm_apply_eq]
    exact or_comm
  · have hpair : ¬ (a = p i ∧ b = p j) := by
      rintro ⟨rfl, rfl⟩
      exact hab hinc
    simp [hab, hpair]

private theorem descends_ssubset {n : ℕ} {p q : Equiv.Perm (Fin n)}
    (h : descends p q) : inversions p ⊂ inversions q := by
  obtain ⟨i, j, hadj, hinc, rfl⟩ := h
  rw [inversions_swap p hadj hinc]
  apply ssubset_insert
  have hij : i < j := Fin.lt_def.mpr (by omega)
  simpa [mem_inversions, hinc] using hij.not_gt

/-- Two different orders of the values disagree on some neighboring pair in the first order. -/
private theorem exists_reversed_adjacent {n : ℕ} (p q : Equiv.Perm (Fin n))
    (hne : p ≠ q) :
    ∃ i j : Fin n, j.val = i.val + 1 ∧ q.symm (p j) < q.symm (p i) := by
  by_contra! h
  let f := p.trans q.symm
  have hmono : StrictMono f := by
    cases n with
    | zero => intro i; exact Fin.elim0 i
    | succ n =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      exact lt_of_le_of_ne (h i.castSucc i.succ rfl)
        (fun heq => Fin.castSucc_lt_succ.ne (f.injective heq))
  apply hne
  apply Equiv.ext
  intro i
  have hi : q.symm (p i) = i := hmono.apply_eq
  simpa only [Equiv.apply_symm_apply] using congrArg q hi

/-- Under inclusion, a neighboring disagreement can be swapped while preserving inclusion. -/
private theorem step_toward {n : ℕ} {p q : Equiv.Perm (Fin n)}
    (hsub : inversions p ⊆ inversions q) (hne : p ≠ q) :
    ∃ r, descends p r ∧ inversions r ⊆ inversions q := by
  obtain ⟨i, j, hadj, hrev⟩ := exists_reversed_adjacent p q hne
  have hinc : p i < p j := by
    have hij : i < j := Fin.lt_def.mpr (by omega)
    rcases (p.injective.ne hij.ne).lt_or_gt with h | h
    · exact h
    · have hmem : (p j, p i) ∈ inversions p := (mem_inversions p _ _).2
        ⟨h, by simpa only [Equiv.symm_apply_apply] using hij⟩
      exact (hrev.not_gt ((mem_inversions q _ _).1 (hsub hmem)).2).elim
  refine ⟨(Equiv.swap i j).trans p, ⟨i, j, hadj, hinc, rfl⟩, ?_⟩
  rw [inversions_swap p hadj hinc, insert_subset_iff]
  exact ⟨(mem_inversions q _ _).2 ⟨hinc, hrev⟩, hsub⟩

/-- Induct on the number of target inversions that are still missing. -/
private theorem reaches_of_subset {n : ℕ} (q : Equiv.Perm (Fin n)) :
    ∀ p, inversions p ⊆ inversions q → p = q ∨ TransGen descends p q := by
  intro s
  refine (measure fun p : Equiv.Perm (Fin n) =>
    (inversions q).card - (inversions p).card).wf.induction
      (C := fun p => inversions p ⊆ inversions q → p = q ∨ TransGen descends p q) s ?_
  intro p ih hpq
  by_cases heq : p = q
  · exact Or.inl heq
  obtain ⟨r, hstep, hrq⟩ := step_toward hpq heq
  have hlt := card_lt_card (descends_ssubset hstep)
  have hle := card_le_card hrq
  have hrec := ih r (show (inversions q).card - (inversions r).card <
    (inversions q).card - (inversions p).card by omega) hrq
  refine Or.inr ?_
  rcases hrec with rfl | hreach
  · exact TransGen.single hstep
  · exact TransGen.head hstep hreach

private theorem comparable_iff {n : ℕ} (p q : Equiv.Perm (Fin n)) :
    TransGen descends p q ↔ inversions p ⊂ inversions q := by
  constructor
  · intro h
    induction h with
    | single h => exact descends_ssubset h
    | tail _ h ih => exact ih.trans (descends_ssubset h)
  · intro h
    obtain ⟨hsub, hne⟩ := Finset.ssubset_iff_subset_ne.mp h
    exact (reaches_of_subset q p hsub).resolve_left (fun heq => hne (congrArg inversions heq))

/-- adapted from `card_filter_univ_eq_natCard_subtype` in Erdos920.erdos_920.variants.lower_bound_k_ge_5.R1.H1.lean -/
private theorem card_filter_univ_eq_natCard_subtype {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    (univ.filter p).card = Nat.card {x : α // p x} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

end OMA.P_mo_176061

open OMA.P_mo_176061

theorem OMA.solution : type_of% @OMA.S_mo_176061.main := by
  intro n
  constructor
  · exact comparable_iff
  · let α := Equiv.Perm (Fin n) × Equiv.Perm (Fin n)
    let e : {pq : α // TransGen descends pq.1 pq.2} ≃
        {pq : α // inversions pq.1 ⊂ inversions pq.2} :=
      Equiv.subtypeEquivRight fun pq => comparable_iff pq.1 pq.2
    rw [Nat.card_congr e]
    exact (card_filter_univ_eq_natCard_subtype _).symm
