import OMAStatements.S_mo_364816

namespace OMA.S_mo_364816

private theorem mem_tuples_of_forall_mem {α : Type} (values : List α) {n : ℕ}
    (f : Fin n → α) (hf : ∀ i, f i ∈ values) : f ∈ tuples values n := by
  induction n with
  | zero =>
    have h : f = Fin.elim0 := funext fun i => Fin.elim0 i
    simp [tuples, h]
  | succ n ih =>
    rw [tuples, List.mem_flatMap]
    exact ⟨f 0, hf 0, List.mem_map.mpr
      ⟨Fin.tail f, ih (Fin.tail f) (fun i => hf i.succ), Fin.cons_self_tail f⟩⟩

private theorem mem_candidates_iff {n : ℕ} {R : Relation n} {t : Table n} :
    t ∈ candidates R ↔ Valid R t := by
  have ht : t ∈ tuples (tuples [false, true] n) n :=
    mem_tuples_of_forall_mem _ t fun i =>
      mem_tuples_of_forall_mem _ (t i) fun j => by cases t i j <;> simp
  simp [candidates, ht]

private theorem iso_refl {n : ℕ} {R : Relation n} {d : Bool} (t : Table n) :
    Isomorphic R d t t :=
  ⟨Equiv.refl _, fun _ _ => rfl, fun _ _ _ _ _ => Iff.rfl⟩

private theorem iso_symm {n : ℕ} {R : Relation n} {d : Bool} {t u : Table n}
    (h : Isomorphic R d t u) : Isomorphic R d u t := by
  obtain ⟨σ, htable, hdata⟩ := h
  refine ⟨σ.symm, ?_, ?_⟩
  · intro a b
    simpa using (htable (σ.symm a) (σ.symm b)).symm
  · intro hd a b j m
    simpa using (hdata hd (σ.symm a) (σ.symm b) (σ.symm j) (σ.symm m)).symm

private theorem iso_trans {n : ℕ} {R : Relation n} {d : Bool} {t u v : Table n}
    (htu : Isomorphic R d t u) (huv : Isomorphic R d u v) : Isomorphic R d t v := by
  obtain ⟨σ, hσ, hRσ⟩ := htu
  obtain ⟨τ, hτ, hRτ⟩ := huv
  exact ⟨σ.trans τ, fun a b => (hσ a b).trans (hτ (σ a) (σ b)),
    fun hd a b j m => (hRσ hd a b j m).trans (hRτ hd (σ a) (σ b) (σ j) (σ m))⟩

private theorem first_iso_eq {n : ℕ} {R : Relation n} {d : Bool} {t u : Table n}
    (h : Isomorphic R d t u) :
    (candidates R).find? (fun v => decide (Isomorphic R d t v)) =
      (candidates R).find? (fun v => decide (Isomorphic R d u v)) := by
  apply List.find?_congr
  intro v _
  exact decide_eq_decide.mpr ⟨iso_trans (iso_symm h), iso_trans h⟩

private theorem mem_enumerate_iff {n : ℕ} {R : Relation n} {d : Bool} {t : Table n} :
    t ∈ enumerate R d ↔ Valid R t ∧
      (candidates R).find? (fun u => decide (Isomorphic R d t u)) = some t := by
  simp only [enumerate, List.mem_dedup, List.mem_filter, mem_candidates_iff, decide_eq_true_eq]

end OMA.S_mo_364816

open OMA.S_mo_364816 in
theorem OMA.solution : type_of% @OMA.S_mo_364816.main := by
  intro n R d
  refine ⟨List.nodup_dedup _, fun t ht => (mem_enumerate_iff.mp ht).1, ?_, ?_⟩
  · intro t ht
    have hex : ((candidates R).find? (fun u => decide (Isomorphic R d t u))).isSome :=
      List.find?_isSome.mpr ⟨t, mem_candidates_iff.mpr ht, decide_eq_true (iso_refl t)⟩
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hex
    have htest := List.find?_some hu
    have hiso : Isomorphic R d t u := of_decide_eq_true htest
    refine ⟨u, mem_enumerate_iff.mpr ⟨mem_candidates_iff.mp (List.mem_of_find?_eq_some hu),
      (first_iso_eq hiso).symm.trans hu⟩, hiso⟩
  · intro t ht u hu hiso
    exact Option.some.inj ((mem_enumerate_iff.mp ht).2.symm.trans
      ((first_iso_eq hiso).trans (mem_enumerate_iff.mp hu).2))
