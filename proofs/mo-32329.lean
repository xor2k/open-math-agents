import OMAStatements.S_mo_32329
import Mathlib.Algebra.Group.Nat.Even

theorem OMA.solution : type_of% @OMA.S_mo_32329.main := by
  classical
  intro S
  let e := S.orderEmbOfFin (k := S.card) rfl
  have mem (i : Fin S.card) : e i ∈ S := (S.orderIsoOfFin rfl i).property
  dsimp only
  rw [Nat.even_iff]
  constructor
  · intro he
    let P := fun x : ℕ => ∃ j : Fin S.card, e j = x ∧ j.val % 2 = 0
    have hp (i : Fin S.card) : P (e i) ↔ i.val % 2 = 0 := by
      constructor
      · rintro ⟨j, hj, hj'⟩
        exact e.injective hj ▸ hj'
      · exact fun h => ⟨i, rfl, h⟩
    refine ⟨S.filter P, S.filter (fun x => ¬ P x), ?_, ?_, ?_, ?_, ?_⟩
    · refine Finset.disjoint_left.mpr fun x hx hy => ?_
      exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
    · ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h : P x <;> simp [h]
    · intro h
      exact Finset.mem_filter.mpr ⟨mem _, (hp ⟨0, h⟩).mpr rfl⟩
    · intro h
      refine Finset.mem_filter.mpr ⟨mem _, ?_⟩
      change ¬ P (e ⟨S.card - 1, _⟩)
      rw [hp]
      dsimp
      omega
    · intro i h
      change e ⟨i, _⟩ ∈ S.filter P ↔ e ⟨i + 1, h⟩ ∈ S.filter (fun x => ¬ P x)
      simp only [Finset.mem_filter, mem, true_and, hp]
      omega
  · rintro ⟨A, B, hd, hu, first, last, alt⟩
    have comp (i : Fin S.card) : e i ∈ A ↔ e i ∉ B := by
      have hi : e i ∈ A ∪ B := by rw [hu]; exact mem i
      rw [Finset.mem_union] at hi
      exact ⟨fun ha => Finset.disjoint_left.mp hd ha, fun hb => hi.resolve_right hb⟩
    have parity (i : ℕ) (h : i < S.card) : e ⟨i, h⟩ ∈ A ↔ i % 2 = 0 := by
      induction i with
      | zero => exact iff_of_true (first h) rfl
      | succ i ih =>
        have step : e ⟨i, Nat.lt_of_succ_lt h⟩ ∈ A ↔ e ⟨i + 1, h⟩ ∈ B := alt i h
        rw [comp, ← step, ih]
        omega
    by_cases h : 0 < S.card
    · have hn := mt (parity (S.card - 1) (Nat.sub_lt h Nat.one_pos)).mpr
        (fun ha => Finset.disjoint_left.mp hd ha (last h))
      omega
    · omega
