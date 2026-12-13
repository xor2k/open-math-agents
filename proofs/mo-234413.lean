import OMAStatements.S_mo_234413

open OMA.S_mo_234413

private theorem conj_prod {G : Type} [Group G] (h : G) (l : List G) :
    (l.map fun x => h * x * h⁻¹).prod = h * l.prod * h⁻¹ := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.prod_cons]
    simp [mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_234413.main := by
  intro G inst S hs hc gen
  have shortest (g : G) : ∃ l : List G, l.length = wordNorm S g ∧
      (∀ x ∈ l, x ∈ S) ∧ l.prod = g := by
    obtain ⟨l, hl, hp⟩ := gen g
    exact Nat.sInf_mem (s := {n : ℕ | ∃ w : List G, w.length = n ∧
      (∀ x ∈ w, x ∈ S) ∧ w.prod = g}) ⟨l.length, l, rfl, hl, hp⟩
  have bound (g : G) (l : List G) (hl : ∀ x ∈ l, x ∈ S) (hp : l.prod = g) :
      wordNorm S g ≤ l.length := by
    unfold wordNorm
    exact Nat.sInf_le ⟨l, rfl, hl, hp⟩
  have inv_le (g : G) : wordNorm S g⁻¹ ≤ wordNorm S g := by
    obtain ⟨l, hn, hl, hp⟩ := shortest g
    rw [← hn]
    refine (bound _ (l.map fun x => x⁻¹).reverse ?_ ?_).trans (by simp)
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
      exact hs y (hl y hy)
    · rw [← List.prod_inv_reverse, hp]
  have conj_le (g h : G) : wordNorm S (h * g * h⁻¹) ≤ wordNorm S g := by
    obtain ⟨l, hn, hl, hp⟩ := shortest g
    rw [← hn]
    refine (bound _ (l.map fun x => h * x * h⁻¹) ?_ ?_).trans (by simp)
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hc y (hl y hy) h
    · rw [conj_prod, hp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    constructor
    · intro hz
      obtain ⟨l, hn, _, hp⟩ := shortest g
      have he := List.length_eq_zero_iff.mp (hn.trans hz)
      simpa [he] using hp.symm
    · rintro rfl
      exact Nat.eq_zero_of_le_zero (bound 1 [] (by simp) rfl)
  · intro g
    exact le_antisymm (inv_le g) (by simpa using inv_le g⁻¹)
  · intro g h
    obtain ⟨l, hn, hl, hp⟩ := shortest g
    obtain ⟨r, hm, hr, hq⟩ := shortest h
    rw [← hn, ← hm, ← List.length_append]
    apply bound
    · intro x hx
      exact (List.mem_append.mp hx).elim (hl x) (hr x)
    · rw [List.prod_append, hp, hq]
  · intro g h
    apply le_antisymm (conj_le g h)
    simpa [mul_assoc] using conj_le (h * g * h⁻¹) h⁻¹
