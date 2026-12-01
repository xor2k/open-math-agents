import OMAStatements.S_arxiv_1810_13406

open OMA.S_arxiv_1810_13406

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_13406.main := by
  classical
  intro E V edges src dst label n hEdge
  let q := Ideal.Quotient.mk (vertexIdeal edges src dst label n)
  -- The cut after k contains the edges from vertices at most k to vertices above k.
  let cut (k : ℕ) := edges.filter (fun e => src e ≤ k ∧ k < dst e)
  have cut_zero : cut 0 = outgoing edges src 0 := by
    ext e
    simp only [cut, outgoing, Finset.mem_filter]
    constructor
    · rintro ⟨he, hs, _⟩
      exact ⟨he, Nat.le_zero.mp hs⟩
    · rintro ⟨he, hs⟩
      have h := (hEdge e he).1
      exact ⟨he, by omega, by omega⟩
  have cut_end : cut n = incoming edges dst (n + 1) := by
    ext e
    simp only [cut, incoming, Finset.mem_filter]
    constructor
    · rintro ⟨he, _, hd⟩
      have h := (hEdge e he).2
      exact ⟨he, by omega⟩
    · rintro ⟨he, hd⟩
      have h := (hEdge e he).1
      exact ⟨he, by omega, by omega⟩
  have cut_step (k : ℕ) (hk : k + 1 ≤ n) :
      q (edgeProduct label (cut k)) = q (edgeProduct label (cut (k + 1))) := by
    let across := edges.filter (fun e => src e ≤ k ∧ k + 1 < dst e)
    have before : cut k = incoming edges dst (k + 1) ∪ across := by
      ext e
      simp only [cut, incoming, across, Finset.mem_union, Finset.mem_filter]
      by_cases he : e ∈ edges
      · simp only [he, true_and]
        have h := (hEdge e he).1
        omega
      · simp [he]
    have after : cut (k + 1) = outgoing edges src (k + 1) ∪ across := by
      ext e
      simp only [cut, outgoing, across, Finset.mem_union, Finset.mem_filter]
      by_cases he : e ∈ edges
      · simp only [he, true_and]
        have h := (hEdge e he).1
        omega
      · simp [he]
    have disjoint_in : Disjoint (incoming edges dst (k + 1)) across := by
      rw [Finset.disjoint_left]
      simp only [incoming, across, Finset.mem_filter]
      rintro e ⟨_, hd⟩ ⟨_, _, hgt⟩
      omega
    have disjoint_out : Disjoint (outgoing edges src (k + 1)) across := by
      rw [Finset.disjoint_left]
      simp only [outgoing, across, Finset.mem_filter]
      rintro e ⟨_, hs⟩ ⟨_, hle, _⟩
      omega
    have vertex_eq :
        q (edgeProduct label (incoming edges dst (k + 1))) =
          q (edgeProduct label (outgoing edges src (k + 1))) := by
      apply Ideal.Quotient.eq.mpr
      exact Ideal.subset_span ⟨k + 1, Nat.zero_lt_succ k, hk, rfl⟩
    rw [before, after]
    simp only [edgeProduct] at vertex_eq
    simp only [edgeProduct, Finset.prod_union disjoint_in, Finset.prod_union disjoint_out,
      map_mul, vertex_eq]
  have cut_const (k : ℕ) (hk : k ≤ n) :
      q (edgeProduct label (cut 0)) = q (edgeProduct label (cut k)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      exact (ih (Nat.le_of_succ_le hk)).trans (cut_step k hk)
  simpa only [cut_zero, cut_end] using cut_const n le_rfl
