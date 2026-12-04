import OMAStatements.S_arxiv_2505_16529
open OMA.S_arxiv_2505_16529

namespace OMA.TraceCount

def elements : Finset Mat :=
  {1, a, b, a * a, a * b, b * a, a * a * a, a * a * b,
    a * b * a, b * a * b, a * a * a * a, a * a * a * b,
    a * a * b * a, a * b * a * b, a * a * a * a * b, a * a * b * a * b}

lemma a_mem : a ∈ G :=
  Submonoid.subset_closure (by simp)

lemma b_mem : b ∈ G :=
  Submonoid.subset_closure (by simp)

lemma elements_subset : (elements : Set Mat) ⊆ G := by
  simp only [elements, Finset.coe_insert, Finset.coe_singleton,
    Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
  repeat' first | constructor | exact G.one_mem | exact a_mem | exact b_mem | apply G.mul_mem

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma mul_mem_elements : ∀ x ∈ elements, x * a ∈ elements ∧ x * b ∈ elements := by
  decide

def preservers : Submonoid Mat where
  carrier := {m | ∀ x ∈ elements, x * m ∈ elements}
  one_mem' := by simp
  mul_mem' := by
    intro m n hm hn x hx
    rw [← mul_assoc]
    exact hn _ (hm _ hx)

lemma coe_G : (G : Set Mat) = elements := by
  have h : G ≤ preservers := Submonoid.closure_le.mpr (by
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨fun x hx => (mul_mem_elements x hx).1, fun x hx => (mul_mem_elements x hx).2⟩)
  apply Set.Subset.antisymm _ elements_subset
  intro m hm
  have hh : ∀ x ∈ elements, x * m ∈ elements := h hm
  change m ∈ elements
  simpa only [one_mul] using hh 1 (by decide)

def traceZero : Finset Mat :=
  elements.filter fun x => Matrix.trace x = 0

lemma trace_eq : {m ∈ (G : Set Mat) | Matrix.trace m = 0} = (traceZero : Set Mat) := by
  ext m
  rw [coe_G]
  simp [traceZero]

lemma card_elements : elements.card = 16 := by decide

lemma card_trace_zero : traceZero.card = 12 := by decide

end OMA.TraceCount

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_16529.main := by
  open OMA.TraceCount in
  rw [trace_eq, coe_G, Set.ncard_coe_finset, Set.ncard_coe_finset,
    card_trace_zero, card_elements]
