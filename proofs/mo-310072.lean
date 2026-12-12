import OMAStatements.S_mo_310072
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_310072.main := by
  intro V _ _ G _ g b hgb hdeg h3 h1
  have hpart : (Finset.univ : Finset V) =
      (Finset.univ.filter (fun v : V => G.degree v = 3)) ∪
      (Finset.univ.filter (fun v : V => G.degree v = 1)) := by
    ext v
    simp [hdeg v]
  have hdisj : Disjoint
      (Finset.univ.filter (fun v : V => G.degree v = 3))
      (Finset.univ.filter (fun v : V => G.degree v = 1)) := by
    rw [Finset.disjoint_left]
    intro v hv3 hv1
    simp only [Finset.mem_filter] at hv3 hv1
    omega
  have hV : Fintype.card V = 2 * g + 2 * b - 2 := by
    change (Finset.univ : Finset V).card = _
    rw [hpart, Finset.card_union_of_disjoint hdisj, h3, h1]
    omega
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hsum2 : ∑ v : V, G.degree v =
      ∑ v ∈ Finset.univ.filter (fun v : V => G.degree v = 3), G.degree v +
      ∑ v ∈ Finset.univ.filter (fun v : V => G.degree v = 1), G.degree v := by
    rw [← Finset.sum_union hdisj, ← hpart]
  have hsum3 : ∑ v ∈ Finset.univ.filter (fun v : V => G.degree v = 3), G.degree v =
      3 * (2 * g + b - 2) := by
    rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)]
    simp [Finset.sum_const, h3, mul_comm]
  have hsum1 : ∑ v ∈ Finset.univ.filter (fun v : V => G.degree v = 1), G.degree v = b := by
    rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)]
    simp [Finset.sum_const, h1]
  have hE : G.edgeFinset.card = 3 * g + 2 * b - 3 := by
    omega
  refine ⟨hV, hE, ?_⟩
  omega
