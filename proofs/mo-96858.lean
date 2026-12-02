import OMAStatements.S_mo_96858

open OMA.S_mo_96858
open scoped BigOperators

open Classical in
/-- Vertices in the same equitable cell have equal neighbour counts into each coarser cell. -/
private theorem count_coarser_cell {V : Type} [Fintype V] {G : SimpleGraph V}
    {τ σ : Setoid V} (hτ : Equitable G τ) (hτσ : τ ≤ σ) {v w : V} (hvw : τ v w) (u : V) :
    ((G.neighborFinset v).filter (fun x => σ u x)).card =
      ((G.neighborFinset w).filter (fun x => σ u x)).card := by
  let q := Quotient.mk τ
  let cells := (Finset.univ.filter (fun x => σ u x)).image q
  have mem_cells (x : V) : q x ∈ cells ↔ σ u x := by
    simp only [cells, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨y, hy, hyx⟩ => σ.trans' hy (hτσ (Quotient.exact hyx)), fun hx => ⟨x, hx, rfl⟩⟩
  have card_eq_sum (z : V) :
      ((G.neighborFinset z).filter (fun x => σ u x)).card =
        ∑ c ∈ cells, ((G.neighborFinset z).filter (fun x => q x = c)).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact congrArg Finset.card (Finset.filter_congr fun x _ => (mem_cells x).symm)
  rw [card_eq_sum v, card_eq_sum w]
  refine Finset.sum_congr rfl fun c _ => ?_
  induction c using Quotient.inductionOn with
  | _ y =>
    have filter_fiber (z : V) :
        (G.neighborFinset z).filter (fun x => q x = Quotient.mk τ y) =
          (G.neighborFinset z).filter (fun x => τ y x) :=
      Finset.filter_congr fun _ _ => Quotient.eq.trans τ.comm'
    rw [filter_fiber v, filter_fiber w]
    exact hτ v w hvw y

/-- The join of all equitable refinements gives the coarsest one
(McKay, *Practical Graph Isomorphism*, §2.3). -/
theorem OMA.solution : type_of% @OMA.S_mo_96858.main := by
  classical
  intro V _ G π
  let refinements : Set (Setoid V) := {τ | Equitable G τ ∧ τ ≤ π}
  let σ := sSup refinements
  have below_σ (τ : Setoid V) (hτ : Equitable G τ) (hτπ : τ ≤ π) : τ ≤ σ :=
    le_sSup (show τ ∈ refinements from ⟨hτ, hτπ⟩)
  have below_π : σ ≤ π := sSup_le fun _ hτ => hτ.2
  have equitable_σ : Equitable G σ := by
    intro v w hvw u
    let count (z : V) := ((G.neighborFinset z).filter (fun x => σ u x)).card
    have hker : σ ≤ Setoid.ker count := by
      apply sSup_le
      intro τ hτ a b hab
      exact count_coarser_cell hτ.1 (below_σ τ hτ.1 hτ.2) hab u
    exact hker hvw
  refine ⟨σ, ⟨equitable_σ, below_π, below_σ⟩, ?_⟩
  intro τ hτ
  exact le_antisymm (below_σ τ hτ.1 hτ.2.1) (hτ.2.2 σ equitable_σ below_π)
