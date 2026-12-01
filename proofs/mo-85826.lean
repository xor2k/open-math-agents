import OMAStatements.S_mo_85826

open OMA.S_mo_85826 (degreeOf)

namespace OMA

/-- Each allowed sum of the labels on opposite sides gives a perfect matching.
The graph construction is adapted from `ofOriented` in
Erdos642.erdos_642.variants.upper_bound_n_log_pow_eight.lean. -/
private def cyclicBipartite {n : ℕ} (k : ℕ) : SimpleGraph (ZMod n ⊕ ZMod n) :=
  SimpleGraph.fromRel fun
    | .inl x, .inr y => (x + y).val < k
    | _, _ => False

private theorem degree_cyclicBipartite {n : ℕ} [NeZero n] (k : Fin (n + 1))
    (v : ZMod n ⊕ ZMod n) : degreeOf (cyclicBipartite k.val) v = k.val := by
  have val_add_sub (x : ZMod n) (i : Fin k.val) :
      (x + ((i.val : ZMod n) - x)).val = i.val := by
    rw [add_comm x, sub_add_cancel, ZMod.val_natCast,
      Nat.mod_eq_of_lt (i.isLt.trans_le (Nat.le_of_lt_succ k.isLt))]
  have adjacent_iff (x y : ZMod n) :
      (x + y).val < k.val ↔ ∃ i : Fin k.val, (i.val : ZMod n) - x = y := by
    constructor
    · intro h
      refine ⟨⟨(x + y).val, h⟩, ?_⟩
      change ((x + y).val : ZMod n) - x = y
      rw [ZMod.natCast_zmod_val, add_comm x y, add_sub_cancel_right]
    · rintro ⟨i, rfl⟩
      rw [val_add_sub]
      exact i.isLt
  have card_range (x : ZMod n) {f : ZMod n → ZMod n ⊕ ZMod n}
      (hf : Function.Injective f) :
      Nat.card (Set.range fun i : Fin k.val => f ((i.val : ZMod n) - x)) = k.val := by
    rw [Nat.card_range_of_injective, Nat.card_fin]
    intro i j hij
    apply Fin.ext
    simpa only [val_add_sub] using congrArg (fun y : ZMod n => (x + y).val) (hf hij)
  unfold degreeOf
  cases v with
  | inl x =>
    have neighbors : (cyclicBipartite k.val).neighborSet (.inl x) =
        Set.range (fun i : Fin k.val => Sum.inr ((i.val : ZMod n) - x)) := by
      ext w
      cases w <;> simp [cyclicBipartite, SimpleGraph.neighborSet, Set.mem_range, adjacent_iff]
    rw [neighbors]
    exact card_range x Sum.inr_injective
  | inr x =>
    have neighbors : (cyclicBipartite k.val).neighborSet (.inr x) =
        Set.range (fun i : Fin k.val => Sum.inl ((i.val : ZMod n) - x)) := by
      ext w
      cases w with
      | inl y =>
        simpa [cyclicBipartite, SimpleGraph.neighborSet, Set.mem_range, add_comm y x]
          using adjacent_iff x y
      | inr y => simp [cyclicBipartite, SimpleGraph.neighborSet, Set.mem_range]
    rw [neighbors]
    exact card_range x Sum.inl_injective

private theorem cyclicBipartite_le {n : ℕ} (k : ℕ) :
    cyclicBipartite (n := n) k ≤ completeBipartiteGraph (ZMod n) (ZMod n) := by
  intro v w
  cases v <;> cases w <;> simp [cyclicBipartite, completeBipartiteGraph]

end OMA

/-- Sample a degree and then draw uniformly from the bipartite graphs with that constant degree. -/
theorem OMA.solution : type_of% @OMA.S_mo_85826.main := by
  intro n _ p
  classical
  let Regular (k : Fin (n + 1)) :=
    {G : SimpleGraph (ZMod n ⊕ ZMod n) //
      G ≤ completeBipartiteGraph (ZMod n) (ZMod n) ∧ ∀ v, degreeOf G v = k.val}
  let sample (k : Fin (n + 1)) : PMF (SimpleGraph (ZMod n ⊕ ZMod n)) := by
    letI : Fintype (Regular k) := Fintype.ofFinite _
    letI : Nonempty (Regular k) :=
      ⟨⟨cyclicBipartite k.val, cyclicBipartite_le k.val, degree_cyclicBipartite k⟩⟩
    exact (PMF.uniformOfFintype (Regular k)).map Subtype.val
  refine ⟨p.bind sample, fun v => ?_⟩
  rw [PMF.map_bind]
  have degree_sample (k : Fin (n + 1)) : (sample k).map (degreeOf · v) = PMF.pure k.val := by
    dsimp only [sample]
    have degree_const : (degreeOf · v) ∘ (Subtype.val : Regular k → _) =
        Function.const (Regular k) k.val := by
      funext G
      exact G.property.2 v
    rw [PMF.map_comp, degree_const, PMF.map_const]
  simp_rw [degree_sample]
  rfl
