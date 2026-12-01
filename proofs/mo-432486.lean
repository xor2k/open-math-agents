import OMAStatements.S_mo_432486

namespace OMA.S_mo_432486

private def leftmost : Term → ℕ
  | .var i => i
  | .pow a _ => leftmost a
  | _ => 0

private theorem evaluate_nat {t : Term} (ht : ExpOnly t) {v : ℕ → ℕ}
    (hv : ∀ i, 0 < v i) :
    0 < evaluate naturalOperations v t ∧
      (evaluate naturalOperations v t = 1 ↔ v (leftmost t) = 1) := by
  induction ht with
  | var i => exact ⟨hv i, Iff.rfl⟩
  | @pow a b _ _ iha ihb =>
    change 0 < evaluate naturalOperations v a ^ evaluate naturalOperations v b ∧
      (evaluate naturalOperations v a ^ evaluate naturalOperations v b = 1 ↔
        v (leftmost a) = 1)
    exact ⟨pow_pos iha.1 _,
      (pow_eq_one_iff_of_nonneg (Nat.zero_le _) ihb.1.ne').trans iha.2⟩

/-- Positive assignments distinguish the leftmost variable of an exponentiation term. -/
private theorem leftmost_eq {s t : Term} (hs : ExpOnly s) (ht : ExpOnly t)
    (h : Satisfies naturalOperations s t) : leftmost s = leftmost t := by
  let v : ℕ → ℕ := fun i => if i = leftmost s then 1 else 2
  have hv (i : ℕ) : 0 < v i := by
    dsimp [v]
    split <;> decide
  have hₛ : evaluate naturalOperations v s = 1 := (evaluate_nat hs hv).2.mpr (by simp [v])
  have hₜ : v (leftmost t) = 1 := (evaluate_nat ht hv).2.mp ((h v).symm.trans hₛ)
  by_contra hne
  simp [v, Ne.symm hne] at hₜ

private theorem evaluate_ring {α : Type} [CommRing α] {t : Term} (ht : ExpOnly t)
    (v : ℕ → α) : evaluate (ringOperations α) v t = v (leftmost t) := by
  induction ht with
  | var _ => rfl
  | pow _ _ iha _ => exact iha

private theorem ring_expModel (α : Type) [CommRing α] : ExpModel (ringOperations α) := by
  intro s t hs ht h v
  rw [evaluate_ring hs, evaluate_ring ht, leftmost_eq hs ht h]

private def cancelEquation : Term × Term :=
  (.var 0, .add (.add (.var 0) (.var 1)) (.neg (.var 1)))

private def encodeLaw (s t : Term) : Term × Term :=
  (.var 0, .add (.add s (.neg t)) (.var 0))

private def unpacking : Set (Term × Term) :=
  {e | e = cancelEquation ∨
    ∃ s t, RingOnly s ∧ RingOnly t ∧ RingLaw s t ∧ e = encodeLaw s t}

private theorem ring_satisfies_unpacking (α : Type) [CommRing α] :
    ∀ e ∈ unpacking, Satisfies (ringOperations α) e.1 e.2 := by
  intro e he
  rcases he with rfl | ⟨s, t, _, _, h, rfl⟩
  · intro v
    change v 0 = (v 0 + v 1) + -v 1
    rw [add_assoc, add_neg_cancel, add_zero]
  · intro v
    change v 0 = (evaluate (ringOperations α) v s + -evaluate (ringOperations α) v t) + v 0
    rw [h α v, add_neg_cancel, zero_add]

private theorem right_add_injective {α : Type} {op : Operations α}
    (h : Satisfies op cancelEquation.1 cancelEquation.2) (b : α) :
    Function.Injective (fun a => op.add a b) := by
  have hInv : Function.LeftInverse (fun a => op.add a (op.neg b)) (fun a => op.add a b) := by
    intro a
    simpa [cancelEquation, evaluate] using (h (fun i => if i = 0 then a else b)).symm
  exact hInv.injective

/-- Comparing the encodings of `s = t` and `t = t` permits two right cancellations. -/
private theorem unpacking_recovers {α : Type} {op : Operations α}
    (hop : ∀ e ∈ unpacking, Satisfies op e.1 e.2) {s t : Term}
    (hs : RingOnly s) (ht : RingOnly t) (hst : RingLaw s t) : Satisfies op s t := by
  have cancel (b : α) := right_add_injective (hop cancelEquation (Or.inl rfl)) b
  have he : encodeLaw s t ∈ unpacking := Or.inr ⟨s, t, hs, ht, hst, rfl⟩
  have hrefl : encodeLaw t t ∈ unpacking := Or.inr ⟨t, t, ht, ht, fun _ _ _ => rfl, rfl⟩
  intro v
  have h := (hop _ he v).symm.trans (hop _ hrefl v)
  change op.add (op.add (evaluate op v s) (op.neg (evaluate op v t))) (v 0) =
    op.add (op.add (evaluate op v t) (op.neg (evaluate op v t))) (v 0) at h
  exact cancel _ (cancel _ h)

end OMA.S_mo_432486

open OMA.S_mo_432486 in
theorem OMA.solution : type_of% @OMA.S_mo_432486.main := by
  refine ⟨unpacking, ?_, ?_⟩
  · intro e he
    rcases he with rfl | ⟨_, _, _, _, _, rfl⟩ <;> exact .var 0
  · intro s t hs ht
    constructor
    · intro h α op _ hop
      exact unpacking_recovers hop hs ht h
    · intro h α _
      exact h α (ringOperations α) (ring_expModel α) (ring_satisfies_unpacking α)
