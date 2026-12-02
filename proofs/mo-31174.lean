import OMAStatements.S_mo_31174
import Mathlib

-- The product of `n + 2` and `2` records membership of `n` in `s`.
-- Every product lies in `{0, 1}`, and either value as an input forces the product to be zero.
open scoped Classical in
private noncomputable def subsetOp (s : Set ℕ) : ℕ → ℕ → ℕ
  | n + 2, _ + 2 => if n ∈ s then 1 else 0
  | _, _ => 0

private theorem subsetOp_assoc (s : Set ℕ) (a b c : ℕ) :
    subsetOp s (subsetOp s a b) c = subsetOp s a (subsetOp s b c) := by
  have range (x y : ℕ) : subsetOp s x y = 0 ∨ subsetOp s x y = 1 := by
    rcases x with (_ | _ | x) <;> rcases y with (_ | _ | y) <;> simp [subsetOp]
    exact (em _).symm
  obtain h | h := range a b <;> obtain k | k := range b c <;>
    rw [h, k] <;> rcases a with (_ | _ | a) <;> rcases c with (_ | _ | c) <;> rfl

private theorem subsetOp_injective : Function.Injective subsetOp := by
  intro s t h
  ext n
  have he := congrFun (congrFun h (n + 2)) 2
  by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;> simp_all [subsetOp]

private theorem uncountable_associative {α : Type*} (e : α ≃ ℕ) :
    ¬ Set.Countable {op : α → α → α | ∀ a b c, op (op a b) c = op a (op b c)} := by
  let op (s : Set ℕ) (a b : α) := e.symm (subsetOp s (e a) (e b))
  have hinj : Function.Injective op := by
    intro s t h
    apply subsetOp_injective
    funext a b
    have he := congrArg e (congrFun (congrFun h (e.symm a)) (e.symm b))
    simpa [op] using he
  have hassoc (s : Set ℕ) (a b c : α) : op s (op s a b) c = op s a (op s b c) := by
    simpa [op] using congrArg e.symm (subsetOp_assoc s (e a) (e b) (e c))
  intro hc
  have hcount : (Set.univ : Set (Set ℕ)).Countable := by
    exact (hc.preimage hinj).mono fun s _ ↦ hassoc s
  obtain ⟨f, hf⟩ := @exists_injective_nat (Set ℕ) (Set.countable_univ_iff.mp hcount)
  exact Function.cantor_injective f hf

theorem OMA.solution : type_of% @OMA.S_mo_31174.main :=
  ⟨uncountable_associative (Equiv.refl ℕ), uncountable_associative Equiv.pnatEquivNat⟩
