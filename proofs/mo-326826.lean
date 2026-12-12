import OMAStatements.S_mo_326826
import Mathlib.Algebra.Field.Rat

open OMA.S_mo_326826

namespace TwistProof

private theorem twice (b : Bool) (i : ℕ) {n : ℕ} (x : Fin n → ℚ) :
    signTwist b i (signTwist b i x) = x := by
  unfold signTwist
  split <;> simp

private theorem evenTwist (b : Bool) (k : ℕ) {n : ℕ} (x : Fin n → ℚ) :
    signTwist b (2 * k) x = x := by
  simp [signTwist, Nat.mul_mod]

private theorem small (p : ℕ) (j : Fin (torusDim p)) : p ≤ 2 := by
  rcases p with _ | _ | _ | p
  · decide
  · decide
  · decide
  · exact Fin.elim0 j

end TwistProof

open TwistProof

theorem OMA.solution : type_of% @OMA.S_mo_326826.main := by
  refine ⟨?_, by decide, ?_, ?_, ?_⟩
  · intro Obj Hom idM prodObj prodHom dim H G K hH hG inj natH natG even wit M N f i x
    have agree {A B : Obj} (g : Hom A B) (d : ℕ) (hd : d % 2 = 0)
        (z : Fin (dim B d) → ℚ) : G g d z = H g d z := by
      obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
      exact even g k z
    by_cases hi : i % 2 = 0
    · exact agree f i hi x
    obtain ⟨T, m, hm⟩ := wit
    let y : Fin (dim T (2 * m + 1)) → ℚ := fun _ => 1
    have e := agree (prodHom f (idM T)) (i + (2 * m + 1)) (by omega)
      (K N T i (2 * m + 1) (pureTensor x y))
    rw [natG, natH, hG, hH] at e
    have t := inj M T i (2 * m + 1) _ _ e
    funext j
    simpa [pureTensor, y] using congrFun (congrFun t j) ⟨0, hm⟩
  · intro b
    refine ⟨by cases b <;> rfl, ?_⟩
    intro p q x y
    funext j
    have h := small (p + q) j
    rcases p with _ | _ | _ | p <;> rcases q with _ | _ | _ | q <;>
      try omega
    all_goals cases b <;> simp [signTwist, torusCup, neg_mul, mul_neg]
  · intro Obj Hom idM comp dim H ε hId hComp G
    refine ⟨?_, ?_, ?_⟩
    · intro M i x
      simp only [G, hId, twice]
    · intro M N P g f i x
      simp only [G, hComp, twice]
    · intro M N f k x
      simp only [G, evenTwist]
  · intro h
    have e := congrFun h ⟨0, by decide⟩
    exact (by decide : (-1 : ℚ) ≠ 1) e
