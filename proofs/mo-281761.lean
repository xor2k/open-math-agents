import OMAStatements.S_mo_281761
import Mathlib

open OMA.S_mo_281761

namespace OMA_Helpers

lemma finSum_eq {n : Nat} (f : Fin n → Int) : finSum f = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum, ih, Fin.sum_univ_castSucc]
    rfl

lemma odd_ne_even (i j : Nat) : 2 * i + 1 ≠ 2 * j := by omega

lemma test_pull (T : Torus4) (P : TorusPullback T) (u v : Fin 8) :
    P.test u v (pullOmega P) = pairingOmega2FormT8 u v T := by
  simp only [pullOmega, P.test_add, P.on_basis, pairingOmega2FormT8, finSum, zero_add]
  rfl

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_281761.main := by
  have h8 : pairingOmega2FormT8 2 4 counterexampleTorusT8 = 1 := by rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, by rfl, ⟨by rfl, h8⟩, test_pull, ?_⟩
  · intro n u v
    unfold sympForm
    rw [finSum_eq, finSum_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · intro n u h j
    let i : Fin n := ⟨j.val / 2, by omega⟩
    have hj : j = ⟨2 * i.val, by omega⟩ ∨ j = ⟨2 * i.val + 1, by omega⟩ := by
      simp only [Fin.ext_iff, i]
      omega
    rcases hj with hj | hj
    · rw [hj]
      simpa [sympForm, finSum_eq, fun a b => (odd_ne_even a b).symm, mul_ite,
        ← Fin.ext_iff] using h (fun k => if k.val = 2 * i.val + 1 then 1 else 0)
    · rw [hj]
      simpa [sympForm, finSum_eq, odd_ne_even, mul_ite, ← Fin.ext_iff] using
        h (fun k => if k.val = 2 * i.val then 1 else 0)
  · intro n a b
    simp [sympForm, finSum_eq, stdLagFrame, odd_ne_even]
  · intro R S CR CS ι ω β p h
    cases p <;> simp [ringPowSucc, ι.map_mul, h, CS.zero_mul]
  · intro β
    have hz : ∀ a c, pairSymp1On3 a c lagTorusT6 = 0 := by decide
    simp [pairingT6, finSum_eq, hz]
  · intro P hp
    have ht := test_pull _ P 2 4
    rw [hp, P.test_zero, h8] at ht
    contradiction
