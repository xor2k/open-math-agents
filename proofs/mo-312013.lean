import OMAStatements.S_mo_312013

/-!
Source: https://mathoverflow.net/questions/312013
Credit: @Kay0k1

Signed trajectory complex on finite intersection generators. A sign-reversing pairing of broken trajectories forces the signed counting matrix to square to zero over the integers. The pairing is the compactified boundary input. No construction of gradient flow or compactification.
-/

open OMA.S_mo_312013

theorem OMA.solution : type_of% @OMA.S_mo_312013.main := by
  intro X T _ _ w h D
  ext x z
  obtain ⟨e, he⟩ := h x z
  let F (p : X × T × T) := w x p.1 p.2.1 * w p.1 z p.2.2
  have eq : ∑ p, F (e p) = ∑ p, F p := Equiv.sum_comp e F
  have neg : ∀ p, F (e p) = -F p := he
  simp only [neg, Finset.sum_neg_distrib] at eq
  have hz : ∑ p, F p = 0 := by omega
  simp only [Fintype.sum_prod_type, F] at hz
  simp only [Matrix.mul_apply, D, Matrix.of_apply, Matrix.zero_apply, Finset.sum_mul]
  simpa only [Finset.mul_sum] using hz
