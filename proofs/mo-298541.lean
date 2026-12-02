import OMAStatements.S_mo_298541

/-!
As in the [MathOverflow discussion](https://mathoverflow.net/questions/298541), right
multiplication by the twist gives an ordinary involution. Its two-cycles are the edges
of a matching, and its fixed points are the isolated vertices.
-/

namespace OMA.P_mo_298541

open OMA.S_mo_298541

private abbrev Involution (n : ℕ) :=
  {p : Equiv.Perm (Fin n) // Function.Involutive p}

private def untwist (n : ℕ) (reverse : Bool) : Twisted n reverse ≃ Involution n := by
  let w := twist n reverse
  refine (Equiv.mulRight w).subtypeEquiv ?_
  intro y
  change y⁻¹ = w * y * w ↔ Function.Involutive (y * w)
  have hproduct : y * (w * y * w) = (y * w) * (y * w) := by
    simp only [mul_assoc]
  rw [← mul_eq_one_iff_inv_eq, hproduct]
  exact ⟨fun h i => Equiv.congr_fun h i, fun h => Equiv.ext h⟩

private def matchingOfInvolution {n : ℕ} (p : Involution n) : Matching n :=
  ⟨{ Adj := fun i j => i ≠ j ∧ p.val i = j
     symm := ⟨by
       intro i j
       rintro ⟨hne, rfl⟩
       exact ⟨hne.symm, p.property i⟩⟩
     loopless := ⟨fun _ h => h.1 rfl⟩ },
    by
      intro i j k hij hik
      exact hij.2.symm.trans hik.2⟩

private noncomputable def partner {n : ℕ} (M : Matching n) (i : Fin n) : Fin n := by
  classical
  exact if h : ∃ j, M.val.Adj i j then h.choose else i

private theorem adj_iff_partner {n : ℕ} (M : Matching n) (i j : Fin n) :
    M.val.Adj i j ↔ i ≠ j ∧ partner M i = j := by
  classical
  by_cases h : ∃ k, M.val.Adj i k
  · rw [partner, dif_pos h]
    constructor
    · intro hij
      exact ⟨hij.ne, M.property h.choose_spec hij⟩
    · rintro ⟨_, rfl⟩
      exact h.choose_spec
  · have hnot : ¬ M.val.Adj i j := fun hij => h ⟨j, hij⟩
    simp [partner, dif_neg h, hnot]

private theorem partner_involutive {n : ℕ} (M : Matching n) : Function.Involutive (partner M) := by
  intro i
  by_cases h : i = partner M i
  · simp only [← h]
  · have hadj := (adj_iff_partner M i (partner M i)).mpr ⟨h, rfl⟩
    exact ((adj_iff_partner M (partner M i) i).mp hadj.symm).2

private noncomputable def involutionEquivMatching (n : ℕ) : Involution n ≃ Matching n where
  toFun := matchingOfInvolution
  invFun M := ⟨(partner_involutive M).toPerm (partner M), partner_involutive M⟩
  left_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    change partner (matchingOfInvolution p) i = p.val i
    by_cases hfix : i = p.val i
    · have hnone : ¬ ∃ j, (matchingOfInvolution p).val.Adj i j := by
        rintro ⟨j, hne, hval⟩
        exact hne (hfix.trans hval)
      classical
      rw [partner, dif_neg hnone]
      exact hfix
    · exact ((adj_iff_partner (matchingOfInvolution p) i (p.val i)).mp ⟨hfix, rfl⟩).2
  right_inv M := by
    apply Subtype.ext
    apply SimpleGraph.ext
    funext i j
    exact propext (adj_iff_partner M i j).symm

end OMA.P_mo_298541

open OMA.P_mo_298541 in
theorem OMA.solution : type_of% @OMA.S_mo_298541.main := by
  intro n reverse
  exact ⟨(untwist n reverse).trans (involutionEquivMatching n), fun _ _ _ => Iff.rfl⟩
