import OMAStatements.S_mo_232008
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232008.main := by
  have hsb : ∀ n d : ℕ,
      Nat.card {a : Fin (n + 1) → ℕ // ∑ i : Fin (n + 1), a i = d} = Nat.choose (d + n) d := by
    intro n
    induction n with
    | zero =>
      intro d
      let e : {a : Fin 1 → ℕ // ∑ i : Fin 1, a i = d} ≃ Unit :=
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ ⟨fun _ ↦ d, by simp⟩
          left_inv := fun ⟨a, ha⟩ ↦ by
            apply Subtype.ext; ext i
            have hi : i = 0 := Subsingleton.elim i 0
            subst hi; simpa using ha.symm
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_unit, add_zero, Nat.choose_self]
    | succ m ih =>
      intro d
      induction d with
      | zero =>
        let e : {a : Fin (m + 2) → ℕ // ∑ i : Fin (m + 2), a i = 0} ≃ Unit :=
          { toFun := fun _ ↦ ()
            invFun := fun _ ↦ ⟨0, by simp⟩
            left_inv := fun ⟨a, ha⟩ ↦ by
              apply Subtype.ext; ext i
              exact ((Finset.sum_eq_zero_iff.mp ha) i (Finset.mem_univ i)).symm
            right_inv := fun _ ↦ rfl }
        rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_unit, Nat.choose_zero_right]
      | succ k ihd =>
        let S := {a : Fin (m + 2) → ℕ // ∑ i : Fin (m + 2), a i = k + 1}
        let A := {a : Fin (m + 1) → ℕ // ∑ i : Fin (m + 1), a i = k + 1}
        let B := {a : Fin (m + 2) → ℕ // ∑ i : Fin (m + 2), a i = k}
        let e : S ≃ A ⊕ B :=
          { toFun := fun ⟨a, ha⟩ ↦
              if h0 : a 0 = 0 then
                Sum.inl ⟨fun i ↦ a i.succ, by
                  rw [Fin.sum_univ_succ, h0, zero_add] at ha; exact ha⟩
              else
                Sum.inr ⟨fun i ↦ if i = 0 then a 0 - 1 else a i, by
                  rw [Fin.sum_univ_succ] at ha ⊢
                  have htail : (∑ i : Fin (m + 1), if i.succ = 0 then a 0 - 1 else a i.succ) =
                      ∑ i : Fin (m + 1), a i.succ :=
                    Finset.sum_congr rfl fun i _ ↦ by simp [Fin.succ_ne_zero]
                  rw [if_pos rfl, htail]; omega⟩
            invFun := fun s ↦ match s with
              | Sum.inl ⟨a, ha⟩ =>
                ⟨Fin.cons 0 a, by rw [Fin.sum_univ_succ]; simpa using ha⟩
              | Sum.inr ⟨b, hb⟩ =>
                ⟨fun i ↦ if i = 0 then b 0 + 1 else b i, by
                  rw [Fin.sum_univ_succ] at hb ⊢
                  have htail : (∑ i : Fin (m + 1), if i.succ = 0 then b 0 + 1 else b i.succ) =
                      ∑ i : Fin (m + 1), b i.succ :=
                    Finset.sum_congr rfl fun i _ ↦ by simp [Fin.succ_ne_zero]
                  rw [if_pos rfl, htail]; omega⟩
            left_inv := fun ⟨a, ha⟩ ↦ by
              dsimp only
              by_cases h0 : a 0 = 0
              · rw [dif_pos h0]; dsimp only
                apply Subtype.ext; ext i
                cases i using Fin.cases with
                | zero => simp [h0]
                | succ j => simp
              · rw [dif_neg h0]; dsimp only
                apply Subtype.ext; ext i
                cases i using Fin.cases with
                | zero => simp; omega
                | succ j => simp [Fin.succ_ne_zero]
            right_inv := fun s ↦ by
              cases s with
              | inl p =>
                rcases p with ⟨a, ha⟩
                dsimp only
                rw [dif_pos (by simp)]
                apply congrArg Sum.inl; apply Subtype.ext; ext i; simp
              | inr q =>
                rcases q with ⟨b, hb⟩
                dsimp only
                rw [dif_neg (by simp)]
                apply congrArg Sum.inr; apply Subtype.ext; ext i
                cases i using Fin.cases with
                | zero => simp
                | succ j => simp [Fin.succ_ne_zero] }
        have hfinA : Finite A := by
          refine Finite.of_injective (fun a : A ↦ (fun i ↦ (⟨a.1 i, by
            have := Finset.single_le_sum (f := a.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            omega⟩ : Fin (k + 2)))) ?_
          intro x y hxy; apply Subtype.ext; ext i
          exact congrArg Fin.val (congrFun hxy i)
        have hfinB : Finite B := by
          refine Finite.of_injective (fun b : B ↦ (fun i ↦ (⟨b.1 i, by
            have := Finset.single_le_sum (f := b.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            omega⟩ : Fin (k + 1)))) ?_
          intro x y hxy; apply Subtype.ext; ext i
          exact congrArg Fin.val (congrFun hxy i)
        rw [Nat.card_congr e, Nat.card_sum, ih (k + 1), ihd]
        rw [show k + 1 + (m + 1) = (k + m + 1) + 1 by omega,
          show k + 1 + m = k + m + 1 by omega,
          show k + (m + 1) = k + m + 1 by omega,
          Nat.choose_succ_succ (k + m + 1) k, add_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro n d hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show d + (m + 1) - 1 = d + m by omega]
    exact hsb m d
  · decide
  · decide
