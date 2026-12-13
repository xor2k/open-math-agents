import OMAStatements.S_mo_368579

namespace OMA.S_mo_368579.Proof

open Cardinal

private lemma card_le_power_of_inter_lt
    (α : Type) (μ : Cardinal.{0}) (_hα : ℵ₀ ≤ #α) (hμ : μ < #α)
    (A : Set (Set α))
    (hA_card : ∀ X ∈ A, #X = #α)
    (hA_inter : ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → #(X ∩ Y : Set α) < μ) :
    #A ≤ (#α) ^ μ := by
  have hM : ∀ X : A, Nonempty (μ.out ↪ X.1) := fun X => by
    rw [← Cardinal.le_def, Cardinal.mk_out, hA_card X.1 X.2]
    exact hμ.le
  let emb : ∀ X : A, μ.out ↪ X.1 := fun X => Classical.choice (hM X)
  let f : A → (μ.out → α) := fun X m => (emb X m).1
  have hf : Function.Injective f := by
    intro X Y hXY
    by_contra hne
    have hne' : X.1 ≠ Y.1 := fun h => hne (Subtype.ext h)
    have hinter := hA_inter X.1 X.2 Y.1 Y.2 hne'
    let j : μ.out → ↥(X.1 ∩ Y.1) := fun m =>
      ⟨f X m, (emb X m).2, by rw [hXY]; exact (emb Y m).2⟩
    have hj : Function.Injective j := by
      intro m₁ m₂ hm
      have hm' := congrArg (fun z : ↥(X.1 ∩ Y.1) => z.1) hm
      exact (emb X).injective (Subtype.ext hm')
    have hle : μ ≤ #(X.1 ∩ Y.1 : Set α) := by
      rw [← Cardinal.mk_out μ]
      exact Cardinal.mk_le_of_injective hj
    exact not_lt.mpr hle hinter
  calc
    #A ≤ #(μ.out → α) := Cardinal.mk_le_of_injective hf
    _ = (#α) ^ #μ.out := (Cardinal.power_def α μ.out).symm
    _ = (#α) ^ μ := by rw [Cardinal.mk_out]

private lemma not_isIntersectionallyStrange_of_power_le
    (α : Type) (hpow : ∀ μ < #α, (#α) ^ μ ≤ #α) :
    ¬ IsIntersectionallyStrange α := by
  rintro ⟨hα, μ, hμ, A, hA_card, hA_gt, hA_inter⟩
  have h1 := card_le_power_of_inter_lt α μ hα hμ A hA_card hA_inter
  have h2 := hpow μ hμ
  exact not_lt.mpr (h1.trans h2) hA_gt

end OMA.S_mo_368579.Proof

theorem OMA.solution : type_of% @OMA.S_mo_368579.main := by
  refine ⟨OMA.S_mo_368579.Proof.card_le_power_of_inter_lt,
    OMA.S_mo_368579.Proof.not_isIntersectionallyStrange_of_power_le, ?_⟩
  apply OMA.S_mo_368579.Proof.not_isIntersectionallyStrange_of_power_le
  intro μ hμ
  rw [Cardinal.mk_nat] at hμ ⊢
  exact Cardinal.power_le_aleph0 le_rfl hμ
