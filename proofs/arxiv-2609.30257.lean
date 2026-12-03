import OMAStatements.S_arxiv_2609_30257

open OMA.S_arxiv_2609_30257

namespace OMA

lemma descents_cons_sublist (a : ℕ) (l : List ℕ) :
    (descents l).Sublist (descents (a :: l)) := by
  cases l with
  | nil => exact List.Sublist.slnil
  | cons b l => exact List.Sublist.cons (decide (b ≤ a)) (List.Sublist.refl _)

lemma descents_sublist_aux {l r : List ℕ} (h : l.Sublist r) :
    (descents l).Sublist (descents r) ∧
      ∀ a : ℕ, (descents (a :: l)).Sublist (descents (a :: r)) := by
  induction h with
  | slnil =>
      exact ⟨List.Sublist.slnil, fun _ => List.Sublist.slnil⟩
  | @cons l r b h ih =>
      refine ⟨ih.1.trans (descents_cons_sublist b r), ?_⟩
      intro a
      cases l with
      | nil => exact List.nil_sublist _
      | cons c l =>
          change (decide (c ≤ a) :: descents (c :: l)).Sublist
            (decide (b ≤ a) :: descents (b :: r))
          by_cases hcmp : decide (c ≤ a) = decide (b ≤ a)
          · rw [hcmp]
            exact List.Sublist.cons_cons _ (ih.1.trans (descents_cons_sublist b r))
          · have hcmp' : decide (c ≤ a) = decide (c ≤ b) := by
              by_cases hca : c ≤ a <;> by_cases hba : b ≤ a
              · simp [hca, hba] at hcmp
              · have hcb : c ≤ b := le_trans hca (le_of_lt (lt_of_not_ge hba))
                simp [hca, hcb]
              · have hcb : ¬ c ≤ b := fun hcb => hca (le_trans hcb hba)
                simp [hca, hcb]
              · simp [hca, hba] at hcmp
            rw [hcmp']
            exact List.Sublist.cons _ (ih.2 b)
  | @cons_cons l r b h ih =>
      refine ⟨ih.2 b, ?_⟩
      intro a
      exact List.Sublist.cons_cons (decide (b ≤ a)) (ih.2 b)

lemma descents_map_add (m : ℕ) (l : List ℕ) :
    descents (l.map (m + ·)) = descents l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      cases l with
      | nil => rfl
      | cons b l =>
          change decide (m + b ≤ m + a) :: descents ((b :: l).map (m + ·)) =
            decide (b ≤ a) :: descents (b :: l)
          rw [ih]
          simp

end OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30257.main := by
  intro u v t hs
  obtain ⟨m, n, σ, τ, π, _, _, _, _, _, hσ, hτ, rfl, rfl, rfl⟩ := hs
  have hσπ : σ.Sublist π := by
    rw [← hσ]
    exact List.filter_sublist
  have hτπ : (τ.map (m + ·)).Sublist π := by
    rw [← hτ]
    exact List.filter_sublist
  refine ⟨(OMA.descents_sublist_aux hσπ).1, ?_⟩
  rw [← OMA.descents_map_add m τ]
  exact (OMA.descents_sublist_aux hτπ).1
