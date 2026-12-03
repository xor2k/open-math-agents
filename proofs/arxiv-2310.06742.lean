import OMAStatements.S_arxiv_2310_06742
import Mathlib

open OMA.S_arxiv_2310_06742

lemma exists_eq_inf' {A : Type*} (s : Finset A) (f : A → ℝ) :
    ∀ (hs : s.Nonempty), ∃ a, a ∈ s ∧ f a = s.inf' hs f := by
  classical
  refine Finset.induction_on s ?_ ?_
  · intro hs
    rcases hs with ⟨x, hx⟩
    simp at hx
  · intro b t _hbt ih hs
    by_cases ht : t.Nonempty
    · rcases ih ht with ⟨a, ha, haf⟩
      rcases le_total (f b) (f a) with hba | hab
      · refine ⟨b, Finset.mem_insert_self b t, le_antisymm ?_ ?_⟩
        · apply Finset.le_inf'
          intro c hc
          rcases Finset.mem_insert.mp hc with hcb | hct
          · rw [hcb]
          · refine le_trans hba ?_
            rw [haf]
            apply Finset.inf'_le
            exact hct
        · apply Finset.inf'_le
          exact Finset.mem_insert_self b t
      · refine ⟨a, Finset.mem_insert_of_mem ha, le_antisymm ?_ ?_⟩
        · apply Finset.le_inf'
          intro c hc
          rcases Finset.mem_insert.mp hc with hcb | hct
          · rw [hcb]
            exact hab
          · rw [haf]
            apply Finset.inf'_le
            exact hct
        · apply Finset.inf'_le
          exact Finset.mem_insert_of_mem ha
    · refine ⟨b, Finset.mem_insert_self b t, le_antisymm ?_ ?_⟩
      · apply Finset.le_inf'
        intro c hc
        rcases Finset.mem_insert.mp hc with hcb | hct
        · rw [hcb]
        · exact False.elim (ht ⟨c, hct⟩)
      · apply Finset.inf'_le
        exact Finset.mem_insert_self b t

lemma exists_eq_inf'_univ {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    ∃ a : A, f a = (Finset.univ : Finset A).inf' Finset.univ_nonempty f := by
  rcases exists_eq_inf' (Finset.univ : Finset A) f Finset.univ_nonempty with ⟨a, _ha, hf⟩
  exact ⟨a, hf⟩

lemma inf'_univ_le {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) (a : A) :
    (Finset.univ : Finset A).inf' Finset.univ_nonempty f ≤ f a := by
  apply Finset.inf'_le
  exact Finset.mem_univ a

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_06742.main := by
  intro X M Y A _hFX _hFY _hFA _hNA π Q W d _hπ _hπsum _hW _hWsum _hd
  have hex : ∀ y : Y, ∃ a : A,
      Finset.sum (Finset.univ : Finset X) (fun x : X => d x a * W (Q x) y * π x) =
        (Finset.univ : Finset A).inf' Finset.univ_nonempty
          (fun a : A => Finset.sum (Finset.univ : Finset X) (fun x : X => d x a * W (Q x) y * π x)) :=
    fun y => exists_eq_inf'_univ
      (fun a : A => Finset.sum (Finset.univ : Finset X) (fun x : X => d x a * W (Q x) y * π x))
  let g : Y → A := fun y => Classical.choose (hex y)
  have hg : ∀ y : Y,
      Finset.sum (Finset.univ : Finset X) (fun x : X => d x (g y) * W (Q x) y * π x) =
        (Finset.univ : Finset A).inf' Finset.univ_nonempty
          (fun a : A => Finset.sum (Finset.univ : Finset X) (fun x : X => d x a * W (Q x) y * π x)) :=
    fun y => Classical.choose_spec (hex y)
  refine ⟨?_, ?_⟩
  · refine Set.mem_range.mpr ⟨g, ?_⟩
    apply Finset.sum_congr rfl
    intro y _hy
    exact hg y
  · intro b hb
    rcases Set.mem_range.mp hb with ⟨g', hbg'⟩
    rw [← hbg']
    apply Finset.sum_le_sum
    intro y _hy
    exact inf'_univ_le
      (fun a : A => Finset.sum (Finset.univ : Finset X) (fun x : X => d x a * W (Q x) y * π x))
      (g' y)
