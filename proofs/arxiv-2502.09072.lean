import OMAStatements.S_arxiv_2502_09072
import Mathlib

open OMA.S_arxiv_2502_09072

lemma card_filter_insert_pos {α : Type*} [DecidableEq α] (E : Finset α) (a : α)
    (ha : a ∉ E) (p : α → Prop) [DecidablePred p] (hp : p a) :
    ((insert a E).filter p).card = (E.filter p).card + 1 := by
  rw [Finset.filter_insert, if_pos hp]
  simp [ha]

lemma card_filter_insert_neg {α : Type*} [DecidableEq α] (E : Finset α) (a : α)
    (p : α → Prop) [DecidablePred p] (hp : ¬ p a) :
    ((insert a E).filter p).card = (E.filter p).card := by
  rw [Finset.filter_insert, if_neg hp]

lemma sum_filter_insert_neg {n r s : ℕ} (E : Finset (Fin n × Fin n)) (a : Fin n × Fin n)
    (u : Fin n → Fin r) (v : Fin n → Fin s)
    (h : ∀ c : Fin s, ¬ (v a.1 = c ∧ v a.2 = c ∧ u a.1 < u a.2)) :
    Finset.univ.sum (fun c : Fin s =>
      ((insert a E).filter (fun e => v e.1 = c ∧ v e.2 = c ∧ u e.1 < u e.2)).card) =
    Finset.univ.sum (fun c : Fin s =>
      (E.filter (fun e => v e.1 = c ∧ v e.2 = c ∧ u e.1 < u e.2)).card) := by
  refine Finset.sum_congr rfl ?_
  intro c _
  exact card_filter_insert_neg E a (fun e => v e.1 = c ∧ v e.2 = c ∧ u e.1 < u e.2) (h c)

lemma sum_filter_insert_pos {n r s : ℕ} (E : Finset (Fin n × Fin n)) (a : Fin n × Fin n)
    (ha : a ∉ E) (u : Fin n → Fin r) (v : Fin n → Fin s)
    (heq : v a.1 = v a.2) (hu : u a.1 < u a.2) :
    Finset.univ.sum (fun c : Fin s =>
      ((insert a E).filter (fun e => v e.1 = c ∧ v e.2 = c ∧ u e.1 < u e.2)).card) =
    Finset.univ.sum (fun c : Fin s =>
      (E.filter (fun e => v e.1 = c ∧ v e.2 = c ∧ u e.1 < u e.2)).card) + 1 := by
  have hcongr : Finset.univ.sum (fun c : Fin s =>
      ((insert a E).filter (fun e => v e.1 = c ∧ v e.2 = c ∧ u e.1 < u e.2)).card) =
    Finset.univ.sum (fun c : Fin s =>
      (E.filter (fun e => v e.1 = c ∧ v e.2 = c ∧ u e.1 < u e.2)).card +
        if c = v a.1 then 1 else 0) := by
    refine Finset.sum_congr rfl ?_
    intro c _
    by_cases hc : c = v a.1
    · rw [if_pos hc]
      exact card_filter_insert_pos E a ha
        (fun e => v e.1 = c ∧ v e.2 = c ∧ u e.1 < u e.2)
        ⟨hc.symm, heq.symm.trans hc.symm, hu⟩
    · rw [if_neg hc, Nat.add_zero]
      exact card_filter_insert_neg E a
        (fun e => v e.1 = c ∧ v e.2 = c ∧ u e.1 < u e.2)
        (fun h => hc h.1.symm)
  have hone : Finset.univ.sum (fun c : Fin s => if c = v a.1 then (1 : ℕ) else 0) = 1 := by
    simp
  rw [hcongr, Finset.sum_add_distrib, hone]

lemma ascent_refinement (n r s : ℕ) (u : Fin n → Fin r) (v : Fin n → Fin s)
    (hrefine : ∀ i j, v i < v j → u i < u j) (E : Finset (Fin n × Fin n)) :
    (E.filter (fun e => u e.1 < u e.2)).card =
      (E.filter (fun e => v e.1 < v e.2)).card +
      Finset.univ.sum (fun c : Fin s =>
        (E.filter (fun e => v e.1 = c ∧ v e.2 = c ∧ u e.1 < u e.2)).card) := by
  induction E using Finset.induction_on
  · simp
  · intros
    rename_i a E' ha ih
    rcases lt_trichotomy (v a.1) (v a.2) with hlt | heq | hgt
    · have hu : u a.1 < u a.2 := hrefine a.1 a.2 hlt
      have h1 : ((insert a E').filter (fun e => u e.1 < u e.2)).card =
          (E'.filter (fun e => u e.1 < u e.2)).card + 1 :=
        card_filter_insert_pos E' a ha (fun e => u e.1 < u e.2) hu
      have h2 : ((insert a E').filter (fun e => v e.1 < v e.2)).card =
          (E'.filter (fun e => v e.1 < v e.2)).card + 1 :=
        card_filter_insert_pos E' a ha (fun e => v e.1 < v e.2) hlt
      have h3 : Finset.univ.sum (fun c : Fin s =>
            ((insert a E').filter (fun e => v e.1 = c ∧ v e.2 = c ∧ u e.1 < u e.2)).card) =
          Finset.univ.sum (fun c : Fin s =>
            (E'.filter (fun e => v e.1 = c ∧ v e.2 = c ∧ u e.1 < u e.2)).card) :=
        sum_filter_insert_neg E' a u v (fun _ hc => ne_of_lt hlt (hc.1.trans hc.2.1.symm))
      rw [h1, h2, h3, ih]
      omega
    · have hv : ¬ v a.1 < v a.2 := by
        rw [heq]
        exact lt_irrefl (v a.2)
      have h2 : ((insert a E').filter (fun e => v e.1 < v e.2)).card =
          (E'.filter (fun e => v e.1 < v e.2)).card :=
        card_filter_insert_neg E' a (fun e => v e.1 < v e.2) hv
      by_cases hu : u a.1 < u a.2
      · have h1 : ((insert a E').filter (fun e => u e.1 < u e.2)).card =
            (E'.filter (fun e => u e.1 < u e.2)).card + 1 :=
          card_filter_insert_pos E' a ha (fun e => u e.1 < u e.2) hu
        have h3 : Finset.univ.sum (fun c : Fin s =>
              ((insert a E').filter (fun e => v e.1 = c ∧ v e.2 = c ∧ u e.1 < u e.2)).card) =
            Finset.univ.sum (fun c : Fin s =>
              (E'.filter (fun e => v e.1 = c ∧ v e.2 = c ∧ u e.1 < u e.2)).card) + 1 :=
          sum_filter_insert_pos E' a ha u v heq hu
        rw [h1, h2, h3, ih, Nat.add_assoc]
      · have h1 : ((insert a E').filter (fun e => u e.1 < u e.2)).card =
            (E'.filter (fun e => u e.1 < u e.2)).card :=
          card_filter_insert_neg E' a (fun e => u e.1 < u e.2) hu
        have h3 : Finset.univ.sum (fun c : Fin s =>
              ((insert a E').filter (fun e => v e.1 = c ∧ v e.2 = c ∧ u e.1 < u e.2)).card) =
            Finset.univ.sum (fun c : Fin s =>
              (E'.filter (fun e => v e.1 = c ∧ v e.2 = c ∧ u e.1 < u e.2)).card) :=
          sum_filter_insert_neg E' a u v (fun _ hc => hu hc.2.2)
        rw [h1, h2, h3, ih]
    · have hu : ¬ u a.1 < u a.2 := lt_asymm (hrefine a.2 a.1 hgt)
      have hv : ¬ v a.1 < v a.2 := lt_asymm hgt
      have h1 : ((insert a E').filter (fun e => u e.1 < u e.2)).card =
          (E'.filter (fun e => u e.1 < u e.2)).card :=
        card_filter_insert_neg E' a (fun e => u e.1 < u e.2) hu
      have h2 : ((insert a E').filter (fun e => v e.1 < v e.2)).card =
          (E'.filter (fun e => v e.1 < v e.2)).card :=
        card_filter_insert_neg E' a (fun e => v e.1 < v e.2) hv
      have h3 : Finset.univ.sum (fun c : Fin s =>
            ((insert a E').filter (fun e => v e.1 = c ∧ v e.2 = c ∧ u e.1 < u e.2)).card) =
          Finset.univ.sum (fun c : Fin s =>
            (E'.filter (fun e => v e.1 = c ∧ v e.2 = c ∧ u e.1 < u e.2)).card) :=
        sum_filter_insert_neg E' a u v (fun _ hc => hu hc.2.2)
      rw [h1, h2, h3, ih]

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_09072.main := by
  intro n r s E _ u v _ _ hrefine
  exact ascent_refinement n r s u v hrefine E
