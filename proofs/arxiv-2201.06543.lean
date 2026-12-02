import OMAStatements.S_arxiv_2201_06543
import Mathlib
open OMA.S_arxiv_2201_06543

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_06543.main := by
  intro A I k S hS u v
  classical
  have pnil : ∀ (T : Set A), project T [] = [] := by intro T; simp [project]
  have papp : ∀ (T : Set A) (x y : List A), project T (x ++ y) = project T x ++ project T y := by
    intro T x y; simp [project]
  have pcons : ∀ (T : Set A) (a : A) (x : List A),
      project T (a :: x) = (if a ∈ T then [a] else []) ++ project T x := by
    intro T a x
    have := papp T [a] x
    rw [show a :: x = [a] ++ x from rfl, this]
    by_cases h : a ∈ T <;> simp [project, h]
  have pmem : ∀ (T : Set A) (x : List A) (c : A), c ∈ project T x → c ∈ x ∧ c ∈ T := by
    intro T x c h
    simp [project] at h
    exact h
  have pswap : ∀ x y, OMA.S_arxiv_2201_06543.Swap I x y → ∀ i, project (S i) x = project (S i) y := by
    intro x y h i
    cases h with
    | step pre a b post hab =>
      have hn : ¬ (a ∈ S i ∧ b ∈ S i) := fun h2 => (hS a b).2 ⟨i, h2⟩ hab
      simp only [papp, pcons, pnil]
      by_cases h1 : a ∈ S i <;> by_cases h2 : b ∈ S i <;> simp_all
  have econs : ∀ (c : A) x y, Relation.EqvGen (OMA.S_arxiv_2201_06543.Swap I) x y →
      Relation.EqvGen (OMA.S_arxiv_2201_06543.Swap I) (c :: x) (c :: y) := by
    intro c x y h
    induction h with
    | rel x y h =>
      cases h with
      | step pre a b post hab =>
        exact Relation.EqvGen.rel _ _ (by
          have := OMA.S_arxiv_2201_06543.Swap.step (I := I) (c :: pre) a b post hab
          simpa using this)
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have move : ∀ (a : A) (p q : List A), (∀ c ∈ p, I.Adj a c) →
      Relation.EqvGen (OMA.S_arxiv_2201_06543.Swap I) (p ++ a :: q) (a :: (p ++ q)) := by
    intro a p q
    induction p with
    | nil => intro _; exact Relation.EqvGen.refl _
    | cons c p ih =>
      intro h
      have h1 := econs c _ _ (ih (fun d hd => h d (List.mem_cons_of_mem _ hd)))
      have h2 : Relation.EqvGen (OMA.S_arxiv_2201_06543.Swap I) (c :: a :: (p ++ q)) (a :: c :: (p ++ q)) :=
        Relation.EqvGen.rel _ _ (by
          have := OMA.S_arxiv_2201_06543.Swap.step (I := I) [] c a (p ++ q) (h c List.mem_cons_self).symm
          simpa using this)
      simpa using Relation.EqvGen.trans _ _ _ h1 h2
  have first : ∀ (a : A) (v : List A), a ∈ v → ∃ p q, v = p ++ a :: q ∧ a ∉ p := by
    intro a v
    induction v with
    | nil => simp
    | cons c v ih =>
      intro h
      by_cases hc : a = c
      · exact ⟨[], v, by simp [hc], by simp⟩
      · obtain ⟨p, q, h1, h2⟩ := ih (by rcases List.mem_cons.1 h with h | h; exact absurd h hc; exact h)
        exact ⟨c :: p, q, by simp [h1], by simp [hc, h2]⟩
  have cov : ∀ a : A, ∃ i, a ∈ S i := by
    intro a
    obtain ⟨i, hi, _⟩ := (hS a a).1 (SimpleGraph.irrefl I)
    exact ⟨i, hi⟩
  have back : ∀ (u v : List A), (∀ i, project (S i) u = project (S i) v) →
      Relation.EqvGen (OMA.S_arxiv_2201_06543.Swap I) u v := by
    intro u
    induction u with
    | nil =>
      intro v h
      cases v with
      | nil => exact Relation.EqvGen.refl _
      | cons c v =>
        obtain ⟨i, hi⟩ := cov c
        have := h i
        rw [pnil, pcons] at this
        simp [hi] at this
    | cons a u ih =>
      intro v h
      obtain ⟨i0, hi0⟩ := cov a
      have hav : a ∈ v := by
        have := h i0
        have ha : a ∈ project (S i0) (a :: u) := by simp [pcons, hi0]
        rw [this] at ha
        exact (pmem _ _ _ ha).1
      obtain ⟨p, q, hv, hap⟩ := first a v hav
      subst hv
      have hadj : ∀ c ∈ p, I.Adj a c := by
        intro c hc
        by_contra hn
        obtain ⟨i, hai, hci⟩ := (hS a c).1 hn
        have e := h i
        rw [pcons, papp, pcons] at e
        simp only [hai, if_true] at e
        have hcp : c ∈ project (S i) p := by simp [project, hc, hci]
        cases hp : project (S i) p with
        | nil => rw [hp] at hcp; simp at hcp
        | cons y Y =>
          rw [hp] at e hcp
          simp at e
          have : y ∈ p := (pmem _ _ _ (by rw [hp]; simp)).1
          exact hap (e.1 ▸ this)
      have hrest : ∀ i, project (S i) u = project (S i) (p ++ q) := by
        intro i
        have e := h i
        rw [pcons, papp, pcons] at e
        by_cases hai : a ∈ S i
        · have hp : project (S i) p = [] := by
            rcases hp : project (S i) p with _ | ⟨y, Y⟩
            · rfl
            · exfalso
              have hy := pmem _ _ y (by rw [hp]; simp)
              exact (hS a y).2 ⟨i, hai, hy.2⟩ (hadj y hy.1)
          rw [hp] at e
          simp only [hai, if_true] at e
          rw [papp, hp]
          simpa using e
        · simp only [hai, if_false] at e
          rw [papp]
          simpa using e
      exact Relation.EqvGen.trans _ _ _ (econs a _ _ (ih _ hrest)) (Relation.EqvGen.symm _ _ (move a p q hadj))
  constructor
  · intro h i
    induction h with
    | rel x y h => exact pswap x y h i
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  · exact fun h => back u v h
