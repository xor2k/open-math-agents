import OMAStatements.S_arxiv_1904_04628
import Mathlib

open OMA.S_arxiv_1904_04628

lemma oma_inv_mul_self {G : Type*} [Group G] (a : G) : a⁻¹ * a = 1 := by
  simp

lemma oma_prod_gt_one {S G : Type*} [Group G] [LinearOrder G]
    (hleft : ∀ (a : G) {b c : G}, b < c → a * b < a * c)
    (eval : FreeGroup S →* G) :
    ∀ (word : List (FreeGroup S)), word ≠ [] → (∀ u ∈ word, 1 < eval u) → 1 < eval word.prod := by
  intro word
  induction word with
  | nil =>
    intro hne
    exact False.elim (hne rfl)
  | cons u tl ih =>
    intro _ hpos
    have hu : 1 < eval u := hpos u (List.mem_cons.mpr (Or.inl rfl))
    cases tl with
    | nil =>
      rw [List.prod_cons, List.prod_nil, mul_one]
      exact hu
    | cons v tl' =>
      rw [List.prod_cons, map_mul]
      have htl : 1 < eval (v :: tl').prod :=
        ih (by intro h; cases h) (fun x hx => hpos x (List.mem_cons.mpr (Or.inr hx)))
      have hmul : eval u * 1 < eval u * eval (v :: tl').prod := hleft (eval u) htl
      rw [mul_one] at hmul
      exact lt_trans hu hmul

lemma oma_prod_lt_one {S G : Type*} [Group G] [LinearOrder G]
    (hleft : ∀ (a : G) {b c : G}, b < c → a * b < a * c)
    (eval : FreeGroup S →* G) :
    ∀ (word : List (FreeGroup S)), word ≠ [] → (∀ u ∈ word, eval u < 1) → eval word.prod < 1 := by
  intro word
  induction word with
  | nil =>
    intro hne
    exact False.elim (hne rfl)
  | cons u tl ih =>
    intro _ hneg
    have hu : eval u < 1 := hneg u (List.mem_cons.mpr (Or.inl rfl))
    cases tl with
    | nil =>
      rw [List.prod_cons, List.prod_nil, mul_one]
      exact hu
    | cons v tl' =>
      rw [List.prod_cons, map_mul]
      have htl : eval (v :: tl').prod < 1 :=
        ih (by intro h; cases h) (fun x hx => hneg x (List.mem_cons.mpr (Or.inr hx)))
      have hmul : eval u * eval (v :: tl').prod < eval u * 1 := hleft (eval u) htl
      rw [mul_one] at hmul
      exact lt_trans hmul hu

lemma oma_subtree_not_gt_one {S G : Type*} [Group G] [LinearOrder G]
    (hleft : ∀ (a : G) {b c : G}, b < c → a * b < a * c)
    (eval : FreeGroup S →* G) {path : List (FreeGroup S)}
    (htree : NonorderingSubtree eval path) :
    (∀ u ∈ path, 1 < eval u) → False := by
  induction htree with
  | leaf word nonempty onPath relation =>
    intro hpos
    have hprod : 1 < eval word.prod :=
      oma_prod_gt_one hleft eval word nonempty (fun u hu => hpos u (onPath u hu))
    rw [relation] at hprod
    exact lt_irrefl (1 : G) hprod
  | branch w nontrivial _ _ ih_left ih_right =>
    intro hpos
    rcases lt_or_gt_of_ne nontrivial with hw_lt | hw_gt
    · have hw_lt' : eval w < 1 := hw_lt
      have hmul : (eval w)⁻¹ * eval w < (eval w)⁻¹ * 1 := hleft (eval w)⁻¹ hw_lt'
      rw [oma_inv_mul_self, mul_one, ← map_inv eval w] at hmul
      exact ih_right (fun u hu => by
        rcases List.mem_cons.mp hu with hu_eq | hmem
        · rw [hu_eq]
          exact hmul
        · exact hpos u hmem)
    · have hw_gt' : 1 < eval w := hw_gt
      exact ih_left (fun u hu => by
        rcases List.mem_cons.mp hu with hu_eq | hmem
        · rw [hu_eq]
          exact hw_gt'
        · exact hpos u hmem)

lemma oma_subtree_not_lt_one {S G : Type*} [Group G] [LinearOrder G]
    (hleft : ∀ (a : G) {b c : G}, b < c → a * b < a * c)
    (eval : FreeGroup S →* G) {path : List (FreeGroup S)}
    (htree : NonorderingSubtree eval path) :
    (∀ u ∈ path, eval u < 1) → False := by
  induction htree with
  | leaf word nonempty onPath relation =>
    intro hneg
    have hprod : eval word.prod < 1 :=
      oma_prod_lt_one hleft eval word nonempty (fun u hu => hneg u (onPath u hu))
    rw [relation] at hprod
    exact lt_irrefl (1 : G) hprod
  | branch w nontrivial _ _ ih_left ih_right =>
    intro hneg
    rcases lt_or_gt_of_ne nontrivial with hw_lt | hw_gt
    · have hw_lt' : eval w < 1 := hw_lt
      exact ih_left (fun u hu => by
        rcases List.mem_cons.mp hu with hu_eq | hmem
        · rw [hu_eq]
          exact hw_lt'
        · exact hneg u hmem)
    · have hw_gt' : 1 < eval w := hw_gt
      have hmul : (eval w)⁻¹ * 1 < (eval w)⁻¹ * eval w := hleft (eval w)⁻¹ hw_gt'
      rw [mul_one, oma_inv_mul_self, ← map_inv eval w] at hmul
      exact ih_right (fun u hu => by
        rcases List.mem_cons.mp hu with hu_eq | hmem
        · rw [hu_eq]
          exact hmul
        · exact hneg u hmem)

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_04628.main := by
  intro S G _instG eval htree_ex hlo
  rcases htree_ex with ⟨w, hw_ne, htree⟩
  unfold IsLeftOrderable at hlo
  rcases hlo with ⟨order, hleft⟩
  letI := order
  have hleft' : ∀ (a : G) {b c : G}, b < c → a * b < a * c := hleft
  rcases lt_or_gt_of_ne hw_ne with hw_lt | hw_gt
  · have hw_lt' : eval w < 1 := hw_lt
    exact oma_subtree_not_lt_one hleft' eval htree (fun u hu => by
      rcases List.mem_cons.mp hu with hu_eq | hnil
      · rw [hu_eq]
        exact hw_lt'
      · simp at hnil)
  · have hw_gt' : 1 < eval w := hw_gt
    exact oma_subtree_not_gt_one hleft' eval htree (fun u hu => by
      rcases List.mem_cons.mp hu with hu_eq | hnil
      · rw [hu_eq]
        exact hw_gt'
      · simp at hnil)
