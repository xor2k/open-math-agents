import OMAStatements.S_mo_56683

open OMA.S_mo_56683

lemma oma_56683_sum_flatten {B C : Type*} [AddCommMonoid C] (f : B → C)
    (xss : List (List B)) :
    (xss.flatten.map f).sum = (xss.map fun xs => (xs.map f).sum).sum := by
  induction xss with
  | nil => rfl
  | cons xs xss ih => simp [List.map_append, List.sum_append, Function.comp_def, ih]

theorem OMA.solution : type_of% @OMA.S_mo_56683.main := by
  constructor
  · refine ⟨[[0], [3, 3]], by simp, ?_, ?_⟩
    · intro xs hx
      simp at hx
      rcases hx with rfl | rfl <;> simp
    · norm_num [mean]
  · intro A _ s
    constructor
    · rintro ⟨w, r⟩ hw
      change s w ≠ 0 at hw
      simp [avg, mul_comm (s w) r, hw]
    · intro xss hn
      have hnum :
          ((xss.map (avg s)).map (fun p => s p.1 * p.2)).sum =
            (xss.flatten.map (fun p => s p.1 * p.2)).sum := by
        rw [oma_56683_sum_flatten]
        induction xss with
        | nil => rfl
        | cons xs xss ih =>
          have hx := hn xs (by simp)
          have ht : ∀ ys ∈ xss, s (ys.map Prod.fst).sum ≠ 0 :=
            fun ys hy => hn ys (by simp [hy])
          have he : s (avg s xs).1 * (avg s xs).2 =
              (xs.map (fun p => s p.1 * p.2)).sum := by
            change s (xs.map Prod.fst).sum *
              ((xs.map (fun p => s p.1 * p.2)).sum / s (xs.map Prod.fst).sum) = _
            field_simp [hx]
          simp only [List.map_cons, List.sum_cons, he, ih ht]
      have hweight :
          ((xss.map (avg s)).map Prod.fst).sum = (xss.flatten.map Prod.fst).sum := by
        rw [oma_56683_sum_flatten]
        simp [List.map_map, Function.comp_def, avg]
      apply Prod.ext
      · exact hweight
      · change
          ((xss.map (avg s)).map (fun p => s p.1 * p.2)).sum /
              s ((xss.map (avg s)).map Prod.fst).sum =
            (xss.flatten.map (fun p => s p.1 * p.2)).sum /
              s (xss.flatten.map Prod.fst).sum
        rw [hnum, hweight]
