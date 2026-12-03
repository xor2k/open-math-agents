import OMAStatements.S_mo_315352

open OMA.S_mo_315352

private lemma bySum_fst_eq_sum (xs : List ℤ) :
    ∀ p ∈ bySum xs, p.1 = p.2.sum := by
  induction xs with
  | nil => simp [bySum]
  | cons a xs ih =>
    intro p hp
    simp only [bySum] at hp
    have hmem := (List.merge_perm_append _).mem_iff.mp hp
    simp only [List.mem_append, List.mem_map] at hmem
    rcases hmem with h | ⟨q, hq, rfl⟩
    · exact ih p h
    · simp [ih q hq]

private lemma bySum_snd_perm (xs : List ℤ) :
    ((bySum xs).map Prod.snd).Perm xs.sublists := by
  induction xs with
  | nil => simp [bySum]
  | cons a xs ih =>
    simp only [bySum, List.sublists_cons]
    refine ((List.merge_perm_append _).map Prod.snd).trans ?_
    simp only [List.map_append, List.map_map, Function.comp_def]
    have hmap : List.map (fun (x : ℤ × List ℤ) => a :: x.2) (bySum xs) =
        (List.map Prod.snd (bySum xs)).map (a :: ·) := List.map_map.symm
    rw [hmap]
    refine (ih.append (ih.map (a :: ·))).trans ?_
    clear ih
    suffices h : ∀ l : List (List ℤ), (l.flatMap fun x => [x, a :: x]).Perm (l ++ l.map (a :: ·)) from
      (h xs.sublists).symm
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append]
      exact ((ih.cons (a :: x)).trans List.perm_middle.symm).cons x

private lemma bySum_pairwise (xs : List ℤ) :
    (bySum xs).Pairwise (fun u v => u.1 ≤ v.1) := by
  induction xs with
  | nil => simp [bySum]
  | cons a xs ih =>
    simp only [bySum]
    have ih2 : ((bySum xs).map fun (s, ys) => (a + s, a :: ys)).Pairwise (fun u v => u.1 ≤ v.1) := by
      rw [List.pairwise_map]
      exact ih.imp (fun {u v} huv => Int.add_le_add_left huv a)
    exact List.Pairwise.merge ih ih2

theorem OMA.solution : type_of% @OMA.S_mo_315352.main := by
  intro xs
  constructor
  · exact (bySum_snd_perm xs).filter _
  · have hp : ((bySum xs).map Prod.snd).Pairwise (fun a b => a.sum ≤ b.sum) := by
      rw [List.pairwise_map]
      exact (bySum_pairwise xs).imp_of_mem (fun {u v} hu hv huv => by
        rwa [← bySum_fst_eq_sum xs u hu, ← bySum_fst_eq_sum xs v hv])
    exact hp.filter _
