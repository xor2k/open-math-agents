import OMAStatements.S_mo_252461

namespace OMA.S_mo_252461

lemma sp_eq (p : ℝ × ℝ) (hx : 0 ≤ p.1) (hy : 0 ≤ p.2) :
    squarePower p = (max (min p.1 (3*p.1-4*p.2)) (max (-p.2) (p.2-4*p.1)),
      min (min (4*p.2-p.1) p.1) (max (4*p.1-3*p.2) (-p.2))) := by
  obtain ⟨x, y⟩ := p
  simp only at hx hy ⊢
  simp only [squarePower]
  refine Prod.ext ?_ ?_ <;>
  · simp only [max_def, min_def]
    split_ifs <;> linarith

lemma sp_mem (p : ℝ × ℝ) (hx : 0 ≤ p.1) (hy : 0 ≤ p.2) (hx1 : p.1 ≤ 1) (hy1 : p.2 ≤ 1) :
    -1 ≤ (squarePower p).1 ∧ (squarePower p).1 ≤ 1 ∧ -1 ≤ (squarePower p).2 ∧ (squarePower p).2 ≤ 1 := by
  obtain ⟨x, y⟩ := p
  simp only at hx hy hx1 hy1 ⊢
  simp only [squarePower]
  split_ifs <;> simp only <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma spA (x y : ℝ) (h1 : y ≤ x) (h2 : 2*y ≤ x) : squarePower (x, y) = (x, 4*y-x) := by
  simp only [squarePower]; rw [if_pos h1, if_pos h2]

lemma spB (x y : ℝ) (h1 : y ≤ x) (h2 : ¬ 2*y ≤ x) : squarePower (x, y) = (3*x-4*y, x) := by
  simp only [squarePower]; rw [if_pos h1, if_neg h2]

lemma spC (x y : ℝ) (h1 : ¬ y ≤ x) (h2 : y ≤ 2*x) : squarePower (x, y) = (-y, 4*x-3*y) := by
  simp only [squarePower]; rw [if_neg h1, if_pos h2]

lemma spD (x y : ℝ) (h1 : ¬ y ≤ x) (h2 : ¬ y ≤ 2*x) : squarePower (x, y) = (y-4*x, -y) := by
  simp only [squarePower]; rw [if_neg h1, if_neg h2]

theorem sq_main_aux :
    let S : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
    let T : Set (ℝ × ℝ) := Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1
    ContinuousOn squarePower S ∧ squarePower '' S = T ∧
      squarePower (0, 0) = (0, 0) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, squarePower (t, 0) = squarePower (0, t) := by
  intro S T
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc : Continuous (fun p : ℝ × ℝ =>
        (max (min p.1 (3*p.1-4*p.2)) (max (-p.2) (p.2-4*p.1)),
         min (min (4*p.2-p.1) p.1) (max (4*p.1-3*p.2) (-p.2)))) := by fun_prop
    refine hc.continuousOn.congr ?_
    rintro p ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
    exact sp_eq p h1 h2
  · ext ⟨u, v⟩
    constructor
    · rintro ⟨p, ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩, hp⟩
      rw [← hp]
      obtain ⟨a, b, c, d⟩ := sp_mem p h1 h2 h1' h2'
      exact ⟨⟨a, b⟩, ⟨c, d⟩⟩
    · rintro ⟨⟨hu, hu'⟩, ⟨hv, hv'⟩⟩
      by_cases hA : -u ≤ v ∧ v ≤ u
      · refine ⟨(u, (v+u)/4), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
        rw [spA _ _ (by linarith) (by linarith)]
        congr 1 <;> ring
      by_cases hB : -v ≤ u ∧ u ≤ v
      · have : u < v := by
          rcases lt_or_eq_of_le hB.2 with h | h
          · exact h
          · exact absurd ⟨by linarith, by linarith⟩ hA
        refine ⟨(v, (3*v-u)/4), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
        rw [spB _ _ (by linarith) (by linarith)]
        congr 1 <;> ring
      by_cases hC : u ≤ -v ∧ u ≤ v
      · have : v < -u := by
          rcases lt_or_eq_of_le hC.1 with h | h
          · linarith
          · exact absurd ⟨by linarith, by linarith⟩ hB
        refine ⟨((v-3*u)/4, -u), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
        rw [spC _ _ (by linarith) (by linarith)]
        congr 1 <;> ring
      · rw [not_and_or] at hA hB hC
        have hv0 : v < 0 ∧ v < u ∧ v ≤ -u := by
          rcases hA with h | h <;> rcases hB with h' | h' <;> rcases hC with h'' | h'' <;>
            refine ⟨?_, ?_, ?_⟩ <;> linarith
        refine ⟨((-v-u)/4, -v), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
        rw [spD _ _ (by linarith) (by linarith)]
        congr 1 <;> ring
  · simp [squarePower]
  · intro t ht
    rcases lt_or_eq_of_le ht.1 with h | h
    · simp only [squarePower]
      rw [if_pos (by linarith), if_pos (by linarith), if_neg (by linarith), if_neg (by linarith)]
      congr 1 <;> ring
    · subst h; rfl

end OMA.S_mo_252461

theorem OMA.solution : type_of% @OMA.S_mo_252461.main := OMA.S_mo_252461.sq_main_aux
