import OMAStatements.S_mo_343726
open OMA.S_mo_343726

lemma mo343726_cover (D : Set ℝ) (hD : IsMeagre D) :
    ∃ G : ℕ → Set ℝ, (∀ n, IsOpen (G n) ∧ Dense (G n)) ∧
      ∀ x, (∀ n, x ∈ G n) → x ∉ D := by
  change Dᶜ ∈ residual ℝ at hD
  obtain ⟨t, hsub, hδ, hd⟩ := mem_residual.mp hD
  have hex : ∃ G : ℕ → Set ℝ, (∀ n, IsOpen (G n)) ∧ t = ⋂ n, G n := by
    first
    | exact isGδ_iff_eq_iInter_nat.mp hδ
    | obtain ⟨G, ho, he⟩ := isGδ_iff_eq_iInter_nat.mp hδ
      refine ⟨G, by assumption, ?_⟩
      first | assumption | symm; assumption
    | exact?
  obtain ⟨G, ho, he⟩ := hex
  refine ⟨G, ?_, ?_⟩
  · intro n
    refine ⟨ho n, hd.mono ?_⟩
    rw [he]
    exact Set.iInter_subset G n
  · intro x hx
    apply hsub
    rw [he]
    exact Set.mem_iInter.mpr hx

lemma mo343726_shrink_nonempty (U : Move) (G : Set ℝ) (hG : Dense G) :
    (U.val ∩ G).Nonempty := by
  exact hG.inter_open_nonempty U.val U.property.1 U.property.2

def mo343726_shrink (U : Move) (G : Set ℝ) (hG : IsOpen G ∧ Dense G) : Move :=
  ⟨U.val ∩ G, U.property.1.inter hG.1, mo343726_shrink_nonempty U G hG.2⟩

theorem OMA.solution : type_of% @OMA.S_mo_343726.main := by
  intro B D hB hBU hD
  rcases hBU with ⟨hFirst, hSecond⟩
  refine ⟨hB.mono Set.subset_union_left, ?_, ?_⟩
  · intro h
    obtain ⟨first, s, hs, hw⟩ := h
    apply hFirst
    refine ⟨first, s, hs, ?_⟩
    intro b hb hstep
    rintro ⟨x, hx, hxb⟩
    exact hw b hb hstep ⟨x, Or.inl hx, hxb⟩
  · intro h
    obtain ⟨s, hs, hw⟩ := h
    obtain ⟨G, hG, havoid⟩ := mo343726_cover D hD
    let t : Strategy := fun n h U => mo343726_shrink (s n h U) (G n) (hG n)
    have hsub (a : ℕ → Move) (n : ℕ) :
        (reply t a n).val ⊆ (reply s a n).val := Set.inter_subset_left
    apply hSecond
    refine ⟨t, ?_, ?_⟩
    · intro n h U
      exact Set.inter_subset_left.trans (hs n h U)
    · intro a ha
      obtain ⟨x, hx, hxs⟩ := hw a (fun n => (ha n).trans (hsub a n))
      have hxt (n : ℕ) : x ∈ (reply t a n).val :=
        ha n (hs (n+1) (fun j => a j.val) (a (n+1)) (hxs (n+1)))
      have hxG (n : ℕ) : x ∈ G n := (hxt n).2
      exact ⟨x, hx.resolve_right (havoid x hxG), hxt⟩
