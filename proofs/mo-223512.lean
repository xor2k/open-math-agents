import OMAStatements.S_mo_223512

open OMA.S_mo_223512

theorem OMA.solution : type_of% @OMA.S_mo_223512.main := by
  intro E _ _ _ f hf ι _ F hF ε hε
  classical
  have hsep : ∀ k, ∃ δ : ℝ, 0 < δ ∧ (¬ (graph f ∩ F k).Nonempty →
      ∀ p ∈ F k, δ ≤ |p.2 - f p.1|) := by
    intro k
    by_cases h : (graph f ∩ F k).Nonempty
    · exact ⟨1, one_pos, fun h' => absurd h h'⟩
    · rcases (F k).eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, fun _ p hp => by simp [he] at hp⟩
      obtain ⟨p, hp, hmin⟩ := (hF k).exists_isMinOn hne
        ((continuous_snd.sub (hf.comp continuous_fst)).abs.continuousOn :
          ContinuousOn (fun p : E × ℝ => |p.2 - f p.1|) (F k))
      refine ⟨|p.2 - f p.1|, ?_, fun _ q hq => hmin hq⟩
      apply abs_pos.2
      intro h0
      exact h ⟨p, sub_eq_zero.1 h0, hp⟩
  choose δ hδ hfar using hsep
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨η, hη, hηε, hηδ⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ∀ k, η ≤ δ k := by
    have hne : (insert ε (Finset.univ.image δ)).Nonempty := Finset.insert_nonempty _ _
    refine ⟨(insert ε (Finset.univ.image δ)).min' hne, ?_, ?_, ?_⟩
    · rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hε
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hy
        exact hδ k
    · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    · exact fun k => Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  have hpt : ∀ k, (graph f ∩ F k).Nonempty → ∃ x : E, (x, f x) ∈ F k := by
    rintro k ⟨⟨x, y⟩, h1, h2⟩
    have h1' : y = f x := h1
    exact ⟨x, h1' ▸ h2⟩
  choose pt hptF using hpt
  set P : Set E := Set.range (fun k : {k : ι // (graph f ∩ F k).Nonempty} => pt k.1 k.2) with hP
  have hPfin : P.Finite := Set.finite_range _
  let t : E → Set ℝ := fun x => if x ∈ P then {f x} else Metric.ball (f x) η
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x
    by_cases h : x ∈ P
    · simp only [t, if_pos h]; exact convex_singleton _
    · simp only [t, if_neg h]; exact convex_ball _ _
  have Hloc : ∀ x : E, ∃ c : ℝ, ∀ᶠ y in nhds x, c ∈ t y := by
    intro x
    refine ⟨f x, ?_⟩
    have h1 : ∀ᶠ y in nhds x, f x ∈ Metric.ball (f y) η := by
      have := hf.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (f x) hη)
      filter_upwards [this] with y hy
      rw [Metric.mem_ball, dist_comm]
      exact hy
    have h2 : ∀ᶠ y in nhds x, y ∈ P → y = x := by
      have hc : IsClosed (P \ {x}) := (hPfin.subset Set.sdiff_subset).isClosed
      have : ∀ᶠ y in nhds x, y ∈ (P \ {x})ᶜ := hc.isOpen_compl.mem_nhds (by simp)
      filter_upwards [this] with y hy hyP
      by_contra hne
      exact hy ⟨hyP, hne⟩
    filter_upwards [h1, h2] with y hy1 hy2
    by_cases h : y ∈ P
    · simp only [t, if_pos h]
      rw [hy2 h]; rfl
    · simp only [t, if_neg h]; exact hy1
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (modelWithCornersSelf ℝ E) (n := (⊤ : ℕ∞)) ht Hloc
  have hclose : ∀ x, |g x - f x| < η := by
    intro x
    have := hg x
    by_cases h : x ∈ P
    · simp only [t, if_pos h, Set.mem_singleton_iff] at this
      rw [this]; simpa using hη
    · simp only [t, if_neg h, Metric.mem_ball, Real.dist_eq] at this
      exact this
  refine ⟨g, g.contMDiff.contDiff, fun x => lt_of_lt_of_le (hclose x) hηε, fun k => ?_⟩
  constructor
  · rintro ⟨⟨x, y⟩, h1, h2⟩
    by_contra h
    have h1' : y = g x := h1
    have := hfar k h _ h2
    simp only [h1'] at this
    exact absurd (lt_of_lt_of_le (hclose x) (hηδ k)) (not_lt.2 this)
  · intro h
    refine ⟨(pt k h, f (pt k h)), ?_, hptF k h⟩
    have hmem : pt k h ∈ P := ⟨⟨k, h⟩, rfl⟩
    have := hg (pt k h)
    simp only [t, if_pos hmem, Set.mem_singleton_iff] at this
    exact this.symm
