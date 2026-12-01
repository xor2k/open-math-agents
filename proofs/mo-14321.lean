import OMAStatements.S_mo_14321

open Set OMA.S_mo_14321

private theorem stage_subset_preceding (d₀ d₁ : Square → Square) (n : ℕ) :
    stage d₀ d₁ (n + 1) ⊆ stage d₀ d₁ n := by
  induction n with
  | zero => exact subset_univ _
  | succ n ih =>
    exact union_subset_union (image_mono ih) (image_mono ih)

private theorem stage_isCompact {d₀ d₁ : Square → Square}
    (h₀ : Continuous d₀) (h₁ : Continuous d₁) (n : ℕ) :
    IsCompact (stage d₀ d₁ n) := by
  induction n with
  | zero =>
    let : CompactSpace Square :=
      (WithLp.homeomorphProd 2 unitInterval unitInterval).symm.compactSpace
    exact isCompact_univ
  | succ n ih => exact (ih.image h₀).union (ih.image h₁)

-- adapted from `isConnected_iInter_of_antitone` in proofs/mo-452140.lean
private theorem nonempty_iInter_inter_of_nested {X : Type*} [TopologicalSpace X] [T2Space X]
    {s : ℕ → Set X} {F : Set X} (hnest : ∀ n, s (n + 1) ⊆ s n)
    (hc : ∀ n, IsCompact (s n)) (hF : IsClosed F) (hne : ∀ n, (s n ∩ F).Nonempty) :
    ((⋂ n, s n) ∩ F).Nonempty := by
  rw [iInter_inter]
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => s n ∩ F) (fun n => inter_subset_inter_left F (hnest n)) hne
    ((hc 0).inter_right hF) (fun n => (hc n).isClosed.inter hF)

private theorem uniqueFibers_iff_stageCriterion {s : ℕ → Set Square}
    (hnest : ∀ n, s (n + 1) ⊆ s n) (hc : ∀ n, IsCompact (s n))
    {p : Square → unitInterval} (hp : Continuous p) :
    UniqueFibers (⋂ n, s n) p ↔ StageCriterion s p := by
  constructor
  · intro h
    constructor
    · intro n t
      obtain ⟨x, ⟨hx, hxt⟩, _⟩ := h t
      exact ⟨x, mem_iInter.mp hx n, hxt⟩
    · intro ε hε
      by_contra! hfail
      let bad : Set (Square × Square) :=
        {z | p z.1 = p z.2} ∩ {z | ε ≤ dist z.1 z.2}
      have hbad : IsClosed bad :=
        (isClosed_eq (hp.comp continuous_fst) (hp.comp continuous_snd)).inter
          (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
      have hne (n : ℕ) : ((s n ×ˢ s n) ∩ bad).Nonempty := by
        obtain ⟨x, hx, y, hy, hxy, hdist⟩ := hfail n
        exact ⟨(x, y), ⟨hx, hy⟩, hxy, hdist⟩
      obtain ⟨⟨x, y⟩, hmem, hxy, hdist⟩ := nonempty_iInter_inter_of_nested
        (fun n => prod_mono (hnest n) (hnest n)) (fun n => (hc n).prod (hc n)) hbad hne
      have hx : x ∈ ⋂ n, s n := mem_iInter.mpr fun n => (mem_iInter.mp hmem n).1
      have hy : y ∈ ⋂ n, s n := mem_iInter.mpr fun n => (mem_iInter.mp hmem n).2
      obtain ⟨z, _, huniq⟩ := h (p y)
      have heq : x = y := (huniq x ⟨hx, hxy⟩).trans (huniq y ⟨hy, rfl⟩).symm
      change ε ≤ dist x y at hdist
      rw [heq, dist_self] at hdist
      exact (not_le_of_gt hε) hdist
  · rintro ⟨hcover, hsmall⟩ t
    let fiber : Set Square := {x | p x = t}
    have hfiber : IsClosed fiber := isClosed_eq hp continuous_const
    obtain ⟨x, hx, hxt⟩ :=
      nonempty_iInter_inter_of_nested hnest hc hfiber (fun n => hcover n t)
    have hpx : p x = t := hxt
    refine ⟨x, ⟨hx, hpx⟩, ?_⟩
    rintro y ⟨hy, hyt⟩
    by_contra hne
    obtain ⟨n, hn⟩ := hsmall (dist y x) (dist_pos.mpr hne)
    exact (lt_irrefl _) (hn y (mem_iInter.mp hy n) x (mem_iInter.mp hx n) (hyt.trans hpx.symm))

theorem OMA.solution : type_of% @OMA.S_mo_14321.main := by
  intro d₀ d₁ k₀ k₁ h₀ h₁
  have hnest := stage_subset_preceding d₀ d₁
  have hc := stage_isCompact h₀.2.continuous h₁.2.continuous
  exact and_congr (uniqueFibers_iff_stageCriterion hnest hc
      (WithLp.continuous_fst 2 unitInterval unitInterval))
    (uniqueFibers_iff_stageCriterion hnest hc
      (WithLp.continuous_snd 2 unitInterval unitInterval))
