import OMAStatements.S_mo_281895

namespace Mo281895Proof

open OMA.S_mo_281895

private def topFlag : WithTop ℕ →o Bool where
  toFun x := if x = ⊤ then ⊤ else ⊥
  monotone' := by
    intro x y hxy
    by_cases hx : x = ⊤
    · have hy : y = ⊤ := top_le_iff.mp (hx ▸ hxy)
      simp [hx, hy]
    · simp [hx]

/-- Mark the points strictly above the natural number `n`. -/
private def cutoff (n : ℕ) : WithTop ℕ →o Bool where
  toFun x := if x ≤ (n : WithTop ℕ) then ⊥ else ⊤
  monotone' := by
    intro x y hxy
    by_cases hy : y ≤ (n : WithTop ℕ)
    · simp [hxy.trans hy, hy]
    · simp [hy]

private theorem topFlag_le_cutoff (n : ℕ) : topFlag ≤ cutoff n := by
  intro x
  by_cases hx : x = ⊤
  · subst x
    simp [topFlag, cutoff]
  · simp [topFlag, hx]

private theorem cutoff_pres (n : ℕ) : Pres (cutoff n) := by
  intro s _ _ a hs
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (cutoff n).monotone (hs.1 hx)
  · intro b hb
    by_cases ha : a ≤ (n : WithTop ℕ)
    · simp [cutoff, ha]
    · have hex : ∃ x ∈ s, ¬ x ≤ (n : WithTop ℕ) := by
        by_contra! h
        exact ha (hs.2 h)
      obtain ⟨x, hx, hxn⟩ := hex
      simpa [cutoff, ha, hxn] using hb (Set.mem_image_of_mem (cutoff n) hx)

private theorem natRange_lub : IsLUB (Set.range ((↑) : ℕ → WithTop ℕ)) ⊤ := by
  refine ⟨fun _ _ => le_top, ?_⟩
  intro b hb
  cases b using WithTop.recTopCoe with
  | top => exact le_rfl
  | coe n =>
    have hn : ((n + 1 : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ) :=
      hb (Set.mem_range_self (n + 1))
    exact (Nat.not_succ_le_self n (WithTop.coe_le_coe.mp hn)).elim

end Mo281895Proof

open Mo281895Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281895.main) := by
  intro h
  obtain ⟨r, hr, hmajor, hleast⟩ := h (WithTop ℕ) Bool topFlag
  have hfinite (n : ℕ) : r (n : WithTop ℕ) ≤ ⊥ := by
    simpa [cutoff] using hleast (cutoff n) (cutoff_pres n) (topFlag_le_cutoff n) (n : WithTop ℕ)
  have hpres := hr _ ⟨_, Set.mem_range_self 0⟩
    (directedOn_range.mpr WithTop.coe_mono.directed_le) _ natRange_lub
  have hbot : r ⊤ ≤ ⊥ := by
    apply hpres.2
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact hfinite n
  have htop : (⊤ : Bool) ≤ r ⊤ := by
    simpa [topFlag] using hmajor (⊤ : WithTop ℕ)
  exact (by decide : ¬ (⊤ : Bool) ≤ ⊥) (htop.trans hbot)
