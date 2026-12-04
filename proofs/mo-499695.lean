import OMAStatements.S_mo_499695

open OMA.S_mo_499695

namespace Mo499695Proof

lemma baire_card : Cardinal.mk (ℕ → ℕ) = Cardinal.continuum := by
  rw [← Cardinal.power_def ℕ ℕ, Cardinal.mk_nat, Cardinal.aleph0_power_aleph0]

lemma baire_univ_card :
    Cardinal.mk (Set.univ : Set (ℕ → ℕ)) = Cardinal.continuum := by
  rw [Cardinal.mk_univ, baire_card]

lemma characteristic_le_of_failure
    {P : Set (ℕ → ℕ) → Prop} {X : Set (ℕ → ℕ)} (hX : ¬ P X) :
    characteristic P ≤ Cardinal.mk X := by
  unfold characteristic
  apply csInf_le'
  change ∃ Y : Set (ℕ → ℕ), ¬ P Y ∧ Cardinal.mk Y = Cardinal.mk X
  exact ⟨X, hX, rfl⟩

lemma le_characteristic_of_failures
    {P : Set (ℕ → ℕ) → Prop} {k : Cardinal.{0}}
    (hne : ∃ X : Set (ℕ → ℕ), ¬ P X)
    (h : ∀ X : Set (ℕ → ℕ), ¬ P X → k ≤ Cardinal.mk X) :
    k ≤ characteristic P := by
  unfold characteristic
  obtain ⟨X, hX⟩ := hne
  refine le_csInf ?_ ?_
  · refine ⟨Cardinal.mk X, ?_⟩
    change ∃ Y : Set (ℕ → ℕ), ¬ P Y ∧ Cardinal.mk Y = Cardinal.mk X
    exact ⟨X, hX, rfl⟩
  · intro c hc
    change (∃ Y : Set (ℕ → ℕ), ¬ P Y ∧ Cardinal.mk Y = c) at hc
    obtain ⟨Y, hY, hcard⟩ := hc
    rw [← hcard]
    exact h Y hY

lemma characteristic_le_continuum
    {P : Set (ℕ → ℕ) → Prop} (hP : ¬ P Set.univ) :
    characteristic P ≤ Cardinal.continuum := by
  rw [← baire_univ_card]
  exact characteristic_le_of_failure (P := P) hP

lemma old_iff_characteristic
    {P : Set (ℕ → ℕ) → Prop} (hP : ¬ P Set.univ) :
    Old P ↔ characteristic P = Cardinal.continuum := by
  classical
  constructor
  · intro hOld
    refine le_antisymm (characteristic_le_continuum hP) ?_
    refine le_characteristic_of_failures ⟨Set.univ, hP⟩ ?_
    intro X hX
    exact le_of_not_gt (fun hlt => hX (hOld X hlt))
  · intro heq X hlt
    by_contra hX
    have hle := characteristic_le_of_failure (P := P) hX
    rw [heq] at hle
    exact (not_lt_of_ge hle) hlt

lemma characteristic_size_lt {k : Cardinal.{0}} (hk : k ≤ Cardinal.continuum) :
    characteristic (fun X => Cardinal.mk X < k) = k := by
  have hmk : k ≤ Cardinal.mk (ℕ → ℕ) := by
    rw [baire_card]
    exact hk
  obtain ⟨X, hX⟩ := Cardinal.le_mk_iff_exists_set.mp hmk
  have hfail : ¬ Cardinal.mk X < k := by
    rw [hX]
    exact lt_irrefl k
  refine le_antisymm ?_ ?_
  · calc
      characteristic (fun Y => Cardinal.mk Y < k) ≤ Cardinal.mk X :=
        characteristic_le_of_failure (P := fun Y => Cardinal.mk Y < k) hfail
      _ = k := hX
  · refine le_characteristic_of_failures
      (P := fun Y => Cardinal.mk Y < k) ⟨X, hfail⟩ ?_
    intro Y hY
    exact le_of_not_gt hY

lemma size_lt_univ_failure {k : Cardinal.{0}} (hk : k ≤ Cardinal.continuum) :
    ¬ Cardinal.mk (Set.univ : Set (ℕ → ℕ)) < k := by
  rw [baire_univ_card]
  exact not_lt_of_ge hk

lemma dominated_univ_failure : ¬ Dominated Set.univ := by
  unfold Dominated
  rintro ⟨f, hf⟩
  have hfinite : (Set.univ : Set ℕ).Finite := by
    apply (hf (fun n => Nat.succ (f n)) (Set.mem_univ _)).subset
    intro n _
    exact Nat.lt_succ_self (f n)
  exact (Set.infinite_univ : (Set.univ : Set ℕ).Infinite) hfinite

end Mo499695Proof

open Mo499695Proof

theorem OMA.solution : type_of% @OMA.S_mo_499695.main := by
  classical
  refine ⟨?_, ?_, ?_, old_iff_characteristic dominated_univ_failure⟩
  · intro P hP
    exact old_iff_characteristic hP
  · intro P Q hP hQ
    refine ⟨?_, ?_⟩
    · constructor
      · intro himp
        by_cases hlt : characteristic P < Cardinal.continuum
        · exact Or.inl hlt
        · have heq : characteristic P = Cardinal.continuum :=
            le_antisymm (characteristic_le_continuum hP) (le_of_not_gt hlt)
          have hOldP : Old P := (old_iff_characteristic hP).mpr heq
          exact Or.inr ((old_iff_characteristic hQ).mp (himp hOldP))
      · rintro (hlt | heq) hOldP
        · exact ((ne_of_lt hlt) ((old_iff_characteristic hP).mp hOldP)).elim
        · exact (old_iff_characteristic hQ).mpr heq
    · intro hle hOldP
      apply (old_iff_characteristic hQ).mpr
      refine le_antisymm (characteristic_le_continuum hQ) ?_
      calc
        Cardinal.continuum = characteristic P :=
          ((old_iff_characteristic hP).mp hOldP).symm
        _ ≤ characteristic Q := hle
  · intro k l hkl hl
    have hk : k < Cardinal.continuum := lt_trans hkl hl
    have hPl := characteristic_size_lt hl.le
    have hQk := characteristic_size_lt hk.le
    refine ⟨(fun X => Cardinal.mk X < l), (fun X => Cardinal.mk X < k),
      (fun _ => Iff.rfl), (fun _ => Iff.rfl), size_lt_univ_failure hl.le,
      size_lt_univ_failure hk.le, hPl, hQk, ?_, ?_⟩
    · intro hOld
      have heq := (old_iff_characteristic (P := fun X => Cardinal.mk X < l)
        (size_lt_univ_failure hl.le)).mp hOld
      exact ((ne_of_lt hl) (hPl.symm.trans heq)).elim
    · rw [hPl, hQk]
      exact not_le_of_gt hkl
