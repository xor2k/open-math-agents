import OMAStatements.S_mo_259265

open TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_259265.main := by
  intro X _ F Q p hp ι U cover q s lift K B d
  have htop : ∀ i, U i ≤ (⊤ : Opens X) := fun _ => le_top
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    change p _ (F.res inf_le_right (s j) - F.res inf_le_left (s i)) = 0
    rw [map_sub, ← hp, ← hp, lift j, lift i, Q.comp_res, Q.comp_res, sub_self]
  · intro i j k
    abel
  · rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨a, ha⟩
      let r : ∀ i, F.A (U i) := fun i => s i - (a i).val
      have hcompat : ∀ i j, F.res inf_le_left (r i) = F.res inf_le_right (r j) := by
        intro i j
        have h := congrFun (congrFun ha i) j
        change F.res inf_le_right (a j).val - F.res inf_le_left (a i).val =
          F.res inf_le_right (s j) - F.res inf_le_left (s i) at h
        dsimp only [r]
        rw [map_sub, map_sub]
        calc
          _ = F.res inf_le_right (s j) -
              (F.res inf_le_right (s j) - F.res inf_le_left (s i)) -
              F.res inf_le_left (a i).val := by abel
          _ = _ := by rw [← h]; abel
      obtain ⟨t, ht, _⟩ := F.glue ⊤ U htop cover r hcompat
      have hpt : ∀ i, Q.res (htop i) (p ⊤ t) = Q.res (htop i) q := by
        intro i
        rw [hp, ht i]
        have ha0 : p (U i) (a i).val = 0 := (a i).property
        change p (U i) (s i - (a i).val) = _
        rw [map_sub, lift i, ha0, sub_zero]
      obtain ⟨z, _, hz⟩ := Q.glue ⊤ U htop cover (fun i => Q.res (htop i) q)
        (by intro i j; rw [Q.comp_res, Q.comp_res])
      exact ⟨t, (hz _ hpt).trans (hz q (fun _ => rfl)).symm⟩
    · rintro ⟨t, ht⟩
      let a : ∀ i, K (U i) := fun i =>
        ⟨s i - F.res (htop i) t, by
          change p (U i) (s i - F.res (htop i) t) = 0
          rw [map_sub, ← hp, ht, lift i, sub_self]⟩
      refine ⟨a, ?_⟩
      funext i j
      change F.res inf_le_right (s j - F.res (htop j) t) -
        F.res inf_le_left (s i - F.res (htop i) t) =
        F.res inf_le_right (s j) - F.res inf_le_left (s i)
      rw [map_sub, map_sub, F.comp_res, F.comp_res]
      abel
