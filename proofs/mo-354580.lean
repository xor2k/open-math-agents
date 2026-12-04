import OMAStatements.S_mo_354580

open OMA.S_mo_354580

theorem OMA.solution : type_of% @OMA.S_mo_354580.main := by
  intro V _ _ σ hσ v
  have hσσ (w : V) : σ (σ w) = w := by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using DFunLike.congr_fun hσ w
  let a : ℂ := 1 / 2
  have ha : a + a = 1 := by norm_num [a]
  refine ⟨(a • (v + σ v), a • (v - σ v)), ⟨?_, ?_, ?_⟩, ?_⟩
  · change σ (a • (v + σ v)) = a • (v + σ v)
    simp only [map_smul, map_add, hσσ, add_comm]
  · change σ (a • (v - σ v)) = -(a • (v - σ v))
    simp only [map_smul, map_sub, hσσ, ← smul_neg, neg_sub]
  · change v = a • (v + σ v) + a • (v - σ v)
    rw [← smul_add, show (v + σ v) + (v - σ v) = v + v by abel,
      smul_add, ← add_smul, ha, one_smul]
  · rintro q ⟨hq₁, hq₂, hqv⟩
    apply Prod.ext
    · change q.1 = a • (v + σ v)
      rw [hqv, map_add, hq₁, hq₂,
        show (q.1 + q.2) + (q.1 + -q.2) = q.1 + q.1 by abel,
        smul_add, ← add_smul, ha, one_smul]
    · change q.2 = a • (v - σ v)
      rw [hqv, map_add, hq₁, hq₂,
        show (q.1 + q.2) - (q.1 + -q.2) = q.2 + q.2 by abel,
        smul_add, ← add_smul, ha, one_smul]
