import OMAStatements.S_mo_136175
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_136175.main := by
  refine ⟨fun k _ x y => ?_, fun K V W _ _ _ _ _ q F G r δ h1 h2 h3 h4 hF hG => ?_⟩
  · constructor
    · rintro ⟨u, z, h, rfl, rfl⟩
      exact mul_eq_zero.mp (by linear_combination h)
    · intro h
      refine ⟨-(x * y), 0, ?_, rfl, ?_⟩
      · ring
      · rcases h with rfl | rfl <;> simp
  · have hrinj : ∀ v, r v = 0 → v = 0 := fun v hv => by
      obtain ⟨a, ha⟩ := (h1 v).1 hv
      simpa using ha.symm
    have hdinj : ∀ v, δ v = 0 → v = 0 := fun v hv => by
      obtain ⟨a, ha⟩ := (h3 v).1 hv
      simpa using ha.symm
    obtain ⟨v, hv⟩ := (h2 ((1:K), (1:K))).1 (by simp)
    obtain ⟨u, hu⟩ := (h4 (1:K)).1 (by simp)
    have hv0 : v ≠ 0 := by
      rintro rfl
      have := congrArg Prod.fst hv
      simp at this
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    have hFv : F v = v := sub_eq_zero.mp (hrinj _ (by rw [map_sub, hF, sub_self]))
    have hGu : G u = u := sub_eq_zero.mp (hdinj _ (by rw [map_sub, hG, sub_self]))
    constructor
    · intro w h
      obtain ⟨hA, hB⟩ := h
      have := hA 0 v hv0 (by simp [hFv])
      have := hB 0 u hu0 (by simp [hGu])
      omega
    · intro w h
      obtain ⟨hA, hB⟩ := h
      have := hA 2 u hu0 (by simp [hGu])
      have := hB (-2) v hv0 (by simp [hFv])
      omega
