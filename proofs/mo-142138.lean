import OMAStatements.S_mo_142138

open OMA.S_mo_142138

private theorem sq_sub_sq_eq_one {a b : ℤ} (h : a ^ 2 - b ^ 2 = 1) :
    (a = 1 ∨ a = -1) ∧ b = 0 := by
  have hfactor : (a - b) * (a + b) = 1 :=
    (show (a - b) * (a + b) = a ^ 2 - b ^ 2 by ring).trans h
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hfactor with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨Or.inl (by omega), by omega⟩
  · exact ⟨Or.inr (by omega), by omega⟩

private theorem isometry_iff_signs (g : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ)) :
    PreservesQ g ↔
      ∃ s t : ℤ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
        ∀ v, g v = (s * v.1, t * v.2) := by
  constructor
  · intro hg
    have h₁ : (g (1, 0)).1 ^ 2 - (g (1, 0)).2 ^ 2 = 1 := by
      simpa [q] using hg (1, 0)
    have h₂ : (g (0, 1)).2 ^ 2 - (g (0, 1)).1 ^ 2 = 1 := by
      have h := hg (0, 1)
      norm_num [q] at h
      linarith only [h]
    obtain ⟨hs, hz₁⟩ := sq_sub_sq_eq_one h₁
    obtain ⟨ht, hz₂⟩ := sq_sub_sq_eq_one h₂
    refine ⟨(g (1, 0)).1, (g (0, 1)).2, hs, ht, ?_⟩
    rintro ⟨x, y⟩
    have hxy : (x, y) = x • ((1, 0) : ℤ × ℤ) + y • ((0, 1) : ℤ × ℤ) := by
      simp [Prod.smul_mk, Prod.mk_add_mk]
    calc
      g (x, y) = g (x • ((1, 0) : ℤ × ℤ) + y • ((0, 1) : ℤ × ℤ)) := congrArg g hxy
      _ = x • g (1, 0) + y • g (0, 1) := by rw [map_add, map_smul, map_smul]
      _ = ((g (1, 0)).1 * x, (g (0, 1)).2 * y) := by
        ext <;> simp [hz₁, hz₂, mul_comm]
  · rintro ⟨s, t, hs, ht, hg⟩ v
    rw [hg]
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp [q]

theorem OMA.solution : type_of% @OMA.S_mo_142138.main := by
  refine ⟨isometry_iff_signs, ?_⟩
  intro V g
  constructor
  · rintro ⟨hq, hV⟩
    obtain ⟨s, t, hs, ht, hg⟩ := (isometry_iff_signs g).mp hq
    refine ⟨s, t, hs, ht, hg, ?_⟩
    intro v hv
    rw [← hg v]
    exact (hV v).mp hv
  · rintro ⟨s, t, hs, ht, hg, hV⟩
    refine ⟨(isometry_iff_signs g).mpr ⟨s, t, hs, ht, hg⟩, ?_⟩
    have mapsTo (v : ℤ × ℤ) (hv : v ∈ V) : g v ∈ V := hg v ▸ hV v hv
    intro v
    refine ⟨mapsTo v, ?_⟩
    intro hv
    have hinv : g (g v) = v := by
      rw [hg (g v), hg v]
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp
    simpa only [hinv] using mapsTo (g v) hv
