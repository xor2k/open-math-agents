import OMAStatements.S_mo_357708

open OMA.S_mo_357708

def mo357708RealForm : LinearMap.BilinForm ℝ ℝ where
  toFun x :=
    { toFun := fun y => x * y
      map_add' := by
        intro y z
        exact mul_add x y z
      map_smul' := by
        intro c y
        simp [smul_eq_mul]
        ring }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    simp [add_mul]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro y
    simp [smul_eq_mul]
    ring

def mo357708ProductForm : LinearMap.BilinForm ℝ (ℝ × ℝ) where
  toFun x :=
    { toFun := fun y => x.1 * y.1 + 2 * (x.2 * y.2)
      map_add' := by
        intro y z
        simp
        ring
      map_smul' := by
        intro c y
        simp [smul_eq_mul]
        ring }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    simp
    ring
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro y
    simp [smul_eq_mul]
    ring

lemma mo357708RealSimple : IsSimpleAlg ℝ := by
  classical
  refine ⟨inferInstance, ?_⟩
  intro I _
  by_cases h : ∃ x : ℝ, x ∈ I ∧ x ≠ 0
  · obtain ⟨x, hx, hx0⟩ := h
    right
    apply top_unique
    intro z _
    have hz : (z / x) • x ∈ I := I.smul_mem _ hx
    rwa [smul_eq_mul, div_mul_cancel₀ _ hx0] at hz
  · left
    apply bot_unique
    intro x hx
    have hx0 : x = 0 := by
      by_contra hn
      exact h ⟨x, hx, hn⟩
    simp [hx0]

lemma mo357708RealAssoc :
    IsAssocInner (fun x y : ℝ => x * y) mo357708RealForm := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    change x * y = y * x
    ring
  · intro x hx
    change 0 < x * x
    exact mul_self_pos.mpr hx
  · intro x y z
    change (x * y) * z = y * (x * z)
    ring

lemma mo357708ProductAssoc :
    IsAssocInner (fun x y : ℝ × ℝ => (x.1 * y.1, x.2 * y.2)) mo357708ProductForm := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    change x.1 * y.1 + 2 * (x.2 * y.2) = y.1 * x.1 + 2 * (y.2 * x.2)
    ring
  · rintro ⟨a, b⟩ h
    change 0 < a * a + 2 * (b * b)
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by
        intro hb
        exact h (by simp [ha, hb])
      have hbpos := mul_self_pos.mpr hb
      nlinarith
    · have hapos := mul_self_pos.mpr ha
      nlinarith [mul_self_nonneg b]
  · intro x y z
    change (x.1 * y.1) * z.1 + 2 * ((x.2 * y.2) * z.2) =
      y.1 * (x.1 * z.1) + 2 * (y.2 * (x.2 * z.2))
    ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357708.main) := by
  intro h
  obtain ⟨c, _, hc⟩ := h ℝ ℝ mo357708RealForm mo357708RealForm
    mo357708RealSimple mo357708RealSimple mo357708RealAssoc mo357708RealAssoc
    mo357708ProductForm mo357708ProductAssoc
  have h₁ := hc (1, 0) (1, 0)
  have h₂ := hc (0, 1) (0, 1)
  change 1 * 1 + 2 * (0 * 0) = c * (1 * 1 + 0 * 0) at h₁
  change 0 * 0 + 2 * (1 * 1) = c * (0 * 0 + 1 * 1) at h₂
  norm_num at h₁ h₂
  linarith
