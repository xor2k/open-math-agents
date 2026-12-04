import OMAStatements.S_mo_173207
open OMA.S_mo_173207

private def mo173207Height (t : I) : I :=
  ⟨(t : ℝ) * (1 - (t : ℝ)), by
    have h₀ : (0 : ℝ) ≤ t := t.2.1
    have h₁ : (t : ℝ) ≤ 1 := t.2.2
    have h₂ : (0 : ℝ) ≤ 1 - (t : ℝ) := sub_nonneg.mpr h₁
    exact ⟨mul_nonneg h₀ h₂, by
      calc
        (t : ℝ) * (1 - (t : ℝ)) ≤ 1 * (1 - (t : ℝ)) :=
          mul_le_mul_of_nonneg_right h₁ h₂
        _ ≤ 1 := by linarith⟩⟩

private def mo173207Edge : C(I, Disk) :=
  ⟨fun t => (t, 0), continuous_id.prodMk continuous_const⟩

private def mo173207Arc : C(I, Disk) :=
  ⟨fun t => (t, mo173207Height t), continuous_id.prodMk (by
    unfold mo173207Height
    exact (continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val)).subtype_mk _)⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_173207.main) := by
  intro h
  let A : Disk := (0, 0)
  let B : Disk := (1, 0)
  have hab : A ≠ B := by
    intro heq
    have hx := congrArg (fun p : Disk => (p.1 : ℝ)) heq
    change (0 : ℝ) = 1 at hx
    norm_num at hx
  have hedge : Function.Injective mo173207Edge := by
    intro s t heq
    exact congrArg Prod.fst heq
  have harc : Function.Injective mo173207Arc := by
    intro s t heq
    exact congrArg Prod.fst heq
  have hzero : mo173207Arc 0 = A := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (0 : ℝ) * (1 - 0) = 0
      simp
  have hone : mo173207Arc 1 = B := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (1 : ℝ) * (1 - 1) = 0
      simp
  obtain ⟨H, _, _, hfix, heq⟩ :=
    h A B hab (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl)))
      mo173207Edge mo173207Arc hedge harc rfl rfl hzero hone
  let m : I := ⟨(1 : ℝ) / 2, by constructor <;> norm_num⟩
  have hm : mo173207Arc m ∈ H 1 '' Set.range mo173207Edge := by
    rw [heq]
    exact ⟨m, rfl⟩
  obtain ⟨x, ⟨t, rfl⟩, ht⟩ := hm
  rw [hfix 1 (mo173207Edge t) (Or.inr (Or.inr (Or.inl rfl)))] at ht
  have hx := congrArg (fun p : Disk => (p.2 : ℝ)) ht
  change (0 : ℝ) = (1 / 2) * (1 - 1 / 2) at hx
  norm_num at hx
