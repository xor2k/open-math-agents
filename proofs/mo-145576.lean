import OMAStatements.S_mo_145576

theorem OMA.solution : type_of% @OMA.S_mo_145576.main := by
  classical
  intro G V _ _ _ ρ v
  by_cases hv : v = 0
  · subst v
    refine ⟨⊤, 1, ?_, ?_, ?_⟩
    · intro g
      simp
    · intro h
      simp
    · simp only [eq_self, true_or, iff_true]
      rintro c w ⟨g, rfl⟩
      exact ⟨g, by simp⟩
  have mul_scalar {g k : G} {c d : ℂˣ}
      (hg : ρ g v = (c : ℂ) • v) (hk : ρ k v = (d : ℂ) • v) :
      ρ (g * k) v = (↑(c * d) : ℂ) • v := by
    rw [map_mul, Module.End.mul_apply, hk, map_smul, hg,
      smul_comm (d : ℂ) (c : ℂ), smul_smul, Units.val_mul]
  let H : Subgroup G :=
    { carrier := {g | ∃ c : ℂˣ, ρ g v = (c : ℂ) • v}
      one_mem' := ⟨1, by simp⟩
      mul_mem' := by
        rintro g k ⟨c, hc⟩ ⟨d, hd⟩
        exact ⟨c * d, mul_scalar hc hd⟩
      inv_mem' := by
        rintro g ⟨c, hc⟩
        refine ⟨c⁻¹, (ρ.inv_apply_eq_iff).2 ?_⟩
        rw [map_smul, hc, smul_smul, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, one_smul] }
  have scalar_exists (h : H) : ∃ c : ℂˣ, ρ h.1 v = (c : ℂ) • v := h.2
  let scalar (h : H) : ℂˣ := (scalar_exists h).choose
  have scalar_spec (h : H) : ρ h.1 v = (scalar h : ℂ) • v :=
    (scalar_exists h).choose_spec
  have scalar_injective : Function.Injective (fun c : ℂˣ => (c : ℂ) • v) :=
    fun _ _ heq => Units.ext (smul_left_injective ℂ hv heq)
  let χ : H →* ℂˣ :=
    { toFun := scalar
      map_one' := scalar_injective (by simpa using (scalar_spec 1).symm)
      map_mul' := fun g k => scalar_injective
        ((scalar_spec (g * k)).symm.trans (mul_scalar (scalar_spec g) (scalar_spec k))) }
  refine ⟨H, χ, fun _ => Iff.rfl, scalar_spec, ?_⟩
  constructor
  · intro h
    right
    intro c
    have v_mem : v ∈ Set.range (fun g => ρ g v) := ⟨1, by simp⟩
    obtain ⟨g, hg⟩ := h c v v_mem
    let k : H := ⟨g, c, hg⟩
    exact ⟨k, scalar_injective ((scalar_spec k).symm.trans hg)⟩
  · rintro (hzero | hsurj)
    · exact (hv hzero).elim
    rintro c w ⟨g, rfl⟩
    obtain ⟨k, hk⟩ := hsurj c
    refine ⟨g * k.1, ?_⟩
    have hkv : ρ k.1 v = (c : ℂ) • v := by
      rw [← hk]
      exact scalar_spec k
    change ρ (g * k.1) v = (c : ℂ) • ρ g v
    rw [map_mul, Module.End.mul_apply, hkv, map_smul]
