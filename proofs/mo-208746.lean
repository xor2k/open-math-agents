import OMAStatements.S_mo_208746

open OMA.S_mo_208746

private abbrev S₃ := Equiv.Perm (Fin 3)

private theorem product_hasNontrivialRep (G : Type) [Group G] :
    HasNontrivialRep (G × S₃) 1 := by
  let χ (e : G × S₃) : ℂ := ((Equiv.Perm.sign e.2 : ℤ) : ℂ)
  let ρ : Representation ℂ (G × S₃) (Fin 1 → ℂ) :=
    { toFun := fun e => χ e • 1
      map_one' := by simp [χ]
      map_mul' := by
        intro x y
        apply LinearMap.ext
        intro v
        change χ (x * y) • v = χ x • (χ y • v)
        rw [smul_smul]
        simp [χ] }
  refine ⟨ρ, (1, Equiv.swap 0 1), fun _ => 1, ?_⟩
  intro h
  have h₀ := congrFun h 0
  change χ (1, Equiv.swap 0 1) * 1 = 1 at h₀
  norm_num [χ, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)] at h₀

theorem OMA.solution : type_of% @OMA.S_mo_208746.main := by
  intro G _ _ d _
  constructor
  · rintro ⟨E, _, _, π, _, _, k, hkd, ρ, g, v, hg⟩
    have hk : k ≠ 0 := by
      rintro rfl
      exact hg (Subsingleton.elim _ _)
    omega
  · intro hd
    refine ⟨G × S₃, inferInstance, inferInstance, MonoidHom.fst G S₃,
      fun g => ⟨(g, 1), rfl⟩, ?_, 1, hd, product_hasNontrivialRep G⟩
    intro hcenter
    let s : S₃ := Equiv.swap 0 1
    let t : S₃ := Equiv.swap 1 2
    have hs : (1, s) ∈ (MonoidHom.fst G S₃).ker := rfl
    have hcomm := Subgroup.mem_center_iff.mp (hcenter hs) (1, t)
    have h₀ := congrArg (fun p : G × S₃ => p.2 0) hcomm
    exact (by decide : (t * s) 0 ≠ (s * t) 0) h₀
