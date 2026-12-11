import OMAStatements.S_mo_215026

open MeasureTheory Set
open scoped ContDiff Manifold

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215026.main) := by
  intro h
  let F : ℝ × ℝ → ℝ := fun q => q.1 * q.1 + q.2
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ F :=
    (contMDiff_fst.mul contMDiff_fst).add contMDiff_snd
  have hD : ∀ y : ℝ, ∃ (U : Set ℝ) (p : ℝ → ℝ), IsOpen U ∧ y ∈ U ∧
        ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ p U ∧
        ∀ z ∈ U, Function.Surjective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) p z) ∧
          LinearMap.ker (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) p z).toLinearMap = (fun _ => ⊥) z := by
    intro y
    refine ⟨univ, id, isOpen_univ, mem_univ _, contMDiffOn_id, fun z _ => ?_⟩
    rw [mfderiv_id]
    exact ⟨fun v => ⟨v, rfl⟩, LinearMap.ker_id⟩
  have htr : ∀ x : ℝ × ℝ, LinearMap.range
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) F x).toLinearMap ⊔ (fun _ => (⊥ : Submodule ℝ ℝ)) (F x) = ⊤ := by
    intro x
    rw [eq_top_iff]
    intro v _
    apply Submodule.mem_sup_left
    let g : ℝ → ℝ × ℝ := fun s => (x.1, s)
    have hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) g x.2 :=
      ((contMDiff_const.prodMk contMDiff_id : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ g)).mdifferentiableAt (by simp)
    have hFd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) F (g x.2) :=
      hF.mdifferentiableAt (by simp)
    have hc := mfderiv_comp_apply x.2 hFd hg v
    have hcomp : F ∘ g = fun s => x.1 * x.1 + s := rfl
    have hv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (F ∘ g) x.2 v = v := by
      rw [hcomp, mfderiv_eq_fderiv]
      have hd : HasFDerivAt (fun s : ℝ => x.1 * x.1 + s) (ContinuousLinearMap.id ℝ ℝ) x.2 :=
        (hasFDerivAt_id x.2).const_add _
      rw [hd.fderiv]; rfl
    exact ⟨_, hc.symm.trans hv⟩
  have := h ℝ ℝ ℝ ℝ ℝ ℝ ℝ (fun _ => ⊥) F hD hF htr 0
  have hset : {s : ℝ | ¬ ∀ m : ℝ, LinearMap.range
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => F (x, s)) m).toLinearMap ⊔
            (fun _ => (⊥ : Submodule ℝ ℝ)) (F (m, s)) = ⊤} = univ := by
    ext s
    simp only [mem_univ, iff_true, not_forall]
    refine ⟨0, ?_⟩
    rw [mfderiv_eq_fderiv]
    have : fderiv ℝ (fun x : ℝ => F (x, s)) 0 = 0 := by
      have hd : HasFDerivAt (fun x : ℝ => x * x + s) (0 : ℝ →L[ℝ] ℝ) 0 := by
        have := ((hasDerivAt_id (0:ℝ)).mul (hasDerivAt_id (0:ℝ))).add_const s
        simp at this
        simpa using this.hasFDerivAt
      exact hd.fderiv
    intro hc
    have h1 := (Submodule.eq_top_iff'.mp hc) (1 : ℝ)
    obtain ⟨y, ⟨w, hw⟩, z, hz, hyz⟩ := Submodule.mem_sup.mp h1
    have hz0 : z = 0 := (Submodule.mem_bot ℝ).mp hz
    have hw0 : y = 0 := by
      rw [← hw]
      change (fderiv ℝ (fun x : ℝ => F (x, s)) 0) w = 0
      rw [this]; rfl
    rw [hz0, hw0] at hyz
    have h2 : (0:ℝ) + 0 = 1 := hyz
    norm_num at h2
  rw [hset, chartAt_self_eq] at this
  simp at this
