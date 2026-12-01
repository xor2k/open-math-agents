import OMAStatements.S_mo_220132

open OMA.S_mo_220132

private theorem regularTorsorTrivialization (n : ℕ) (K : Type)
    [DivisionRing K] [TopologicalSpace K] :
    ∃ T : Quot (Rel n K) ≃ₜ (Fin n → K), ∀ g : G n,
      ∃ L : (Fin n → K) ≃ₗ[K] (Fin n → K), ∀ v, T (Quot.mk _ (g, v)) = L v := by
  let f (p : G n × (Fin n → K)) : Fin n → K := p.2 ∘ p.1
  have respects : ∀ p q, Rel n K p q → f p = f q := by
    intro p q hrel
    obtain ⟨h, hg, hv⟩ := hrel
    funext i
    simp [f, hg, hv, Equiv.Perm.mul_apply]
  have hf : Continuous f := by
    exact continuous_prod_of_discrete_left.mpr fun g =>
      continuous_pi fun i => continuous_apply (g i)
  let T : Quot (Rel n K) ≃ₜ (Fin n → K) :=
    { toFun := Quot.lift f respects
      invFun := fun w => Quot.mk _ (1, w)
      left_inv := by
        intro q
        induction q using Quot.inductionOn with
        | _ p =>
          obtain ⟨g, v⟩ := p
          symm
          apply Quot.sound
          exact ⟨g⁻¹, (inv_mul_cancel g).symm, rfl⟩
      right_inv := fun _ => rfl
      continuous_toFun := continuous_quot_lift respects hf
      continuous_invFun := continuous_quot_mk.comp (continuous_const.prodMk continuous_id) }
  exact ⟨T, fun g => ⟨LinearEquiv.piCongrLeft K (fun _ : Fin n => K) g |>.symm,
    fun _ => rfl⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_220132.main := by
  refine ⟨fun _ σ => Matrix.det_permutation σ, ?_⟩
  intro n hn
  refine ⟨?_, regularTorsorTrivialization n⟩
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  exact ⟨Equiv.swap a b, by simp [Equiv.Perm.sign_swap hab]⟩
