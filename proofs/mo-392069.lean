import OMAStatements.S_mo_392069

open OMA.S_mo_392069

def mo392069Flip : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
  fun v => WithLp.toLp 2 (fun i => if i = 0 then -v i else v i)

lemma mo392069Flip_apply (v : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    mo392069Flip v i = if i = 0 then -v i else v i := rfl

def mo392069Reflection : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toLinearEquiv :=
    { toFun := mo392069Flip
      invFun := mo392069Flip
      left_inv := by
        intro v
        ext i
        simp only [mo392069Flip_apply]
        split_ifs <;> simp
      right_inv := by
        intro v
        ext i
        simp only [mo392069Flip_apply]
        split_ifs <;> simp
      map_add' := by
        intro v w
        ext i
        simp only [mo392069Flip_apply, PiLp.add_apply]
        split_ifs <;> simp [add_comm]
      map_smul' := by
        intro c v
        ext i
        simp only [mo392069Flip_apply, PiLp.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
  norm_map' := by
    intro v
    change ‖mo392069Flip v‖ = ‖v‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [mo392069Flip_apply]
    split_ifs <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_392069.main := by
  let b : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 1
  let x : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  have hb : b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    simp [b]
  have hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    simp [x]
  have hbfix : mo392069Reflection b = b := by
    change mo392069Flip b = b
    ext i
    rw [mo392069Flip_apply]
    split_ifs with h
    · subst i
      simp [b]
    · rfl
  refine ⟨mo392069Reflection, ⟨b, hb⟩, ⟨x, hx⟩, hbfix, ?_, ?_, ?_⟩
  · change mo392069Reflection (-b) = -b
    rw [map_neg, hbfix]
  · change mo392069Flip x = -x
    ext i
    rw [mo392069Flip_apply]
    split_ifs with h
    · rfl
    · simp [x, h]
  · change -x ≠ x
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
    norm_num [x, PiLp.single_apply] at h0
