import OMAStatements.S_mo_495822

open OMA.S_mo_495822

theorem OMA.solution : type_of% @OMA.S_mo_495822.main := by
  intro M N _ _ f g K h
  let φ : C(Torus f, ℝ) :=
    { toFun := Quot.lift (fun x : M × ℝ => (K x).2 - x.2) (by
        rintro x _ rfl
        show _ = (K (shift f x)).2 - (shift f x).2
        rw [h]
        simp only [shift]
        ring)
      continuous_toFun := continuous_quot_lift _ (by
        have := K.continuous
        fun_prop) }
  refine ⟨{ toFun := fun p => height f p.2 + (((1 - (p.1 : ℝ)) * φ p.2 : ℝ) : AddCircle (1:ℝ))
            continuous_toFun := by
              have h1 := (height f).continuous
              have h2 := φ.continuous
              have h3 : Continuous (fun r : ℝ => (r : AddCircle (1:ℝ))) := continuous_quotient_mk'
              fun_prop
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro q
    induction q using Quot.ind with
    | mk x =>
      simp only [Set.Icc.coe_zero, sub_zero, one_mul]
      change ((x.2 : ℝ) : AddCircle (1:ℝ)) + (((K x).2 - x.2 : ℝ) : AddCircle (1:ℝ)) = ((K x).2 : AddCircle (1:ℝ))
      rw [← AddCircle.coe_add]  
      congr 1
      ring
  · intro q
    simp
