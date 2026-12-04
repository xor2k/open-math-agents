import OMAStatements.S_mo_203781

open OMA.S_mo_203781

lemma mo203781_frame {G H : Type*} [Group G] [Group H] (p : G →* H) :
    FrameRule p := by
  intro ι F a g h
  dsimp only
  have ht (i j : ι) :
      (p (F i) * a i) * ((a i)⁻¹ * p (g i j) * a j) = p (F j) * a j := by
    calc
      _ = (p (F i) * p (g i j)) * a j := by group
      _ = p (F j) * a j := by rw [← map_mul, h i j]
  constructor
  · intro i j b
    constructor
    · intro hb
      exact mul_left_cancel (hb.trans (ht i j).symm)
    · rintro rfl
      exact ht i j
  · intro i j k
    have hg : g i j * g j k = g i k := by
      apply mul_left_cancel (a := F i)
      rw [← mul_assoc, h i j, h j k, h i k]
    calc
      _ = (a i)⁻¹ * (p (g i j) * p (g j k)) * a k := by group
      _ = _ := by rw [← map_mul, hg]

theorem OMA.solution : type_of% @OMA.S_mo_203781.main := by
  refine ⟨mo203781_frame, ?_, ?_⟩
  · intro R S _ _ n _ _ s
    let p : Matrix.GeneralLinearGroup n R →* Matrix.GeneralLinearGroup n S :=
      Matrix.GeneralLinearGroup.map s
    refine ⟨p, mo203781_frame p, ?_, ?_⟩
    · intro g i j
      rfl
    · intro a
      refine ⟨MulAut.conj a⁻¹, ?_⟩
      intro g
      simp [MulAut.conj_apply]
  · intro X ι _ σ hσ hh U hU hcover
    let V : ι × ι → Set X := fun q => U q.1 ∩ σ ⁻¹' U q.2
    refine ⟨V, ?_, ?_, ?_⟩
    · intro q
      exact ⟨(hU q.1).inter ((hU q.2).preimage hσ), fun _ hx => hx.1⟩
    · intro x
      obtain ⟨i, hi⟩ := hcover x
      obtain ⟨j, hj⟩ := hcover (σ x)
      exact ⟨(i, j), hi, hj⟩
    · intro q
      ext x
      change (σ x ∈ U q.1 ∧ σ (σ x) ∈ U q.2) ↔
        (x ∈ U q.2 ∧ σ x ∈ U q.1)
      rw [hh x, and_comm]
