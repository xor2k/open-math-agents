import OMAStatements.S_arxiv_2610_35319

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35319.main := by
  intro E F _ _ _ _ A D C S u v t force Sdot hu hv hS hSyl
  have hSu : HasDerivAt (fun s => S s (u s)) (Sdot (u t) + (S t) (A (u t) + force)) t :=
    hS.clm_apply hu
  have hsum : HasDerivAt (fun s => v s + S s (u s))
      ((D (v t) + C (u t)) + (Sdot (u t) + (S t) (A (u t) + force))) t :=
    hv.add hSu
  convert hsum using 1
  have hSyl_u : (Sdot + (S t).comp A - D.comp (S t)) (u t) = (-C) (u t) := by
    rw [hSyl]
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, neg_apply, map_add] at hSyl_u ⊢
  abel_nf
  rw [sub_eq_neg_add] at hSyl_u
  have : D ((S t) (u t)) = Sdot (u t) + (S t) (A (u t)) + C (u t) := by
    have h1 := congrArg (fun x => x + D ((S t) (u t)) + C (u t)) hSyl_u
    abel_nf at h1 ⊢
    exact h1.symm
  rw [this]
  abel
