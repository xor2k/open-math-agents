import OMAStatements.S_mo_165691

open OMA.S_mo_165691

variable {ι M : Type*} [AddCommGroup M]

private theorem prepend_single (i : ι) (w : List ι) (m : M) :
    prepend i (Finsupp.single w m) = Finsupp.single (i :: w) m := by
  exact Finsupp.embDomain_single ⟨List.cons i, List.cons_injective⟩ w m

private noncomputable def differentialHom (act : ι → M →+ M) : List ι → M →+ (List ι →₀ M)
  | [] => 0
  | i :: w => (Finsupp.singleAddHom w).comp (act i) -
      (prepend i).comp (differentialHom act w)

private theorem differentialHom_apply (act : ι → M →+ M) (w : List ι) (m : M) :
    differentialHom act w m = differential act w m := by
  induction w with
  | nil => rfl
  | cons i w ih =>
      simp [differentialHom, differential, ih]

variable {k : Type*} [Field k] [Module k M]

private theorem lodayBoundary_prepend (act : ι → M →+ M) (a : ι)
    (p w : List ι) (m : M) :
    lodayBoundary (fun _ _ => (0 : ι →₀ k)) act (a :: p) w m =
      prepend a (lodayBoundary (fun _ _ => (0 : ι →₀ k)) act p w m) := by
  induction w generalizing p with
  | nil => simp [lodayBoundary]
  | cons j w ih =>
      rw [lodayBoundary, lodayBoundary]
      simp [lodayFace, ih, map_sub]

private theorem lodayBoundary_eq_differential (act : ι → M →+ M) (w : List ι) (m : M) :
    lodayBoundary (fun _ _ => (0 : ι →₀ k)) act [] w m = differential act w m := by
  induction w with
  | nil => simp [lodayBoundary, differential]
  | cons i w ih =>
      rw [lodayBoundary]
      simp [lodayFace, lodayBoundary_prepend, ih, differential]

theorem OMA.solution : type_of% @OMA.S_mo_165691.main := by
  intro k ι M _ _ _ action comm
  let act : ι → M →+ M := fun i => (action i).toAddMonoidHom
  let D := Finsupp.liftAddHom (differentialHom act)
  have on_single (w : List ι) (m : M) : D (Finsupp.single w m) = differential act w m := by
    rw [Finsupp.liftAddHom_apply_single, differentialHom_apply]
  let coefficientAction (i : ι) : (List ι →₀ M) →+ (List ι →₀ M) :=
    Finsupp.mapRange.addMonoidHom (act i)
  have coefficient_on_single (i : ι) (w : List ι) (m : M) :
      coefficientAction i (Finsupp.single w m) = Finsupp.single w (act i m) :=
    Finsupp.mapRange_single (hf := map_zero (act i))
  have homotopy (i : ι) :
      D.comp (prepend i) + (prepend i).comp D = coefficientAction i := by
    apply Finsupp.addHom_ext
    intro w m
    simp [prepend_single, on_single, coefficient_on_single, differential]
  have homotopy_apply (i : ι) (z : List ι →₀ M) :
      D (prepend i z) + prepend i (D z) = coefficientAction i z :=
    DFunLike.congr_fun (homotopy i) z
  have coefficients_commute_with_prepend (i j : ι) :
      (coefficientAction i).comp (prepend j) = (prepend j).comp (coefficientAction i) := by
    apply Finsupp.addHom_ext
    intro w m
    simp [prepend_single, coefficient_on_single]
  have coefficient_commutes (i : ι) (w : List ι) (m : M) :
      coefficientAction i (differential act w m) = differential act w (act i m) := by
    induction w with
    | nil => simp [differential]
    | cons j w ih =>
        have commute (z : List ι →₀ M) :
            coefficientAction i (prepend j z) = prepend j (coefficientAction i z) :=
          DFunLike.congr_fun (coefficients_commute_with_prepend i j) z
        have h : act i (act j m) = act j (act i m) := comm i j m
        simp [differential, map_sub, coefficient_on_single, commute, ih, h]
  have square_zero : D.comp D = 0 := by
    apply Finsupp.addHom_ext
    intro w m
    change D (D (Finsupp.single w m)) = 0
    induction w with
    | nil => simp [on_single, differential]
    | cons i w ih =>
        rw [on_single, differential, map_sub, on_single, sub_eq_zero]
        have ih' : D (differential act w m) = 0 := by
          simpa only [on_single] using ih
        have h := homotopy_apply i (differential act w m)
        rw [ih', map_zero, add_zero, coefficient_commutes] at h
        exact h.symm
  exact ⟨D, on_single, fun w m => (on_single w m).trans
      (lodayBoundary_eq_differential act w m).symm,
    fun z => DFunLike.congr_fun square_zero z, homotopy_apply⟩
