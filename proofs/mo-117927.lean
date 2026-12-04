import OMAStatements.S_mo_117927
open OMA.S_mo_117927
open Polynomial IntermediateField

lemma mo117927_primitive (E : Type*) [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E] :
    ∃ x : E, (minpoly ℚ x).natDegree = Module.finrank ℚ E ∧ ℚ⟮x⟯ = ⊤ := by
  obtain ⟨x, hx⟩ := Field.exists_primitive_element ℚ E
  refine ⟨x, ?_, hx⟩
  rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral x), hx,
    IntermediateField.finrank_top']

theorem OMA.solution : type_of% @OMA.S_mo_117927.main := by
  classical
  intro n hn p h
  obtain ⟨e⟩ := h
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let translations : Multiplicative (Fin n) →* Equiv.Perm (Fin n) :=
    { toFun := fun a => Equiv.addLeft (Multiplicative.toAdd a)
      map_one' := by
        ext1 x
        change 0 + x = x
        exact zero_add x
      map_mul' := by
        intro a b
        ext1 x
        rw [Equiv.Perm.mul_apply]
        change (Multiplicative.toAdd a + Multiplicative.toAdd b) + x =
          Multiplicative.toAdd a + (Multiplicative.toAdd b + x)
        exact add_assoc _ _ _ }
  have hinj : Function.Injective translations := by
    intro a b hab
    have hab' := congrArg (fun σ : Equiv.Perm (Fin n) => σ 0) hab
    change Multiplicative.toAdd a + 0 = Multiplicative.toAdd b + 0 at hab'
    exact Multiplicative.toAdd.injective (by simpa only [add_zero] using hab')
  let f := e.symm.toMonoidHom.comp translations
  have hf : Function.Injective f := e.symm.injective.comp hinj
  let H := f.range
  have hH : Nat.card H = n := by
    calc
      Nat.card H = Nat.card (Multiplicative (Fin n)) :=
        (Nat.card_congr (Equiv.ofInjective f hf)).symm
      _ = n := Nat.card_fin n
  let L : IntermediateField ℚ p.SplittingField := IntermediateField.fixedField H
  let : IsSplittingField ℚ p.SplittingField p := IsSplittingField.splittingField p
  let : Normal ℚ p.SplittingField := Normal.of_isSplittingField p
  let : IsGalois ℚ p.SplittingField := IsGalois.mk
  have hE : Module.finrank ℚ p.SplittingField = n.factorial := by
    rw [← IsGalois.card_aut_eq_finrank ℚ p.SplittingField]
    calc
      Nat.card (p.Gal) = Nat.card (Equiv.Perm (Fin n)) := Nat.card_congr e.toEquiv
      _ = n.factorial := by rw [Nat.card_perm, Nat.card_fin]
  have hLE : Module.finrank L p.SplittingField = n :=
    (IntermediateField.finrank_fixedField_eq_card H).trans hH
  have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hnfac : n.factorial = n * (n - 1).factorial := by
    simpa only [hn'] using Nat.factorial_succ (n - 1)
  have hL : Module.finrank ℚ L = (n - 1).factorial := by
    have ht := Module.finrank_mul_finrank ℚ L p.SplittingField
    rw [hLE, hE, hnfac, Nat.mul_comm (Module.finrank ℚ L) n] at ht
    exact Nat.eq_of_mul_eq_mul_left hn ht
  obtain ⟨a, ha, _⟩ := mo117927_primitive L
  obtain ⟨s, hs, hgen⟩ := mo117927_primitive p.SplittingField
  let α : p.SplittingField := a
  refine ⟨α, s - α, ?_, ?_⟩
  · have hmin := minpoly.algebraMap_eq (A := ℚ)
      (algebraMap L p.SplittingField).injective a
    change minpoly ℚ α = minpoly ℚ a at hmin
    rw [hmin, ha, hL]
  · have hsum : α + (s - α) = s := by abel
    rw [hsum, hs, hE]
    exact ⟨rfl, hgen⟩
