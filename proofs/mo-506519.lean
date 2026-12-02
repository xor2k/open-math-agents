import OMAStatements.S_mo_506519

section

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]

-- Restriction to the dual numbers records the value and the first-order coefficient
-- (Will Sawin, MathOverflow 506519).
private def dualLift (p : A →ₐ[k] B) (d : A →ₗ[k] B)
    (leibniz : ∀ a b, d (a * b) = p a * d b + p b * d a) : A →ₐ[k] TrivSqZeroExt B B := by
  have d_one : d 1 = 0 := (add_eq_left (a := d 1)).mp <| by
    simpa only [one_mul, map_one] using (leibniz 1 1).symm
  let pair : A →ₗ[k] TrivSqZeroExt B B := p.toLinearMap.prod d
  refine AlgHom.ofLinearMap pair (TrivSqZeroExt.ext (map_one p) d_one) ?_
  intro a b
  refine TrivSqZeroExt.ext (map_mul p a b) ?_
  rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul]
  exact leibniz a b

private def liftCoeff (s : A →ₐ[k] TrivSqZeroExt B B) : A →ₗ[k] B :=
  ((TrivSqZeroExt.sndHom B B).restrictScalars k).comp s.toLinearMap

private theorem liftCoeff_leibniz (s : A →ₐ[k] TrivSqZeroExt B B) (p : A →ₐ[k] B)
    (hs : ∀ a, (s a).fst = p a) (a b : A) :
    liftCoeff s (a * b) = p a * liftCoeff s b + p b * liftCoeff s a := by
  change (s (a * b)).snd = p a * (s b).snd + p b * (s a).snd
  simp only [map_mul, TrivSqZeroExt.snd_mul, hs, op_smul_eq_smul, smul_eq_mul]

end

theorem OMA.solution : type_of% @OMA.S_mo_506519.main := by
  intro k A _ _ _
  constructor
  · refine ⟨{
      toFun := fun d =>
        ⟨dualLift (AlgHom.id k A) d.toLinearMap (fun a b => d.leibniz a b), fun _ => rfl⟩
      invFun := fun s =>
        Derivation.mk' (liftCoeff s.val) (liftCoeff_leibniz s.val (AlgHom.id k A) s.property)
      left_inv := fun _ => Derivation.ext fun _ => rfl
      right_inv := fun s => Subtype.ext (AlgHom.ext fun a =>
        TrivSqZeroExt.ext (s.property a).symm rfl) }⟩
  · intro p
    refine ⟨{
      toFun := fun d =>
        let linear : A →ₗ[k] k :=
          { toFun := d.toFun, map_add' := d.map_add', map_smul' := d.map_smul' }
        ⟨dualLift p linear d.leibniz', fun _ => rfl⟩
      invFun := fun s =>
        let linear := liftCoeff s.val
        { toFun := linear
          map_add' := linear.map_add
          map_smul' := linear.map_smul
          leibniz' := liftCoeff_leibniz s.val p s.property }
      left_inv := fun d => by cases d; rfl
      right_inv := fun s => Subtype.ext (AlgHom.ext fun a =>
        TrivSqZeroExt.ext (s.property a).symm rfl) }⟩
