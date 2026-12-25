import OMAStatements.S_mo_263604

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_263604.main := by
  have key : ∀ (A : Type) [Ring A] (φ : A ≃+* A),
      Nonempty (ModuleCat.restrictScalars.{0} φ.toRingHom ≅ 𝟭 (ModuleCat.{0} A)) ↔
        ∃ u : Aˣ, ∀ a, φ a = (u : A) * a * (↑u⁻¹ : A) := by
    intro A _ φ
    constructor
    · rintro ⟨α⟩
      let R : ModuleCat.{0} A := ModuleCat.of A A
      let f : A →+ A := (α.hom.app R).hom.toAddMonoidHom
      let finv : A →+ A := (α.inv.app R).hom.toAddMonoidHom
      have hfg : ∀ x, f (finv x) = x := by
        intro x
        have h := congrArg (fun k => k.hom x) (α.inv_hom_id_app R)
        exact h
      have hgf : ∀ x, finv (f x) = x := by
        intro x
        have h := congrArg (fun k => k.hom x) (α.hom_inv_id_app R)
        exact h
      have hlin : ∀ a x : A, f (φ a * x) = a * f x := by
        intro a x
        exact (α.hom.app R).hom.map_smul a x
      have hnat : ∀ x b : A, f (x * b) = f x * b := by
        intro x b
        let r : R ⟶ R := ModuleCat.ofHom (LinearMap.toSpanSingleton A A b ∘ₗ LinearMap.id)
        let r' : R ⟶ R := ModuleCat.ofHom
          { toFun := fun y : A => y * b
            map_add' := fun y z => add_mul y z b
            map_smul' := fun a y => mul_assoc a y b }
        have h := congrArg (fun k => k.hom x) (α.hom.naturality r')
        exact h
      let c : A := f 1
      have hfx : ∀ x, f x = c * x := by
        intro x
        have := hnat 1 x
        rwa [one_mul] at this
      have hcomm : ∀ a, c * φ a = a * c := by
        intro a
        have := hlin a 1
        rw [mul_one, hfx] at this
        exact this
      have h1 : c * finv 1 = 1 := by rw [← hfx, hfg]
      have h2 : finv 1 * c = 1 := by
        have : f (finv 1 * c) = f 1 := by
          rw [hfx, ← mul_assoc, h1, one_mul]
        have := congrArg finv this
        rwa [hgf, hgf] at this
      refine ⟨⟨finv 1, c, h2, h1⟩, fun a => ?_⟩
      show φ a = finv 1 * a * c
      rw [mul_assoc, ← hcomm, ← mul_assoc, h2, one_mul]
    · rintro ⟨u, hu⟩
      have hk : ∀ a : A, (↑u⁻¹ : A) * φ a = a * (↑u⁻¹ : A) := by
        intro a
        rw [hu, mul_assoc (u : A), Units.inv_mul_cancel_left]
      have hk' : ∀ a : A, (u : A) * a = φ a * (u : A) := by
        intro a
        rw [hu, Units.inv_mul_cancel_right]
      have iso : ∀ M : ModuleCat.{0} A,
          Nonempty { e : (ModuleCat.restrictScalars.{0} φ.toRingHom).obj M ≅ M //
            ∀ m, e.hom.hom m = (↑u⁻¹ : A) • (show M from m) } := by
        intro M
        let N := (ModuleCat.restrictScalars.{0} φ.toRingHom).obj M
        let F : N →+ M :=
          { toFun := fun m => (↑u⁻¹ : A) • (show M from m)
            map_zero' := by
              show (↑u⁻¹ : A) • (0 : M) = 0
              exact smul_zero _
            map_add' := fun x y => smul_add (↑u⁻¹ : A) (show M from x) (show M from y) }
        have hF : ∀ (a : A) (m : N), F (a • m) = a • F m := by
          intro a m
          show (↑u⁻¹ : A) • (φ a • (show M from m)) = a • ((↑u⁻¹ : A) • (show M from m))
          rw [smul_smul, smul_smul, hk]
        let L : N →ₗ[A] M := { F with map_smul' := hF }
        have hL : Function.Bijective L := by
          constructor
          · intro x y h
            have h' := congrArg (fun z : M => (u : A) • z) h
            change (u : A) • ((↑u⁻¹ : A) • (show M from x)) = (u : A) • ((↑u⁻¹ : A) • (show M from y)) at h'
            rwa [smul_smul, smul_smul, Units.mul_inv, one_smul, one_smul] at h'
          · intro y
            refine ⟨(show N from (u : A) • y), ?_⟩
            change (↑u⁻¹ : A) • ((u : A) • y) = y
            rw [smul_smul, Units.inv_mul, one_smul]
        exact ⟨⟨(LinearEquiv.ofBijective L hL).toModuleIso, fun m => rfl⟩⟩
      let e := fun M => Classical.choice (iso M)
      refine ⟨NatIso.ofComponents (fun M => (e M).1) ?_⟩
      intro M N g
      ext m
      change (e N).1.hom.hom (g.hom m) = g.hom ((e M).1.hom.hom m)
      refine ((e N).2 _).trans (Eq.trans ?_ (congrArg g.hom ((e M).2 m)).symm)
      exact (g.hom.map_smul (↑u⁻¹ : A) (show M from m)).symm
  refine ⟨key, ?_, ?_⟩
  · intro A _ φ
    rw [key A φ]
    constructor
    · rintro ⟨u, hu⟩ a
      rw [hu, mul_comm (u : A), mul_assoc, Units.mul_inv, mul_one]
    · intro h
      exact ⟨1, fun a => by simp [h a]⟩
  · let U : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, -1]
    have hU : U * U = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
    let u : (Matrix (Fin 2) (Fin 2) ℚ)ˣ := ⟨U, U, hU, hU⟩
    let φ : Matrix (Fin 2) (Fin 2) ℚ ≃+* Matrix (Fin 2) (Fin 2) ℚ :=
      { toFun := fun x => U * x * U
        invFun := fun x => U * x * U
        left_inv := fun x => by
          simp only [mul_assoc, hU, mul_one]
          rw [← mul_assoc, hU, one_mul]
        right_inv := fun x => by
          simp only [mul_assoc, hU, mul_one]
          rw [← mul_assoc, hU, one_mul]
        map_mul' := fun x y => by
          simp only [mul_assoc]
          rw [← mul_assoc U U, hU, one_mul]
        map_add' := fun x y => by
          rw [mul_add, add_mul] }
    refine ⟨φ, ⟨!![0, 1; 0, 0], ?_⟩, (key _ φ).2 ⟨u, fun a => rfl⟩⟩
    intro h
    have := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℚ => m 0 1) h
    simp [φ, U, Matrix.mul_apply, Fin.sum_univ_two] at this
    norm_num at this
