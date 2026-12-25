import OMAStatements.S_mo_214472
import Mathlib

open OMA.S_mo_214472

theorem OMA.solution : type_of% @OMA.S_mo_214472.main := by
  have hcongr : ∀ {R : Type _} [CommRing R] (k : ℕ) {M N : Type _}
      [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N],
      (M ≃ₗ[R] N) → IsKthSyzygy R k M → IsKthSyzygy R k N := by
    intro R _ k
    induction k with
    | zero =>
      intro M N _ _ _ _ e hM
      have : Module.Finite R M := hM
      exact Module.Finite.equiv e
    | succ k ih =>
      intro M N _ _ _ _ e ⟨r, f, hinj, hq⟩
      let f' : N →ₗ[R] (Fin r → R) := f.comp e.symm.toLinearMap
      have hinj' : Function.Injective f' := hinj.comp e.symm.injective
      have hrng : LinearMap.range f' = LinearMap.range f := by
        ext v
        simp only [LinearMap.mem_range, f', LinearMap.comp_apply]
        constructor
        · rintro ⟨y, hy⟩; exact ⟨e.symm y, hy⟩
        · rintro ⟨x, hx⟩; exact ⟨e x, by simpa using hx⟩
      refine ⟨r, f', hinj', ?_⟩
      exact ih (Submodule.quotEquivOfEq _ _ hrng.symm) hq
  have hmono : ∀ (R : Type _) [CommRing R] [IsNoetherianRing R] (k : ℕ) (M : Type _)
      [AddCommGroup M] [Module R M], IsKthSyzygy R (k + 1) M → IsKthSyzygy R k M := by
    intro R _ _ k
    induction k with
    | zero =>
      intro M _ _ ⟨r, f, hinj, _⟩
      have : Module.Finite R (LinearMap.range f) := inferInstance
      exact Module.Finite.equiv (LinearEquiv.ofInjective f hinj).symm
    | succ k ih =>
      intro M _ _ ⟨r, f, hinj, hq⟩
      exact ⟨r, f, hinj, ih _ hq⟩
  refine ⟨hmono, ?_, ?_, ?_, ?_⟩
  · intro R _ _ M _ _ ⟨r, f, hinj, _⟩ a m ha ham
    apply hinj
    rw [map_zero]
    funext i
    have hi : a * f m i = 0 := by
      have h : a • f m = 0 := by rw [← map_smul, ham, map_zero]
      have h' := congrFun h i
      simpa [Pi.smul_apply, smul_eq_mul] using h'
    exact (mul_eq_zero.mp hi).resolve_left ha
  · intro R _ k
    induction k with
    | zero =>
      intro n
      change Module.Finite R (Fin n → R)
      infer_instance
    | succ k ih =>
      intro n
      refine ⟨n, LinearMap.id, Function.injective_id, ?_⟩
      have hsub : Subsingleton ((Fin n → R) ⧸ LinearMap.range (LinearMap.id : (Fin n → R) →ₗ[R] Fin n → R)) := by
        rw [LinearMap.range_id]
        infer_instance
      let e : (Fin 0 → R) ≃ₗ[R]
          ((Fin n → R) ⧸ LinearMap.range (LinearMap.id : (Fin n → R) →ₗ[R] Fin n → R)) :=
        { toFun := fun _ => 0
          invFun := fun _ => Fin.elim0
          map_add' := fun _ _ => (add_zero 0).symm
          map_smul' := fun c _ => (smul_zero c).symm
          left_inv := fun v => funext fun i => Fin.elim0 i
          right_inv := fun q => Subsingleton.elim _ _ }
      exact hcongr k e (ih 0)
  · intro R _ k
    induction k with
    | zero =>
      intro M N _ _ _ _ hM hN
      have : Module.Finite R M := hM
      have : Module.Finite R N := hN
      change Module.Finite R (M × N)
      infer_instance
    | succ k ih =>
      intro M N _ _ _ _ ⟨r, f, hinjf, hqf⟩ ⟨s, g, hinjg, hqg⟩
      let eSum : ((Fin r → R) × (Fin s → R)) ≃ₗ[R] (Fin (r + s) → R) :=
        (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin s) R R).symm.trans
          (LinearEquiv.funCongrLeft R R finSumFinEquiv.symm)
      let fg : M × N →ₗ[R] (Fin (r + s) → R) :=
        eSum.toLinearMap.comp (f.prodMap g)
      have hinj : Function.Injective fg := eSum.injective.comp (hinjf.prodMap hinjg)
      have heqQ : (((Fin r → R) ⧸ LinearMap.range f) × ((Fin s → R) ⧸ LinearMap.range g)) ≃ₗ[R]
          ((Fin (r + s) → R) ⧸ LinearMap.range fg) := by
        let φ : ((Fin r → R) × (Fin s → R)) →ₗ[R] ((Fin (r + s) → R) ⧸ LinearMap.range fg) :=
          (Submodule.mkQ (LinearMap.range fg)).comp eSum.toLinearMap
        let ψ : (((Fin r → R) ⧸ LinearMap.range f) × ((Fin s → R) ⧸ LinearMap.range g)) →ₗ[R]
            ((Fin (r + s) → R) ⧸ LinearMap.range fg) :=
          (Submodule.liftQ (LinearMap.range f) (φ.comp (LinearMap.inl R _ _)) (by
            rintro _ ⟨m, rfl⟩
            change Submodule.mkQ (LinearMap.range fg) (eSum (f m, 0)) = 0
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact ⟨(m, 0), by simp [fg]⟩)).coprod
          (Submodule.liftQ (LinearMap.range g) (φ.comp (LinearMap.inr R _ _)) (by
            rintro _ ⟨n, rfl⟩
            change Submodule.mkQ (LinearMap.range fg) (eSum (0, g n)) = 0
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact ⟨(0, n), by simp [fg]⟩))
        refine LinearEquiv.ofBijective ψ ⟨?_, ?_⟩
        · rw [injective_iff_map_eq_zero]
          rintro ⟨q1, q2⟩ hq
          obtain ⟨v1, rfl⟩ := Submodule.Quotient.mk_surjective _ q1
          obtain ⟨v2, rfl⟩ := Submodule.Quotient.mk_surjective _ q2
          have hmem : eSum (v1, v2) ∈ LinearMap.range fg := by
            have h0 : Submodule.Quotient.mk (eSum (v1, 0)) + Submodule.Quotient.mk (eSum (0, v2)) =
                (0 : (Fin (r + s) → R) ⧸ LinearMap.range fg) := hq
            rw [← Submodule.Quotient.mk_add, ← map_add] at h0
            have hadd : ((v1, (0 : Fin s → R)) + ((0 : Fin r → R), v2)) = (v1, v2) := by
              ext <;> simp
            rw [hadd] at h0
            exact (Submodule.Quotient.mk_eq_zero _).mp h0
          obtain ⟨⟨m, n⟩, hmn⟩ := hmem
          have hpair : (f m, g n) = (v1, v2) := eSum.injective hmn
          apply Prod.ext
          · exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨m, congrArg Prod.fst hpair⟩
          · exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨n, congrArg Prod.snd hpair⟩
        · intro q
          obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          let v := eSum.symm w
          refine ⟨(Submodule.Quotient.mk v.1, Submodule.Quotient.mk v.2), ?_⟩
          have hval : ψ (Submodule.Quotient.mk v.1, Submodule.Quotient.mk v.2) =
              Submodule.Quotient.mk (eSum (v.1, 0)) + Submodule.Quotient.mk (eSum (0, v.2)) := rfl
          rw [hval, ← Submodule.Quotient.mk_add, ← map_add]
          have hadd : (v.1, (0 : Fin s → R)) + ((0 : Fin r → R), v.2) = v := by ext <;> simp
          rw [hadd, eSum.apply_symm_apply]
      exact ⟨r + s, fg, hinj, hcongr k heqQ (ih _ _ hqf hqg)⟩
  · intro hsyz
    obtain ⟨r, f, hinj, _⟩ := hsyz
    have hkill : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
    have h0 : f (1 : ZMod 2) = 0 := by
      funext i
      have hi : (2 : ℤ) * f (1 : ZMod 2) i = 0 := by
        have h : (2 : ℤ) • f 1 = 0 := by rw [← map_smul, hkill, map_zero]
        have h' := congrFun h i
        simpa [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h'
      change f (1 : ZMod 2) i = 0
      omega
    have h10 : (1 : ZMod 2) = 0 := hinj (by rw [h0, map_zero])
    exact one_ne_zero h10
