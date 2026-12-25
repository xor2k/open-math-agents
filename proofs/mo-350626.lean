import OMAStatements.S_mo_350626
import Mathlib

open OMA.S_mo_350626

theorem OMA.solution : type_of% @OMA.S_mo_350626.main := by
  refine ⟨?_, ?_⟩
  · intro R _ A T _ _ _ _ a hsurj
    let eQ : (A ⧸ LinearMap.ker a) ≃ₗ[R] T :=
      LinearMap.quotKerEquivOfSurjective a hsurj
    let toForm : {h : T →ₗ[R] A // a.comp h = LinearMap.id} →
        {ω : A →ₗ[R] LinearMap.ker a // ω.comp (LinearMap.ker a).subtype = LinearMap.id} :=
      fun ⟨h, hh⟩ =>
        ⟨(LinearMap.id - h.comp a).codRestrict (LinearMap.ker a) (fun v => by
            rw [LinearMap.mem_ker]
            change a (v - h (a v)) = 0
            rw [map_sub, show a (h (a v)) = a v from LinearMap.congr_fun hh (a v), sub_self]),
          LinearMap.ext fun ⟨k, hk⟩ => Subtype.ext (by
            rw [LinearMap.mem_ker] at hk
            change k - h (a k) = k
            rw [hk, map_zero, sub_zero])⟩
    let toLift : {ω : A →ₗ[R] LinearMap.ker a // ω.comp (LinearMap.ker a).subtype = LinearMap.id} →
        {h : T →ₗ[R] A // a.comp h = LinearMap.id} :=
      fun ⟨ω, hω⟩ =>
        let p : A →ₗ[R] A := LinearMap.id - (LinearMap.ker a).subtype.comp ω
        have hp_ker : LinearMap.ker a ≤ LinearMap.ker p := by
          intro k hk
          rw [LinearMap.mem_ker]
          change k - (ω k).1 = 0
          have h1 : ω k = ⟨k, hk⟩ := LinearMap.congr_fun hω ⟨k, hk⟩
          rw [h1, sub_self]
        let h : T →ₗ[R] A := (Submodule.liftQ (LinearMap.ker a) p hp_ker).comp eQ.symm.toLinearMap
        ⟨h, LinearMap.ext fun t => by
          obtain ⟨v, rfl⟩ := hsurj t
          have he : eQ.symm (a v) = Submodule.Quotient.mk v :=
            eQ.symm_apply_eq.mpr rfl
          change a ((Submodule.liftQ (LinearMap.ker a) p hp_ker) (eQ.symm (a v))) = a v
          rw [he]
          change a (v - (ω v).1) = a v
          rw [map_sub, (ω v).2, sub_zero]⟩
    let e : {h : T →ₗ[R] A // a.comp h = LinearMap.id} ≃
        {ω : A →ₗ[R] LinearMap.ker a // ω.comp (LinearMap.ker a).subtype = LinearMap.id} :=
      { toFun := toForm
        invFun := toLift
        left_inv := fun ⟨h, hh⟩ => by
          apply Subtype.ext; apply LinearMap.ext; intro t
          obtain ⟨v, rfl⟩ := hsurj t
          have he : eQ.symm (a v) = Submodule.Quotient.mk v := eQ.symm_apply_eq.mpr rfl
          simp only [toLift, toForm, LinearMap.comp_apply, LinearEquiv.coe_coe, he,
            Submodule.liftQ_apply, LinearMap.sub_apply, LinearMap.id_apply,
            LinearMap.codRestrict_apply, Submodule.subtype_apply]
          abel
        right_inv := fun ⟨ω, hω⟩ => by
          apply Subtype.ext; apply LinearMap.ext; intro v; apply Subtype.ext
          have he : eQ.symm (a v) = Submodule.Quotient.mk v := eQ.symm_apply_eq.mpr rfl
          simp only [toLift, toForm, LinearMap.comp_apply, LinearEquiv.coe_coe, he,
            Submodule.liftQ_apply, LinearMap.sub_apply, LinearMap.id_apply,
            LinearMap.codRestrict_apply, Submodule.subtype_apply]
          abel }
    refine ⟨⟨e⟩, fun ⟨h, hh⟩ => ?_⟩
    have hah : ∀ t : T, a (h t) = t := fun t => LinearMap.congr_fun hh t
    let eSplit : A ≃ₗ[R] (LinearMap.ker a × T) :=
      { toFun := fun v =>
          (⟨v - h (a v), by rw [LinearMap.mem_ker, map_sub, hah, sub_self]⟩, a v)
        invFun := fun q => q.1.1 + h q.2
        map_add' := fun u v => by ext <;> simp [map_add] <;> abel
        map_smul' := fun c v => by ext <;> simp [map_smul, smul_sub]
        left_inv := fun v => by simp
        right_inv := fun ⟨⟨k, hk⟩, t⟩ => by
          rw [LinearMap.mem_ker] at hk
          ext
          · simp [map_add, hk, hah]
          · simp [map_add, hk, hah] }
    exact ⟨eSplit⟩
  · intro S _ D g A hg0 hgi0 hA1
    have hd_neg : ∀ x : S, D.d (-x) = -D.d x := by
      intro x
      have h0 : D.d 0 = 0 := by
        have h := D.d_add 0 0; rw [add_zero] at h
        exact add_right_cancel (by rw [← h, zero_add])
      have h := D.d_add x (-x)
      rw [add_neg_cancel, h0] at h
      exact eq_neg_of_add_eq_zero_right h.symm
    have hd_sub : ∀ x y : S, D.d (x - y) = D.d x - D.d y := by
      intro x y; rw [sub_eq_add_neg, D.d_add, hd_neg, ← sub_eq_add_neg]
    have hdinv : D.d g.inv = -(g.inv * D.d g.val * g.inv) := by
      have h := D.leibniz00 hg0 hgi0
      rw [g.val_inv, D.d_one] at h
      have h1 : g.val * D.d g.inv = -(D.d g.val * g.inv) :=
        eq_neg_of_add_eq_zero_right h.symm
      have h2 := congrArg (fun x => g.inv * x) h1
      simp only [← mul_assoc, g.inv_val, one_mul, mul_neg] at h2
      exact h2
    have hcov : curv D (gaugeAct D g A) = g.val * curv D A * g.inv := by
      unfold curv gaugeAct
      rw [hd_sub, D.leibniz10 (D.mul_deg01 hg0 hA1) hgi0, D.leibniz01 hg0 hA1,
        D.leibniz10 (D.d_deg0 hg0) hgi0, D.d_sq_zero hg0, hdinv]
      have hsq : (g.val * A * g.inv - D.d g.val * g.inv) *
          (g.val * A * g.inv - D.d g.val * g.inv) =
          g.val * (A * A) * g.inv -
          g.val * A * g.inv * D.d g.val * g.inv -
          D.d g.val * A * g.inv +
          D.d g.val * g.inv * D.d g.val * g.inv := by
        rw [sub_mul, mul_sub, mul_sub]
        have t1 : g.val * A * g.inv * (g.val * A * g.inv) = g.val * (A * A) * g.inv := by
          calc g.val * A * g.inv * (g.val * A * g.inv)
              = g.val * A * (g.inv * g.val) * A * g.inv := by simp only [mul_assoc]
            _ = g.val * (A * A) * g.inv := by rw [g.inv_val, mul_one]; simp only [mul_assoc]
        have t2 : D.d g.val * g.inv * (g.val * A * g.inv) = D.d g.val * A * g.inv := by
          calc D.d g.val * g.inv * (g.val * A * g.inv)
              = D.d g.val * (g.inv * g.val) * A * g.inv := by simp only [mul_assoc]
            _ = D.d g.val * A * g.inv := by rw [g.inv_val, mul_one]
        rw [t1, t2]
        simp only [mul_assoc]
        abel
      rw [hsq]
      simp only [zero_mul, mul_neg, sub_neg_eq_add, add_mul, mul_add, mul_assoc]
      abel
    refine ⟨hdinv, hcov, ?_⟩
    constructor
    · intro h0; rw [hcov, h0, mul_zero, zero_mul]
    · intro h0
      rw [hcov] at h0
      have h1 := congrArg (fun x => g.inv * x * g.val) h0
      simp only [mul_zero, zero_mul] at h1
      rw [show g.inv * (g.val * curv D A * g.inv) * g.val =
            (g.inv * g.val) * curv D A * (g.inv * g.val) by simp only [mul_assoc],
          g.inv_val, one_mul, mul_one] at h1
      exact h1
