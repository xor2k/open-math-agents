import OMAStatements.S_mo_508133

open OMA.S_mo_508133 Polynomial

/-- The odd sections of the sign-twisted line vanish at the fixed point, as in
Verbitsky's counterexample (https://mathoverflow.net/a/508295). On the affine
line, multiplication by `X` identifies them with the even sections. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508133.main) := by
  intro reflectsIso
  let f : A →ₗ[A] A := LinearMap.mulLeft A X
  have reflect_mul (p : A) : σ (X * p) = -(X * σ p) := by
    simp only [σ, mul_comp, X_comp, neg_mul]
  have equivariant (p : A) : σ (f p) = -(f (σ p)) := reflect_mul p
  have maps_fixed (p : fixed 1) : σ (f p.val) = C (-1) * f p.val := by
    have hp : σ p.val = p.val := by simpa only [C_1, one_mul] using p.property
    change σ (X * p.val) = C (-1) * (X * p.val)
    simp only [reflect_mul, hp, map_neg, C_1, neg_one_mul]
  have bijective_fixed :
      Function.Bijective (fun p : fixed 1 => (⟨f p.val, maps_fixed p⟩ : fixed (-1))) := by
    constructor
    · intro p q hpq
      have hmul : X * p.val = X * q.val := congrArg Subtype.val hpq
      exact Subtype.ext (mul_left_cancel₀ X_ne_zero hmul)
    · intro q
      have hq : σ q.val = -q.val := by
        simpa only [map_neg, C_1, neg_one_mul] using q.property
      have hzero : q.val.eval 0 = -(q.val.eval 0) := by
        simpa only [σ, eval_comp, eval_neg, eval_X, neg_zero] using
          congrArg (eval (0 : ℂ)) hq
      obtain ⟨p, hp⟩ : X ∣ q.val := by
        rw [X_dvd_iff, coeff_zero_eq_eval_zero]
        exact CharZero.neg_eq_self_iff.mp hzero.symm
      have heven : σ p = p := by
        rw [hp, reflect_mul, neg_inj] at hq
        exact mul_left_cancel₀ X_ne_zero hq
      refine ⟨⟨p, by simpa only [C_1, one_mul] using heven⟩, Subtype.ext ?_⟩
      exact hp.symm
  obtain ⟨p, hp⟩ := (reflectsIso f equivariant maps_fixed bijective_fixed).surjective 1
  change X * p = 1 at hp
  have h : (0 : ℂ) = 1 := by
    simpa only [eval_mul, eval_X, zero_mul, eval_one] using congrArg (eval (0 : ℂ)) hp
  exact zero_ne_one h
