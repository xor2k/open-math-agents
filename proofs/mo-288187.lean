import OMAStatements.S_mo_288187

open OMA.S_mo_288187

private theorem section_subset {K : Type*} [Field K] : X' K ⊆ X K := by
  intro v hv
  change v 1 = v 0 ^ 3 ∧ v 2 = v 0 ^ 2 at hv
  change v 1 ^ 2 = v 2 ^ 3
  rw [hv.1, hv.2]
  ring

private theorem orbit_iff {K : Type*} [Field K] (v w : Fin 3 → K) :
    (∃ t : K, w = act t v) ↔ (w 1 = v 1 ∧ w 2 = v 2) := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨w 0 - v 0, ?_⟩
    funext i
    fin_cases i
    · change w 0 = v 0 + (w 0 - v 0)
      ring
    · exact h₁
    · exact h₂

private theorem cusp_parameter {K : Type*} [Field K] {y z : K} (h : y ^ 2 = z ^ 3) :
    ∃! s : K, s ^ 3 = y ∧ s ^ 2 = z := by
  by_cases hz : z = 0
  · subst z
    have hy : y = 0 := by simpa using h
    subst y
    exact ⟨0, by simp, fun s hs => by simpa using hs.2⟩
  · have hs : (y / z) ^ 2 = z := by
      rw [div_pow, h, pow_succ, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hz)]
    refine ⟨y / z, ⟨?_, hs⟩, ?_⟩
    · rw [pow_succ, hs, mul_comm, div_mul_cancel₀ _ hz]
    · intro s hs'
      apply (eq_div_iff hz).2
      rw [← hs'.2, ← hs'.1]
      ring

private theorem no_invariant_extension (K : Type*) [Field K] [IsAlgClosed K] :
    ¬ ∃ P : MvPolynomial (Fin 3) K,
        (∀ t : K, ∀ v ∈ X K, MvPolynomial.eval (act t v) P = MvPolynomial.eval v P) ∧
        (∀ v ∈ X' K, MvPolynomial.eval v P = v 0) := by
  rintro ⟨P, hInv, hRestrict⟩
  let f : Fin 3 → Polynomial K := ![0, Polynomial.X ^ 3, Polynomial.X ^ 2]
  let F := MvPolynomial.eval₂Hom Polynomial.C f
  -- Substitution of zero, the cube, and the square leaves the linear coefficient zero.
  have hCoeff : ∀ Q : MvPolynomial (Fin 3) K, (F Q).coeff 1 = 0 := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [F, MvPolynomial.eval₂Hom_C]
    | add Q R hQ hR => simp [hQ, hR]
    | mul_X Q i _ =>
      rw [map_mul, show F (MvPolynomial.X i) = f i from MvPolynomial.eval₂Hom_X' _ _ _]
      fin_cases i <;> simp [f, Polynomial.coeff_mul_X_pow']
  have hEval (s : K) : (F P).eval s = s := by
    let v : Fin 3 → K := ![s, s ^ 3, s ^ 2]
    have hv' : v ∈ X' K := ⟨rfl, rfl⟩
    have hv : v ∈ X K := section_subset hv'
    have hPoint : (Polynomial.evalRingHom s) ∘ f = act (-s) v := by
      funext i
      fin_cases i <;> simp [f, act, v, Polynomial.evalRingHom]
    have hC : (Polynomial.evalRingHom s).comp Polynomial.C = RingHom.id K :=
      RingHom.ext fun a => Polynomial.eval_C
    change (Polynomial.evalRingHom s) (MvPolynomial.eval₂ Polynomial.C f P) = s
    rw [MvPolynomial.eval₂_comp_left, hC, hPoint, MvPolynomial.eval₂_id,
      hInv (-s) v hv, hRestrict v hv']
    rfl
  have heq : F P = Polynomial.X := Polynomial.funext fun s => by simpa using hEval s
  simpa [heq] using hCoeff P

theorem OMA.solution : type_of% @OMA.S_mo_288187.main := by
  intro K _ _
  refine ⟨section_subset, ?_, orbit_iff, ?_, no_invariant_extension K⟩
  · intro t v hv
    exact hv
  · intro v hv
    obtain ⟨s, hs, hUnique⟩ := cusp_parameter (show v 1 ^ 2 = v 2 ^ 3 from hv)
    let w : Fin 3 → K := ![s, v 1, v 2]
    have hw : w ∈ X' K := ⟨hs.1.symm, hs.2.symm⟩
    refine ⟨w, ⟨hw, (orbit_iff v w).2 ⟨rfl, rfl⟩⟩, ?_⟩
    rintro u ⟨hu, hOrbit⟩
    change u 1 = u 0 ^ 3 ∧ u 2 = u 0 ^ 2 at hu
    obtain ⟨h₁, h₂⟩ := (orbit_iff v u).1 hOrbit
    have h₀ : u 0 = s := hUnique _ ⟨hu.1.symm.trans h₁, hu.2.symm.trans h₂⟩
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
