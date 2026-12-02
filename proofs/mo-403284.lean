import OMAStatements.S_mo_403284
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403284.main := by
  intro K _ _ n hn f hf
  classical
  obtain ⟨b, hb⟩ : ∃ b : Fin n → K, MvPolynomial.eval b f ≠ MvPolynomial.eval 0 f := by
    by_contra! h
    apply hf (MvPolynomial.eval 0 f)
    apply MvPolynomial.funext
    intro x
    simpa using h x

  -- Restrict to the line through zero and b, where the endpoint values differ.
  let line (i : Fin n) := Polynomial.C (b i) * Polynomial.X
  let p := MvPolynomial.eval₂Hom Polynomial.C line f
  have hpEval (t : K) : p.eval t = MvPolynomial.eval (fun i => b i * t) f := by
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by
      apply RingHom.ext
      intro c
      simp
    simpa [p, line, MvPolynomial.eval₂_id, hC] using
      (MvPolynomial.polynomial_eval_eval₂ (x := t) Polynomial.C line f)
  have hp : p.natDegree ≠ 0 := by
    intro h
    have he : p.eval 1 = p.eval 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h]
      simp
    apply hb
    have hzero : (fun _ : Fin n => (0 : K)) = 0 := rfl
    simpa only [hpEval, mul_one, mul_zero, hzero] using he

  let L := AlgebraicClosure K
  let a := algebraMap K L
  let q := (p.comp (Polynomial.X ^ 2)).map a
  have hq : 2 ≤ q.natDegree := by
    dsimp [q]
    rw [Polynomial.natDegree_map, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
    omega

  -- Embedding the univariate ring into one coordinate has an evaluation retraction.
  let j : Fin n := ⟨0, by omega⟩
  let embed : Polynomial L →+* MvPolynomial (Fin n) L :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X j)
  let project : MvPolynomial (Fin n) L →+* Polynomial L :=
    MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)
  have hproj : project.comp embed = RingHom.id (Polynomial L) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [project, embed]
    · simp [project, embed]
  have hleft : Function.LeftInverse project embed := RingHom.congr_fun hproj
  have : IsLocalHom embed := isLocalHom_of_leftInverse project hleft

  let u (i : Fin n) : MvPolynomial (Fin n) K := MvPolynomial.C (b i) * MvPolynomial.X j ^ 2
  let g := (embed.comp (Polynomial.mapRingHom a)).comp
    (Polynomial.compRingHom (Polynomial.X ^ 2))
  have hC : g.comp Polynomial.C = (MvPolynomial.map a).comp MvPolynomial.C := by
    apply RingHom.ext
    intro c
    simp [g, embed]
  have hsub : embed q = MvPolynomial.map a (MvPolynomial.eval₂Hom MvPolynomial.C u f) := by
    change g (MvPolynomial.eval₂Hom Polynomial.C line f) = _
    rw [MvPolynomial.map_eval₂Hom, MvPolynomial.map_eval₂Hom, hC]
    apply MvPolynomial.eval₂Hom_congr rfl ?_ rfl
    funext i
    simp [g, embed, line, u, map_mul, map_pow]
  refine ⟨u, ?_⟩
  dsimp only
  rw [← hsub]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have : q = 0 := hleft.injective (h.trans (map_zero embed).symm)
    simp [this] at hq
  · intro h
    have := Polynomial.natDegree_eq_zero_of_isUnit (h.of_map embed q)
    omega
  · intro h
    have hdegree : q.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some
      (IsAlgClosed.degree_eq_one_of_irreducible L (Irreducible.of_map h))
    omega
