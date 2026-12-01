import OMAStatements.S_arxiv_1801_08071

open OMA.S_arxiv_1801_08071

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_08071.main := by
  intro R V W _ _ _ _ _ A B _ _ _ _ dV dW hV hW
  let D (p : ℤ) : (V →ₗ[R] W) →ₗ[R] (V →ₗ[R] W) :=
    LinearMap.lcomp R W (dV : V →ₗ[R] V) -
      (p.negOnePow : ℤ) • LinearMap.llcomp R V W W (dW : W →ₗ[R] W)
  have hD (p : ℤ) (f : V →ₗ[R] W) :
      D p f = f.comp (dV : V →ₗ[R] V) -
        (p.negOnePow : ℤ) • (dW : W →ₗ[R] W).comp f := rfl
  have hdegree (p : ℤ) (f : degreeHom A B p) :
      D p (f : V →ₗ[R] W) ∈ degreeHom A B (p - 1) := by
    rw [hD]
    change ∀ (i : ℤ) (x : V), x ∈ A i →
      f.val (dV.val x) - (p.negOnePow : ℤ) • dW.val (f.val x) ∈ B (i + (p - 1))
    intro i x hx
    have hpre : f.val (dV.val x) ∈ B ((i + -1) + p) := f.property _ _ (dV.property i x hx)
    have hpost : dW.val (f.val x) ∈ B ((i + p) + -1) := dW.property _ _ (f.property i x hx)
    rw [show (i + -1) + p = i + (p - 1) by omega] at hpre
    rw [show (i + p) + -1 = i + (p - 1) by omega] at hpost
    exact (B _).sub_mem hpre (zsmul_mem hpost _)
  let δ (p : ℤ) : degreeHom A B p →ₗ[R] degreeHom A B (p - 1) :=
    LinearMap.codRestrict _ ((D p).domRestrict _) (hdegree p)
  refine ⟨δ, fun p f => hD p f, ?_⟩
  intro p
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  change D (p - 1) (D p (f : V →ₗ[R] W)) = 0
  have hsign : ((p - 1).negOnePow : ℤ) = -(p.negOnePow : ℤ) := by
    simp [Int.negOnePow_sub]
  simp only [hD, hsign, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.smul_comp,
    LinearMap.comp_smul, LinearMap.comp_assoc, hV, LinearMap.comp_zero]
  rw [← LinearMap.comp_assoc (f : V →ₗ[R] W) (dW : W →ₗ[R] W) (dW : W →ₗ[R] W), hW]
  simp
