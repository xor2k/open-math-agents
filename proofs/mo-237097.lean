import OMAStatements.S_mo_237097
open OMA.S_mo_237097

private lemma mo237097_mem_axis {v : SpaceCoords} {hv : v ≠ 0}
    (hx : v.1 0 = 0) (hy : v.1 1 = 0) :
    Projectivization.mk ℂ v hv ∈ axis := by
  constructor
  · intro w hw he
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ w v hw hv).mp he
    have h := congrArg (fun u : SpaceCoords => u.1 0) ha
    change a * v.1 0 = w.1 0 at h
    simp [coordinates, ← h, hx]
  · intro w hw he
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ w v hw hv).mp he
    have h := congrArg (fun u : SpaceCoords => u.1 1) ha
    change a * v.1 1 = w.1 1 at h
    simp [coordinates, ← h, hy]

private lemma mo237097_axis_point (p q : Quadric) {v : SpaceCoords} (hv : v ≠ 0)
    (hx : v.1 0 = 0) (hy : v.1 1 = 0)
    (hp : p.zz * v.1 2 ^ 2 = 0) (hq : q.zz * v.1 2 ^ 2 = 0) :
    Projectivization.mk ℂ v hv ∈ intersection p q := by
  intro w hw he
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ w v hw hv).mp he
  have hx' := congrArg (fun u : SpaceCoords => u.1 0) ha
  have hy' := congrArg (fun u : SpaceCoords => u.1 1) ha
  have hz' := congrArg (fun u : SpaceCoords => u.1 2) ha
  change a * v.1 0 = w.1 0 at hx'
  change a * v.1 1 = w.1 1 at hy'
  change a * v.1 2 = w.1 2 at hz'
  simp only [quad, ← hx', ← hy', ← hz', hx, hy, mul_zero, zero_mul, zero_add]
  constructor
  · linear_combination -(a ^ 2) * hp
  · linear_combination -(a ^ 2) * hq

private noncomputable def mo237097_linear (a b c : ℂ) : HomogeneousPolynomial :=
  MvPolynomial.C a * MvPolynomial.X 0 +
    MvPolynomial.C b * MvPolynomial.X 1 +
    MvPolynomial.C c * MvPolynomial.X 2

private lemma mo237097_linear_hom (a b c : ℂ) :
    (mo237097_linear a b c).IsHomogeneous 1 := by
  unfold mo237097_linear
  exact ((MvPolynomial.isHomogeneous_C _ a).mul (MvPolynomial.isHomogeneous_X ℂ 0)).add
    ((MvPolynomial.isHomogeneous_C _ b).mul (MvPolynomial.isHomogeneous_X ℂ 1)) |>.add
    ((MvPolynomial.isHomogeneous_C _ c).mul (MvPolynomial.isHomogeneous_X ℂ 2))

private noncomputable def mo237097_det (p q : Quadric) : HomogeneousPolynomial :=
  (MvPolynomial.X 3 - mo237097_linear p.xx p.xy p.xz) *
    (MvPolynomial.X 3 - mo237097_linear 0 q.yy q.yz) -
    mo237097_linear 0 p.yy p.yz * mo237097_linear q.xx q.xy q.xz

private lemma mo237097_det_hom (p q : Quadric) :
    (mo237097_det p q).IsHomogeneous 2 := by
  unfold mo237097_det
  exact (((MvPolynomial.isHomogeneous_X ℂ 3).sub (mo237097_linear_hom p.xx p.xy p.xz)).mul
    ((MvPolynomial.isHomogeneous_X ℂ 3).sub (mo237097_linear_hom 0 q.yy q.yz))).sub
    ((mo237097_linear_hom 0 p.yy p.yz).mul (mo237097_linear_hom q.xx q.xy q.xz))

private lemma mo237097_eval_det (p q : Quadric) (v : SpaceCoords) :
    MvPolynomial.eval (coordinates v) (mo237097_det p q) =
      (v.2 - xPart p v.1) * (v.2 - yPart q v.1) -
        yPart p v.1 * xPart q v.1 := by
  simp [mo237097_det, mo237097_linear, coordinates, xPart, yPart]

private lemma mo237097_open (g : HomogeneousPolynomial) (d : ℕ)
    (hg : g.IsHomogeneous d) : @IsOpen Space zariski (projectiveZeros g)ᶜ := by
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨g, d, hg, rfl⟩

private lemma mo237097_cover (p q : Quadric) (hp : p.zz = 0) (hq : q.zz = 0) :
    intersection p q ⊆ axis ∪ projectiveZeros (mo237097_det p q) := by
  classical
  intro P hP
  by_cases hA : P ∈ axis
  · exact Or.inl hA
  · right
    intro v hv he
    obtain ⟨h1, h2⟩ := hP v hv he
    have h1' : v.1 0 * (v.2 - xPart p v.1) - v.1 1 * yPart p v.1 = 0 := by
      simp only [quad, hp, zero_mul, add_zero] at h1
      linear_combination h1
    have h2' : v.1 1 * (v.2 - yPart q v.1) - v.1 0 * xPart q v.1 = 0 := by
      simp only [quad, hq, zero_mul, add_zero] at h2
      linear_combination h2
    rw [mo237097_eval_det]
    by_cases hx : v.1 0 = 0
    · have hy : v.1 1 ≠ 0 := fun hy => hA (he ▸ mo237097_mem_axis hx hy)
      apply (mul_eq_zero.mp ?_).resolve_left hy
      linear_combination (v.2 - xPart p v.1) * h2' + xPart q v.1 * h1'
    · apply (mul_eq_zero.mp ?_).resolve_left hx
      linear_combination (v.2 - yPart q v.1) * h1' + yPart p v.1 * h2'

private lemma mo237097_subset_axis (p q : Quadric) (hp : p.zz = 0) (hq : q.zz = 0)
    (hI : @IsIrreducible Space zariski (intersection p q)) :
    intersection p q ⊆ axis := by
  classical
  let _ : TopologicalSpace Space := zariski
  let A := intersection p q
  let D := projectiveZeros (mo237097_det p q)
  have hopenA : IsOpen axisᶜ := by
    change IsOpen ((projectiveZeros (MvPolynomial.X 0)) ∩
      (projectiveZeros (MvPolynomial.X 1)))ᶜ
    rw [Set.compl_inter]
    exact (mo237097_open _ 1 (MvPolynomial.isHomogeneous_X ℂ 0)).union
      (mo237097_open _ 1 (MvPolynomial.isHomogeneous_X ℂ 1))
  have hopenD : IsOpen Dᶜ := mo237097_open _ 2 (mo237097_det_hom p q)
  have hD : ¬ A ⊆ D := by
    intro hAD
    have ht (t : ℂ) : (t - p.xz) * (t - q.yz) - p.yz * q.xz = 0 := by
      let v : SpaceCoords := (![0, 0, 1], t)
      have hv : v ≠ 0 := by
        intro he
        have h := congrArg (fun u : SpaceCoords => u.1 2) he
        exact one_ne_zero h
      have h := hAD (mo237097_axis_point p q hv rfl rfl (by simp [hp]) (by simp [hq]))
        v hv rfl
      rw [mo237097_eval_det] at h
      simpa [v, xPart, yPart] using h
    have htwo : (2 : ℂ) = 0 := by
      linear_combination ht 1 + ht (-1) - 2 * ht 0
    exact (by norm_num : (2 : ℂ) ≠ 0) htwo
  intro P hP
  by_contra hn
  obtain ⟨Q, hQ, hQD⟩ := Set.not_subset.mp hD
  have hin := hI.2 axisᶜ Dᶜ hopenA hopenD ⟨P, hP, hn⟩ ⟨Q, hQ, hQD⟩
  obtain ⟨R, hR⟩ := hin
  exact (mo237097_cover p q hp hq hR.1).elim hR.2.1 hR.2.2

theorem OMA.solution : type_of% @OMA.S_mo_237097.main := by
  intro p q hI
  constructor
  · intro P hP hdrop
    obtain ⟨v, hv, hfst, he, hthird⟩ := hdrop
    unfold thirdPoint at hthird
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hthird
    have hx := congrFun ha 0
    have hy := congrFun ha 1
    have hz := congrFun ha 2
    change a * 0 = v.1 0 at hx
    change a * 0 = v.1 1 at hy
    change a * 1 = v.1 2 at hz
    have hx' : v.1 0 = 0 := by simpa using hx.symm
    have hy' : v.1 1 = 0 := by simpa using hy.symm
    have hz' : v.1 2 ≠ 0 := by
      rw [← hz, mul_one]
      exact Units.ne_zero a
    obtain ⟨hp, hq⟩ := hP v hv he
    simp only [quad, hx', hy', zero_mul, mul_zero, zero_add] at hp hq
    exact mo237097_subset_axis p q
      ((mul_eq_zero.mp hp.symm).resolve_right (pow_ne_zero _ hz'))
      ((mul_eq_zero.mp hq.symm).resolve_right (pow_ne_zero _ hz')) hI
  · rintro ⟨f, hf⟩
    let v : SpaceCoords := (0, 1)
    have hv : v ≠ 0 := by
      intro he
      exact one_ne_zero (congrArg Prod.snd he)
    let P : intersection p q :=
      ⟨Projectivization.mk ℂ v hv,
        mo237097_axis_point p q hv rfl rfl (by simp [v]) (by simp [v])⟩
    obtain ⟨w, hw, hwfst, he, _⟩ := hf P
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ w v hw hv).mp he
    apply hwfst
    simpa [v] using (congrArg Prod.fst ha).symm
