import OMAStatements.S_arxiv_2507_16484

namespace OMA

open S_arxiv_2507_16484
open scoped Matrix

private lemma offset_four : diagonalOffset 4 = 3 := by decide +kernel

private lemma offset_three : diagonalOffset 3 = 2 := by decide +kernel

private lemma eig_coordinates {t : ℝ} {x : Vec} {l : ℝ} :
    eig t x l ↔
      2 * (x 1 + x 2) = l * x 0 ∧
      2 * x 0 + (1 + 3 * t) * x 1 + t * x 3 = l * x 1 ∧
      2 * x 0 - x 2 = l * x 2 ∧
      t * x 1 + (1 + 2 * t) * x 3 = l * x 3 := by
  norm_num [eig, offset_four, offset_three]

private noncomputable def ritzMatrix (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 2, 2, 0; 2, 1 + 3 * t, 0, t; 2, 0, -1, 0; 0, t, 0, 1 + 2 * t]

private lemma ritzMatrix_hermitian (t : ℝ) : (ritzMatrix t).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ritzMatrix, Matrix.conjTranspose_apply]

-- adapted from `dotProduct_eq_inner` in proofs/arxiv-2608.00482.lean
private lemma dot_eq_inner (u v : EuclideanSpace ℝ (Fin 4)) :
    dot u.ofLp v.ofLp = inner ℝ u v := by
  change dotProduct u.ofLp v.ofLp = inner ℝ u v
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma exists_eigenbasis (t : ℝ) :
    ∃ (s : Fin 4 → Vec) (l : Fin 4 → ℝ), (∀ i, eig t (s i) (l i)) ∧
      (∀ i j, dot (s i) (s j) = if i = j then 1 else 0) := by
  let H := ritzMatrix_hermitian t
  refine ⟨fun i => (H.eigenvectorBasis i).ofLp, H.eigenvalues, ?_, ?_⟩
  · intro i
    rw [eig_coordinates]
    let x : Vec := (H.eigenvectorBasis i).ofLp
    let l : ℝ := H.eigenvalues i
    have h : (ritzMatrix t) *ᵥ x = l • x := H.mulVec_eigenvectorBasis i
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp [ritzMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, smul_eq_mul] at h0 h1 h2 h3
    exact ⟨by linarith only [h0], h1, by linarith only [h2], h3⟩
  · intro i j
    rw [dot_eq_inner]
    exact (orthonormal_iff_ite.mp H.eigenvectorBasis.orthonormal) i j

private lemma unit_coordinates {x : Vec} (h : dot x x = 1) (i : Fin 4) :
    |x i| ≤ 1 := by
  apply abs_le_of_sq_le_sq _ (by norm_num)
  simp only [dot, Fin.sum_univ_four] at h
  fin_cases i
  · change x 0 ^ 2 ≤ 1 ^ 2
    nlinarith only [h, sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  · change x 1 ^ 2 ≤ 1 ^ 2
    nlinarith only [h, sq_nonneg (x 0), sq_nonneg (x 2), sq_nonneg (x 3)]
  · change x 2 ^ 2 ≤ 1 ^ 2
    nlinarith only [h, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3)]
  · change x 3 ^ 2 ≤ 1 ^ 2
    nlinarith only [h, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private lemma lift_coordinates (x : Vec) :
    dot (lift x) (lift x) = x 0 ^ 2 + (x 1 + x 3) ^ 2 + x 2 ^ 2 := by
  simp [dot, lift, Fin.sum_univ_four]
  ring

private lemma tail_pairing (t : ℝ) (x : Vec) :
    dot (tail t) (lift x) = 2 * x 0 + t * (x 1 + x 3) := by
  norm_num [dot, tail, lift, offset_four, offset_three, Fin.sum_univ_four]
  simp

private lemma first_coordinate_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 10000)
    {x : Vec} (hn : dot x x = 1)
    (hp : dot (tail t) (lift x) ^ 2 ≤ (1 / 10000) ^ 2 * dot (lift x) (lift x)) :
    |x 0| ≤ 1 / 1000 := by
  have hnorm : dot (lift x) (lift x) ≤ 2 := by
    rw [lift_coordinates]
    simp only [dot, Fin.sum_univ_four] at hn
    nlinarith only [hn, sq_nonneg (x 1 - x 3), sq_nonneg (x 0), sq_nonneg (x 2)]
  have hpair : |2 * x 0 + t * (x 1 + x 3)| ≤ 2 / 10000 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    rw [tail_pairing] at hp
    linarith only [hp, hnorm]
  have hb : |x 1 + x 3| ≤ 2 := by
    linarith only [abs_add_le (x 1) (x 3), unit_coordinates hn 1, unit_coordinates hn 3]
  have htb : |t * (x 1 + x 3)| ≤ 2 / 10000 := by
    rw [abs_mul, abs_of_nonneg ht]
    linarith only [mul_le_mul ht' hb (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 10000)]
  have ha : |2 * x 0| ≤ |2 * x 0 + t * (x 1 + x 3)| + |t * (x 1 + x 3)| := by
    have h := abs_add_le (2 * x 0 + t * (x 1 + x 3)) (-(t * (x 1 + x 3)))
    rwa [add_neg_cancel_right, abs_neg] at h
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ha
  linarith only [ha, hpair, htb]

private lemma abs_le_of_gap {gap x bound : ℝ}
    (hg : 1 ≤ |gap|) (hx : |gap * x| ≤ bound) : |x| ≤ bound := by
  rw [abs_mul] at hx
  have h := mul_le_mul_of_nonneg_right hg (abs_nonneg x)
  rw [one_mul] at h
  exact h.trans hx

private lemma sum_abs_bounds (b c : ℝ) :
    |b| ≤ |b + c| + |c| ∧ |c| ≤ |b + c| + |b| := by
  constructor
  · simpa only [add_neg_cancel_right, abs_neg] using abs_add_le (b + c) (-c)
  · rw [add_comm b c]
    simpa only [add_neg_cancel_right, abs_neg] using abs_add_le (c + b) (-b)

/-- A small residual pairing forces the first three eigenvector coordinates to be small. -/
private lemma concentrated_eigenvector {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 10000)
    {x : Vec} {l : ℝ} (he : eig t x l) (hn : dot x x = 1)
    (hp : dot (tail t) (lift x) ^ 2 ≤ (1 / 10000) ^ 2 * dot (lift x) (lift x)) :
    |x 0| ≤ 1 / 10 ∧ |x 1| ≤ 1 / 10 ∧ |x 2| ≤ 1 / 10 ∧ 1 / 2 ≤ |x 3| := by
  obtain ⟨h0, h1, h2, _⟩ := eig_coordinates.mp he
  have ha := first_coordinate_bound ht ht' hn hp
  have hb : |(l - (1 + 3 * t)) * x 1| ≤ 3 / 1000 := by
    have heq : (l - (1 + 3 * t)) * x 1 = 2 * x 0 + t * x 3 := by linarith only [h1]
    rw [heq]
    have ht3 : |t * x 3| ≤ 1 / 10000 := by
      rw [abs_mul, abs_of_nonneg ht]
      exact (mul_le_mul ht' (unit_coordinates hn 3) (abs_nonneg _) (by norm_num)).trans_eq
        (mul_one _)
    have h := abs_add_le (2 * x 0) (t * x 3)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    linarith only [h, ha, ht3]
  have hc : |(l + 1) * x 2| ≤ 3 / 1000 := by
    have heq : (l + 1) * x 2 = 2 * x 0 := by linarith only [h2]
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [ha]
  have hsum (hl : |l| ≤ 3) : |x 1 + x 2| ≤ 2 / 1000 := by
    have h := congrArg abs h0
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul] at h
    have hmul := mul_le_mul hl ha (abs_nonneg (x 0)) (by norm_num : (0 : ℝ) ≤ 3)
    linarith only [h, hmul]
  have ⟨hB, hC⟩ : |x 1| ≤ 1 / 10 ∧ |x 2| ≤ 1 / 10 := by
    have ⟨hsb, hsc⟩ := sum_abs_bounds (x 1) (x 2)
    by_cases hbGap : 1 ≤ |l - (1 + 3 * t)|
    · have hbSmall := abs_le_of_gap hbGap hb
      refine ⟨by linarith only [hbSmall], ?_⟩
      by_cases hcGap : 1 ≤ |l + 1|
      · linarith only [abs_le_of_gap hcGap hc]
      · obtain ⟨hlo, hhi⟩ := abs_lt.mp (lt_of_not_ge hcGap)
        have hl : |l| ≤ 3 := abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩
        linarith only [hsc, hsum hl, hbSmall]
    · obtain ⟨hlo, hhi⟩ := abs_lt.mp (lt_of_not_ge hbGap)
      have hl : |l| ≤ 3 := abs_le.mpr ⟨by linarith only [hlo, ht], by linarith only [hhi, ht']⟩
      have hcGap : 1 ≤ |l + 1| := by
        have h := le_abs_self (l + 1)
        linarith only [h, hlo, ht]
      have hcSmall := abs_le_of_gap hcGap hc
      exact ⟨by linarith only [hsb, hsum hl, hcSmall], by linarith only [hcSmall]⟩
  have hA : |x 0| ≤ 1 / 10 := by linarith only [ha]
  refine ⟨hA, hB, hC, ?_⟩
  by_contra! hd
  have hsq (u : ℝ) (hu : |u| ≤ 1 / 10) : u ^ 2 ≤ (1 / 10) ^ 2 := by
    rw [← sq_abs u]
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hu
  have hdSq : x 3 ^ 2 ≤ (1 / 2) ^ 2 := by
    rw [← sq_abs (x 3)]
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hd.le
  simp only [dot, Fin.sum_univ_four] at hn
  nlinarith only [hn, hsq _ hA, hsq _ hB, hsq _ hC, hdSq]

private lemma concentrated_not_orthogonal {x y : Vec}
    (hx : |x 0| ≤ 1 / 10 ∧ |x 1| ≤ 1 / 10 ∧ |x 2| ≤ 1 / 10 ∧ 1 / 2 ≤ |x 3|)
    (hy : |y 0| ≤ 1 / 10 ∧ |y 1| ≤ 1 / 10 ∧ |y 2| ≤ 1 / 10 ∧ 1 / 2 ≤ |y 3|)
    (h : dot x y = 0) : False := by
  obtain ⟨hx0, hx1, hx2, hx3⟩ := hx
  obtain ⟨hy0, hy1, hy2, hy3⟩ := hy
  have hprod {a b : ℝ} (ha : |a| ≤ 1 / 10) (hb : |b| ≤ 1 / 10) : |a * b| ≤ 1 / 100 := by
    rw [abs_mul]
    linarith only [mul_le_mul ha hb (abs_nonneg b) (by norm_num : (0 : ℝ) ≤ 1 / 10)]
  have hsmall : |x 0 * y 0 + x 1 * y 1 + x 2 * y 2| ≤ 3 / 100 := by
    linarith only [abs_add_le (x 0 * y 0 + x 1 * y 1) (x 2 * y 2),
      abs_add_le (x 0 * y 0) (x 1 * y 1), hprod hx0 hy0, hprod hx1 hy1, hprod hx2 hy2]
  have hlarge : 1 / 4 ≤ |x 3 * y 3| := by
    rw [abs_mul]
    linarith only [mul_le_mul hx3 hy3 (by norm_num : (0 : ℝ) ≤ 1 / 2) (abs_nonneg (x 3))]
  simp only [dot, Fin.sum_univ_four] at h
  have heq : x 3 * y 3 = -(x 0 * y 0 + x 1 * y 1 + x 2 * y 2) := by linarith only [h]
  rw [heq, abs_neg] at hlarge
  linarith only [hsmall, hlarge]

/-- At most one Ritz vector can satisfy the pairing bound, and its line stays away from the current vector. -/
private lemma no_selection {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 10000)
    {s : Fin 4 → Vec} {l : Fin 4 → ℝ} (he : ∀ i, eig t (s i) (l i))
    (ho : ∀ i j, dot (s i) (s j) = if i = j then 1 else 0)
    (I : Finset (Fin 4)) : ¬ within t (1 / 10000) s I := by
  intro h
  obtain ⟨hp, v, hv, hvclose⟩ := h
  have hselected (i : Fin 4) (hi : i ∈ I) :
      |s i 0| ≤ 1 / 10 ∧ |s i 1| ≤ 1 / 10 ∧ |s i 2| ≤ 1 / 10 ∧ 1 / 2 ≤ |s i 3| := by
    have hmem : lift (s i) ∈ Submodule.span ℝ (lift '' (s '' (I : Set (Fin 4)))) :=
      Submodule.subset_span ⟨s i, ⟨i, hi, rfl⟩, rfl⟩
    exact concentrated_eigenvector ht ht' (he i) (by simpa using ho i i) (hp _ hmem)
  have hdir : |v 2| ≤ |v 1| := by
    by_cases hempty : I = ∅
    · subst I
      have hz : v = 0 := by simpa using hv
      simp [hz]
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hI : I = {i} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => ?_⟩
        by_contra hne
        exact concentrated_not_orthogonal (hselected j hj) (hselected i hi)
          (by simpa [hne] using ho j i)
      obtain ⟨_, hb, hc, hd⟩ := hselected i hi
      have hbc : |s i 2| ≤ |s i 1 + s i 3| := by
        linarith only [(sum_abs_bounds (s i 1) (s i 3)).2, hb, hc, hd]
      rw [hI] at hv
      have hv' : v ∈ Submodule.span ℝ {lift (s i)} := by simpa using hv
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv'
      simpa [Pi.smul_apply, smul_eq_mul, lift, abs_mul] using
        mul_le_mul_of_nonneg_left hbc (abs_nonneg a)
  simp [dot, current, Fin.sum_univ_four] at hvclose
  have hv₁ : |v 1| ≤ 1 / 10000 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    nlinarith only [hvclose, sq_nonneg (v 0), sq_nonneg (v 2 - 1), sq_nonneg (v 3)]
  have hv₂ : |v 2 - 1| ≤ 1 / 10000 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    nlinarith only [hvclose, sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 3)]
  linarith only [hdir, hv₁, (abs_le.mp hv₂).1, le_abs_self (v 2)]

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2507_16484.main) := by
  rintro ⟨m₀, h⟩
  let m := max 14 m₀
  let t : ℝ := (1 / 2) ^ m
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ 1 / 10000 := calc
    t ≤ (1 / 2 : ℝ) ^ 14 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left 14 m₀)
    _ ≤ _ := by norm_num
  obtain ⟨s, l, he, ho⟩ := OMA.exists_eigenbasis t
  obtain ⟨I, hI⟩ := h m (le_refl _) s l he ho
  exact OMA.no_selection ht ht' he ho I hI
