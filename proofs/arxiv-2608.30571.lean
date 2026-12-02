import OMAStatements.S_arxiv_2608_30571

namespace OMA.P_arxiv_2608_30571

open Matrix
open scoped BigOperators

-- adapted from `dotProduct_eq_inner` in proofs/arxiv-2608.00482.lean
private lemma dot_eq_inner {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    u.ofLp ⬝ᵥ v.ofLp = inner ℝ u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

-- adapted from `herm_dotProduct_mulVec_comm` in proofs/arxiv-2608.00482.lean
private lemma dot_mulVec_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (u v : Fin n → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = (A *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    isHermitian_iff_isSymm.mp hA |>.eq]

-- adapted from `herm_mulVec_expand` in proofs/arxiv-2608.00482.lean
private lemma mulVec_expand {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 (A *ᵥ x.ofLp) =
      ∑ i : Fin n, (hA.eigenvalues i * inner ℝ (hA.eigenvectorBasis i) x) • hA.eigenvectorBasis i := by
  have hx : x = ∑ i : Fin n, inner ℝ (hA.eigenvectorBasis i) x • hA.eigenvectorBasis i :=
    (hA.eigenvectorBasis.sum_repr' x).symm
  have hx' : x.ofLp = ∑ i : Fin n, inner ℝ (hA.eigenvectorBasis i) x • (hA.eigenvectorBasis i).ofLp :=
    by simpa using congrArg WithLp.ofLp hx
  apply WithLp.ofLp_injective
  rw [WithLp.ofLp_toLp, hx', Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis, smul_smul, mul_comm,
    WithLp.ofLp_sum, WithLp.ofLp_smul]

-- adapted from `herm_quad_expand` in proofs/arxiv-2608.00482.lean
private lemma bilinear_expand {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x y : EuclideanSpace ℝ (Fin n)) :
    x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) =
      ∑ i : Fin n, hA.eigenvalues i * inner ℝ (hA.eigenvectorBasis i) x *
        inner ℝ (hA.eigenvectorBasis i) y := by
  calc
    _ = inner ℝ x (WithLp.toLp 2 (A *ᵥ y.ofLp)) := by rw [← dot_eq_inner, WithLp.ofLp_toLp]
    _ = _ := by
      rw [mulVec_expand hA y, inner_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [inner_smul_right, real_inner_comm (hA.eigenvectorBasis i) x]
      ring

private lemma quad_sub_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (v w : Fin n → ℝ) (c : ℝ) :
    (v - c • w) ⬝ᵥ (A *ᵥ (v - c • w)) =
      v ⬝ᵥ (A *ᵥ v) - 2 * c * (w ⬝ᵥ (A *ᵥ v)) + c ^ 2 * (w ⬝ᵥ (A *ᵥ w)) := by
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [dot_mulVec_symm hA v w, dotProduct_comm (A *ᵥ v) w]
  ring

private lemma diagonal_nonneg {ι : Type*} [Fintype ι] (d x y : ι → ℝ) (j : ι)
    (hj : d j < 0) (hd : ∀ i ≠ j, 0 ≤ d i) (hx : ∃ i, d i * x i ≠ 0)
    (hxx : (∑ i, d i * (x i)^2) ≤ 0) (hxy : (∑ i, d i * x i * y i) = 0) :
    0 ≤ ∑ i, d i * (y i)^2 := by
  classical
  let s : Finset ι := Finset.univ.erase j
  have hsplit (f : ι → ℝ) : (∑ i ∈ s, f i) + f j = ∑ i, f i :=
    Finset.sum_erase_add _ _ (Finset.mem_univ j)
  have hd' : ∀ i ∈ s, 0 ≤ d i := fun i hi => hd i (Finset.mem_erase.mp hi).1
  have hnonneg (v : ι → ℝ) : ∀ i ∈ s, 0 ≤ d i * (v i)^2 :=
    fun i hi => mul_nonneg (hd' i hi) (sq_nonneg _)
  have hxx' : (∑ i ∈ s, d i * (x i)^2) ≤ -d j * (x j)^2 := by
    rw [← hsplit] at hxx
    linarith
  have hxj : x j ≠ 0 := by
    intro hxj
    have hzero : (∑ i ∈ s, d i * (x i)^2) = 0 := by
      rw [hxj, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hxx'
      exact le_antisymm hxx' (Finset.sum_nonneg (hnonneg x))
    obtain ⟨i, hi⟩ := hx
    have hij : i ≠ j := by
      rintro rfl
      simp [hxj] at hi
    have hi' : i ∈ s := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (hnonneg x)).mp hzero i hi'
    rcases mul_eq_zero.mp hterm with hdi | hxi
    · simp [hdi] at hi
    · have : x i = 0 := by simpa [sq] using hxi
      simp [this] at hi
  have hxy' : (∑ i ∈ s, d i * x i * y i) = -(d j * x j * y j) := by
    rw [← hsplit] at hxy
    linarith
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (r := fun i => d i * x i * y i)
    (hnonneg x) (hnonneg y) (fun i _ => le_of_eq (by ring))
  rw [hxy'] at hcs
  have hbound := hcs.trans (mul_le_mul_of_nonneg_right hxx' (Finset.sum_nonneg (hnonneg y)))
  have hcancel : -d j * (x j)^2 * (-d j * (y j)^2) ≤
      -d j * (x j)^2 * (∑ i ∈ s, d i * (y i)^2) := by
    calc
      _ = (-(d j * x j * y j))^2 := by ring
      _ ≤ _ := hbound
  have hy' := le_of_mul_le_mul_left hcancel (mul_pos (neg_pos.mpr hj) (sq_pos_of_ne_zero hxj))
  rw [← hsplit]
  linarith

private theorem main_proved : type_of% @OMA.S_arxiv_2608_30571.main := by
  classical
  intro n A hA b V P hneg hb hV hapa _ hap _
  have hAt : Aᵀ = A := (isHermitian_iff_isSymm.mp hA).eq
  have hVt : Vᴴ = Vᵀ := by ext; simp
  have hcompression : (Vᵀ * A * V).PosSemidef ↔
      ∀ y : Fin n → ℝ, b ⬝ᵥ y = 0 → 0 ≤ y ⬝ᵥ (A *ᵥ y) := by
    have hquad (v : Fin (n - 1) → ℝ) :
        v ⬝ᵥ ((Vᵀ * A * V) *ᵥ v) = (V *ᵥ v) ⬝ᵥ (A *ᵥ (V *ᵥ v)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    constructor
    · intro h y hy
      have hy' : y ∈ Set.range V.mulVec := hV.symm ▸ hy
      obtain ⟨v, rfl⟩ := hy'
      rw [← hquad]
      simpa only [star_trivial] using h.dotProduct_mulVec_nonneg v
    · intro h
      refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun v => ?_)
      · rw [← hVt]
        exact isHermitian_conjTranspose_mul_mul V hA
      · rw [star_trivial, hquad]
        apply h
        change V *ᵥ v ∈ {y | b ⬝ᵥ y = 0}
        rw [← hV]
        exact ⟨v, rfl⟩
  rw [hcompression]
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hneg
  have hjneg : hA.eigenvalues j < 0 := by
    have : j ∈ Finset.univ.filter (fun i => hA.eigenvalues i < 0) := by rw [hj]; simp
    simpa using this
  let u := (hA.eigenvectorBasis j).ofLp
  have hu : u ⬝ᵥ (A *ᵥ u) < 0 := by
    change (hA.eigenvectorBasis j).ofLp ⬝ᵥ
      (A *ᵥ (hA.eigenvectorBasis j).ofLp) < 0
    rw [hA.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, dot_eq_inner,
      real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 j]
    simpa using hjneg
  let x := P *ᵥ b
  have hfix : b ∈ Set.range A.mulVec → A *ᵥ x = b := by
    rintro ⟨v, rfl⟩
    change A *ᵥ (P *ᵥ (A *ᵥ v)) = A *ᵥ v
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hapa]
  constructor
  · intro h
    have hbu : b ⬝ᵥ u ≠ 0 := fun e => (not_lt_of_ge (h u e)) hu
    have hbR : b ∈ Set.range A.mulVec := by
      let z := b - A *ᵥ x
      have hz : A *ᵥ z = 0 := by
        have hAap : A * (A * P) = A := by
          have ht := congrArg Matrix.transpose hapa
          rwa [Matrix.transpose_mul, hAt, hap] at ht
        change A *ᵥ (b - A *ᵥ (P *ᵥ b)) = 0
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec b A P, Matrix.mulVec_mulVec, hAap,
          sub_self]
      have horth : (A *ᵥ x) ⬝ᵥ z = 0 := by
        rw [← dot_mulVec_symm hA, hz, dotProduct_zero]
      have hzb : b ⬝ᵥ z = z ⬝ᵥ z := by
        have h := sub_dotProduct (u := b) (v := A *ᵥ x) (w := z)
        change z ⬝ᵥ z = b ⬝ᵥ z - (A *ᵥ x) ⬝ᵥ z at h
        linarith
      have hz0 : z = 0 := by
        by_contra hne
        have hden : b ⬝ᵥ z ≠ 0 := by rwa [hzb, ne_eq, dotProduct_self_eq_zero]
        let c := (b ⬝ᵥ u) / (b ⬝ᵥ z)
        have hker : b ⬝ᵥ (u - c • z) = 0 := by
          rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hden, sub_self]
        have hnonneg := h (u - c • z) hker
        rw [quad_sub_smul hA, dot_mulVec_symm hA z u, hz] at hnonneg
        simp at hnonneg
        exact (not_lt_of_ge hnonneg) hu
      exact ⟨x, (sub_eq_zero.mp hz0).symm⟩
    refine ⟨hbR, ?_⟩
    have hAx := hfix hbR
    by_contra! hpos
    let c := (b ⬝ᵥ x) / (b ⬝ᵥ u)
    have hc : c * (b ⬝ᵥ u) = b ⬝ᵥ x := div_mul_cancel₀ _ hbu
    have hker : b ⬝ᵥ (x - c • u) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hc, sub_self]
    have hnonneg := h (x - c • u) hker
    rw [quad_sub_smul hA, hAx, dotProduct_comm x b, dotProduct_comm u b, mul_assoc, hc] at hnonneg
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hu.le]
  · rintro ⟨hbR, hbx⟩ y hy
    have hAx := hfix hbR
    let X : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    let Y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
    have hX : X.ofLp = x := WithLp.ofLp_toLp _ _
    have hY : Y.ofLp = y := WithLp.ofLp_toLp _ _
    have hd : ∀ i ≠ j, 0 ≤ hA.eigenvalues i := by
      intro i hij
      by_contra! hi
      have hmem : i ∈ Finset.univ.filter (fun i => hA.eigenvalues i < 0) := by simp [hi]
      rw [hj, Finset.mem_singleton] at hmem
      exact hij hmem
    have hcoeff : ∃ i, hA.eigenvalues i * inner ℝ (hA.eigenvectorBasis i) X ≠ 0 := by
      by_contra! hzero
      have h := mulVec_expand hA X
      simp only [hX, hAx, hzero, zero_smul, Finset.sum_const_zero] at h
      exact hb (by simpa using congrArg WithLp.ofLp h)
    have hxx := bilinear_expand hA X X
    have hxy := bilinear_expand hA Y X
    have hyy := bilinear_expand hA Y Y
    simp only [hX, hY, hAx, mul_assoc, ← sq] at hxx hyy
    simp only [hX, hY, hAx] at hxy
    rw [dotProduct_comm y b, hy] at hxy
    change b ⬝ᵥ x ≤ 0 at hbx
    rw [dotProduct_comm b x, hxx] at hbx
    rw [hyy]
    apply diagonal_nonneg _ _ _ j hjneg hd hcoeff hbx
    simpa only [mul_right_comm] using hxy.symm

end OMA.P_arxiv_2608_30571

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_30571.main :=
  OMA.P_arxiv_2608_30571.main_proved
