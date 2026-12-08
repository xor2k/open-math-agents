import OMAStatements.S_mo_285259

open scoped BigOperators
open Matrix MvPolynomial
open OMA.S_mo_285259

namespace OMA_Helpers

private theorem sum_diagonal {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (v : ι → ℂ) (i j : ι) :
    (U * diagonal v * Uᵀ) i j = ∑ k, U i k * U j k * v k := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, transpose_apply]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem diagonalize {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : M.IsSymm) :
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ),
      M = U * diagonal v * Uᵀ ∧ (diagonal v).rank ≤ M.rank := by
  classical
  let B := M.toBilin'
  have hb : B.IsSymm := by
    constructor
    intro x y
    simp only [B, Matrix.toBilin'_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [show M i j = M j i from congr_fun (congr_fun hM j) i]
    ring
  obtain ⟨b₀, hb₀⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp hb)
  let e₀ := finCongr (Module.finrank_fin_fun (R := ℂ) (n := n))
  let b := b₀.reindex e₀
  have hb' : LinearMap.IsOrthoᵢ B b := by
    intro i j hij
    simpa [b, Function.onFun] using hb₀ (e₀.symm.injective.ne hij)
  let e := Pi.basisFun ℂ (Fin n)
  let P := e.toMatrix b
  let Q := b.toMatrix e
  let v : Fin n → ℂ := fun i => B (b i) (b i)
  have hP : P * Q = 1 := by
    change e.toMatrix b * b.toMatrix e = 1
    rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]
  have hD : Pᵀ * M * P = diagonal v := by
    have hh := B.toMatrix_mul_basis_toMatrix e b
    have hmat : B.toMatrix e = M := by
      exact LinearMap.BilinForm.toMatrix'_toBilin' M
    have hchange : B.toMatrix b = Pᵀ * M * P := by
      simpa [P, hmat, Matrix.mul_assoc] using hh.symm
    rw [← hchange]
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, diagonal_apply]
    split_ifs with h
    · subst j
      rfl
    · exact hb' h
  refine ⟨Qᵀ, v, ?_, ?_⟩
  · rw [← hD, transpose_transpose]
    calc
      M = (P * Q)ᵀ * M * (P * Q) := by simp [hP]
      _ = Qᵀ * (Pᵀ * M * P) * Q := by simp [transpose_mul, Matrix.mul_assoc]
  · rw [← hD]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

private theorem parametrize {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : M.IsSymm) (S : Finset (Fin n)) (h : M.rank ≤ S.card) :
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ),
      (∀ i ∉ S, v i = 0) ∧ M = U * diagonal v * Uᵀ := by
  classical
  obtain ⟨U, v, hU, hv⟩ := diagonalize M hM
  let T : Finset (Fin n) := Finset.univ.filter fun i => v i ≠ 0
  have hT : T.card ≤ S.card := by
    have ht := hv.trans h
    rw [Matrix.rank_diagonal] at ht
    simpa [T, Fintype.card_subtype] using ht
  obtain ⟨W, hWS, hW⟩ := Finset.exists_subset_card_eq hT
  let e : (↑T : Type) ≃ (↑W : Type) := Fintype.equivOfCardEq (by simpa using hW.symm)
  let p : Equiv.Perm (Fin n) := e.extendSubtype
  have hp (i : Fin n) (hi : v i ≠ 0) : p i ∈ S := by
    have hi' : i ∈ T := by simp [T, hi]
    rw [Equiv.extendSubtype_apply_of_mem e i hi']
    exact hWS (e ⟨i, hi'⟩).property
  refine ⟨Matrix.of fun i j => U i (p.symm j), v ∘ p.symm, ?_, ?_⟩
  · intro j hj
    by_contra hvj
    exact hj (by simpa using hp (p.symm j) hvj)
  · ext i j
    rw [hU, sum_diagonal, sum_diagonal]
    exact (Equiv.sum_comp p.symm (fun k => U i k * U j k * v k)).symm

private theorem numeric_bound {n d r : ℕ} (hr : r ≤ n)
    (a : Fin n → ℕ) (ha : ∑ i, a i = d) :
    ∃ S : Finset (Fin n), S.card = r ∧
      (∑ i ∈ Sᶜ, a i) ≤ d / n * (n - r) + (d % n - r) := by
  classical
  let q := d / n
  let T : Finset (Fin n) := Finset.univ.filter fun i => q < a i
  have hd : q * n + d % n = d := by
    simpa [q, Nat.mul_comm] using Nat.div_add_mod d n
  by_cases ht : r ≤ T.card
  · obtain ⟨S, hST, hS⟩ := Finset.exists_subset_card_eq ht
    refine ⟨S, hS, ?_⟩
    have hi : (q + 1) * r ≤ ∑ i ∈ S, a i := by
      calc
        (q + 1) * r = ∑ _i ∈ S, (q + 1) := by simp [hS, Nat.mul_comm]
        _ ≤ ∑ i ∈ S, a i := Finset.sum_le_sum fun i hi =>
          Nat.succ_le_of_lt (by simpa [T] using hST hi)
    have hsum := Finset.sum_add_sum_compl S a
    rw [ha] at hsum
    have hmul := Nat.mul_sub_left_distrib q n r
    rw [Nat.add_mul, Nat.one_mul] at hi
    change (∑ i ∈ Sᶜ, a i) ≤ q * (n - r) + (d % n - r)
    omega
  · obtain ⟨S, hTS, _, hS⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ T) (by omega : T.card ≤ r) (by simpa using hr)
    refine ⟨S, hS, le_trans ?_ (Nat.le_add_right _ _)⟩
    calc
      (∑ i ∈ Sᶜ, a i) ≤ ∑ _i ∈ Sᶜ, q := by
        apply Finset.sum_le_sum
        intro i hi
        by_contra h'
        exact (Finset.mem_compl.mp hi) (hTS (by simp [T, Nat.lt_of_not_ge h']))
      _ = q * (n - r) := by simp [Finset.card_compl, hS, Nat.mul_comm]

private abbrev Params (n : ℕ) := MvPolynomial (Fin n × Fin n) ℂ
private abbrev DiagPoly (n : ℕ) := MvPolynomial (Fin n) (Params n)

private noncomputable def entries (n : ℕ) : Sym2 (Fin n) → DiagPoly n :=
  Sym2.lift ⟨fun i j => ∑ k, C (X (i,k) * X (j,k)) * X k, by
    intro i j
    simp only [mul_comm (X (i, _) : Params n) (X (j, _))]⟩

private noncomputable def param (n : ℕ) :
    MvPolynomial (Sym2 (Fin n)) ℂ →+* DiagPoly n :=
  eval₂Hom (C.comp C) (entries n)

private noncomputable def scale {n : ℕ} (S : Finset (Fin n)) :
    DiagPoly n →+* Polynomial (DiagPoly n) := by
  classical
  exact eval₂Hom (Polynomial.C.comp C) fun i =>
    Polynomial.C (X i) * Polynomial.X ^ (if i ∈ S then 0 else 1)

private noncomputable def specialize {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n → ℂ) : DiagPoly n →+* ℂ :=
  eval₂Hom (eval fun ij => U ij.1 ij.2) v

private theorem scale_eval {n : ℕ} (S : Finset (Fin n))
    (U : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ)
    (x : Sym2 (Fin n) → ℂ)
    (hx : symmetricMatrixOfEntries x =
      U * diagonal (fun i => if i ∈ S then v i else 0) * Uᵀ)
    (f : MvPolynomial (Sym2 (Fin n)) ℂ) :
    specialize U v ((scale S (param n f)).eval 0) = eval x f := by
  classical
  have he : (specialize U v).comp ((Polynomial.evalRingHom 0).comp (scale S)) =
      specialize U (fun i => if i ∈ S then v i else 0) := by
    simp only [scale, specialize, comp_eval₂Hom]
    congr 1
    · apply RingHom.ext
      intro c
      simp
    · funext i
      by_cases hi : i ∈ S <;> simp [hi]
  change ((specialize U v).comp ((Polynomial.evalRingHom 0).comp (scale S))) (param n f) = _
  rw [he]
  change ((specialize U _).comp (param n)) f = _
  rw [param, comp_eval₂Hom]
  apply eval₂Hom_congr
  · ext c
    simp [specialize]
  · funext s
    induction s using Sym2.inductionOn with
    | _ i j =>
      have hh := congr_fun (congr_fun hx i) j
      rw [sum_diagonal] at hh
      simpa [specialize, entries, symmetricMatrixOfEntries] using hh.symm
  · rfl

private theorem symm_entries {n : ℕ} (x : Sym2 (Fin n) → ℂ) :
    (symmetricMatrixOfEntries x).IsSymm := by
  ext i j
  exact congrArg x Sym2.eq_swap

private theorem rank_supported {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n → ℂ) (S : Finset (Fin n))
    (hv : ∀ i ∉ S, v i = 0) :
    (U * diagonal v * Uᵀ).rank ≤ S.card := by
  classical
  calc
    _ ≤ (U * diagonal v).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (diagonal v).rank := Matrix.rank_mul_le_right _ _
    _ ≤ S.card := by
      rw [Matrix.rank_diagonal, Fintype.card_subtype]
      exact Finset.card_le_card fun i hi => by
        by_contra hn
        simp [hv i hn] at hi

private theorem scale_zero_iff {n : ℕ} (S : Finset (Fin n))
    (f : MvPolynomial (Sym2 (Fin n)) ℂ) :
    (scale S (param n f)).eval 0 = 0 ↔
      f ∈ rankIdeal symmetricMatrixOfEntries S.card := by
  classical
  rw [rankIdeal, mem_vanishingIdeal_iff]
  constructor
  · intro h x hx
    obtain ⟨U, v, hv, he⟩ := parametrize _ (symm_entries x) S hx
    have he' : symmetricMatrixOfEntries x =
        U * diagonal (fun i => if i ∈ S then v i else 0) * Uᵀ := by
      have hh : (fun i => if i ∈ S then v i else 0) = v := by
        funext i
        by_cases hi : i ∈ S
        · exact if_pos hi
        · rw [if_neg hi, hv i hi]
      rwa [hh]
    have := scale_eval S U v x he' f
    rwa [h, map_zero, eq_comm] at this
  · intro h
    apply MvPolynomial.ext
    intro a
    apply MvPolynomial.funext
    intro u
    let p := (scale S (param n f)).eval 0
    have hhmap : MvPolynomial.map (eval u) p = 0 := by
      apply MvPolynomial.funext
      intro v
      let U : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => u (i,j)
      let w : Fin n → ℂ := fun i => if i ∈ S then v i else 0
      let M := U * diagonal w * Uᵀ
      have hm : M.IsSymm := by simp [Matrix.IsSymm, M, transpose_mul, Matrix.mul_assoc]
      let x := Sym2.lift ⟨fun i j => M i j, fun i j => congr_fun (congr_fun hm j) i⟩
      have hx : symmetricMatrixOfEntries x = M := rfl
      have hr : (symmetricMatrixOfEntries x).rank ≤ S.card := by
        rw [hx]
        exact rank_supported U w S (fun i hi => if_neg hi)
      have hh := scale_eval S U v x hx f
      have hx0 : eval x f = 0 := h x hr
      rw [hx0] at hh
      change eval v (MvPolynomial.map (eval u) p) = eval v 0
      rw [← eval₂_eq_eval_map, map_zero]
      exact hh
    have hc := congrArg (coeff a) hhmap
    simpa [p, coeff_map] using hc

private theorem param_ne_zero {n : ℕ} {f : MvPolynomial (Sym2 (Fin n)) ℂ}
    (hf : f ≠ 0) : param n f ≠ 0 := by
  intro h
  have h' := (scale_zero_iff Finset.univ f).mp (by simp [h])
  apply hf
  apply MvPolynomial.funext
  intro x
  have hx : (symmetricMatrixOfEntries x).rank ≤ (Finset.univ : Finset (Fin n)).card := by
    simpa using Matrix.rank_le_width (symmetricMatrixOfEntries x)
  exact (mem_vanishingIdeal_iff.mp h' x hx).trans (map_zero _).symm

private theorem param_homogeneous {n d : ℕ} {f : MvPolynomial (Sym2 (Fin n)) ℂ}
    (hf : f.IsHomogeneous d) : (param n f).IsHomogeneous d := by
  classical
  have hentry (s : Sym2 (Fin n)) : (entries n s).IsHomogeneous 1 := by
    induction s using Sym2.inductionOn with
    | _ i j =>
      change (∑ k, C (X (i,k) * X (j,k)) * X k : DiagPoly n).IsHomogeneous 1
      exact IsHomogeneous.sum _ _ _ fun k _ =>
        (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)
  rw [f.as_sum, map_sum]
  apply IsHomogeneous.sum
  intro a ha
  rw [param, eval₂Hom_monomial, Finsupp.prod]
  have hp := IsHomogeneous.prod a.support (fun i => entries n i ^ a i) a
    (fun i _ => by simpa using (hentry i).pow (a i))
  have hd : (∑ i ∈ a.support, a i) = d := (hf.degree_eq_sum_deg_support ha).symm
  simpa only [RingHom.comp_apply, hd, zero_add] using (isHomogeneous_C _ (C (f.coeff a))).mul hp

private theorem scale_coeff {n : ℕ} (S : Finset (Fin n))
    (p : DiagPoly n) (a : Fin n →₀ ℕ) (j : ℕ) :
    ((scale S p).coeff j).coeff a =
      if j = ∑ i ∈ Sᶜ, a i then p.coeff a else 0 := by
  classical
  have hm (b : Fin n →₀ ℕ) (c : Params n) :
      scale S (monomial b c) =
        Polynomial.C (monomial b c) * Polynomial.X ^ (∑ i ∈ Sᶜ, b i) := by
    rw [scale, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp)]
    simp only [RingHom.comp_apply, mul_pow, Finset.prod_mul_distrib,
      ← map_pow, ← map_prod, ← pow_mul, Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← Polynomial.C.map_mul]
    have hprod : (∏ x, X x ^ b x : DiagPoly n) = monomial b 1 := by
      rw [← Finsupp.prod_fintype _ _ (by simp), Finsupp.prod, prod_X_pow_eq_monomial]
    have hsum : (∑ i, (if i ∈ S then 0 else 1) * b i) = ∑ i ∈ Sᶜ, b i := by
      have hcompl : Sᶜ = Finset.univ.filter (fun i => i ∉ S) := by ext i; simp
      rw [hcompl, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [hi]
    rw [hprod, C_mul_monomial, mul_one, hsum]
  nth_rw 1 [p.as_sum]
  simp only [map_sum, hm, Polynomial.finsetSum_coeff, coeff_sum]
  have hz (b : Fin n →₀ ℕ) (hba : b ≠ a) :
      coeff a ((Polynomial.C (monomial b (coeff b p)) *
        Polynomial.X ^ (∑ i ∈ Sᶜ, b i)).coeff j) = 0 := by
    by_cases hj : j = ∑ i ∈ Sᶜ, b i <;>
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hj, coeff_monomial, hba]
  by_cases ha : a ∈ p.support
  · rw [Finset.sum_eq_single a]
    · by_cases hj : j = ∑ i ∈ Sᶜ, a i <;>
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hj, coeff_monomial]
    · exact fun b _ hba => hz b hba
    · exact fun h => (h ha).elim
  · simp only [notMem_support_iff.mp ha, ite_self]
    exact Finset.sum_eq_zero fun b hb => hz b (fun h => ha (h ▸ hb))

private theorem exponents_bound {n d : ℕ} (m : ℕ → ℕ)
    (f : MvPolynomial (Sym2 (Fin n)) ℂ) (hf : f ≠ 0) (hd : f.IsHomogeneous d)
    (hv : ∀ r : ℕ, 1 ≤ r → r ≤ n →
      vanishesToOrder (rankIdeal symmetricMatrixOfEntries r) (m r) f) :
    ∀ r : ℕ, 1 ≤ r → r ≤ n → m r ≤ d / n * (n - r) + (d % n - r) := by
  classical
  obtain ⟨a, ha⟩ := support_nonempty.mpr (param_ne_zero hf)
  have ha' : ∑ i, a i = d := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply]
    exact ((param_homogeneous hd).degree_eq_sum_deg_support ha).symm
  intro r hr hrn
  obtain ⟨S, hS, hsum⟩ := numeric_bound hrn a ha'
  obtain ⟨g, hg, hgf⟩ := hv r hr hrn
  rw [← hS] at hg
  let I := rankIdeal (symmetricMatrixOfEntries (n := n)) S.card
  let J : Ideal (Polynomial (DiagPoly n)) := Ideal.span {Polynomial.X}
  let phi := (scale S).comp (param n)
  have hm : Ideal.map phi I ≤ J := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    change phi p ∈ J
    rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    exact (scale_zero_iff S p).mpr hp
  have hh₁ : phi (g * f) ∈ Ideal.map phi (I ^ m r) :=
    Ideal.mem_map_of_mem phi (by simpa only [I, hS] using hgf)
  have hh₂ : Ideal.map phi (I ^ m r) ≤ J ^ m r := by
    rw [Ideal.map_pow]
    exact pow_le_pow_left' hm _
  have hh := hh₂ hh₁
  have hdiv : Polynomial.X ^ m r ∣ phi f := by
    change phi (g * f) ∈ Ideal.span {Polynomial.X} ^ m r at hh
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, map_mul] at hh
    apply Polynomial.prime_X.pow_dvd_of_dvd_mul_left _ _ hh
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    exact fun h => hg ((scale_zero_iff S g).mp h)
  refine le_trans (le_of_not_gt fun hlt => ?_) hsum
  have hz := Polynomial.X_pow_dvd_iff.mp hdiv _ hlt
  change (scale S (param n f)).coeff _ = 0 at hz
  have hc := congrArg (coeff a) hz
  simp [scale_coeff, mem_support_iff.mp ha] at hc

private noncomputable def generic {n : ℕ} : Matrix (Fin n) (Fin n) (Params n) :=
  Matrix.of fun i j => X (i,j)

private noncomputable def leading {n k : ℕ} (hk : k ≤ n) :
    Matrix (Fin k) (Fin k) (Params n) :=
  generic.submatrix (Fin.castLE hk) (Fin.castLE hk)

private noncomputable def delta {n k : ℕ} (hk : k ≤ n) : Params n := (leading hk).det

private noncomputable def point {n : ℕ} (r : ℕ) (ij : Fin n × Fin n) : ℂ :=
  if ij.1 = ij.2 ∧ ij.1.val < r then 1 else 0

private theorem point_rank {n r : ℕ} :
    (matrixOfEntries (n := n) (point r)).rank ≤ r := by
  classical
  have he : matrixOfEntries (n := n) (point r) =
      diagonal (fun i : Fin n => if i.val < r then (1 : ℂ) else 0) := by
    ext i j
    by_cases h : i = j <;> simp [matrixOfEntries, point, h]
  rw [he, Matrix.rank_diagonal]
  let e : { i : Fin n // (if i.val < r then (1 : ℂ) else 0) ≠ 0 } → Fin r :=
    fun i => ⟨i.val.val, by
      by_contra h
      exact i.property (if_neg h)⟩
  have he' : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    apply Fin.ext
    exact congrArg (fun z : Fin r => z.val) hab
  simpa using Fintype.card_le_of_injective e he'

private theorem eval_delta {n k r : ℕ} (hk : k ≤ n) (hkr : k ≤ r) :
    eval (point r) (delta hk) = 1 := by
  classical
  rw [delta, RingHom.map_det]
  change ((leading hk).map (eval (point r))).det = 1
  have he : (leading hk).map (eval (point r)) = 1 := by
    ext i j
    have hi : i.val < r := i.isLt.trans_le hkr
    rcases eq_or_ne i j with hij | hij
    · subst j
      simp [leading, generic, point, hi]
    · have hne : Fin.castLE hk i ≠ Fin.castLE hk j := fun h => hij (Fin.castLE_injective hk h)
      simp [leading, generic, point, hne, hij]
  rw [he, Matrix.det_one]

private theorem delta_homogeneous {n k : ℕ} (hk : k ≤ n) :
    (delta hk).IsHomogeneous k := by
  classical
  rw [delta, Matrix.det_apply]
  apply IsHomogeneous.sum
  intro p _
  have hp : (∏ i : Fin k, leading hk (p i) i).IsHomogeneous k := by
    simpa using IsHomogeneous.prod Finset.univ (fun i => leading hk (p i) i)
      (fun _ => 1) (fun i _ => isHomogeneous_X _ _)
  have he : ((Equiv.Perm.sign p : ℤ) : Params n) =
      C (((Equiv.Perm.sign p : ℤ) : ℂ)) := by simp
  rw [Units.smul_def, zsmul_eq_mul]
  simpa only [zero_add, ← he] using
    (isHomogeneous_C (Fin n × Fin n) (((Equiv.Perm.sign p : ℤ) : ℂ))).mul hp

private theorem block_identity {R : Type} [CommRing R] {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι R) (B : Matrix ι κ R) (E : Matrix κ ι R) (D : Matrix κ κ R) :
    A.det ^ Fintype.card κ * (fromBlocks A B E D).det =
      A.det * (A.det • D - E * A.adjugate * B).det := by
  let L : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
    fromBlocks 1 0 (-(E * A.adjugate)) (A.det • (1 : Matrix κ κ R))
  have hl : L * fromBlocks A B E D =
      fromBlocks A B 0 (A.det • D - E * A.adjugate * B) := by
    change fromBlocks _ _ _ _ * fromBlocks _ _ _ _ = _
    rw [fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.neg_mul,
      Matrix.smul_mul, Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one,
      sub_eq_add_neg, add_comm]
    simp
  have he := congrArg Matrix.det hl
  change (L * fromBlocks A B E D).det = _ at he
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁] at he
  change (fromBlocks _ 0 _ _).det * _ = _ at he
  simpa [Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul] using he

private theorem eval_border {n r : ℕ} (hr : r ≤ n) (i j : Fin n)
    (x : Fin n × Fin n → ℂ) (hx : (matrixOfEntries x).rank ≤ r) :
    eval x (fromBlocks (leading hr)
      (Matrix.of fun a (_ : Unit) => X (Fin.castLE hr a, j))
      (Matrix.of fun (_ : Unit) a => X (i, Fin.castLE hr a))
      (Matrix.of fun (_ _ : Unit) => X (i,j))).det = 0 := by
  classical
  let fi : Fin r ⊕ Unit → Fin n := Sum.elim (Fin.castLE hr) (fun _ => i)
  let fj : Fin r ⊕ Unit → Fin n := Sum.elim (Fin.castLE hr) (fun _ => j)
  let M := fromBlocks (leading hr)
    (Matrix.of fun a (_ : Unit) => X (Fin.castLE hr a, j))
    (Matrix.of fun (_ : Unit) a => X (i, Fin.castLE hr a))
    (Matrix.of fun (_ _ : Unit) => X (i,j))
  change eval x M.det = 0
  rw [RingHom.map_det]
  change (M.map (eval x)).det = 0
  have he : M.map (eval x) = (matrixOfEntries x).submatrix fi fj := by
    ext (a | a) (b | b) <;> simp [M, leading, generic, fi, fj, matrixOfEntries, Matrix.map_apply]
  rw [he]
  by_contra hd
  have hh := Matrix.rank_submatrix_le (matrixOfEntries x) fi fj
  rw [Matrix.rank_of_det_ne_zero hd] at hh
  simp at hh
  omega

private theorem mul_entry {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ R) (E : Matrix κ ι R) (T : Matrix ι ι R) (i j : κ) :
    (E * T * B) i j =
      ((Matrix.of fun (_ : Unit) a => E i a) * T *
        (Matrix.of fun a (_ : Unit) => B a j)) () () := by
  simp [Matrix.mul_apply]

private def HasOrder {n : ℕ} (r m : ℕ) (f : Params n) : Prop :=
  ∃ g : Params n, eval (point r) g ≠ 0 ∧ g * f ∈ rankIdeal matrixOfEntries r ^ m

private theorem delta_order {n k r : ℕ} (hk : k ≤ n) (hr : r ≤ n) :
    HasOrder r (k - r) (delta hk) := by
  classical
  by_cases hkr : k ≤ r
  · refine ⟨1, by simp, ?_⟩
    simp [Nat.sub_eq_zero_of_le hkr]
  have hrk : r ≤ k := by omega
  let e : Fin r ⊕ Fin (k-r) ≃ Fin k :=
    finSumFinEquiv.trans (finCongr (by omega))
  let idx : Fin r ⊕ Fin (k-r) → Fin n := fun i => Fin.castLE hk (e i)
  have hidx (i : Fin r) : idx (Sum.inl i) = Fin.castLE hr i := by
    apply Fin.ext
    simp [idx, e, finSumFinEquiv_apply_left]
  let A := leading hr
  let B : Matrix (Fin r) (Fin (k-r)) (Params n) :=
    Matrix.of fun i j => X (Fin.castLE hr i, idx (Sum.inr j))
  let E : Matrix (Fin (k-r)) (Fin r) (Params n) :=
    Matrix.of fun i j => X (idx (Sum.inr i), Fin.castLE hr j)
  let D : Matrix (Fin (k-r)) (Fin (k-r)) (Params n) :=
    Matrix.of fun i j => X (idx (Sum.inr i), idx (Sum.inr j))
  let Z := A.det • D - E * A.adjugate * B
  let I := rankIdeal (matrixOfEntries (n := n)) r
  have he : fromBlocks A B E D = (leading hk).submatrix e e := by
    ext (i | i) (j | j) <;>
      simp [A, B, E, D, leading, generic, ← hidx, idx]
  have hA : eval (point r) A.det ≠ 0 := by
    change eval (point r) (delta hr) ≠ 0
    rw [eval_delta hr le_rfl]
    exact one_ne_zero
  have hZ (i j : Fin (k-r)) : Z i j ∈ I := by
    let B' : Matrix (Fin r) Unit (Params n) := Matrix.of fun a _ => B a j
    let E' : Matrix Unit (Fin r) (Params n) := Matrix.of fun _ a => E i a
    let D' : Matrix Unit Unit (Params n) := Matrix.of fun _ _ => D i j
    have hbord := block_identity A B' E' D'
    simp only [Fintype.card_unit, pow_one, Matrix.det_unique] at hbord
    have heq : A.det * (fromBlocks A B' E' D').det = A.det * Z i j := by
      convert hbord using 2
      simp [Z, B', E', D', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_entry]
    have hbord' : (fromBlocks A B' E' D').det = Z i j :=
      mul_left_cancel₀ (by
        intro hz
        exact hA (by simp [hz])) heq
    rw [← hbord']
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    exact eval_border hr _ _ x hx
  have hdet : Z.det ∈ I ^ (k-r) := by
    rw [Matrix.det_apply]
    apply Ideal.sum_mem
    intro p _
    rw [Units.smul_def, zsmul_eq_mul]
    apply Ideal.mul_mem_left
    have hprod := Ideal.prod_mem_prod (s := (Finset.univ : Finset (Fin (k-r))))
      (I := fun _ => I) (x := fun i => Z (p i) i) (fun i _ => hZ (p i) i)
    simpa using hprod
  refine ⟨A.det ^ (k-r), by simpa using pow_ne_zero (k-r) hA, ?_⟩
  have hb := block_identity A B E D
  rw [he, Matrix.det_submatrix_equiv_self, Fintype.card_fin] at hb
  change A.det ^ (k-r) * (leading hk).det ∈ _
  rw [hb]
  exact Ideal.mul_mem_left _ _ hdet

private theorem order_mul {n r a b : ℕ} {f g : Params n}
    (hf : HasOrder r a f) (hg : HasOrder r b g) : HasOrder r (a + b) (f * g) := by
  obtain ⟨u, hu, huf⟩ := hf
  obtain ⟨v, hv, hvg⟩ := hg
  refine ⟨u * v, by rw [map_mul]; exact mul_ne_zero hu hv, ?_⟩
  rw [pow_add, show u * v * (f * g) = (u * f) * (v * g) by ring]
  exact Ideal.mul_mem_mul huf hvg

private theorem order_pow {n r a : ℕ} {f : Params n}
    (hf : HasOrder r a f) (q : ℕ) : HasOrder r (q * a) (f ^ q) := by
  obtain ⟨u, hu, huf⟩ := hf
  refine ⟨u ^ q, by rw [map_pow]; exact pow_ne_zero q hu, ?_⟩
  rw [← mul_pow, Nat.mul_comm q, pow_mul]
  exact Ideal.pow_mem_pow huf q

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_285259.main := by
  classical
  intro n d hn m hf
  obtain ⟨f, hf, hd, hv⟩ := hf
  have hbound := exponents_bound m f hf hd hv
  have hs : d % n ≤ n := (Nat.mod_lt d hn).le
  refine ⟨delta (n := n) le_rfl ^ (d / n) * delta hs, ?_, ?_, ?_⟩
  · apply mul_ne_zero
    · apply pow_ne_zero
      intro h
      have hh := eval_delta (n := n) (r := n) le_rfl le_rfl
      simp [h] at hh
    · intro h
      have hh := eval_delta (r := n) hs hs
      simp [h] at hh
  · simpa [Nat.mul_comm, Nat.div_add_mod] using
      ((delta_homogeneous (n := n) le_rfl).pow (d / n)).mul (delta_homogeneous hs)
  · intro r hr hrn
    obtain ⟨g, hg, hgf⟩ := order_mul
      (order_pow (delta_order (n := n) le_rfl hrn) (d / n)) (delta_order hs hrn)
    refine ⟨g, ?_, Ideal.pow_le_pow_right (hbound r hr hrn) hgf⟩
    exact fun h => hg (mem_vanishingIdeal_iff.mp h (point r) point_rank)
