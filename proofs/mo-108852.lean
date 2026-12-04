import OMAStatements.S_mo_108852
open OMA.S_mo_108852
open Matrix Polynomial
open scoped BigOperators

namespace MO108852

noncomputable def idx {n k : ℕ} (S : Subsets n k) (i : Fin k) : Fin n :=
  (S.val.orderIsoOfFin S.property i).val

lemma idx_inj {n k : ℕ} (S : Subsets n k) : Function.Injective (idx S) := by
  intro i j h
  exact (S.val.orderIsoOfFin S.property).injective (Subtype.ext h)

lemma mem_idx {n k : ℕ} (S : Subsets n k) (a : Fin n) :
    a ∈ S.val ↔ ∃ i, idx S i = a := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := (S.val.orderIsoOfFin S.property).surjective ⟨a,h⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  · rintro ⟨i, rfl⟩
    exact ((S.val.orderIsoOfFin S.property) i).property

noncomputable def minor {R : Type} [CommRing R] {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Subsets n k) (Subsets n k) R :=
  fun S T => (A.submatrix (idx S) (idx T)).det

noncomputable def idxPerm {n k : ℕ} :
    (Σ _ : Subsets n k, Equiv.Perm (Fin k)) ≃
      {f : Fin k → Fin n // Function.Injective f} := by
  classical
  refine Equiv.ofBijective (fun p => ⟨idx p.1 ∘ p.2, (idx_inj p.1).comp p.2.injective⟩) ⟨?_, ?_⟩
  · rintro ⟨S, p⟩ ⟨T, q⟩ h
    have hh (i : Fin k) : idx S (p i) = idx T (q i) :=
      congrFun (congrArg Subtype.val h) i
    have st : S = T := by
      apply Subtype.ext
      ext a
      simp only [mem_idx]
      constructor
      · rintro ⟨i, rfl⟩
        obtain ⟨j, rfl⟩ := p.surjective i
        exact ⟨q j, (hh j).symm⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨j, rfl⟩ := q.surjective i
        exact ⟨p j, hh j⟩
    subst T
    congr 1
    apply Equiv.ext
    intro i
    exact idx_inj S (hh i)
  · rintro ⟨f, hf⟩
    let S : Subsets n k := ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ hf]; simp⟩
    let g (i : Fin k) : ↥S.val := ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    let e := Equiv.ofBijective g ⟨fun i j h => hf (congrArg Subtype.val h), by
      intro a
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp a.property
      exact ⟨i, Subtype.ext hi⟩⟩
    refine ⟨⟨S, e.trans (S.val.orderIsoOfFin S.property).toEquiv.symm⟩, ?_⟩
    apply Subtype.ext
    funext i
    change ((S.val.orderIsoOfFin S.property).toEquiv
      ((S.val.orderIsoOfFin S.property).toEquiv.symm (e i))).val = f i
    rw [Equiv.apply_symm_apply]
    rfl

lemma det_rect {R : Type} [CommRing R] {n k : ℕ}
    (A : Matrix (Fin k) (Fin n) R) (B : Matrix (Fin n) (Fin k) R) :
    (A * B).det =
      ∑ f : Fin k → Fin n, (A.submatrix id f).det * ∏ j, B (f j) j := by
  classical
  simp only [Matrix.det_apply', Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  simp_rw [Fintype.prod_sum (κ := fun _ : Fin k => Fin n)]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.prod_mul_distrib]
  ring

lemma minor_mul {R : Type} [CommRing R] {n k : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    minor (k := k) (A * B) = minor A * minor B := by
  classical
  ext S T
  change ((A * B).submatrix (idx S) (idx T)).det = _
  have he : (A * B).submatrix (idx S) (idx T) =
      A.submatrix (idx S) id * B.submatrix id (idx T) := rfl
  rw [he, det_rect, Matrix.mul_apply]
  let f (g : Fin k → Fin n) : R :=
    (A.submatrix (idx S) g).det * ∏ j, B (g j) (idx T j)
  change ∑ g, f g = _
  have hz (g : Fin k → Fin n) (hg : ¬ Function.Injective g) : f g = 0 := by
    obtain ⟨i, j, hij, hn⟩ := Function.not_injective_iff.mp hg
    unfold f
    rw [Matrix.det_zero_of_column_eq hn (fun z => congrArg (A (idx S z)) hij), zero_mul]
  calc
    ∑ g, f g = ∑ g ∈ Finset.univ.filter Function.Injective, f g := by
      symm
      exact Finset.sum_subset (Finset.filter_subset _ _) (by simpa using hz)
    _ = ∑ g : {g : Fin k → Fin n // Function.Injective g}, f g.val :=
      Finset.sum_subtype _ (by simp) _
    _ = ∑ p : Σ _ : Subsets n k, Equiv.Perm (Fin k), f (idx p.1 ∘ p.2) := by
      symm
      exact Fintype.sum_equiv idxPerm _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro U _
      simp only [minor, Matrix.det_apply' (B.submatrix (idx U) (idx T)), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      have hp : A.submatrix (idx S) (idx U ∘ p) =
          (A.submatrix (idx S) (idx U)).submatrix id p := rfl
      unfold f
      rw [hp, Matrix.det_permute']
      simp only [Function.comp_apply, Matrix.submatrix_apply]
      ring

end MO108852
namespace MO108852

lemma split_coeff {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R) {j : ℕ} (hj : j ≤ n) :
    (∏ i, (X - C (x i))).coeff j = (-1 : R) ^ (n-j) * (chernPoly x).coeff (n-j) := by
  classical
  have hp : (∏ i, (X - C (x i))) =
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset,
        C ((-1 : R)^t.card * ∏ i ∈ t, x i) * X^(n-t.card) := by
    simp_rw [sub_eq_add_neg, add_comm X, ← map_neg]
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.prod_const, ← map_prod, Finset.card_sdiff,
      Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hn : (∏ i ∈ t, -x i) = (-1 : R)^t.card * ∏ i ∈ t, x i := by
      calc
        (∏ i ∈ t, -x i) = ∏ i ∈ t, (-1 : R) * x i := by simp
        _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [hn]
  have hc : chernPoly x =
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset,
        C (∏ i ∈ t, x i) * X^t.card := by
    unfold chernPoly
    simp_rw [add_comm (1 : R[X])]
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, Finset.prod_const, one_pow, mul_one, mul_comm]
  rw [hp, hc]
  simp only [Polynomial.finsetSum_coeff, Finset.mul_sum, C_mul_X_pow_eq_monomial, coeff_monomial]
  apply Finset.sum_congr rfl
  intro t ht
  have hcard : t.card ≤ n := by simpa using Finset.card_le_card (Finset.mem_powerset.mp ht)
  by_cases h : t.card = n-j
  · have hh : n-(n-j) = j := by omega
    simp [h, hh]
  · have hh : n-t.card ≠ j := by omega
    simp [h, hh]

lemma root_sum {R : Type} [CommRing R] [Nontrivial R] {n : ℕ}
    (x : Fin n → R) (i : Fin n) :
    (∑ j : Fin n, x i ^ j.val * (-((-1 : R) ^ (n-j.val) * (chernPoly x).coeff (n-j.val)))) =
      x i ^ n := by
  classical
  let p : Polynomial R := ∏ j, (X - C (x j))
  have hm : p.Monic := monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C (x j))
  have hd : p.natDegree = n := by
    change (∏ j, (X - C (x j))).natDegree = _
    rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (x j))]
    simp
  have he : p.eval (x i) = 0 := by
    unfold p
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hl : p.coeff n = 1 := hd ▸ hm.coeff_natDegree
  rw [eval_eq_sum_range, hd, Finset.sum_range_succ, hl, one_mul, ← Fin.sum_univ_eq_sum_range] at he
  simp_rw [← split_coeff x (Nat.le_of_lt (Fin.is_lt _))]
  simp only [mul_neg, Finset.sum_neg_distrib]
  change -(∑ j : Fin n, x i ^ j.val * p.coeff j.val) = _
  simp_rw [mul_comm (x i ^ _) (p.coeff _)]
  exact neg_eq_iff_add_eq_zero.mpr he

lemma companion_eigen {R : Type} [CommRing R] [Nontrivial R] {n : ℕ} (x : Fin n → R) :
    vandermonde x * companion n (chernPoly x).coeff = diagonal x * vandermonde x := by
  classical
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_apply]
  simp only [vandermonde_apply, companion]
  split_ifs with hj
  · rw [root_sum]
    exact (congrArg (fun m : ℕ => x i ^ m) hj.symm).trans (pow_succ' _ _)
  · let l : Fin n := ⟨j.val+1, by have := j.isLt; omega⟩
    rw [Finset.sum_eq_single l]
    · change x i ^ (j.val+1) * (if j.val + 1 = j.val + 1 then 1 else 0) = _
      simp [pow_succ']
    · intro b _ hb
      have hh : b.val ≠ j.val+1 := fun h => hb (Fin.ext h)
      simp [hh]
    · simp

end MO108852
namespace MO108852

noncomputable def pencil {R ι : Type} [CommRing R] [DecidableEq ι]
    (A : Matrix ι ι R) : Matrix ι ι R[X] :=
  1 + (X : R[X]) • A.map C

lemma pencil_apply {R ι : Type} [CommRing R] [DecidableEq ι]
    (A : Matrix ι ι R) (i j : ι) :
    pencil A i j = (if i = j then 1 else 0) + X * C (A i j) := by
  simp [pencil, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]

lemma compound_coeff {R : Type} [CommRing R] {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (S T : Subsets n k) :
    (minor (pencil A) S T).coeff 1 = additiveCompound k A S T := by
  unfold minor additiveCompound
  congr 1

lemma pencil_intertwine {R ι : Type} [CommRing R] [DecidableEq ι] [Fintype ι]
    (P A B : Matrix ι ι R) (h : P * A = B * P) :
    P.map C * pencil A = pencil B * P.map C := by
  have hh : (P * A).map (C : R →+* R[X]) = (B * P).map C := congrArg (fun M => M.map C) h
  simp only [Matrix.map_mul] at hh
  simp only [pencil, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_mul, hh]

lemma minor_map {R D : Type} [CommRing R] [CommRing D] {n k : ℕ}
    (f : R →+* D) (A : Matrix (Fin n) (Fin n) R) :
    minor (k := k) (A.map f) = (minor A).map f := by
  ext S T
  exact (f.map_det (A.submatrix (idx S) (idx T))).symm

lemma comp_intertwine {R : Type} [CommRing R] {n k : ℕ} (P A B : Matrix (Fin n) (Fin n) R)
    (h : P * A = B * P) :
    minor P * additiveCompound k A = additiveCompound k B * minor P := by
  have hh := congrArg (minor (k := k)) (pencil_intertwine P A B h)
  rw [minor_mul, minor_mul, minor_map] at hh
  ext S T
  have hst := congrArg (fun M : Matrix (Subsets n k) (Subsets n k) R[X] => (M S T).coeff 1) hh
  simpa only [Matrix.mul_apply, Matrix.map_apply, Polynomial.finsetSum_coeff, coeff_C_mul, coeff_mul_C,
    compound_coeff] using hst

lemma minor_diag {R : Type} [CommRing R] {n k : ℕ} (d : Fin n → R) :
    minor (k := k) (diagonal d) = diagonal (fun S : Subsets n k => ∏ i : Fin k, d (idx S i)) := by
  classical
  ext S T
  rw [Matrix.diagonal_apply]
  by_cases h : S = T
  · subst T
    rw [if_pos rfl]
    have hh : (diagonal d).submatrix (idx S) (idx S) = diagonal (fun i => d (idx S i)) := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, (idx_inj S).eq_iff]
    rw [minor, hh, Matrix.det_diagonal]
  · rw [if_neg h]
    by_cases hst : S.val ⊆ T.val
    · have hts : ¬ T.val ⊆ S.val := fun hts => h (Subtype.ext (Finset.Subset.antisymm hst hts))
      obtain ⟨a, haT, haS⟩ := Finset.not_subset.mp hts
      obtain ⟨j, rfl⟩ := (mem_idx T a).mp haT
      apply Matrix.det_eq_zero_of_column_eq_zero j
      intro i
      have hh : idx S i ≠ idx T j := fun e => haS ((mem_idx S _).mpr ⟨i,e⟩)
      simp [hh]
    · obtain ⟨a, haS, haT⟩ := Finset.not_subset.mp hst
      obtain ⟨i, rfl⟩ := (mem_idx S a).mp haS
      apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      have hh : idx S i ≠ idx T j := fun e => haT ((mem_idx T _).mpr ⟨j,e.symm⟩)
      simp [hh]

lemma minor_one {R : Type} [CommRing R] {n k : ℕ} :
    minor (k := k) (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [← Matrix.diagonal_one, minor_diag]
  simp

lemma coeff_diag_prod {R ι : Type} [CommRing R] (s : Finset ι) (d : ι → R) :
    (∏ i ∈ s, (1 + X * C (d i))).coeff 0 = 1 ∧
    (∏ i ∈ s, (1 + X * C (d i))).coeff 1 = ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert a s h ih =>
    rw [Finset.prod_insert h, Finset.sum_insert h]
    constructor
    · rw [mul_coeff_zero, ih.1]
      simp [coeff_add, mul_coeff_zero, coeff_one, coeff_X]
    · rw [add_mul, one_mul, coeff_add, mul_assoc, coeff_X_mul, mul_coeff_zero, ih.1, ih.2]
      simp [add_comm]

lemma comp_diag {R : Type} [CommRing R] {n k : ℕ} (x : Fin n → R) :
    additiveCompound k (diagonal x) = diagonal (fun S : Subsets n k => ∑ i ∈ S.val, x i) := by
  classical
  have hh : pencil (diagonal x) = diagonal (fun i => 1 + X * C (x i)) := by
    ext i j
    by_cases h : i = j <;> simp [pencil_apply, h]
  ext S T
  rw [← compound_coeff, hh, minor_diag]
  by_cases h : S = T
  · subst T
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, (coeff_diag_prod Finset.univ _).2]
    exact (Fintype.sum_equiv (S.val.orderIsoOfFin S.property).toEquiv _ _ (fun _ => rfl)).trans
      (Finset.sum_subtype S.val (fun _ => Iff.rfl) _).symm
  · simp [h]

lemma det_diag_pencil {R ι : Type} [CommRing R] [DecidableEq ι] [Fintype ι] (d : ι → R) :
    (pencil (diagonal d)).det = ∏ i, (1 + X * C (d i)) := by
  have hh : pencil (diagonal d) = diagonal (fun i => 1 + X * C (d i)) := by
    ext i j
    by_cases h : i = j <;> simp [pencil_apply, h]
  rw [hh, Matrix.det_diagonal]

lemma field_result {K : Type} [Field K] {n : ℕ} (k : ℕ) (x : Fin n → K)
    (hx : Function.Injective x) :
    (pencil (additiveCompound k (companion n (chernPoly x).coeff))).det =
      ∏ S : Subsets n k, (1 + X * C (∑ i ∈ S.val, x i)) := by
  classical
  let P := vandermonde x
  have hp : IsUnit P.det := by
    apply isUnit_iff_ne_zero.mpr
    change (vandermonde x).det ≠ 0
    rw [det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (fun h => (ne_of_lt (Finset.mem_Ioi.mp hj)) (hx h).symm)
  let Q : Matrix (Subsets n k) (Subsets n k) K[X] := (minor P).map C
  have hQ : Q * (minor P⁻¹).map C = 1 := by
    change (C : K →+* K[X]).mapMatrix (minor P) * (C : K →+* K[X]).mapMatrix (minor P⁻¹) = _
    rw [← map_mul, ← minor_mul, P.mul_nonsing_inv hp, minor_one, map_one]
  have hqd : Q.det ≠ 0 := by
    have hh := congrArg Matrix.det hQ
    rw [Matrix.det_mul, Matrix.det_one] at hh
    exact fun h => by simp [h] at hh
  have h := pencil_intertwine (minor P) _ _ (comp_intertwine (k := k) P _ _ (companion_eigen x))
  rw [comp_diag] at h
  have hh := congrArg Matrix.det h
  simp only [Matrix.det_mul] at hh
  change Q.det * _ = _ * Q.det at hh
  rw [mul_comm _ Q.det] at hh
  rw [← det_diag_pencil]
  exact mul_left_cancel₀ hqd hh

end MO108852
namespace MO108852

lemma pencil_map {R D ι : Type} [CommRing R] [CommRing D] [DecidableEq ι]
    (f : R →+* D) (A : Matrix ι ι R) :
    (pencil A).map (Polynomial.mapRingHom f) = pencil (A.map f) := by
  ext i j
  by_cases h : i = j <;> simp [pencil_apply, h]

lemma additive_map {R D : Type} [CommRing R] [CommRing D] {n k : ℕ}
    (f : R →+* D) (A : Matrix (Fin n) (Fin n) R) :
    (additiveCompound k A).map f = additiveCompound k (A.map f) := by
  ext S T
  simp only [Matrix.map_apply, ← compound_coeff, ← pencil_map, minor_map]
  exact (coeff_map f 1).symm

lemma chern_map {R D : Type} [CommRing R] [CommRing D] {n : ℕ}
    (f : R →+* D) (x : Fin n → R) :
    Polynomial.map f (chernPoly x) = chernPoly (f ∘ x) := by
  change (Polynomial.mapRingHom f) (∏ i, (1 + X * C (x i))) = _
  rw [map_prod]
  simp [chernPoly]

lemma companion_map {R D : Type} [CommRing R] [CommRing D] {n : ℕ}
    (f : R →+* D) (x : Fin n → R) :
    (companion n (chernPoly x).coeff).map f = companion n (chernPoly (f ∘ x)).coeff := by
  ext i j
  by_cases h : j.val + 1 = n
  · simp only [Matrix.map_apply, companion, h, if_true, map_neg, map_mul, map_pow, map_one,
      ← coeff_map f, chern_map]
  · by_cases hi : i.val = j.val + 1 <;> simp [companion, h, hi]

lemma specialize {R D : Type} [CommRing R] [CommRing D] {n : ℕ}
    (k : ℕ) (f : R →+* D) (x : Fin n → R) :
    let M := (pencil (additiveCompound k (companion n (chernPoly x).coeff))).det
    let N := ∏ S : Subsets n k, (1 + X * C (∑ i ∈ S.val, x i))
    (Polynomial.map f M, Polynomial.map f N) =
      ((pencil (additiveCompound k (companion n (chernPoly (f ∘ x)).coeff))).det,
        ∏ S : Subsets n k, (1 + X * C (∑ i ∈ S.val, (f ∘ x) i))) := by
  dsimp only
  apply Prod.ext
  · change (Polynomial.mapRingHom f) (pencil _).det = _
    rw [RingHom.map_det]
    change ((pencil _).map (Polynomial.mapRingHom f)).det = _
    rw [pencil_map, additive_map, companion_map]
  · change (Polynomial.mapRingHom f) (∏ S : Subsets n k, _) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro S _
    rw [map_add, map_one, map_mul]
    change 1 + Polynomial.map f X * Polynomial.map f (C (∑ i ∈ S.val, x i)) =
      1 + X * C (∑ i ∈ S.val, f (x i))
    rw [Polynomial.map_X, Polynomial.map_C, map_sum]

lemma general_result {R : Type} [CommRing R] (n k : ℕ) (x : Fin n → R) :
    (pencil (additiveCompound k (companion n (chernPoly x).coeff))).det =
      ∏ S : Subsets n k, (1 + X * C (∑ i ∈ S.val, x i)) := by
  classical
  let D := MvPolynomial (Fin n) ℤ
  let K := FractionRing D
  let y : Fin n → D := MvPolynomial.X
  let f : D →+* K := algebraMap D K
  have hf : Function.Injective f := IsFractionRing.injective D K
  have hy : Function.Injective y := MvPolynomial.X_injective
  let M := (pencil (additiveCompound k (companion n (chernPoly y).coeff))).det
  let N := ∏ S : Subsets n k, (1 + X * C (∑ i ∈ S.val, y i))
  have hs := specialize k f y
  have hMN : M = N := by
    apply Polynomial.ext
    intro j
    apply hf
    rw [← coeff_map, ← coeff_map]
    exact congrArg (fun p : K[X] => p.coeff j)
      ((congrArg Prod.fst hs).trans ((field_result k (f ∘ y) (hf.comp hy)).trans
        (congrArg Prod.snd hs).symm))
  let g : D →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) x
  have hg : g ∘ y = x := funext (fun i => MvPolynomial.eval₂Hom_X' _ _ _)
  have he := specialize k g y
  rw [hg] at he
  exact (congrArg Prod.fst he).symm.trans
    ((congrArg (Polynomial.map g) hMN).trans (congrArg Prod.snd he))

end MO108852

theorem OMA.solution : type_of% @OMA.S_mo_108852.main := by
  intro R _ n k x
  exact MO108852.general_result n k x
