import OMAStatements.S_mo_196691

open Polynomial Matrix
open OMA.S_mo_196691

namespace OMA.Mo196691

private lemma offdiag_successor {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {A : Matrix ι ι ℤ} (hA : ∀ i j, 0 ≤ A i j)
    (hpow : ∃ m : ℕ, ∀ i j, 0 < (A ^ m) i j) (i : ι) :
    ∃ j, i ≠ j ∧ 0 < A i j := by
  by_contra! h
  have hz : ∀ m j, i ≠ j → (A ^ m) i j = 0 := by
    intro m
    induction m with
    | zero => intro j hij; simp [Matrix.one_apply_ne hij]
    | succ m ih =>
      intro j hij
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      by_cases hil : i = l
      · subst l
        simp [le_antisymm (h j hij) (hA i j)]
      · simp [ih l hil]
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨m, hm⟩ := hpow
  simpa [hz m j hj.symm] using hm i j

private lemma positive_trace_two (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : ∀ i j, 0 ≤ A i j) (hpow : ∃ m : ℕ, ∀ i j, 0 < (A ^ m) i j) :
    1 ≤ A 0 0 + A 1 1 := by
  by_contra! h
  have h₀ : A 0 0 = 0 := by linarith [hA 0 0, hA 1 1]
  have h₁ : A 1 1 = 0 := by linarith [hA 0 0, hA 1 1]
  have hz (m : ℕ) :
      ((A ^ m) 0 0 = 0 ∧ (A ^ m) 1 1 = 0) ∨
      ((A ^ m) 0 1 = 0 ∧ (A ^ m) 1 0 = 0) := by
    induction m with
    | zero => right; simp
    | succ m ih =>
      simp only [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      rcases ih with ⟨h₂, h₃⟩ | ⟨h₂, h₃⟩
      · right; simp [h₀, h₁, h₂, h₃]
      · left; simp [h₀, h₁, h₂, h₃]
  obtain ⟨m, hm⟩ := hpow
  rcases hz m with ⟨h₂, _⟩ | ⟨h₂, _⟩
  · simpa [h₂] using hm 0 0
  · simpa [h₂] using hm 0 1

private lemma balanced_product (a b : ℤ) :
    a * b ≤ ((a + b) / 2) * (a + b - (a + b) / 2) := by
  let u := (a + b) / 2
  let v := a + b - u
  change a * b ≤ u * v
  have he : v - u = 0 ∨ v - u = 1 := by dsimp [v, u]; omega
  have hab : b = v - (a - u) := by dsimp [v]; ring
  have hid : u * v - a * b = (a - u) * ((a - u) - (v - u)) := by rw [hab]; ring
  have hp : 0 ≤ (a - u) * ((a - u) - (v - u)) := by
    by_cases h : a - u ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  linarith

private theorem quadratic : QuadraticClassification := by
  intro T D
  constructor
  · rintro ⟨A, hA, hp, hc⟩
    have hc' := Matrix.charpoly_fin_two A
    rw [hc] at hc'
    have hT : T = A 0 0 + A 1 1 := by
      have hh := congrArg (fun p : ℤ[X] => p.coeff 1) hc'
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
        Matrix.trace, Fin.sum_univ_two] at hh
      norm_num at hh
      linarith
    have hD : D = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
      have hh := congrArg (fun p : ℤ[X] => p.coeff 0) hc'
      simpa [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
        Matrix.det_fin_two] using hh
    have h01 : 0 < A 0 1 := by
      obtain ⟨j, hj, hj'⟩ := offdiag_successor hA hp 0
      fin_cases j <;> simp_all
    have h10 : 0 < A 1 0 := by
      obtain ⟨j, hj, hj'⟩ := offdiag_successor hA hp 1
      fin_cases j <;> simp_all
    rw [hT, hD]
    exact ⟨positive_trace_two A hA hp,
      (sub_lt_self _ (mul_pos h01 h10)).trans_le (balanced_product _ _)⟩
  · rintro ⟨hT, hD⟩
    let a := T / 2
    let b := T - a
    let c := a * b - D
    have ha : 0 ≤ a := by dsimp [a]; omega
    have hb : 0 ≤ b := by dsimp [a, b]; omega
    have hc : 0 < c := sub_pos.mpr hD
    have ht : a + b = T := by dsimp [b]; omega
    have hd : a * b - c = D := by dsimp [c]; ring
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![a, 1; c, b]
    refine ⟨A, ?_, ⟨2, ?_⟩, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [A, ha, hb, hc.le]
    · have hp : 0 < a + b := ht ▸ (by omega : 0 < T)
      have hd₀ := mul_nonneg ha ha
      have hd₁ := mul_nonneg hb hb
      have hcp := mul_pos hc hp
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [A, pow_two, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
    · have htr : A.trace = T := by simpa [A, Matrix.trace, Fin.sum_univ_two] using ht
      have hdet : A.det = D := by simpa [A, Matrix.det_fin_two] using hd
      rw [Matrix.charpoly_fin_two, htr, hdet]

private lemma cubic_example : Realizes 0 := by
  let A : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 0, 0, 1; 1, 1, 0]
  refine ⟨A, ?_, ⟨5, ?_⟩, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · change A.charpoly = (_ : ℤ[X])
    rw [pow_zero, mul_one, Matrix.charpoly, Matrix.det_fin_three]
    simp [A, Matrix.charmatrix, Matrix.scalar_apply]
    ring

private lemma family_trace {k : ℕ} {A : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ}
    (hc : A.charpoly = (X ^ 3 - X - 1) * (X - 1) ^ k) : A.trace = k := by
  have hdeg : (X ^ 3 - X - 1 : ℤ[X]).natDegree ≤ 3 :=
    (natDegree_sub_le _ _).trans (max_le
      ((natDegree_sub_le _ _).trans (by simp)) (by simp))
  have hc₃ : (X ^ 3 - X - 1 : ℤ[X]).coeff 3 = 1 := by
    norm_num [coeff_sub, coeff_X_pow, coeff_X, coeff_one]
  have h₁ := monic_of_natDegree_le_of_coeff_eq_one 3 hdeg hc₃
  have h₂ : (X - 1 : ℤ[X]).Monic := by simpa using monic_X_sub_C (1 : ℤ)
  have hn₁ : (X ^ 3 - X - 1 : ℤ[X]).nextCoeff = 0 := by
    have hdeg' := le_antisymm hdeg (le_natDegree_of_ne_zero (show _ ≠ 0 by rw [hc₃]; decide))
    norm_num [nextCoeff, hdeg', coeff_sub, coeff_X_pow, coeff_X, coeff_one]
  have hn₂ : (X - 1 : ℤ[X]).nextCoeff = -1 := by
    simpa using nextCoeff_X_sub_C (1 : ℤ)
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, hc, h₁.nextCoeff_mul (h₂.pow k),
    h₂.nextCoeff_pow, hn₁, hn₂]
  simp

/-- Cramer's rule gives an entrywise positive vector at the parameter `3/4`. -/
private lemma positive_subvector {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 ≤ B i j)
    (hchar : ∀ x : ℝ, 4 / 3 ≤ x → 0 < B.charpoly.eval x) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ ∀ i, (B *ᵥ v) i < (4 / 3) * v i := by
  let M (t : ℝ) : Matrix ι ι ℝ := 1 - t • B
  let w (t : ℝ) : ι → ℝ := (M t).cramer 1
  have hdet (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (3 / 4)) : 0 < (M t).det := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · simp [← h, M]
    have hr : 4 / 3 ≤ t⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ h).2
      linarith [ht.2]
    have hM : M t = t • (Matrix.scalar ι t⁻¹ - B) := by
      ext i j
      by_cases hij : i = j <;> simp [M, hij, mul_sub, mul_inv_cancel₀ h.ne']
    rw [hM, Matrix.det_smul, ← Matrix.eval_charpoly]
    exact mul_pos (pow_pos h _) (hchar _ hr)
  have heq (t : ℝ) (i : ι) :
      w t i - t * (B *ᵥ w t) i = (M t).det := by
    have h := congrFun (Matrix.mulVec_cramer (M t) (1 : ι → ℝ)) i
    simpa only [M, w, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one] using h
  have hw : Continuous w :=
    (continuous_const.sub (continuous_id.smul continuous_const)).matrix_cramer continuous_const
  let s : Finset ι := Finset.univ
  let hs : s.Nonempty := Finset.univ_nonempty
  let f (t : ℝ) := s.inf' hs (w t)
  have hf : Continuous f :=
    Continuous.finset_inf'_apply hs (fun i _ => (continuous_apply i).comp hw)
  have hf0 : f 0 = 1 := by
    simp [f, w, M, Matrix.cramer_eq_adjugate_mulVec]
  have hnz (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (3 / 4)) : f t ≠ 0 := by
    intro hz
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hs (w t)
    have hwi : w t i = 0 := hi.symm.trans hz
    have hwn (j : ι) : 0 ≤ w t j :=
      hz ▸ Finset.inf'_le (f := w t) (Finset.mem_univ j)
    have hb : 0 ≤ (B *ᵥ w t) i :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hB i j) (hwn j)
    have hx := heq t i
    rw [hwi, zero_sub] at hx
    linarith [mul_nonneg ht.1 hb, hdet t ht]
  have hfpos : 0 < f (3 / 4) := by
    by_contra! h
    have hmem : (0 : ℝ) ∈ Set.Icc (f (3 / 4)) (f 0) := ⟨h, by rw [hf0]; norm_num⟩
    obtain ⟨t, ht, hzero⟩ :=
      intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 3 / 4) hf.continuousOn hmem
    exact hnz t ht hzero
  refine ⟨w (3 / 4), fun i => hfpos.trans_le (Finset.inf'_le (f := w (3 / 4))
    (Finset.mem_univ i)), fun i => ?_⟩
  linarith [heq (3 / 4) i, hdet (3 / 4) (by norm_num : (3 / 4 : ℝ) ∈ Set.Icc 0 (3 / 4))]

private lemma family_eval_pos {k : ℕ} {A : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ}
    (hc : A.charpoly = (X ^ 3 - X - 1) * (X - 1) ^ k) (x : ℝ) (hx : 4 / 3 ≤ x) :
    0 < (A.map (Int.castRingHom ℝ)).charpoly.eval x := by
  rw [Matrix.charpoly_map, hc]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_one, eval_mul, eval_pow, eval_sub, eval_X, eval_one]
  have hx0 : 0 ≤ x := by linarith
  have hx2 : (4 / 3 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
  have hp : (4 / 3 : ℝ) * (7 / 9) ≤ x * (x ^ 2 - 1) :=
    mul_le_mul hx (by linarith) (by norm_num) hx0
  exact mul_pos (by nlinarith only [hp]) (pow_pos (by linarith) _)

open Quiver in
private lemma shortest_nodup {ι : Type*} [Quiver ι] {a b : ι} (p : Path a b)
    (hp : ∀ q : Path a b, p.length ≤ q.length) : p.vertices.Nodup := by
  induction p with
  | nil => simp
  | @cons c b p e ih =>
    rw [Path.vertices_cons, List.nodup_concat]
    constructor
    · intro hb
      obtain ⟨q, r, hr⟩ := p.exists_eq_comp_of_mem_vertices hb
      have h := hp q
      simp only [Path.length_cons] at h
      rw [hr, Path.length_comp] at h
      omega
    · apply ih
      intro q
      have h := hp (q.cons e)
      simpa using h

open Quiver in
private lemma short_path_to_complement {ι : Type*} [DecidableEq ι] [Quiver ι]
    (S : Finset ι) (a : ι) (h : ∃ b ∉ S, Nonempty (Path a b)) :
    ∃ b ∉ S, ∃ p : Path a b, p.length ≤ S.card := by
  classical
  have hex : ∃ m : ℕ, ∃ b ∉ S, ∃ p : Path a b, p.length = m := by
    obtain ⟨b, hb, ⟨p⟩⟩ := h
    exact ⟨p.length, b, hb, p, rfl⟩
  obtain ⟨b, hb, p, hp⟩ := Nat.find_spec hex
  have hshort {c : ι} (hc : c ∉ S) (q : Path a c) : p.length ≤ q.length :=
    hp.symm ▸ Nat.find_min' hex ⟨c, hc, q, rfl⟩
  refine ⟨b, hb, p, ?_⟩
  cases p with
  | nil => simp
  | @cons c b q e =>
    have hn := shortest_nodup (q.cons e) (hshort hb)
    have hq := (List.nodup_concat _ _).1 hn |>.2
    have hsub : q.vertices.toFinset ⊆ S := by
      intro u hu
      by_contra hnu
      obtain ⟨q₁, q₂, he⟩ := q.exists_eq_comp_of_mem_vertices (List.mem_toFinset.mp hu)
      have hh := hshort hnu q₁
      rw [Path.length_cons, he, Path.length_comp] at hh
      omega
    have hcard := Finset.card_le_card hsub
    simpa [List.toFinset_card_of_nodup hq] using hcard

/-- A positive diagonal entry forces a coordinate drop that a path through at most
three zero-diagonal vertices cannot recover. -/
private lemma family_exclusion {k : ℕ} (h : Realizes k) : k = 0 := by
  by_contra hk
  obtain ⟨A, hA, hp, hc⟩ := h
  let B : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ := A.map (Int.castRingHom ℝ)
  have hB (i j) : 0 ≤ B i j := by
    change 0 ≤ (A i j : ℝ)
    exact_mod_cast hA i j
  obtain ⟨v, hv, hAv⟩ := positive_subvector B hB (family_eval_pos hc)
  have hterms (i j) : 0 ≤ B i j * v j := mul_nonneg (hB i j) (hv j).le
  have hdiag_le (i) : A i i ≤ 1 := by
    by_contra! hi
    have htwo : (2 : ℝ) ≤ B i i := by
      change 2 ≤ (A i i : ℝ)
      exact_mod_cast (show (2 : ℤ) ≤ A i i by omega)
    have hsum : B i i * v i ≤ (B *ᵥ v) i :=
      Finset.single_le_sum (f := fun j => B i j * v j) (fun j _ => hterms i j)
        (Finset.mem_univ i)
    linarith only [mul_le_mul_of_nonneg_right htwo (hv i).le, hsum, hAv i, hv i]
  have hdiag (i) : A i i = if 0 < A i i then 1 else 0 := by
    have hl := hA i i
    have hu := hdiag_le i
    split_ifs <;> omega
  have hedge (i j) (hij : i ≠ j) (haij : 0 < A i j) :
      B i i * v i + v j < (4 / 3) * v i := by
    have hone : (1 : ℝ) ≤ B i j := by
      change 1 ≤ (A i j : ℝ)
      exact_mod_cast (show (1 : ℤ) ≤ A i j by omega)
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun l => B i l * v l) (Finset.subset_univ ({i, j} : Finset _))
      (fun l _ _ => hterms i l)
    rw [Finset.sum_pair hij] at hsum
    change B i i * v i + B i j * v j ≤ (B *ᵥ v) i at hsum
    linarith only [mul_le_mul_of_nonneg_right hone (hv j).le, hsum, hAv i]
  have hedge' (i j) (haij : 0 < A i j) : v j ≤ (4 / 3) * v i := by
    rcases eq_or_ne i j with rfl | hij
    · linarith only [hv i]
    · linarith only [hedge i j hij haij, hterms i i]
  let L : Finset (Fin (k + 3)) := Finset.univ.filter (fun i => 0 < A i i)
  let Z : Finset (Fin (k + 3)) := Finset.univ.filter (fun i => ¬0 < A i i)
  have hL : L.card = k := by
    have hcard : (L.card : ℤ) = A.trace := by
      calc
        (L.card : ℤ) = ∑ i ∈ L, (1 : ℤ) := by simp
        _ = A.trace := by
          simp only [Matrix.trace, Matrix.diag_apply, L, Finset.sum_filter]
          exact Finset.sum_congr rfl fun i _ => (hdiag i).symm
    rw [family_trace hc] at hcard
    exact_mod_cast hcard
  have hZ : Z.card = 3 := by
    have hcard := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (k + 3)))) (p := fun i => 0 < A i i)
    change L.card + Z.card = _ at hcard
    rw [hL, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hL_ne : L.Nonempty := Finset.card_pos.mp (hL.symm ▸ Nat.pos_of_ne_zero hk)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image L v hL_ne
  have hii : B i i = 1 := by
    have hi' : 0 < A i i := (Finset.mem_filter.mp hi).2
    change (A i i : ℝ) = 1
    exact_mod_cast ((hdiag i).trans (if_pos hi'))
  obtain ⟨j, hij, haij⟩ := offdiag_successor hA hp i
  have hdrop : v j < (1 / 3) * v i := by
    have h := hedge i j hij haij
    rw [hii, one_mul] at h
    linarith only [h]
  let : Quiver (Fin (k + 3)) := Matrix.toQuiver A
  obtain ⟨m, hm⟩ := hp
  obtain ⟨p⟩ := (Matrix.pow_apply_pos_iff_nonempty_path hA m j i).mp (hm j i)
  have hZi : i ∉ Z := by
    simp [Z, (Finset.mem_filter.mp hi).2]
  obtain ⟨l, hl, q, hq⟩ := short_path_to_complement Z j ⟨i, hZi, ⟨p.1⟩⟩
  have hpath {a b : Fin (k + 3)} (p : Quiver.Path a b) :
      v b ≤ (4 / 3) ^ p.length * v a := by
    induction p with
    | nil => simp
    | @cons c b p e ih =>
      calc
        v b ≤ (4 / 3) * v c := hedge' c b e.down
        _ ≤ (4 / 3) * ((4 / 3) ^ p.length * v a) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (4 / 3) ^ (p.cons e).length * v a := by rw [Quiver.Path.length_cons, pow_succ]; ring
  have hreach : v l ≤ (4 / 3) ^ 3 * v j :=
    (hpath q).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (hq.trans_eq hZ)) (hv j).le)
  have hl' : l ∈ L := by simpa [L, Z] using hl
  have hvi := hmin l hl'
  norm_num at hreach
  linarith only [hreach, hvi, hdrop, hv i]

private theorem example_family : ExampleClassification := by
  intro k
  constructor
  · exact family_exclusion
  · rintro rfl
    exact cubic_example

end OMA.Mo196691

theorem OMA.solution : type_of% @OMA.S_mo_196691.main :=
  ⟨OMA.Mo196691.example_family, OMA.Mo196691.quadratic⟩
