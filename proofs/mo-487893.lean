import OMAStatements.S_mo_487893
open OMA.S_mo_487893
open Finset MvPolynomial
namespace OMA.Mo487893

noncomputable def H {n : ℕ} (R : Type) [CommRing R] (s : Finset (Fin n)) (k : ℕ) :
    MvPolynomial (Fin n) R :=
  ∑ m : Sym (Fin n) k, if ∀ i ∈ m, i ∈ s then (Multiset.map X m.val).prod else 0

lemma H_zero {n : ℕ} (R : Type) [CommRing R] (s : Finset (Fin n)) : H R s 0 = 1 := by
  classical
  unfold H
  rw [Fintype.sum_unique]
  let m : Sym (Fin n) 0 := ⟨0, rfl⟩
  rw [show (default : Sym (Fin n) 0) = m from Subsingleton.elim _ _]
  have h : ∀ i ∈ m, i ∈ s := by
    intro i hi
    have hh : i ∈ (0 : Multiset (Fin n)) := Sym.mem_coe.mpr hi
    simp at hh
  rw [if_pos h]
  change (Multiset.map X (0 : Multiset (Fin n))).prod = 1
  simp

lemma H_empty_succ {n : ℕ} (R : Type) [CommRing R] (k : ℕ) :
    H R (∅ : Finset (Fin n)) (k + 1) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro m _
  apply if_neg
  intro h
  have e : m.val = 0 := Multiset.eq_zero_of_forall_notMem (fun i hi => by
    simpa using h i (Sym.mem_coe.mp hi))
  have hc : Multiset.card m.val = k + 1 := m.property
  rw [e] at hc
  simp at hc

lemma H_insert {n : ℕ} (R : Type) [CommRing R] (s : Finset (Fin n)) (a : Fin n)
    (ha : a ∉ s) (k : ℕ) :
    H R (insert a s) (k + 1) = H R s (k + 1) + X a * H R (insert a s) k := by
  classical
  unfold H
  rw [Finset.mul_sum]
  let f (m : Sym (Fin n) (k + 1)) : MvPolynomial (Fin n) R :=
    if ∀ i ∈ m, i ∈ insert a s then (Multiset.map X m.val).prod else 0
  change ∑ m, f m = _ 
  rw [← Finset.sum_filter_add_sum_filter_not (p := fun m => a ∉ m) (f := f)]
  congr 1
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : a ∈ m
    · have h : ¬ ∀ i ∈ m, i ∈ s := fun hs => ha (hs a hm)
      simp [hm, h]
    · have e : (∀ i ∈ m, i ∈ insert a s) ↔ ∀ i ∈ m, i ∈ s := by
        constructor
        · intro h i hi
          exact (Finset.mem_insert.mp (h i hi)).resolve_left (fun e => hm (e ▸ hi))
        · intro h i hi
          exact Finset.mem_insert_of_mem (h i hi)
      simp only [if_pos hm, f, e]
  · symm
    apply Finset.sum_bij (fun m _ => Sym.cons a m)
    · intro m _
      simp [Sym.mem_cons]
    · intro m _ m' _ h
      apply Subtype.ext
      simpa [Sym.coe_cons] using congrArg (fun z : Sym (Fin n) (k + 1) => z.val) h
    · intro m hm
      have h : a ∈ m := by simpa using (Finset.mem_filter.mp hm).2
      exact ⟨m.erase a h, Finset.mem_univ _, Sym.cons_erase h⟩
    · intro m _
      simp [f, mul_ite, Sym.coe_cons]


noncomputable def G {n : ℕ} (R : Type) [CommRing R] (s : Finset (Fin n)) :
    PowerSeries (MvPolynomial (Fin n) R) := PowerSeries.mk (H R s)

noncomputable def L {n : ℕ} (R : Type) [CommRing R] (a : Fin n) :
    PowerSeries (MvPolynomial (Fin n) R) :=
  1 - PowerSeries.C (X a) * PowerSeries.X

lemma coeff_L_mul {n : ℕ} (R : Type) [CommRing R] (a : Fin n)
    (F : PowerSeries (MvPolynomial (Fin n) R)) :
    (PowerSeries.coeff 0 (L R a * F) = PowerSeries.coeff 0 F) ∧
    ∀ k, PowerSeries.coeff (k + 1) (L R a * F) =
      PowerSeries.coeff (k + 1) F - X a * PowerSeries.coeff k F := by
  have he : L R a * F = F - (PowerSeries.C (X a) * F) * PowerSeries.X := by
    unfold L
    rw [sub_mul, one_mul, mul_right_comm]
  rw [he]
  constructor
  · simp
  · intro k
    simp [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul]

lemma G_insert {n : ℕ} (R : Type) [CommRing R] (s : Finset (Fin n)) (a : Fin n)
    (ha : a ∉ s) : L R a * G R (insert a s) = G R s := by
  apply PowerSeries.ext
  intro k
  cases k with
  | zero => rw [(coeff_L_mul R a _).1]; simp [G, H_zero]
  | succ k =>
    rw [(coeff_L_mul R a _).2]
    simp [G, H_insert R s a ha]

lemma G_prod {n : ℕ} (R : Type) [CommRing R] (s t : Finset (Fin n))
    (hst : Disjoint s t) :
    (∏ a ∈ s, L R a) * G R (s ∪ t) = G R t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.disjoint_insert_left] at hst
    have h : a ∉ s ∪ t := by simp [ha, hst.1]
    rw [Finset.prod_insert ha, Finset.insert_union, mul_right_comm, G_insert R _ _ h, mul_comm]
    exact ih hst.2

lemma prod_coeff_zero {n : ℕ} (R : Type) [CommRing R] (s : Finset (Fin n))
    (k : ℕ) (hk : s.card < k) :
    PowerSeries.coeff k (∏ a ∈ s, L R a) = 0 := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp [PowerSeries.coeff_one, show k ≠ 0 by simp at hk; omega]
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hk
    cases k with
    | zero => omega
    | succ k =>
      rw [Finset.prod_insert ha, (coeff_L_mul R a _).2,
        ih (k + 1) (by omega), ih k (by omega), mul_zero, sub_zero]

lemma G_single {n : ℕ} (R : Type) [CommRing R] (a : Fin n) (k : ℕ) :
    PowerSeries.coeff k (G R {a}) = X a ^ k := by
  induction k with
  | zero => simp [G, H_zero]
  | succ k ih =>
    rw [G, PowerSeries.coeff_mk, show ({a} : Finset (Fin n)) = insert a ∅ by simp,
      H_insert R ∅ a (by simp), H_empty_succ, zero_add, pow_succ']
    simpa [G] using congrArg (fun z => X a * z) ih

lemma H_univ_int {n : ℕ} (R : Type) [CommRing R] (t j : ℕ) :
    hsymmInt R n ((t : ℤ) - j) =
      if j ≤ t then PowerSeries.coeff (t - j) (G R Finset.univ) else 0 := by
  split_ifs with h
  · rw [hsymmInt, if_neg (by omega), show ((t : ℤ) - j).toNat = t - j by omega]
    simp [G, H, MvPolynomial.hsymm]
  · exact if_pos (by omega)

lemma convolve {n : ℕ} (R : Type) [CommRing R] (a : Fin n) (t : ℕ) :
    (∑ j : Fin n, hsymmInt R n ((t : ℤ) - (j : ℕ)) *
      PowerSeries.coeff j.val (∏ b ∈ Finset.univ.erase a, L R b)) = X a ^ t := by
  classical
  let P := ∏ b ∈ Finset.univ.erase a, L R b
  have hp : P * G R Finset.univ = G R {a} := by
    have hu : (Finset.univ.erase a : Finset (Fin n)) ∪ {a} = Finset.univ := by
      ext b
      by_cases h : b = a <;> simp [h]
    have hd : Disjoint (Finset.univ.erase a) {a} := by simp
    simpa only [hu] using G_prod R (Finset.univ.erase a) {a} hd
  rw [← G_single R a, ← hp, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i P *
      PowerSeries.coeff j (G R Finset.univ)) t]
  simp_rw [H_univ_int]
  let f (j : ℕ) := (if j ≤ t then PowerSeries.coeff (t-j) (G R Finset.univ) else 0) *
    PowerSeries.coeff j P
  change (∑ j : Fin n, f j.val) = _
  rw [Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ j ∈ Finset.range (min n (t+1)), f j := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.min_le_left ..))
      intro j hj hnot
      simp only [Finset.mem_range] at hj hnot
      have hh : ¬ j ≤ t := by omega
      simp [f, hh]
    _ = ∑ j ∈ Finset.range (t+1), f j := by
      apply Finset.sum_subset (Finset.range_mono (Nat.min_le_right ..))
      intro j hj hnot
      simp only [Finset.mem_range] at hj hnot
      have hh : (Finset.univ.erase a).card < j := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
        have := a.isLt
        omega
      simp [f, P, prod_coeff_zero R _ _ hh]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ t := by simpa [Nat.lt_succ_iff] using hj
      simp [f, P, hj', mul_comm]


lemma delta_eq_rev {n : ℕ} (i : Fin n) : delta n i = (i.rev : ℕ) := by
  simp only [delta, Fin.val_rev]
  omega

lemma det_zero_comp (R : Type) [CommRing R] (n : ℕ) :
    jacobiTrudi R (fun _ : Fin n => 0) = 1 := by
  let A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) :=
    fun i j => hsymmInt R n (((0 : ℕ) : ℤ) - (i : ℤ) + (j : ℤ))
  have hA : A.IsUpperTriangular := by
    intro i j h
    have hh : j.val < i.val := h
    exact if_pos (by omega)
  change A.det = 1
  rw [Matrix.det_of_isUpperTriangular hA]
  apply Finset.prod_eq_one
  intro i _
  simp [A, hsymmInt]

lemma bialt (R : Type) [CommRing R] (n : ℕ) (α : Fin n → ℕ) :
    jacobiTrudi R α * alternant R (delta n) =
      alternant R (fun i => α i + delta n i) := by
  let B : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) :=
    fun j a => PowerSeries.coeff j.val (∏ b ∈ Finset.univ.erase a, L R b)
  have he (β : Fin n → ℕ) :
      jacobiTrudi R β * B.det = alternant R (fun i => β i + delta n i) := by
    let A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) :=
      fun i j => hsymmInt R n ((β i : ℤ) - (i : ℤ) + (j : ℤ))
    let A' := Matrix.reindex Fin.revPerm Fin.revPerm A
    let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) :=
      fun i j => X i ^ (β (Fin.rev j) + delta n (Fin.rev j))
    have hab : A' * B = M.transpose := by
      apply Matrix.ext
      intro i a
      rw [Matrix.mul_apply, Matrix.transpose_apply]
      convert convolve R a (β i.rev + delta n i.rev) using 1
      apply Finset.sum_congr rfl
      intro j _
      change hsymmInt R n ((β i.rev : ℤ) - (i.rev : ℤ) + (j.rev : ℤ)) * B j a =
        hsymmInt R n (((β i.rev + delta n i.rev : ℕ) : ℤ) - j.val) * B j a
      congr 2
      simp only [delta_eq_rev, Fin.rev_rev, Nat.cast_add, Fin.val_rev]
      have hi := i.isLt
      have hj := j.isLt
      omega
    have hx := congrArg Matrix.det hab
    rw [Matrix.det_mul, Matrix.det_transpose] at hx
    change ((Matrix.reindex Fin.revPerm Fin.revPerm) A).det * B.det = M.det at hx
    rw [Matrix.det_reindex_self] at hx
    exact hx
  have hb : B.det = alternant R (delta n) := by
    simpa [det_zero_comp] using he (fun _ => 0)
  rw [← hb]
  exact he α

lemma comp_mem {n : ℕ} (lam α : Fin n → ℕ) (e : Equiv.Perm (Fin n)) :
    α ∈ rearrangements lam → α ∘ e ∈ rearrangements lam := by
  intro h
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h
  exact Finset.mem_image.mpr ⟨e.trans p, Finset.mem_univ _, rfl⟩

lemma rearr_sum {n : ℕ} {S : Type} [AddCommMonoid S] (lam : Fin n → ℕ)
    (e : Equiv.Perm (Fin n)) (f : (Fin n → ℕ) → S) :
    (∑ α ∈ rearrangements lam, f (α ∘ e)) = ∑ α ∈ rearrangements lam, f α := by
  apply Finset.sum_bij (fun α _ => α ∘ e)
  · intro α h
    exact comp_mem lam α e h
  · intro α _ β _ h
    funext j
    simpa using congrFun h (e.symm j)
  · intro β h
    refine ⟨β ∘ e.symm, comp_mem lam β e.symm h, ?_⟩
    funext j
    simp [Function.comp_def]
  · intros
    rfl

lemma sum_alt (R : Type) [CommRing R] (n : ℕ) (lam : Fin n → ℕ) :
    monomialSymm R lam * alternant R (delta n) =
      ∑ α ∈ rearrangements lam, alternant R (fun i => α i + delta n i) := by
  let A (γ : Fin n → ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) :=
    fun i j => (X j : MvPolynomial (Fin n) R) ^ γ (Fin.rev i)
  have ha (γ : Fin n → ℕ) : alternant R γ = (A γ).det := by
    rw [← Matrix.det_transpose]
    rfl
  simp only [ha, Matrix.det_apply', Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  let e : Equiv.Perm (Fin n) := p.trans Fin.revPerm
  let d : MvPolynomial (Fin n) R := ∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ delta n (e i)
  let f (α : Fin n → ℕ) : MvPolynomial (Fin n) R :=
    ∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ α i
  have hh (α : Fin n → ℕ) :
      (∏ i : Fin n, A (fun j => α j + delta n j) (p i) i) = f (α ∘ e) * d := by
    simp only [A, f, d, ← Finset.prod_mul_distrib, ← pow_add]
    rfl
  simp only [hh, ← Finset.sum_mul, ← Finset.mul_sum, rearr_sum lam e f]
  change monomialSymm R lam * (_ * d) = _ * (monomialSymm R lam * d)
  ring

lemma alt_ne_zero (n : ℕ) : alternant ℤ (delta n) ≠ 0 := by
  have h : (fun i j : Fin n => (X i : MvPolynomial (Fin n) ℤ) ^ delta n (Fin.rev j)) =
      Matrix.vandermonde (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ)) := by
    ext i j
    simp [Matrix.vandermonde, delta_eq_rev]
  rw [alternant, h, Matrix.det_vandermonde]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  apply sub_ne_zero.mpr
  exact fun e => (ne_of_gt (Finset.mem_Ioi.mp hj)) (MvPolynomial.X_injective e)

lemma expansion (R : Type) [CommRing R] (n : ℕ) (lam : Fin n → ℕ) :
    monomialSymm R lam = ∑ α ∈ rearrangements lam, jacobiTrudi R α := by
  have h : monomialSymm ℤ lam = ∑ α ∈ rearrangements lam, jacobiTrudi ℤ α := by
    apply mul_right_cancel₀ (alt_ne_zero n)
    rw [sum_alt, Finset.sum_mul]
    simp only [bialt]
  let f : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) R :=
    MvPolynomial.map (Int.castRingHom R)
  have hm (k : ℤ) : f (hsymmInt ℤ n k) = hsymmInt R n k := by
    by_cases hk : k < 0 <;> simp [f, hsymmInt, hk, MvPolynomial.map_hsymm]
  have hj (α : Fin n → ℕ) : f (jacobiTrudi ℤ α) = jacobiTrudi R α := by
    unfold jacobiTrudi
    rw [f.map_det (fun i j : Fin n => hsymmInt ℤ n ((α i : ℤ) - (i : ℤ) + (j : ℤ)))]
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    exact hm _
  have hh := congrArg f h
  simp only [map_sum, hj] at hh
  rw [← hh]
  simp [monomialSymm, f]



lemma vec_two {A : Type} (a b c : A) : (![a, b, c] : Fin 3 → A) 2 = c := rfl

lemma det_three_fn {S : Type} [CommRing S] (f : Fin 3 → Fin 3 → S) :
    Matrix.det f =
      f 0 0 * f 1 1 * f 2 2 - f 0 0 * f 1 2 * f 2 1 - f 0 1 * f 1 0 * f 2 2 +
        f 0 1 * f 1 2 * f 2 0 + f 0 2 * f 1 0 * f 2 1 - f 0 2 * f 1 1 * f 2 0 :=
  Matrix.det_fin_three f

lemma three_rearr :
    rearrangements (![2, 1, 0] : Fin 3 → ℕ) =
    {![2, 1, 0], ![1, 2, 0], ![2, 0, 1], ![0, 1, 2], ![1, 0, 2], ![0, 2, 1]} := by
  decide

lemma special (R : Type) [CommRing R] :
    jacobiTrudi R (![1, 2, 0]) = 0 ∧
    jacobiTrudi R (![2, 0, 1]) = 0 ∧
    jacobiTrudi R (![0, 1, 2]) = 0 ∧
    jacobiTrudi R (![1, 0, 2]) = -jacobiTrudi R (![1, 1, 1]) ∧
    jacobiTrudi R (![0, 2, 1]) = -jacobiTrudi R (![1, 1, 1]) ∧
    monomialSymm R (![2, 1, 0]) =
      jacobiTrudi R (![2, 1, 0]) - 2 * jacobiTrudi R (![1, 1, 1]) := by
  have h1 : jacobiTrudi R (![1, 2, 0]) = 0 := by
    norm_num [jacobiTrudi, det_three_fn, hsymmInt, Matrix.cons_val_succ, vec_two]
    ring
  have h2 : jacobiTrudi R (![2, 0, 1]) = 0 := by
    norm_num [jacobiTrudi, det_three_fn, hsymmInt, Matrix.cons_val_succ, vec_two]
  have h3 : jacobiTrudi R (![0, 1, 2]) = 0 := by
    norm_num [jacobiTrudi, det_three_fn, hsymmInt, Matrix.cons_val_succ, vec_two]
    ring
  have h4 : jacobiTrudi R (![1, 0, 2]) = -jacobiTrudi R (![1, 1, 1]) := by
    norm_num [jacobiTrudi, det_three_fn, hsymmInt, Matrix.cons_val_succ, vec_two]
    ring
  have h5 : jacobiTrudi R (![0, 2, 1]) = -jacobiTrudi R (![1, 1, 1]) := by
    norm_num [jacobiTrudi, det_three_fn, hsymmInt, Matrix.cons_val_succ, vec_two]
    ring
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  rw [expansion R 3, three_rearr]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, h1, h2, h3, h4, h5]
  ring

end OMA.Mo487893

theorem OMA.solution : type_of% @OMA.S_mo_487893.main := by
  exact ⟨OMA.Mo487893.bialt, OMA.Mo487893.expansion, OMA.Mo487893.special⟩
