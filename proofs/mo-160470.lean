import OMAStatements.S_mo_160470

namespace OMA.Mo160470

open OMA.S_mo_160470 Matrix
open scoped Matrix

noncomputable section

variable {k K : Type*} [Field k] [Field K]

private lemma vanishing_mem {n : ℕ} (ι : k →+* K) (S : Set (GLn n K))
    (p : MvPolynomial (MatrixCoordinates n) k) :
    p ∈ vanishingIdeal ι S ↔ ∀ x : S, MvPolynomial.eval₂ ι (matrixCoordinates x.val) p = 0 := by
  simp [vanishingIdeal, RingHom.mem_ker]

private lemma defined_over {n : ℕ} {ι : k →+* K} (hι : Function.Surjective ι)
    (S : Set (GLn n K)) : IsDefinedOver ι S := by
  have he (p : MvPolynomial (MatrixCoordinates n) k) :
      MvPolynomial.map ι p ∈ vanishingIdeal (RingHom.id K) S ↔
        p ∈ vanishingIdeal ι S := by
    rw [vanishing_mem, vanishing_mem]
    simp [MvPolynomial.eval₂_map]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    exact fun p hp => (he p).2 hp
  · intro p hp
    obtain ⟨q, rfl⟩ := MvPolynomial.map_surjective (σ := MatrixCoordinates n) ι hι p
    exact Ideal.mem_map_of_mem _ ((he q).1 hp)

private lemma regular_of_coordinates {A B σ τ : Type*} (a : A → σ → K)
    (b : B → τ → K) (f : A → B) (q : τ → MvPolynomial σ K)
    (hq : ∀ x i, MvPolynomial.eval (a x) (q i) = b (f x) i) :
    IsRegular (RingHom.id K) a b f := by
  intro p
  let Q := MvPolynomial.eval₂Hom MvPolynomial.C q
  refine ⟨Q p, fun x => ?_⟩
  have he : (MvPolynomial.eval (a x)).comp Q = MvPolynomial.eval (b (f x)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [Q]
    · intro i
      simpa [Q] using hq x i
  exact DFunLike.congr_fun he p

private lemma regular_over {A B σ τ : Type*} {ι : k →+* K} (hι : Function.Surjective ι)
    {a : A → σ → K} {b : B → τ → K} {f : A → B}
    (h : IsRegular (RingHom.id K) a b f) : IsRegular ι a b f := by
  intro p
  obtain ⟨q, hq⟩ := h (MvPolynomial.map ι p)
  obtain ⟨r, rfl⟩ := MvPolynomial.map_surjective (σ := σ) ι hι q
  exact ⟨r, fun x => by simpa [MvPolynomial.eval₂_map] using hq x⟩

private abbrev E : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
private abbrev L (i : Fin 2) : Fin 4 := E (.inl i)
private abbrev R (i : Fin 2) : Fin 4 := E (.inr i)

private def bd {F : Type*} [Zero F] (A B : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 4) (Fin 4) F :=
  Matrix.reindex E E (Matrix.fromBlocks A 0 0 B)

private def od {F : Type*} [Zero F] (A B : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 4) (Fin 4) F :=
  Matrix.reindex E E (Matrix.fromBlocks 0 A B 0)

private lemma bd_ll {F : Type*} [Zero F] (A B : Matrix (Fin 2) (Fin 2) F) (i j) :
    bd A B (L i) (L j) = A i j := by simp [bd, Matrix.reindex_apply]

private lemma bd_rr {F : Type*} [Zero F] (A B : Matrix (Fin 2) (Fin 2) F) (i j) :
    bd A B (R i) (R j) = B i j := by simp [bd, Matrix.reindex_apply]

private lemma bd_lr {F : Type*} [Zero F] (A B : Matrix (Fin 2) (Fin 2) F) (i j) :
    bd A B (L i) (R j) = 0 := by simp [bd, Matrix.reindex_apply]

private lemma bd_rl {F : Type*} [Zero F] (A B : Matrix (Fin 2) (Fin 2) F) (i j) :
    bd A B (R i) (L j) = 0 := by simp [bd, Matrix.reindex_apply]

private lemma bd_inj {F : Type*} [Zero F] {A B C D : Matrix (Fin 2) (Fin 2) F}
    (h : bd A B = bd C D) : A = C ∧ B = D := by
  constructor
  · ext i j
    simpa only [bd_ll] using congrArg (fun M => M (L i) (L j)) h
  · ext i j
    simpa only [bd_rr] using congrArg (fun M => M (R i) (R j)) h

private lemma bd_one {F : Type*} [Semiring F] : bd (1 : Matrix (Fin 2) (Fin 2) F) 1 = 1 := by
  simp [bd, Matrix.fromBlocks_one]

private lemma bd_mul {F : Type*} [Semiring F] (A B C D : Matrix (Fin 2) (Fin 2) F) :
    bd A B * bd C D = bd (A * C) (B * D) := by
  dsimp [bd]
  rw [Matrix.submatrix_mul_equiv]
  simp [Matrix.fromBlocks_multiply]

private lemma bd_sub {F : Type*} [Ring F] (A B C D : Matrix (Fin 2) (Fin 2) F) :
    bd A B - bd C D = bd (A - C) (B - D) := by
  ext i j
  obtain ⟨i, rfl⟩ := E.surjective i
  obtain ⟨j, rfl⟩ := E.surjective j
  cases i <;> cases j <;> simp [Matrix.sub_apply, bd_ll, bd_rr, bd_lr, bd_rl]

private lemma bd_pow {F : Type*} [Semiring F] (A B : Matrix (Fin 2) (Fin 2) F) (m : ℕ) :
    bd A B ^ m = bd (A ^ m) (B ^ m) := by
  induction m with
  | zero => simp [bd_one]
  | succ m ih => simp only [pow_succ, ih, bd_mul]

private lemma bd_det {F : Type*} [CommRing F] (A B : Matrix (Fin 2) (Fin 2) F) :
    (bd A B).det = A.det * B.det := by
  simp [bd, Matrix.det_fromBlocks_zero₂₁]

private lemma od_bd {F : Type*} [Semiring F] (A B C D : Matrix (Fin 2) (Fin 2) F) :
    od A B * bd C D = od (A * D) (B * C) := by
  dsimp [od, bd]
  rw [Matrix.submatrix_mul_equiv]
  simp [Matrix.fromBlocks_multiply]

private lemma od_od {F : Type*} [Semiring F] (A B C D : Matrix (Fin 2) (Fin 2) F) :
    od A B * od C D = bd (A * D) (B * C) := by
  dsimp [od, bd]
  rw [Matrix.submatrix_mul_equiv]
  simp [Matrix.fromBlocks_multiply]

private def blockHom (K : Type*) [Field K] : GLn 2 K × GLn 2 K →* GLn 4 K where
  toFun p :=
    ⟨bd p.1.val p.2.val, bd p.1.inv p.2.inv,
      by rw [bd_mul, p.1.val_inv, p.2.val_inv, bd_one],
      by rw [bd_mul, p.1.inv_val, p.2.inv_val, bd_one]⟩
  map_one' := Units.ext bd_one
  map_mul' p q := Units.ext (bd_mul _ _ _ _).symm

private def G (K : Type*) [Field K] : Subgroup (GLn 4 K) := (blockHom K).range

private def blockEquiv (K : Type*) [Field K] : (GLn 2 K × GLn 2 K) ≃* G K :=
  MonoidHom.ofInjective (f := blockHom K) fun p q h => by
    obtain ⟨h₁, h₂⟩ := bd_inj (congrArg Units.val h)
    exact Prod.ext (Units.ext h₁) (Units.ext h₂)

private lemma blockEquiv_val (a b : GLn 2 K) :
    (blockEquiv K (a,b)).val.val = bd a.val b.val := rfl

private def mkGL (A : Matrix (Fin 2) (Fin 2) K) (h : A.det ≠ 0) : GLn 2 K :=
  Matrix.GeneralLinearGroup.mk'' A (IsUnit.mk0 _ h)

private lemma block_mem (x : GLn 4 K)
    (h₁ : ∀ i j, x.val (L i) (R j) = 0) (h₂ : ∀ i j, x.val (R i) (L j) = 0) :
    x ∈ G K := by
  let A : Matrix (Fin 2) (Fin 2) K := fun i j => x.val (L i) (L j)
  let B : Matrix (Fin 2) (Fin 2) K := fun i j => x.val (R i) (R j)
  have he : bd A B = x.val := by
    ext i j
    obtain ⟨i, rfl⟩ := E.surjective i
    obtain ⟨j, rfl⟩ := E.surjective j
    cases i <;> cases j <;> simp [bd, Matrix.reindex_apply, Matrix.fromBlocks, A, B, h₁, h₂]
  have hd : A.det * B.det ≠ 0 := by
    rw [← bd_det, he]
    exact x.det.ne_zero
  exact ⟨(mkGL A (left_ne_zero_of_mul hd), mkGL B (right_ne_zero_of_mul hd)), Units.ext he⟩

private lemma G_closed : IsZariskiClosed (G K : Set (GLn 4 K)) := by
  intro x hx
  apply block_mem
  · intro i j
    simpa [matrixCoordinates] using hx (MvPolynomial.X (some (L i, R j))) (by
      rw [vanishing_mem]
      rintro ⟨y, ⟨p, rfl⟩⟩
      simp [matrixCoordinates, blockHom, bd_lr])
  · intro i j
    simpa [matrixCoordinates] using hx (MvPolynomial.X (some (R i, L j))) (by
      rw [vanishing_mem]
      rintro ⟨y, ⟨p, rfl⟩⟩
      simp [matrixCoordinates, blockHom, bd_rl])

private abbrev Vars := (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)
private abbrev P (K : Type*) [Field K] := MvPolynomial Vars K

private def genA (K : Type*) [Field K] : Matrix (Fin 2) (Fin 2) (P K) :=
  fun i j => MvPolynomial.X (.inl (i,j))

private def genB (K : Type*) [Field K] : Matrix (Fin 2) (Fin 2) (P K) :=
  fun i j => MvPolynomial.X (.inr (i,j))

private def δ (K : Type*) [Field K] : P K := (genA K).det * (genB K).det

private def values (A B : Matrix (Fin 2) (Fin 2) K) : Vars → K
  | .inl (i,j) => A i j
  | .inr (i,j) => B i j

private lemma eval_δ (A B : Matrix (Fin 2) (Fin 2) K) :
    MvPolynomial.eval (values A B) (δ K) = A.det * B.det := by
  simp [δ, genA, genB, Matrix.det_fin_two, values]

private lemma δ_ne_zero : δ K ≠ 0 := by
  intro h
  have he := eval_δ (1 : Matrix (Fin 2) (Fin 2) K) 1
  simp [h] at he

private def φ (K : Type*) [Field K] :
    MvPolynomial (MatrixCoordinates 4) K →+* Localization.Away (δ K) :=
  MvPolynomial.eval₂Hom ((algebraMap (P K) _).comp MvPolynomial.C) fun c =>
    match c with
    | none => IsLocalization.Away.invSelf (δ K)
    | some (i,j) => algebraMap (P K) _ (bd (genA K) (genB K) i j)

private def evalBlock (a b : GLn 2 K) : Localization.Away (δ K) →+* K :=
  IsLocalization.Away.lift (δ K)
    (g := MvPolynomial.eval (values a.val b.val)) (by
      rw [eval_δ]
      exact a.det.isUnit.mul b.det.isUnit)

private lemma evalBlock_comp (a b : GLn 2 K) :
    (evalBlock a b).comp (φ K) =
      MvPolynomial.eval (matrixCoordinates (blockHom K (a,b))) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [φ, evalBlock, IsLocalization.Away.lift_eq]
  · intro c
    cases c with
    | none =>
      simp only [RingHom.comp_apply, φ, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X,
        matrixCoordinates]
      let d := (blockHom K (a,b)).det
      change evalBlock a b (IsLocalization.Away.invSelf (δ K)) = (d⁻¹).val
      have hd : evalBlock a b (algebraMap (P K) _ (δ K)) = d.val := by
        rw [evalBlock, IsLocalization.Away.lift_eq, eval_δ]
        exact (bd_det _ _).symm
      apply mul_right_cancel₀ d.ne_zero
      rw [← hd, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one, hd]
      exact (Units.inv_mul d).symm ▸ rfl
    | some ij =>
      obtain ⟨i,j⟩ := ij
      obtain ⟨i,rfl⟩ := E.surjective i
      obtain ⟨j,rfl⟩ := E.surjective j
      cases i <;> cases j <;>
        simp [φ, evalBlock, IsLocalization.Away.lift_eq, matrixCoordinates, blockHom,
          bd, Matrix.reindex_apply, genA, genB, values]

private lemma G_prime [Infinite K] :
    (vanishingIdeal (RingHom.id K) (G K : Set (GLn 4 K))).IsPrime := by
  let : IsDomain (Localization.Away (δ K)) := Localization.Away.isDomain δ_ne_zero
  have he : vanishingIdeal (RingHom.id K) (G K : Set (GLn 4 K)) = RingHom.ker (φ K) := by
    ext p
    rw [vanishing_mem, RingHom.mem_ker]
    constructor
    · intro hp
      obtain ⟨m, q, hq⟩ := IsLocalization.Away.surj (δ K) (φ K p)
      have hz : q * δ K = 0 := by
        apply MvPolynomial.funext
        intro v
        let A : Matrix (Fin 2) (Fin 2) K := fun i j => v (.inl (i,j))
        let B : Matrix (Fin 2) (Fin 2) K := fun i j => v (.inr (i,j))
        have hv : values A B = v := by
          funext x
          rcases x with ⟨i,j⟩ | ⟨i,j⟩ <;> rfl
        simp only [map_mul, map_zero]
        by_cases hd : MvPolynomial.eval v (δ K) = 0
        · rw [hd, mul_zero]
        · apply mul_eq_zero.mpr
          left
          rw [← hv, eval_δ] at hd
          let a := mkGL A (left_ne_zero_of_mul hd)
          let b := mkGL B (right_ne_zero_of_mul hd)
          have hap : evalBlock a b (φ K p) = 0 := by
            have hh := DFunLike.congr_fun (evalBlock_comp a b) p
            exact hh.trans (hp ⟨blockHom K (a,b), ⟨(a,b),rfl⟩⟩)
          have hq' := congrArg (evalBlock a b) hq
          rw [map_mul, hap, zero_mul] at hq'
          simpa [evalBlock, IsLocalization.Away.lift_eq, show values a.val b.val = v from hv]
            using hq'.symm
      have hq0 : q = 0 := (mul_eq_zero.mp hz).resolve_right δ_ne_zero
      rw [hq0, map_zero] at hq
      have hu : IsUnit (algebraMap (P K) (Localization.Away (δ K)) (δ K)) :=
        IsLocalization.Away.algebraMap_isUnit (δ K)
      exact (mul_eq_zero.mp hq).resolve_right (pow_ne_zero _ hu.ne_zero)
    · rintro hp ⟨x, ⟨⟨a,b⟩, rfl⟩⟩
      have hh := DFunLike.congr_fun (evalBlock_comp a b) p
      change evalBlock a b (φ K p) = _ at hh
      rw [hp, map_zero] at hh
      exact hh.symm
  rw [he]
  exact RingHom.ker_isPrime _

private def diagHom (n : ℕ) (K : Type*) [Field K] : (Fin n → Kˣ) →* GLn n K where
  toFun t :=
    ⟨Matrix.diagonal (fun i => (t i).val), Matrix.diagonal (fun i => (t i)⁻¹.val),
      by simp [Matrix.diagonal_mul_diagonal],
      by simp [Matrix.diagonal_mul_diagonal]⟩
  map_one' := Units.ext (by simp)
  map_mul' t s := Units.ext (by simp [Matrix.diagonal_mul_diagonal])

private def T (n : ℕ) (K : Type*) [Field K] : Subgroup (GLn n K) := (diagHom n K).range

private def diagEquiv (n : ℕ) (K : Type*) [Field K] : (Fin n → Kˣ) ≃* T n K :=
  MonoidHom.ofInjective (f := diagHom n K) fun t s h => by
    funext i
    apply Units.ext
    have hh := congrArg (fun x : GLn n K => x.val i i) h
    simpa [diagHom] using hh

private lemma diag_mem {n : ℕ} (x : GLn n K) :
    x ∈ T n K ↔ ∀ i j, i ≠ j → x.val i j = 0 := by
  constructor
  · rintro ⟨t,rfl⟩ i j hij
    simp [diagHom, hij]
  · intro h
    have hx : Matrix.diagonal (fun i => x.val i i) = x.val := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp
      · simp [hij, h i j hij]
    have hd : (∏ i, x.val i i) ≠ 0 := by
      rw [← Matrix.det_diagonal, hx]
      exact x.det.ne_zero
    exact ⟨fun i => Units.mk0 _ (fun h => hd (Finset.prod_eq_zero (Finset.mem_univ i) h)),
      Units.ext hx⟩

private lemma T_closed {n : ℕ} : IsZariskiClosed (T n K : Set (GLn n K)) := by
  intro x hx
  apply (diag_mem x).2
  intro i j hij
  simpa [matrixCoordinates] using hx (MvPolynomial.X (some (i,j))) (by
    rw [vanishing_mem]
    intro y
    simpa [matrixCoordinates] using (diag_mem y.val).1 y.prop i j hij)

private lemma T_le : T 4 K ≤ G K := by
  intro x hx
  apply block_mem
  · intro i j
    exact (diag_mem x).1 hx _ _ (fun h => by cases E.injective h)
  · intro i j
    exact (diag_mem x).1 hx _ _ (fun h => by cases E.injective h)

private lemma diag_val {n : ℕ} (t : Fin n → Kˣ) :
    (diagEquiv n K t).val.val = Matrix.diagonal (fun i => (t i).val) := rfl

private lemma diag_det_inv {n : ℕ} (t : Fin n → Kˣ) :
    ((diagEquiv n K t).val.det⁻¹ : Kˣ).val = ∏ i, (t i)⁻¹.val := by
  change (((diagHom n K t).det)⁻¹ : Kˣ).val = _
  rw [← map_inv]
  exact Matrix.det_diagonal

private lemma T_split {n : ℕ} {ι : k →+* K} (hι : Function.Surjective ι) :
    IsSplitTorus ι (T n K) := by
  classical
  refine ⟨T_closed, defined_over hι _, n, diagEquiv n K, regular_over hι ?_, regular_over hι ?_⟩
  · apply regular_of_coordinates _ _ _
      (fun c => match c with
        | none => ∏ i, MvPolynomial.X (.inr i)
        | some (i,j) => if i = j then MvPolynomial.X (.inl i) else 0)
    intro t c
    rcases c with _ | ⟨i,j⟩
    · simp only [MvPolynomial.eval_prod, MvPolynomial.eval_X, matrixCoordinates,
        torusCoordinates, diag_det_inv]
    · by_cases hij : i = j <;> simp [hij, matrixCoordinates, torusCoordinates, diag_val]
  · apply regular_of_coordinates _ _ _
      (fun c => match c with
        | .inl i => MvPolynomial.X (some (i,i))
        | .inr i => MvPolynomial.X none * ∏ j ∈ Finset.univ.erase i, MvPolynomial.X (some (j,j)))
    intro x c
    obtain ⟨t,rfl⟩ := (diagEquiv n K).surjective x
    rcases c with i | i
    · simp [matrixCoordinates, torusCoordinates, diag_val]
    · simp only [MvPolynomial.eval_mul, MvPolynomial.eval_prod, MvPolynomial.eval_X,
        matrixCoordinates, torusCoordinates, diag_val, Matrix.diagonal_apply_eq, diag_det_inv]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => (t j)⁻¹.val) (Finset.mem_univ i),
        mul_assoc, ← Finset.prod_mul_distrib]
      simp

private lemma T_maximal [CharZero K] {ι : k →+* K} (hι : Function.Surjective ι) :
    IsSplitMaximalTorus ι (G K) (T 4 K) := by
  refine ⟨T_le, T_split hι, ?_⟩
  intro U hU hTU _
  obtain ⟨_, _, r, e, _, _⟩ := hU
  apply le_antisymm _ hTU
  intro x hx
  let d : Fin 4 → Kˣ := fun i => Units.mk0 ((i.val + 1 : ℕ) : K)
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  let a := diagHom 4 K d
  have ha : a ∈ U := hTU ⟨d,rfl⟩
  obtain ⟨u, hu⟩ := e.surjective ⟨x,hx⟩
  obtain ⟨v, hv⟩ := e.surjective ⟨a,ha⟩
  have hc : x * a = a * x := by
    have h := congrArg (fun w : U => w.val) (map_mul e u v |>.symm.trans
      ((congrArg e (mul_comm u v)).trans (map_mul e v u)))
    rwa [hu, hv] at h
  apply (diag_mem x).2
  intro i j hij
  have hh := congrArg (fun w : GLn 4 K => w.val i j) hc
  change (x.val * Matrix.diagonal (fun l => (d l).val)) i j =
    (Matrix.diagonal (fun l => (d l).val) * x.val) i j at hh
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hh
  have hn : (d j).val - (d i).val ≠ 0 := by
    intro h
    apply hij
    apply Fin.ext
    exact Nat.add_right_cancel (Nat.cast_injective (sub_eq_zero.mp h).symm)
  apply (mul_eq_zero.mp (show x.val i j * ((d j).val - (d i).val) = 0 by
    linear_combination hh)).resolve_right hn

private def upper (K : Type*) [Field K] : GLn 2 K where
  val := !![1, 1; 0, 1]
  inv := !![1, -1; 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private def lower (K : Type*) [Field K] : GLn 2 K where
  val := !![1, 0; 1, 1]
  inv := !![1, 0; -1, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma nilp_test (a : GLn 2 K) (ha : IsNilpotent (a.val - 1))
    (h : ∀ b : GLn 2 K, IsNilpotent ((a * (b * a * b⁻¹)).val - 1)) : a = 1 := by
  have ht (b : GLn 2 K) := (Matrix.isNilpotent_trace_of_isNilpotent (h b)).eq_zero
  have h₀ : Matrix.trace (a.val * a.val - 1) = 0 := by
    simpa [Units.val_mul] using ht 1
  have h₁ := ht (upper K)
  have h₂ := ht (lower K)
  change Matrix.trace (a.val * ((!![1, 1; 0, 1] * a.val) * !![1, -1; 0, 1]) - 1) = 0 at h₁
  change Matrix.trace (a.val * ((!![1, 0; 1, 1] * a.val) * !![1, 0; -1, 1]) - 1) = 0 at h₂
  simp only [Matrix.trace_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁ h₂
  norm_num at h₀ h₁ h₂
  have h10 : a.val 1 0 = 0 := by
    apply sq_eq_zero_iff.mp
    linear_combination h₀ - h₁
  have h01 : a.val 0 1 = 0 := by
    apply sq_eq_zero_iff.mp
    linear_combination h₀ - h₂
  have hd : a.val - 1 = Matrix.diagonal (fun i => a.val i i - 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h10, h01, Matrix.sub_apply]
  obtain ⟨m, hm⟩ := ha
  rw [hd, Matrix.diagonal_pow] at hm
  have hv (i : Fin 2) : a.val i i - 1 = 0 := by
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M i i) hm
    exact (pow_eq_zero_iff'.mp (show (a.val i i - 1) ^ m = 0 by simpa using hh)).1
  apply Units.ext
  exact sub_eq_zero.mp (by simp [hd, hv])

private lemma nilp_blocks {a b : GLn 2 K}
    (h : IsNilpotent ((blockEquiv K (a,b)).val.val - 1)) :
    IsNilpotent (a.val - 1) ∧ IsNilpotent (b.val - 1) := by
  obtain ⟨m, hm⟩ := h
  rw [blockEquiv_val, ← bd_one, bd_sub, bd_pow] at hm
  have hz : bd (0 : Matrix (Fin 2) (Fin 2) K) 0 = 0 := by simp [bd]
  rw [← hz] at hm
  exact ⟨⟨m,(bd_inj hm).1⟩, ⟨m,(bd_inj hm).2⟩⟩

private lemma G_reductive [Infinite K] : IsReductive (G K) := by
  refine ⟨G_closed, G_prime, ?_⟩
  intro N hN _ _ hn
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨⟨a,b⟩, rfl⟩ := (blockEquiv K).surjective x
  have hpair := nilp_blocks (hn ⟨_,hx⟩)
  have hprod (c d : GLn 2 K) :
      blockEquiv K (a * (c * a * c⁻¹), b * (d * b * d⁻¹)) ∈ N := by
    simpa only [← map_inv, ← map_mul, Prod.mk_mul_mk, Prod.inv_mk] using
      N.mul_mem hx (hN.conj_mem _ hx (blockEquiv K (c,d)))
  have ha := nilp_test a hpair.1 fun c => (nilp_blocks (hn ⟨_, hprod c 1⟩)).1
  have hb := nilp_test b hpair.2 fun d => (nilp_blocks (hn ⟨_, hprod 1 d⟩)).2
  simp [ha, hb, ← Prod.one_eq_mk]

private lemma ambient_regular {n : ℕ} {S : Subgroup (GLn n K)} (u : GLn n K)
    (f : S → S) (hf : ∀ x, (f x).val = u * x.val * u⁻¹) :
    IsRegular (RingHom.id K) (fun x : S => matrixCoordinates x.val)
      (fun x : S => matrixCoordinates x.val) f := by
  classical
  apply regular_of_coordinates _ _ _
    (fun c => match c with
      | none => MvPolynomial.X none
      | some (i,j) => ∑ b, (∑ a, MvPolynomial.C (u.val i a) *
          MvPolynomial.X (some (a,b))) * MvPolynomial.C (u.inv b j))
  intro x c
  rw [hf]
  rcases c with _ | ⟨i,j⟩
  · have hd : (u * x.val * u⁻¹).det = x.val.det := by
      simp
    simp only [MvPolynomial.eval_X, matrixCoordinates, hd]
  · simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      matrixCoordinates, Units.val_mul, Matrix.mul_apply]
    rfl

private def J (K : Type*) [Field K] : GLn 2 K :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

private def D (K : Type*) [Field K] : GLn 2 K :=
  ⟨!![1, 0; 0, -1], !![1, 0; 0, -1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

private def H (K : Type*) [Field K] [CharZero K] : GLn 2 K :=
  ⟨!![1, 1; 1, -1], !![2⁻¹, 2⁻¹; 2⁻¹, -2⁻¹],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

private lemma JH [CharZero K] : J K * H K = H K * D K := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, H, D, Matrix.mul_apply, Fin.sum_univ_two]

private lemma HinvJ [CharZero K] : (H K)⁻¹ * J K = D K * (H K)⁻¹ := by
  have hh := congrArg (fun x : GLn 2 K => (H K)⁻¹ * x * (H K)⁻¹) (JH (K := K))
  simpa [mul_assoc] using hh

private def θ₀ (K : Type*) [Field K] : MulAut (G K) :=
  MulAut.conj (blockEquiv K (J K, D K))

private lemma θ_apply (a b : GLn 2 K) :
    θ₀ K (blockEquiv K (a,b)) =
      blockEquiv K (J K * a * (J K)⁻¹, D K * b * (D K)⁻¹) := by
  simp only [θ₀, MulAut.conj_apply, ← map_mul, ← map_inv, Prod.mk_mul_mk, Prod.inv_mk]

private def τ₀ (K : Type*) [Field K] [CharZero K] : MulAut (G K) :=
  (blockEquiv K).symm.trans ((MulEquiv.prodComm : GLn 2 K × GLn 2 K ≃* GLn 2 K × GLn 2 K).trans
    ((MulAut.conj (H K, (H K)⁻¹)).trans (blockEquiv K)))

private lemma τ_apply [CharZero K] (a b : GLn 2 K) :
    τ₀ K (blockEquiv K (a,b)) =
      blockEquiv K (H K * b * (H K)⁻¹, (H K)⁻¹ * a * H K) := by
  simp only [τ₀, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MulAut.conj_apply,
    Prod.inv_mk, inv_inv]
  rfl

private lemma θ_invol (x : G K) : θ₀ K (θ₀ K x) = x := by
  obtain ⟨⟨a,b⟩, rfl⟩ := (blockEquiv K).surjective x
  have hJ : (J K)⁻¹ = J K := Units.ext rfl
  have hD : (D K)⁻¹ = D K := Units.ext rfl
  have hJ' : J K * J K = 1 := by rw [← hJ]; exact inv_mul_cancel _
  have hD' : D K * D K = 1 := by rw [← hD]; exact inv_mul_cancel _
  rw [θ_apply, θ_apply]
  simp only [hJ, hD]
  apply congrArg (blockEquiv K)
  apply Prod.ext
  · change J K * (J K * a * J K) * J K = a
    calc
      _ = (J K * J K) * a * (J K * J K) := by simp only [mul_assoc]
      _ = a := by simp [hJ']
  · change D K * (D K * b * D K) * D K = b
    calc
      _ = (D K * D K) * b * (D K * D K) := by simp only [mul_assoc]
      _ = b := by simp [hD']

private lemma τ_invol [CharZero K] (x : G K) : τ₀ K (τ₀ K x) = x := by
  obtain ⟨⟨a,b⟩, rfl⟩ := (blockEquiv K).surjective x
  simp [τ_apply, mul_assoc]

private lemma θ_ambient (x : G K) :
    (θ₀ K x).val = blockHom K (J K,D K) * x.val * (blockHom K (J K,D K))⁻¹ := rfl

private def exchange (K : Type*) [Field K] [CharZero K] : GLn 4 K :=
  ⟨od (H K).val (H K).inv, od (H K).val (H K).inv,
    by rw [od_od, (H K).val_inv, (H K).inv_val, bd_one],
    by rw [od_od, (H K).val_inv, (H K).inv_val, bd_one]⟩

private lemma τ_ambient [CharZero K] (x : G K) :
    (τ₀ K x).val = exchange K * x.val * (exchange K)⁻¹ := by
  obtain ⟨⟨a,b⟩, rfl⟩ := (blockEquiv K).surjective x
  apply Units.ext
  rw [τ_apply, blockEquiv_val]
  change bd ((H K).val * b.val * (H K).inv) ((H K).inv * a.val * (H K).val) =
    od (H K).val (H K).inv * bd a.val b.val * od (H K).val (H K).inv
  rw [od_bd, od_od]

private def algebraicInvolution {ι : k →+* K} (hι : Function.Surjective ι)
    (f : MulAut (G K)) (hf : ∀ x, f (f x) = x) (u : GLn 4 K)
    (hu : ∀ x, (f x).val = u * x.val * u⁻¹) : algebraicAut ι (G K) :=
  ⟨f, regular_over hι (ambient_regular u f hu),
    regular_over hι (ambient_regular u f.symm fun x => by
      have hh : f.symm x = f x := f.injective (by rw [f.apply_symm_apply, hf])
      rw [hh, hu])⟩

private def θ {ι : k →+* K} (hι : Function.Surjective ι) : algebraicAut ι (G K) :=
  algebraicInvolution hι (θ₀ K) θ_invol _ θ_ambient

private def τ [CharZero K] {ι : k →+* K} (hι : Function.Surjective ι) : algebraicAut ι (G K) :=
  algebraicInvolution hι (τ₀ K) τ_invol _ τ_ambient

private lemma τ_central [CharZero K] {ι : k →+* K} (hι : Function.Surjective ι) :
    τ hι ∈ Subgroup.centralizer ({θ hι} : Set (algebraicAut ι (G K))) := by
  rw [Subgroup.mem_centralizer_iff]
  rintro _ rfl
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  obtain ⟨⟨a,b⟩, rfl⟩ := (blockEquiv K).surjective x
  change θ₀ K (τ₀ K (blockEquiv K (a,b))) = τ₀ K (θ₀ K (blockEquiv K (a,b)))
  simp only [τ_apply, θ_apply]
  congr 1
  apply Prod.ext
  · change J K * (H K * b * (H K)⁻¹) * (J K)⁻¹ =
      H K * (D K * b * (D K)⁻¹) * (H K)⁻¹
    have hh := congrArg Inv.inv (JH (K := K))
    simp only [_root_.mul_inv_rev] at hh
    simpa only [mul_assoc] using
      (show (J K * H K) * b * ((H K)⁻¹ * (J K)⁻¹) =
        (H K * D K) * b * ((D K)⁻¹ * (H K)⁻¹) by rw [JH, hh])
  · change D K * ((H K)⁻¹ * a * H K) * (D K)⁻¹ =
      (H K)⁻¹ * (J K * a * (J K)⁻¹) * H K
    have hh := congrArg Inv.inv (HinvJ (K := K))
    simp only [_root_.mul_inv_rev, inv_inv] at hh
    simpa only [mul_assoc] using
      (show (D K * (H K)⁻¹) * a * (H K * (D K)⁻¹) =
        ((H K)⁻¹ * J K) * a * ((J K)⁻¹ * H K) by rw [HinvJ, hh])

private lemma pair_diag (a b : GLn 2 K) :
    (blockEquiv K (a,b)).val ∈ T 4 K ↔
      (a.val 0 1 = 0 ∧ a.val 1 0 = 0) ∧ (b.val 0 1 = 0 ∧ b.val 1 0 = 0) := by
  rw [diag_mem]
  constructor
  · intro h
    have hL (i j : Fin 2) (hn : i ≠ j) : a.val i j = 0 := by
      simpa only [blockEquiv_val, bd_ll] using h (L i) (L j) (fun he => hn (Sum.inl.inj (E.injective he)))
    have hR (i j : Fin 2) (hn : i ≠ j) : b.val i j = 0 := by
      simpa only [blockEquiv_val, bd_rr] using h (R i) (R j) (fun he => hn (Sum.inr.inj (E.injective he)))
    exact ⟨⟨hL 0 1 (by decide),hL 1 0 (by decide)⟩,⟨hR 0 1 (by decide),hR 1 0 (by decide)⟩⟩
  · rintro ⟨⟨ha,h'a⟩,⟨hb,h'b⟩⟩ i j hij
    obtain ⟨i,rfl⟩ := E.surjective i
    obtain ⟨j,rfl⟩ := E.surjective j
    rcases i with i | i <;> rcases j with j | j
    · change bd a.val b.val (L i) (L j) = 0
      rw [bd_ll]
      fin_cases i <;> fin_cases j <;> first | exact ha | exact h'a | exact (hij rfl).elim
    · exact bd_lr _ _ _ _
    · exact bd_rl _ _ _ _
    · change bd a.val b.val (R i) (R j) = 0
      rw [bd_rr]
      fin_cases i <;> fin_cases j <;> first | exact hb | exact h'b | exact (hij rfl).elim

private lemma θ_preserves {ι : k →+* K} (hι : Function.Surjective ι) :
    PreservesTorus (T 4 K) (θ hι).val := by
  have hm (x : G K) (hx : x.val ∈ T 4 K) : (θ₀ K x).val ∈ T 4 K := by
    obtain ⟨⟨a,b⟩, rfl⟩ := (blockEquiv K).surjective x
    obtain ⟨⟨ha,h'a⟩,⟨hb,h'b⟩⟩ := (pair_diag a b).1 hx
    rw [θ_apply, pair_diag]
    have hJ : (J K)⁻¹ = J K := Units.ext rfl
    have hD : (D K)⁻¹ = D K := Units.ext rfl
    simp only [hJ, hD, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [J, D, ha, h'a, hb, h'b]
  ext x
  change (∃ y, y.val ∈ T 4 K ∧ θ₀ K y = x) ↔ x.val ∈ T 4 K
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hm y hy
  · intro hx
    exact ⟨θ₀ K x,hm x hx,θ_invol x⟩

private lemma no_section [CharZero K] {ι : k →+* K} (hι : Function.Surjective ι) :
    ¬ HasTorusPreservingSection (T 4 K) (θ hι) := by
  rintro ⟨s, hs, hp⟩
  let C := Subgroup.centralizer ({θ hι} : Set (algebraicAut ι (G K)))
  let I := innerCentralizer (θ hι)
  let w : C := ⟨τ hι, τ_central hι⟩
  let q := QuotientGroup.mk' I w
  have hq : QuotientGroup.mk' I w = QuotientGroup.mk' I (s q) := (hs q).symm
  rw [QuotientGroup.mk'_eq_mk'] at hq
  obtain ⟨z, hz, hzw⟩ := hq
  change ∃ g : G K, MulAut.conj g = z.val.val at hz
  obtain ⟨g, hg⟩ := hz
  have hl : (s q).val.val = τ₀ K * MulAut.conj g := by
    rw [hg]
    exact (congrArg (fun v : C => v.val.val) hzw).symm
  have hc := Subgroup.mem_centralizer_iff.mp (s q).prop (θ hι) (Set.mem_singleton _)
  let t := blockEquiv K (1,D K)
  have ht : t.val ∈ T 4 K := by
    rw [pair_diag]
    simp [D]
  have hfix : θ₀ K t = t := by simp [t, θ_apply, mul_assoc]
  have hcomm : θ₀ K ((s q).val.val t) = (s q).val.val (θ₀ K t) :=
    congrArg (fun a : algebraicAut ι (G K) => a.val t) hc
  have ht' : ((s q).val.val t).val ∈ T 4 K := by
    have h : (s q).val.val t ∈ (s q).val.val '' {x : G K | x.val ∈ T 4 K} := ⟨t,ht,rfl⟩
    rwa [hp q] at h
  obtain ⟨⟨a,b⟩, rfl⟩ := (blockEquiv K).surjective g
  let v := H K * b
  let m := v * D K * v⁻¹
  have hm : (s q).val.val t = blockEquiv K (m,1) := by
    rw [hl, MulAut.mul_apply]
    have hinner : MulAut.conj (blockEquiv K (a,b)) t =
        blockEquiv K (1,b * D K * b⁻¹) := by
      simp only [t, MulAut.conj_apply, ← map_mul, ← map_inv, Prod.mk_mul_mk, Prod.inv_mk,
        mul_one, mul_inv_cancel]
    rw [hinner, τ_apply]
    simp [m, v, mul_assoc, _root_.mul_inv_rev]
  rw [hm, pair_diag] at ht'
  rw [hfix, hm, θ_apply] at hcomm
  have hj : J K * m * (J K)⁻¹ = m := congrArg Prod.fst ((blockEquiv K).injective hcomm)
  have he : m.val 1 1 = m.val 0 0 := by
    have hJ : (J K)⁻¹ = J K := Units.ext rfl
    rw [hJ] at hj
    have hh := congrArg (fun x : GLn 2 K => x.val 0 0) hj
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] at hh
    simpa [J] using hh
  have htr : Matrix.trace m.val = 0 := by
    change Matrix.trace (((v * D K) * v⁻¹).val) = 0
    rw [Units.val_mul, Matrix.trace_mul_comm, Units.val_mul, ← Matrix.mul_assoc,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    simp [D, Matrix.trace_fin_two]
  rw [Matrix.trace_fin_two] at htr
  have h00 : m.val 0 0 = 0 := by
    have hh : (2 : K) * m.val 0 0 = 0 := by linear_combination htr - he
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  exact m.det.ne_zero (by simp [Matrix.det_fin_two, h00, ht'.1.1])

universe u

private abbrev Base : Type u := AlgebraicClosure (ULift.{u} ℚ)

private lemma base_surj :
    Function.Surjective (algebraMap Base.{u} (AlgebraicClosure Base.{u})) :=
  IsAlgClosed.algebraMap_bijective_of_isIntegral.2

private instance base_charZero : CharZero (AlgebraicClosure Base.{u}) := by
  let : CharZero (ULift.{u} ℚ) :=
    ⟨fun a b h => Nat.cast_injective (congrArg ULift.down h)⟩
  infer_instance

end
end OMA.Mo160470

open OMA.Mo160470 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160470.main) := by
  intro h
  exact no_section base_surj (h Base 4 _ _ (defined_over base_surj _) G_reductive
    (T_maximal base_surj) (θ base_surj) (θ_preserves base_surj))
