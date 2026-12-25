import OMAStatements.S_mo_335098

/-!
# Base change factorization of local Euler factors over finite abelian extensions

Source: https://mathoverflow.net/questions/335098
Credit: @Kay0k1

Proof of the root-of-unity factorization in C[X], the cyclic-extension local Euler-factor
factorization, and the quadratic extension specialization.
-/

private lemma prod_X_sub_root_eq {f : ℕ} (hf : 0 < f) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ f) :
    ∏ j ∈ Finset.range f, (Polynomial.X - Polynomial.C (ζ ^ j)) =
      Polynomial.X ^ f - 1 := by
  have hp_monic : (Polynomial.X ^ f - 1 : Polynomial ℂ).Monic := by
    have h := Polynomial.monic_X_pow_sub_C (1 : ℂ) hf.ne'
    simpa only [map_one] using h
  have hprod_monic : (∏ j ∈ Finset.range f, (Polynomial.X - Polynomial.C (ζ ^ j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
  have hroots_mem : ∀ j ∈ Finset.range f,
      (Polynomial.X ^ f - 1 : Polynomial ℂ).IsRoot (ζ ^ j) := by
    intro j _
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
  have hinj : Set.InjOn (fun j : ℕ => ζ ^ j) (Finset.range f : Set ℕ) := by
    intro a ha b hb hab
    exact hζ.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  have hdvd : (∏ j ∈ Finset.range f, (Polynomial.X - Polynomial.C (ζ ^ j))) ∣
      (Polynomial.X ^ f - 1 : Polynomial ℂ) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a ha b hb hab
      have hne : ζ ^ a ≠ ζ ^ b := fun h => hab (hinj ha hb h)
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
    · intro j hj
      exact Polynomial.dvd_iff_isRoot.mpr (hroots_mem j hj)
  have hdeg_p : (Polynomial.X ^ f - 1 : Polynomial ℂ).natDegree = f := by
    have h := Polynomial.natDegree_X_pow_sub_C (n := f) (r := (1 : ℂ))
    simpa only [map_one] using h
  have hdeg_prod : (∏ j ∈ Finset.range f, (Polynomial.X - Polynomial.C (ζ ^ j))).natDegree = f := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one]
  rcases hdvd with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hq; exact hp_monic.ne_zero hq
  have hq_deg : q.natDegree = 0 := by
    have hmul : (Polynomial.X ^ f - 1 : Polynomial ℂ).natDegree =
        (∏ j ∈ Finset.range f, (Polynomial.X - Polynomial.C (ζ ^ j))).natDegree + q.natDegree := by
      rw [hq]
      exact Polynomial.natDegree_mul hprod_monic.ne_zero hq_ne
    omega
  have hq_monic : q.Monic := by
    have h1 : ((∏ j ∈ Finset.range f, (Polynomial.X - Polynomial.C (ζ ^ j))) * q).leadingCoeff = 1 :=
      by rw [← hq]; exact hp_monic.leadingCoeff
    rw [Polynomial.leadingCoeff_mul, hprod_monic.leadingCoeff, one_mul] at h1
    exact h1
  have hq_one : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg
  rw [hq_one, mul_one] at hq
  exact hq.symm

private lemma prod_one_sub_root_eq {f : ℕ} (hf : 0 < f) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ f) :
    ∏ j ∈ Finset.range f, (1 - Polynomial.C (ζ ^ j) * Polynomial.X) =
      1 - Polynomial.X ^ f := by
  apply Polynomial.funext
  intro x
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
  by_cases hx : x = 0
  · subst hx
    simp [zero_pow hf.ne']
  · have hxinv_pow : x⁻¹ ^ f ≠ 0 := pow_ne_zero f (inv_ne_zero hx)
    have hmul : x⁻¹ ^ f * ∏ j ∈ Finset.range f, (1 - ζ ^ j * x) =
        x⁻¹ ^ f * (1 - x ^ f) := by
      have hL : x⁻¹ ^ f * ∏ j ∈ Finset.range f, (1 - ζ ^ j * x) =
          ∏ j ∈ Finset.range f, (x⁻¹ - ζ ^ j) := by
        rw [show x⁻¹ ^ f = ∏ _j ∈ Finset.range f, x⁻¹ by simp]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        field_simp [hx]
      rw [hL]
      have hbase := congrArg (Polynomial.eval x⁻¹) (prod_X_sub_root_eq hf hζ)
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_one] at hbase
      rw [hbase]
      rw [mul_sub, mul_one, ← mul_pow, inv_mul_cancel₀ hx, one_pow]
    exact mul_left_cancel₀ hxinv_pow hmul

private lemma prod_one_sub_root_mul_eq {f : ℕ} (hf : 0 < f) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ f)
    (a : ℂ) :
    ∏ j ∈ Finset.range f, (1 - Polynomial.C (ζ ^ j * a) * Polynomial.X) =
      1 - Polynomial.C (a ^ f) * Polynomial.X ^ f := by
  have h := congrArg (Polynomial.aeval (Polynomial.C a * Polynomial.X))
    (prod_one_sub_root_eq hf hζ)
  simp only [map_prod, map_sub, map_one, map_mul, Polynomial.aeval_C,
    Polynomial.algebraMap_eq, Polynomial.aeval_X, map_pow] at h
  convert h using 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_mul, map_pow]
    ring
  · rw [mul_pow, map_pow]

private lemma isPrimitiveRoot_of_orderOf {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (g : Multiplicative (ZMod n)) :
    IsPrimitiveRoot (ζ ^ (Multiplicative.toAdd g).val) (orderOf g) := by
  set a := (Multiplicative.toAdd g).val
  have hpow_eq : ∀ k : ℕ, (ζ ^ a) ^ k = 1 ↔ g ^ k = 1 := by
    intro k
    rw [← pow_mul, hζ.pow_eq_one_iff_dvd]
    constructor
    · intro hdvd
      have hz : ((k : ℕ) : ZMod n) * Multiplicative.toAdd g = 0 := by
        rw [show Multiplicative.toAdd g = (a : ZMod n) by simp [a]]
        rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        simpa [mul_comm] using hdvd
      have : k • Multiplicative.toAdd g = 0 := by
        simpa [nsmul_eq_mul] using hz
      exact congrArg Multiplicative.ofAdd this
    · intro hgk
      have : k • Multiplicative.toAdd g = 0 := by
        have := congrArg Multiplicative.toAdd hgk
        simpa using this
      rw [nsmul_eq_mul, show Multiplicative.toAdd g = (a : ZMod n) by simp [a],
        ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at this
      simpa [mul_comm] using this
  rw [IsPrimitiveRoot.iff_def]
  constructor
  · exact (hpow_eq (orderOf g)).mpr (pow_orderOf_eq_one g)
  · intro l hl
    exact orderOf_dvd_of_pow_eq_one ((hpow_eq l).mp hl)

theorem OMA.solution : type_of% @OMA.S_mo_335098.main := by
  refine ⟨fun f hf ζ hζ => prod_one_sub_root_eq hf hζ, ?_, ?_⟩
  · intro n _ g d α
    dsimp only
    set f := orderOf g
    have hf_pos : 0 < f := orderOf_pos g
    have hcard : Fintype.card (Multiplicative (ZMod n)) = n := by
      simp [ZMod.card]
    have hfdvd : f ∣ n := by
      rw [← hcard]
      exact orderOf_dvd_card
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
    have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
    set ω : ℂ := ζ ^ (Multiplicative.toAdd g).val
    have hω : IsPrimitiveRoot ω f := isPrimitiveRoot_of_orderOf hζ g
    have hex_char : ∀ χ : Multiplicative (ZMod n) →* ℂˣ,
        ∃ k : ℕ, k < n ∧ ζ ^ k = (χ (Multiplicative.ofAdd (1 : ZMod n)) : ℂ) := by
      intro χ
      have hupow : ((χ (Multiplicative.ofAdd (1 : ZMod n)) : ℂ)) ^ n = 1 := by
        have : (Multiplicative.ofAdd (1 : ZMod n)) ^ n = 1 := by
          apply Multiplicative.toAdd.injective
          simp [nsmul_eq_mul]
        have := congrArg (fun x => (χ x : ℂ)) this
        simpa [map_pow] using this
      exact hζ.eq_pow_of_pow_eq_one hupow
    let toFin : (Multiplicative (ZMod n) →* ℂˣ) → Fin n := fun χ =>
      ⟨Classical.choose (hex_char χ), (Classical.choose_spec (hex_char χ)).1⟩
    let ofFin : Fin n → (Multiplicative (ZMod n) →* ℂˣ) := fun k =>
      let u : ℂˣ := Units.mk0 (ζ ^ k.val) (pow_ne_zero _ (hζ.ne_zero (NeZero.ne n)))
      { toFun := fun x => u ^ (Multiplicative.toAdd x).val
        map_one' := by simp
        map_mul' := fun x y => by
          rw [← pow_add]
          have hpow1 : u ^ n = 1 := by
            apply Units.ext
            change (ζ ^ k.val) ^ n = 1
            rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
          have hmod : ∀ a b : ℕ, a % n = b % n → u ^ a = u ^ b := by
            intro a b hab
            rw [← Nat.div_add_mod a n, ← Nat.div_add_mod b n, hab]
            simp [pow_add, pow_mul, hpow1]
          have hval : (Multiplicative.toAdd (x * y)).val % n =
              ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % n := by
            change (Multiplicative.toAdd x + Multiplicative.toAdd y).val % n = _
            rw [ZMod.val_add, Nat.mod_mod]
          exact hmod _ _ hval }
    have hinv_left : ∀ χ, ofFin (toFin χ) = χ := by
      intro χ
      ext x
      change (ζ ^ (toFin χ).val) ^ ZMod.val (Multiplicative.toAdd x) = (χ x : ℂ)
      have h1 : ζ ^ (toFin χ).val = (χ (Multiplicative.ofAdd (1 : ZMod n)) : ℂ) :=
        (Classical.choose_spec (hex_char χ)).2
      rw [h1, ← Units.val_pow_eq_pow_val, ← map_pow]
      congr 2
      apply Multiplicative.toAdd.injective
      simp [nsmul_eq_mul]
    have hinv_right : ∀ k, toFin (ofFin k) = k := by
      intro k
      apply Fin.ext
      have h1 : ζ ^ (toFin (ofFin k)).val = ζ ^ k.val := by
        have hdef := (Classical.choose_spec (hex_char (ofFin k))).2
        have hval : ((ofFin k) (Multiplicative.ofAdd (1 : ZMod n)) : ℂ) = ζ ^ k.val := by
          change (ζ ^ k.val) ^ (1 : ZMod n).val = ζ ^ k.val
          by_cases hn1 : n = 1
          · subst hn1
            simp [Subsingleton.elim k 0]
          · haveI : Fact (1 < n) := ⟨by have := NeZero.pos n; omega⟩
            simp [ZMod.val_one]
        exact hdef.trans hval
      exact hζ.pow_inj (toFin (ofFin k)).isLt k.isLt h1
    let e : (Multiplicative (ZMod n) →* ℂˣ) ≃ Fin n :=
      ⟨toFin, ofFin, hinv_left, hinv_right⟩
    let S : Finset (Multiplicative (ZMod n) →* ℂˣ) := Finset.univ.image ofFin
    refine ⟨S, ?_, ?_, ?_⟩
    · intro χ
      exact Finset.mem_image.mpr ⟨toFin χ, Finset.mem_univ _, hinv_left χ⟩
    · rw [show S = Finset.univ.image e.symm from rfl,
        Finset.card_image_of_injective _ e.symm.injective, Finset.card_fin]
    · rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hreindex : ∏ χ ∈ S,
          (1 - Polynomial.C ((χ g : ℂ) * α i) * Polynomial.X) =
          ∏ k : Fin n, (1 - Polynomial.C (ω ^ k.val * α i) * Polynomial.X) := by
        rw [show S = Finset.univ.image e.symm from rfl,
          Finset.prod_image (fun a _ b _ h => e.symm.injective h)]
        refine Finset.prod_congr rfl fun k _ => ?_
        have heq : ((ofFin k) g : ℂ) = ω ^ k.val := by
          change (ζ ^ k.val) ^ (Multiplicative.toAdd g).val =
            (ζ ^ (Multiplicative.toAdd g).val) ^ k.val
          rw [← pow_mul, ← pow_mul, mul_comm]
        change 1 - Polynomial.C (((ofFin k) g : ℂ) * α i) * Polynomial.X =
          1 - Polynomial.C (ω ^ k.val * α i) * Polynomial.X
        rw [heq]
      rw [hreindex, Fin.prod_univ_eq_prod_range (fun k =>
        1 - Polynomial.C (ω ^ k * α i) * Polynomial.X) n]
      have hnmul : n = (n / f) * f := (Nat.div_mul_cancel hfdvd).symm
      have hblock : ∀ m : ℕ,
          ∏ k ∈ Finset.range (m * f), (1 - Polynomial.C (ω ^ k * α i) * Polynomial.X) =
            (1 - Polynomial.C (α i ^ f) * Polynomial.X ^ f) ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ]
          congr 1
          have hshift : ∏ r ∈ Finset.range f,
              (1 - Polynomial.C (ω ^ (m * f + r) * α i) * Polynomial.X) =
              ∏ r ∈ Finset.range f, (1 - Polynomial.C (ω ^ r * α i) * Polynomial.X) := by
            refine Finset.prod_congr rfl fun r _ => ?_
            rw [pow_add, mul_comm m f, pow_mul, hω.pow_eq_one, one_pow, one_mul]
          rw [hshift, prod_one_sub_root_mul_eq hf_pos hω (α i)]
      conv_lhs => rw [hnmul]
      exact hblock (n / f)
  · intro d α
    constructor
    · rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by rw [sq]
    · rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by
        rw [map_pow]
        ring
