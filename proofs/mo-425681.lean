import OMAStatements.S_mo_425681

open OMA.S_mo_425681
open scoped Matrix BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_425681.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n K _ d hn
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := by
      intro h; have := congr_arg Fin.val h; simp [i0, i1] at this
    -- Rewrite symSMatrix d as outer product: rows i0 and i1 are linearly dependent
    -- If d i0 = 0 then row i0 is 0; else d i0 • row i1 = d i1 • row i0.
    -- Use Matrix.det_eq_zero_of_row_eq_zero or Matrix.det_eq_zero_of_row_dependent via
    -- multiplying row i1 by d i0 (if we are in a domain) — in general CommRing,
    -- use the universal factorization symSMatrix d = A * B where inner dim is 1 < 2 <= n!
    -- Even simpler: prove det (of fun i j => d i * d j) = 0 using the Leibniz formula!
    rw [Matrix.det_apply]
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        ∏ i : Fin n, symSMatrix d (σ i) i = ∏ i : Fin n, d i * d i := by
      intro σ
      simp only [symSMatrix, Matrix.of_apply, Finset.prod_mul_distrib]
      congr 1
      exact Equiv.prod_comp σ d
    calc ∑ σ : Equiv.Perm (Fin n),
          Equiv.Perm.sign σ • ∏ i : Fin n, symSMatrix d (σ i) i
        = ∑ σ : Equiv.Perm (Fin n),
          Equiv.Perm.sign σ • ∏ i : Fin n, d i * d i := by
          refine Finset.sum_congr rfl fun σ _ => by rw [hterm σ]
      _ = (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ)) •
          ∏ i : Fin n, d i * d i := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp [Units.smul_def]
      _ = 0 := by
          have hsign : (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ)) = 0 := by
            let τ : Equiv.Perm (Fin n) := Equiv.swap i0 i1
            have hτ : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hne
            have hbij : (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ)) =
                ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign (τ * σ) : ℤ) :=
              (Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => (Equiv.Perm.sign σ : ℤ))).symm
            have hneg : ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign (τ * σ) : ℤ) =
                -(∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ)) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [map_mul, hτ]
              push_cast
              ring
            omega
          rw [hsign, zero_smul]
  · intro n K _ d h2
    dsimp only
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := by
      intro h; have := congr_arg Fin.val h; simp [i0, i1] at this
    refine ⟨?_, ?_⟩
    · ext i
      simp only [Matrix.mulVec, dotProduct, symSMatrix, Matrix.of_apply, Pi.zero_apply]
      calc ∑ j : Fin n, d i * d j * (if j = i0 then d i1 else if j = i1 then -d i0 else 0)
          = ∑ j : Fin n, (if j = i0 then d i * d i0 * d i1 else if j = i1 then -(d i * d i1 * d i0) else 0) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs with h0 h1
            · subst h0; ring
            · subst h1; ring
            · ring
        _ = ∑ j ∈ ({i0, i1} : Finset (Fin n)),
              (if j = i0 then d i * d i0 * d i1 else if j = i1 then -(d i * d i1 * d i0) else 0) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
            simp [hc.1, hc.2]
        _ = 0 := by rw [Finset.sum_pair hne]; simp [hne.symm]; ring
    · intro hd0 hv
      have h1 := congr_fun hv i1
      simp only [hne.symm, ↓reduceIte, Pi.zero_apply] at h1
      exact hd0 (neg_eq_zero.mp h1)
  · intro G K _ _ b
    dsimp only
    constructor
    · intro hM x₁ x₂ hx
      have hdiff : x₁ - x₂ ∈ mugerCenter (fun x y => Additive.toMul (b x y)) := by
        intro y
        have hx' : b x₁ = b x₂ := hx
        have hby : b (x₁ - x₂) y = 0 := by
          rw [map_sub, AddMonoidHom.sub_apply, hx', sub_self]
        change Additive.toMul (b (x₁ - x₂) y) = 1
        rw [hby]
        rfl
      rw [hM] at hdiff
      exact sub_eq_zero.mp hdiff
    · intro hinj
      ext x
      simp only [mugerCenter, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro hx
        apply hinj
        ext y
        have hy := hx y
        have : b x y = 0 := congr_arg Additive.ofMul hy
        simpa using this
      · rintro rfl y
        simp only [map_zero, AddMonoidHom.zero_apply]
        rfl
  · intro G K _ _ _
    constructor
    · ext x
      simp [mugerCenter]
    · intro h
      obtain ⟨x, hx⟩ := exists_ne (0 : G)
      have hmem : x ∈ mugerCenter (fun (_ _ : G) => (1 : K)) := by
        intro y; rfl
      rw [h] at hmem
      exact hx hmem
  · intro n hn zeta hzeta x z
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hpow_mod : ∀ k : ℕ, zeta ^ (k % n) = zeta ^ k := by
      intro k
      conv_rhs => rw [← Nat.div_add_mod k n]
      rw [pow_add, pow_mul, hzeta.pow_eq_one, one_pow, one_mul]
    have hterm : ∀ y : ZMod n,
        zeta ^ ((x * y).val) * (zeta ^ ((z * y).val))⁻¹ =
        (zeta ^ ((x - z).val)) ^ y.val := by
      intro y
      have hz_ne : zeta ≠ 0 := hzeta.ne_zero (by omega)
      have hxz : ((x - z) * y).val = ((x - z).val * y.val) % n := by
        simp [ZMod.val_mul]
      have hxzy : (zeta ^ ((x - z).val)) ^ y.val = zeta ^ (((x - z) * y).val) := by
        rw [← pow_mul, ← hpow_mod, ← hxz]
      rw [hxzy]
      have hadd : (x - z) * y + z * y = x * y := by ring
      have hmul : zeta ^ (((x - z) * y).val) * zeta ^ ((z * y).val) = zeta ^ ((x * y).val) := by
        rw [← pow_add, ← hpow_mod]
        have hv : (((x - z) * y).val + (z * y).val) % n = (x * y).val := by
          rw [← ZMod.val_add, hadd]
        rw [hv]
      have hpos : zeta ^ ((z * y).val) ≠ 0 := pow_ne_zero _ hz_ne
      exact ((eq_mul_inv_iff_mul_eq₀ hpos).mpr hmul).symm
    have hsum_eq : (∑ y : ZMod n, zeta ^ ((x * y).val) * (zeta ^ ((z * y).val))⁻¹) =
        ∑ k ∈ Finset.range n, (zeta ^ ((x - z).val)) ^ k := by
      have h1 : (∑ y : ZMod n, zeta ^ ((x * y).val) * (zeta ^ ((z * y).val))⁻¹) =
          ∑ y : ZMod n, (zeta ^ ((x - z).val)) ^ y.val :=
        Finset.sum_congr rfl fun y _ => hterm y
      rw [h1]
      let e : Fin n ≃ ZMod n :=
        { toFun := fun k => (k.val : ZMod n)
          invFun := fun y => ⟨y.val, ZMod.val_lt y⟩
          left_inv := fun k => Fin.ext (ZMod.val_natCast_of_lt k.isLt)
          right_inv := fun y => ZMod.natCast_zmod_val y }
      rw [← Equiv.sum_comp e]
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < n := Finset.mem_range.mp hk
      simp [hk', e, ZMod.val_natCast_of_lt hk']
    rw [hsum_eq]
    by_cases hxz : x = z
    · subst hxz
      simp [sub_self, ZMod.val_zero]
    · simp only [hxz, ↓reduceIte]
      have hval_ne : (x - z).val ≠ 0 := by
        intro h0
        exact hxz (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0))
      have hval_lt : (x - z).val < n := ZMod.val_lt (x - z)
      have hw_ne : zeta ^ ((x - z).val) ≠ 1 :=
        hzeta.pow_ne_one_of_pos_of_lt hval_ne hval_lt
      have hw_n : (zeta ^ ((x - z).val)) ^ n = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hzeta.pow_eq_one, one_pow]
      rw [geom_sum_eq hw_ne, hw_n, sub_self, zero_div]
