import OMAStatements.S_mo_32726

open OMA.S_mo_32726 Polynomial

namespace OMA.S_mo_32726

private lemma coeff_cartierTrace {k : Type*} [CommRing k] (p : ℕ) [Fact p.Prime]
    (f : Polynomial k) (n : ℕ) :
    (cartierTrace p f).coeff n = f.coeff (n * p + (p - 1)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold cartierTrace
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hn : n ∈ Finset.range (f.natDegree + 1)
  · rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hmn
      simp [Ne.symm hmn]
    · intro h; exact absurd hn h
  · rw [Finset.sum_eq_zero]
    · have hge : f.natDegree + 1 ≤ n := by simpa [Finset.mem_range] using hn
      have hdeg : f.natDegree < n * p + (p - 1) := by
        calc f.natDegree < n := by omega
          _ ≤ n * p := Nat.le_mul_of_pos_right n hp
          _ ≤ n * p + (p - 1) := Nat.le_add_right _ _
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt hdeg).symm
    · intro m hm
      have hmn : n ≠ m := by intro heq; exact hn (heq ▸ hm)
      simp [hmn]

private lemma coeff_expandP_mul {k : Type*} [CommRing k] (p : ℕ) [Fact p.Prime]
    (g f : Polynomial k) (m : ℕ) :
    (expandP k p g * f).coeff m =
      ∑ q ∈ Finset.range (m / p + 1), g.coeff q * f.coeff (m - q * p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hexp : expandP k p g = g.sum (fun q c => C c * X ^ (q * p)) := by
    unfold expandP
    change g.eval₂ C (X ^ p) = _
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl ?_
    intro q _
    rw [← pow_mul, mul_comm p q]
  rw [hexp, Polynomial.sum_def, Finset.sum_mul, Polynomial.finsetSum_coeff]
  have hterm : ∀ q : ℕ,
      (C (g.coeff q) * X ^ (q * p) * f).coeff m =
        if q * p ≤ m then g.coeff q * f.coeff (m - q * p) else 0 := by
    intro q
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs <;> ring
  simp_rw [hterm]
  have hsub : g.support ⊆ Finset.range (max (g.natDegree + 1) (m / p + 1)) := by
    intro q hq
    rw [Finset.mem_range]
    have hle := Polynomial.le_natDegree_of_mem_supp q hq
    omega
  calc (∑ q ∈ g.support, if q * p ≤ m then g.coeff q * f.coeff (m - q * p) else 0)
      = ∑ q ∈ Finset.range (max (g.natDegree + 1) (m / p + 1)),
          if q * p ≤ m then g.coeff q * f.coeff (m - q * p) else 0 := by
        refine Finset.sum_subset hsub ?_
        intro q _ hq
        have hz : g.coeff q = 0 := Polynomial.notMem_support_iff.mp hq
        simp [hz]
    _ = ∑ q ∈ Finset.range (m / p + 1),
          if q * p ≤ m then g.coeff q * f.coeff (m - q * p) else 0 := by
        symm
        refine Finset.sum_subset (by intro q hq; rw [Finset.mem_range] at hq ⊢; omega) ?_
        intro q _ hq
        rw [Finset.mem_range] at hq
        rw [if_neg]
        intro hle
        have hqd : q ≤ m / p := Nat.le_div_iff_mul_le hp |>.mpr hle
        omega
    _ = ∑ q ∈ Finset.range (m / p + 1), g.coeff q * f.coeff (m - q * p) := by
        refine Finset.sum_congr rfl ?_
        intro q hq
        rw [Finset.mem_range] at hq
        rw [if_pos]
        exact Nat.mul_le_of_le_div p q m (by omega)

private lemma cartierTrace_expandP_mul {k : Type*} [CommRing k] (p : ℕ) [Fact p.Prime]
    (g f : Polynomial k) :
    cartierTrace p (expandP k p g * f) = g * cartierTrace p f := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  ext n
  rw [coeff_cartierTrace, coeff_expandP_mul]
  have hdiv : (n * p + (p - 1)) / p = n := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp]
    have hlt : p - 1 < p := by omega
    rw [Nat.div_eq_of_lt hlt, zero_add]
  rw [hdiv]
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => g.coeff i * (cartierTrace p f).coeff j) n]
  refine Finset.sum_congr rfl ?_
  intro q hq
  rw [Finset.mem_range] at hq
  rw [coeff_cartierTrace]
  congr 2
  have hsub : n * p + (p - 1) - q * p = (n - q) * p + (p - 1) := by
    rw [Nat.sub_mul]
    have hqp : q * p ≤ n * p := Nat.mul_le_mul_right p (by omega)
    omega
  rw [hsub]

private lemma cartierTrace_nondegenerate {k : Type*} [CommRing k] (p : ℕ) [Fact p.Prime]
    (f : Polynomial k) (h : ∀ j < p, cartierTrace p (f * X ^ j) = 0) :
    f = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  ext m
  rw [Polynomial.coeff_zero]
  let n := m / p
  let r := m % p
  let j := p - 1 - r
  have hr : r < p := Nat.mod_lt m hp
  have hj : j < p := by omega
  have heq : (cartierTrace p (f * X ^ j)).coeff n = 0 := by rw [h j hj, Polynomial.coeff_zero]
  rw [coeff_cartierTrace, Polynomial.coeff_mul_X_pow'] at heq
  have hle : j ≤ n * p + (p - 1) := by omega
  rw [if_pos hle] at heq
  have hidx : n * p + (p - 1) - j = m := by
    have hdm : m = n * p + r := by
      have h := Nat.div_add_mod m p
      calc m = p * (m / p) + m % p := h.symm
        _ = (m / p) * p + m % p := by rw [mul_comm]
    omega
  rwa [hidx] at heq

private lemma cartierTrace_X_pow_mul_X_pow {k : Type*} [CommRing k] (p : ℕ) [Fact p.Prime]
    (i j : ℕ) (hi : i < p) (hj : j < p) :
    cartierTrace p ((X : Polynomial k) ^ i * X ^ j) = if i + j = p - 1 then 1 else 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [← pow_add]
  ext n
  rw [coeff_cartierTrace, Polynomial.coeff_X_pow]
  by_cases hij : i + j = p - 1
  · rw [if_pos hij, Polynomial.coeff_one]
    by_cases hn : n = 0
    · subst hn; simp [hij]
    · rw [if_neg hn, if_neg]
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have : p ≤ n * p := Nat.le_mul_of_pos_left p hn1
      omega
  · rw [if_neg hij, Polynomial.coeff_zero, if_neg]
    intro heq
    by_cases hn : n = 0
    · subst hn; simp at heq; exact hij heq.symm
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have : p ≤ n * p := Nat.le_mul_of_pos_left p hn1
      omega

private lemma f_finite_field_duality (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [ExpChar k p]
    [Module.Finite k (FPush k p)] :
    letI : Module (FPush k p) (FPush k p →ₗ[k] k) := frobUpperShriekModule k p
    Nonempty ((FPush k p →ₗ[k] k) ≃ₗ[FPush k p] FPush k p) := by
  letI : Module (FPush k p) (FPush k p →ₗ[k] k) := frobUpperShriekModule k p
  haveI : Module.Finite k (FPush k p →ₗ[k] k) := by
    change Module.Finite k (Module.Dual k (FPush k p))
    infer_instance
  have hfin_k : Module.finrank k (FPush k p →ₗ[k] k) = Module.finrank k (FPush k p) :=
    Subspace.dual_finrank_eq
  have hpos : 0 < Module.finrank k (FPush k p) := Module.finrank_pos
  haveI : IsScalarTower k (FPush k p) (FPush k p →ₗ[k] k) :=
    { smul_assoc := fun r a φ => by
        ext x
        show φ ((algebraMap k (FPush k p) r * a) * x) = r • φ (a * x)
        rw [mul_assoc, ← Algebra.smul_def, map_smul] }
  have htower : Module.finrank k (FPush k p) *
      Module.finrank (FPush k p) (FPush k p →ₗ[k] k) =
      Module.finrank k (FPush k p →ₗ[k] k) :=
    Module.finrank_mul_finrank k (FPush k p) (FPush k p →ₗ[k] k)
  have hrank1 : Module.finrank (FPush k p) (FPush k p →ₗ[k] k) = 1 := by
    rw [hfin_k] at htower
    nlinarith
  haveI : Module.Finite (FPush k p) (FPush k p →ₗ[k] k) :=
    Module.Finite.of_restrictScalars_finite k (FPush k p) (FPush k p →ₗ[k] k)
  have e : (FPush k p →ₗ[k] k) ≃ₗ[FPush k p] (Fin 1 → FPush k p) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [hrank1])
  exact ⟨e.trans (LinearEquiv.funUnique (Fin 1) (FPush k p) (FPush k p))⟩

end OMA.S_mo_32726

theorem OMA.solution : type_of% @OMA.S_mo_32726.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p _ k _ _ _
    exact f_finite_field_duality p k
  · intro p _ k _ f g
    exact cartierTrace_expandP_mul p g f
  · intro p _ k _ f h
    exact cartierTrace_nondegenerate p f h
  · intro p _ k _ φ hφ
    let f : Polynomial k := ∑ i ∈ Finset.range p, expandP k p (φ (X ^ (p - 1 - i))) * X ^ i
    refine ⟨f, ?_, ?_⟩
    · intro h
      have hdecomp : h = ∑ j ∈ Finset.range p,
          expandP k p (cartierTrace p (h * X ^ (p - 1 - j))) * X ^ j := by
        ext m
        have hp : 0 < p := (Fact.out : p.Prime).pos
        rw [Polynomial.finset_sum_coeff]
        let r := m % p
        have hr : r < p := Nat.mod_lt m hp
        have hr_mem : r ∈ Finset.range p := Finset.mem_range.mpr hr
        rw [Finset.sum_eq_single r]
        · rw [Polynomial.coeff_mul_X_pow']
          have hrm : r ≤ m := Nat.mod_le m p
          rw [if_pos hrm]
          have hq : m - r = (m / p) * p := by
            have := Nat.div_add_mod m p
            have hmul : (m / p) * p = p * (m / p) := mul_comm _ _
            omega
          have hexp : ∀ (u : Polynomial k) (q : ℕ),
              (expandP k p u).coeff (q * p) = u.coeff q := by
            intro u q
            unfold expandP
            change (u.eval₂ C (X ^ p)).coeff (q * p) = u.coeff q
            rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.finsetSum_coeff]
            by_cases hmem : q ∈ u.support
            · rw [Finset.sum_eq_single q]
              · rw [Polynomial.coeff_C_mul, ← pow_mul, mul_comm p q, Polynomial.coeff_X_pow]
                simp
              · intro s _ hsq
                rw [Polynomial.coeff_C_mul, ← pow_mul, mul_comm p s, Polynomial.coeff_X_pow]
                rw [if_neg]
                · ring
                · intro heq
                  exact hsq (Nat.eq_of_mul_eq_mul_right hp heq).symm
              · intro h; exact absurd hmem h
            · rw [Finset.sum_eq_zero]
              · exact (Polynomial.notMem_support_iff.mp hmem).symm
              · intro s hs
                have hsq : s ≠ q := by intro heq; exact hmem (heq ▸ hs)
                rw [Polynomial.coeff_C_mul, ← pow_mul, mul_comm p s, Polynomial.coeff_X_pow]
                rw [if_neg]
                · ring
                · intro heq
                  exact hsq (Nat.eq_of_mul_eq_mul_right hp heq).symm
          rw [hq, hexp, coeff_cartierTrace, Polynomial.coeff_mul_X_pow']
          have hle : p - 1 - r ≤ m / p * p + (p - 1) := by omega
          rw [if_pos hle]
          congr 1
          have := Nat.div_add_mod m p
          omega
        · intro j hj hjr
          rw [Finset.mem_range] at hj
          rw [Polynomial.coeff_mul_X_pow']
          split_ifs with hjm
          · have hndvd : ¬ p ∣ (m - j) := by
              intro hdvd
              have h1 : (m - j) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
              have h2 : m % p = j := by
                rcases hdvd with ⟨t, ht⟩
                have hmeq : m = p * t + j := by omega
                rw [hmeq, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
              exact hjr h2.symm
            have hexp0 : ∀ (u : Polynomial k) (d : ℕ), ¬ p ∣ d →
                (expandP k p u).coeff d = 0 := by
              intro u d hd
              unfold expandP
              change (u.eval₂ C (X ^ p)).coeff d = 0
              rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.finsetSum_coeff]
              apply Finset.sum_eq_zero
              intro s _
              rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow, if_neg]
              · ring
              · intro heq; exact hd ⟨s, heq⟩
            exact hexp0 _ _ hndvd
          · rfl
        · intro h; exact absurd hr_mem h
      have hcalc1 : φ h = ∑ j ∈ Finset.range p,
          cartierTrace p (h * X ^ (p - 1 - j)) * φ (X ^ j) := by
        conv_lhs => rw [hdecomp]
        rw [map_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        exact hφ _ _
      have hcalc2 : cartierTrace p (f * h) = ∑ j ∈ Finset.range p,
          cartierTrace p (h * X ^ (p - 1 - j)) * φ (X ^ j) := by
        have hfh : f * h = ∑ j ∈ Finset.range p,
            expandP k p (cartierTrace p (h * X ^ (p - 1 - j))) * (f * X ^ j) := by
          conv_lhs => rw [hdecomp]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro j _
          ring
        rw [hfh]
        have hadd : ∀ (S : Finset ℕ) (F : ℕ → Polynomial k),
            cartierTrace p (∑ j ∈ S, F j) = ∑ j ∈ S, cartierTrace p (F j) := by
          intro S F
          ext n
          rw [coeff_cartierTrace, Polynomial.finset_sum_coeff, Polynomial.finset_sum_coeff]
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [coeff_cartierTrace]
        rw [hadd]
        refine Finset.sum_congr rfl ?_
        intro j hj
        rw [Finset.mem_range] at hj
        rw [cartierTrace_expandP_mul]
        congr 1
        dsimp only [f]
        rw [Finset.sum_mul, hadd]
        have hi_mem : p - 1 - j ∈ Finset.range p := by
          rw [Finset.mem_range]; omega
        rw [Finset.sum_eq_single (p - 1 - j)]
        · rw [mul_assoc, cartierTrace_expandP_mul,
            cartierTrace_X_pow_mul_X_pow p (p - 1 - j) j (by omega) hj,
            if_pos (by omega), mul_one]
          congr 2; omega
        · intro i hi hne
          rw [Finset.mem_range] at hi
          rw [mul_assoc, cartierTrace_expandP_mul,
            cartierTrace_X_pow_mul_X_pow p i j hi hj,
            if_neg (by omega), mul_zero]
        · intro h; exact absurd hi_mem h
      rw [hcalc1, hcalc2]
    · intro g hg
      have hdiff : ∀ j < p, cartierTrace p ((g - f) * X ^ j) = 0 := by
        intro j hj
        have hsub : cartierTrace p ((g - f) * X ^ j) =
            cartierTrace p (g * X ^ j) - cartierTrace p (f * X ^ j) := by
          ext n
          simp only [coeff_cartierTrace, Polynomial.coeff_sub, sub_mul]
        rw [hsub, ← hg (X ^ j)]
        have hfg : cartierTrace p (f * X ^ j) = φ (X ^ j) := by
          dsimp only [f]
          have hadd : ∀ (S : Finset ℕ) (F : ℕ → Polynomial k),
              cartierTrace p (∑ i ∈ S, F i) = ∑ i ∈ S, cartierTrace p (F i) := by
            intro S F
            ext n
            rw [coeff_cartierTrace, Polynomial.finset_sum_coeff, Polynomial.finset_sum_coeff]
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [coeff_cartierTrace]
          rw [Finset.sum_mul, hadd]
          have hi_mem : p - 1 - j ∈ Finset.range p := by
            rw [Finset.mem_range]; omega
          rw [Finset.sum_eq_single (p - 1 - j)]
          · rw [mul_assoc, cartierTrace_expandP_mul,
              cartierTrace_X_pow_mul_X_pow p (p - 1 - j) j (by omega) hj,
              if_pos (by omega), mul_one]
            congr 2; omega
          · intro i hi hne
            rw [Finset.mem_range] at hi
            rw [mul_assoc, cartierTrace_expandP_mul,
              cartierTrace_X_pow_mul_X_pow p i j hi hj,
              if_neg (by omega), mul_zero]
          · intro h; exact absurd hi_mem h
        rw [hfg, sub_self]
      exact sub_eq_zero.mp (cartierTrace_nondegenerate p (g - f) hdiff)
