import OMAStatements.S_mo_199185
open OMA.S_mo_199185
open Polynomial

lemma oma_reverse_degree (p : ℤ[X]) (hp : p ≠ 0) :
    p.reverse.natDegree = p.natDegree - p.natTrailingDegree := by
  have ht := p.natTrailingDegree_le_natDegree
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_reverse]
    by_cases h : n ≤ p.natDegree
    · rw [revAt_le h]
      apply coeff_eq_zero_of_lt_natTrailingDegree
      omega
    · rw [revAt_eq_self_of_lt (by omega : p.natDegree < n)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [coeff_reverse, revAt_le (by omega : p.natDegree - p.natTrailingDegree ≤ p.natDegree)]
    rw [show p.natDegree - (p.natDegree - p.natTrailingDegree) = p.natTrailingDegree by omega]
    exact coeff_natTrailingDegree_ne_zero.mpr hp

lemma oma_reverse_factor (p : ℤ[X]) (hp : p ≠ 0) :
    X ^ p.natTrailingDegree * p.reverse.reverse = p := by
  have ht := p.natTrailingDegree_le_natDegree
  ext n
  by_cases hn : p.natTrailingDegree ≤ n
  · let j := n - p.natTrailingDegree
    have hj : j + p.natTrailingDegree = n := by dsimp [j]; omega
    rw [← hj, coeff_X_pow_mul, coeff_reverse, oma_reverse_degree p hp]
    by_cases hd : n ≤ p.natDegree
    · rw [revAt_le (by dsimp [j]; omega), coeff_reverse, revAt_le (by omega)]
      congr 1
      dsimp [j]
      omega
    · rw [revAt_eq_self_of_lt (by dsimp [j]; omega : p.natDegree - p.natTrailingDegree < j)]
      rw [coeff_eq_zero_of_natDegree_lt (by rw [oma_reverse_degree p hp]; dsimp [j]; omega),
        coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [mul_comm, coeff_mul_X_pow', if_neg hn,
      coeff_eq_zero_of_lt_natTrailingDegree (by omega : n < p.natTrailingDegree)]

lemma oma_cast : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by
  ext z
  change algebraMap ℚ ℂ (z : ℚ) = (z : ℂ)
  exact map_intCast (algebraMap ℚ ℂ) z

lemma oma_factor (f : ℤ[X]) (hf : f ≠ 0) :
    (f.map (Int.castRingHom ℂ)) =
      X ^ f.natTrailingDegree * (removeZeroRoots f).map (algebraMap ℚ ℂ) := by
  rw [removeZeroRoots, map_map, oma_cast]
  conv_lhs => rw [← oma_reverse_factor f hf]
  rw [Polynomial.map_mul, Polynomial.map_pow, map_X]

lemma oma_nonzero (f : ℤ[X]) (hf : f ≠ 0) :
    ((removeZeroRoots f).map (algebraMap ℚ ℂ)).coeff 0 ≠ 0 := by
  rw [removeZeroRoots, map_map, oma_cast, coeff_map, coeff_zero_reverse]
  intro h
  have hh : ((f.reverse.leadingCoeff : ℤ) : ℂ) = (0 : ℂ) := h
  have hzero : f.reverse.leadingCoeff = 0 := by exact_mod_cast hh
  exact hf (reverse_eq_zero.mp (not_ne_iff.mp (fun h => (leadingCoeff_ne_zero.mpr h) hzero)))

lemma oma_root_mul (g : ℂ[X]) (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (X ^ m * g).IsRoot z ↔ g.IsRoot z := by
  simp [IsRoot.def, hz]

lemma oma_root_derivative_mul (g : ℂ[X]) (m : ℕ) {z : ℂ} (hz : z ≠ 0)
    (hg : g.IsRoot z) : (X ^ m * g).derivative.IsRoot z ↔ g.derivative.IsRoot z := by
  simp [derivative_mul, IsRoot.def, IsRoot.def.mp hg, hz]

lemma oma_common (p q : ℂ[X]) :
    ¬ IsCoprime p q ↔ ∃ z, p.IsRoot z ∧ q.IsRoot z := by
  classical
  constructor
  · intro h
    let r := EuclideanDomain.gcd p q
    have hr : r.degree ≠ 0 := by
      intro hd
      exact h (EuclideanDomain.gcd_isUnit_iff.mp (isUnit_iff_degree_eq_zero.mpr hd))
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root r hr
    exact ⟨z, hz.dvd (EuclideanDomain.gcd_dvd_left p q),
      hz.dvd (EuclideanDomain.gcd_dvd_right p q)⟩
  · rintro ⟨z, h₁, h₂⟩ ⟨a, b, hab⟩
    have hh := congrArg (eval z) hab
    simp [IsRoot.def.mp h₁, IsRoot.def.mp h₂] at hh

lemma oma_resultant (g : ℚ[X]) (hg : g ≠ 0) (t : ℂ) (ht : t ≠ 0) :
    aeval t ((g.map C).resultant ((g.map C).comp (C (X : ℚ[X]) * X))) = 0 ↔
      ∃ b : ℂ, (g.map (algebraMap ℚ ℂ)).IsRoot b ∧
        (g.map (algebraMap ℚ ℂ)).IsRoot (t * b) := by
  let e : ℚ[X] →+* ℂ := eval₂RingHom (algebraMap ℚ ℂ) t
  let G := g.map (algebraMap ℚ ℂ)
  have he : e.comp C = algebraMap ℚ ℂ := by ext a; simp [e]
  have h₁ : (g.map C).map e = G := by rw [map_map, he]
  have h₂ : ((g.map C).comp (C (X : ℚ[X]) * X)).map e = G.comp (C t * X) := by
    rw [map_comp, h₁, Polynomial.map_mul, map_C, map_X]
    simp [e]
  have hdeg₁ : (g.map C : ℚ[X][X]).natDegree = G.natDegree := by
    simp [G, natDegree_map]
  have hdeg₂ : ((g.map C).comp (C (X : ℚ[X]) * X)).natDegree =
      (G.comp (C t * X)).natDegree := by
    simp [natDegree_comp, hdeg₁, natDegree_C_mul (show (X : ℚ[X]) ≠ 0 by simp), natDegree_C_mul ht]
  change e ((g.map C).resultant ((g.map C).comp (C (X : ℚ[X]) * X))) = 0 ↔ _
  rw [← resultant_map_map, h₁, h₂, hdeg₁, hdeg₂, resultant_eq_zero_iff]
  have hG : G ≠ 0 := by simpa [G] using hg
  rw [and_iff_right (Or.inl hG), oma_common _ _]
  simp only [IsRoot.def, eval_comp, eval_mul, eval_C, eval_X, G]

lemma oma_field_bound (P : ℚ[X]) (hP : P.Monic) (a b : ℂ)
    (ha : aeval a P = 0) (hb : aeval b P = 0)
    (k : ℕ) (hk : 0 < k) (h : IsPrimitiveRoot (a / b) k) :
    k.totient ≤ P.natDegree ^ 2 := by
  let A := IntermediateField.adjoin ℚ ({a} : Set ℂ)
  let B := IntermediateField.adjoin (↥A) ({b} : Set ℂ)
  have ia : IsIntegral ℚ a := ⟨P, hP, ha⟩
  have ib : IsIntegral ℚ b := ⟨P, hP, hb⟩
  have ib' : IsIntegral (↥A) b := ib.tower_top
  let : FiniteDimensional ℚ (↥A) := IntermediateField.adjoin.finiteDimensional ia
  let : FiniteDimensional (↥A) (↥B) := IntermediateField.adjoin.finiteDimensional ib'
  let : FiniteDimensional ℚ (↥B) := FiniteDimensional.trans ℚ (↥A) (↥B)
  have da : Module.finrank ℚ (↥A) ≤ P.natDegree := by
    change Module.finrank ℚ (↥(IntermediateField.adjoin ℚ ({a} : Set ℂ))) ≤ _
    rw [IntermediateField.adjoin.finrank ia]
    exact natDegree_le_of_dvd (minpoly.dvd ℚ a ha) hP.ne_zero
  have db : Module.finrank (↥A) (↥B) ≤ P.natDegree := by
    change Module.finrank (↥A) (↥(IntermediateField.adjoin (↥A) ({b} : Set ℂ))) ≤ _
    rw [IntermediateField.adjoin.finrank ib']
    have hv : aeval b (P.map (algebraMap ℚ (↥A))) = 0 := by
      rwa [aeval_map_algebraMap]
    rw [← natDegree_map (algebraMap ℚ (↥A)) (p := P)]
    exact natDegree_le_of_dvd (minpoly.dvd (↥A) b hv) (hP.map _).ne_zero
  let a' : A := ⟨a, IntermediateField.mem_adjoin_simple_self ℚ a⟩
  let b' : B := ⟨b, IntermediateField.mem_adjoin_simple_self (↥A) b⟩
  let z : B := algebraMap (↥A) (↥B) a' / b'
  let e : (↥B) →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ (↥B) ℂ
  have he : e z = a / b := by
    change algebraMap (↥B) ℂ (algebraMap (↥A) (↥B) a' / b') = _
    rw [map_div₀, ← IsScalarTower.algebraMap_apply]
    rfl
  calc
    k.totient = (cyclotomic k ℚ).natDegree := (natDegree_cyclotomic k ℚ).symm
    _ = (minpoly ℚ z).natDegree := by
      rw [cyclotomic_eq_minpoly_rat h hk, ← he, minpoly.algHom_eq e e.injective]
    _ ≤ Module.finrank ℚ (↥B) := minpoly.natDegree_le z
    _ = Module.finrank ℚ (↥A) * Module.finrank (↥A) (↥B) :=
      (Module.finrank_mul_finrank ℚ (↥A) (↥B)).symm
    _ ≤ P.natDegree ^ 2 := by simpa [pow_two] using Nat.mul_le_mul da db

lemma oma_totient (n : ℕ) :
    n ≤ 2 * n.totient ^ 2 ∧ (¬ 2 ∣ n → n ≤ n.totient ^ 2) := by
  induction n using Nat.recOnPrimePow with
  | zero => simp
  | one => simp
  | prime_pow_mul a p j hp hpa hj ih =>
    have hcop := (hp.coprime_iff_not_dvd.mpr hpa).pow_left j
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp hj, mul_pow, mul_pow]
    have ht : p ^ (j - 1) ≤ (p ^ (j - 1)) ^ 2 := by
      have hh : 0 < p ^ (j - 1) := pow_pos hp.pos _
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ hh
    have hj' : j - 1 + 1 = j := by omega
    have he : p ^ j = p ^ (j - 1) * p := by
      conv_lhs => rw [← hj', pow_succ]
    by_cases h : p = 2
    · have hodd : ¬ 2 ∣ a := by simpa [h] using hpa
      have htwo : 2 ∣ p ^ j * a := by
        rw [he, h]
        exact dvd_mul_of_dvd_left (dvd_mul_left 2 _) _
      constructor
      · calc
          p ^ j * a = 2 * (p ^ (j - 1) * a) := by rw [he, h]; ring
          _ ≤ 2 * ((p ^ (j - 1)) ^ 2 * a.totient ^ 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul ht (ih.2 hodd))
          _ = 2 * ((p ^ (j - 1)) ^ 2 * (p - 1) ^ 2 * a.totient ^ 2) := by simp [h]
      · intro hh
        exact (hh htwo).elim
    · have hp' : p ≤ (p - 1) ^ 2 := by
        have hpp := hp.two_le
        have hh : 2 ≤ p - 1 := by omega
        calc
          p ≤ 2 * (p - 1) := by omega
          _ ≤ (p - 1) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hh
      have hpow : p ^ j ≤ (p ^ (j - 1)) ^ 2 * (p - 1) ^ 2 := by
        rw [he]
        exact Nat.mul_le_mul ht hp'
      constructor
      · calc
          p ^ j * a ≤ ((p ^ (j - 1)) ^ 2 * (p - 1) ^ 2) * (2 * a.totient ^ 2) :=
            Nat.mul_le_mul hpow ih.1
          _ = 2 * ((p ^ (j - 1)) ^ 2 * (p - 1) ^ 2 * a.totient ^ 2) := by ring
      · intro hodd
        exact Nat.mul_le_mul hpow (ih.2 fun hh => hodd (dvd_mul_of_dvd_right hh _))

theorem OMA.solution : type_of% @OMA.S_mo_199185.main := by
  intro f count hf
  let g := removeZeroRoots f
  let G := g.map (algebraMap ℚ ℂ)
  let P := f.map (Int.castRingHom ℚ)
  let F := f.map (Int.castRingHom ℂ)
  have hP : P.Monic := hf.map _
  have hF : F = X ^ f.natTrailingDegree * G := oma_factor f hf.ne_zero
  have hzero : ¬ G.IsRoot 0 := by
    intro h
    apply oma_nonzero f hf.ne_zero
    change G.eval 0 = 0 at h
    change G.coeff 0 = 0
    rwa [coeff_zero_eq_eval_zero]
  have hg : g ≠ 0 := by
    intro h
    apply hzero
    simp [G, h, IsRoot.def]
  have hroot {z : ℂ} (hz : z ≠ 0) : F.IsRoot z ↔ G.IsRoot z := by
    rw [hF, oma_root_mul _ _ hz]
  have hder {z : ℂ} (hz : z ≠ 0) (h : G.IsRoot z) :
      F.derivative.IsRoot z ↔ G.derivative.IsRoot z := by
    rw [hF, oma_root_derivative_mul _ _ hz h]
  have hrat {z : ℂ} (h : F.IsRoot z) : aeval z P = 0 := by
    rw [← eval_map_algebraMap, show P.map (algebraMap ℚ ℂ) = F by rw [map_map, oma_cast]]
    exact h
  have hrep : ¬ Squarefree g ↔ ∃ z, G.IsRoot z ∧ G.derivative.IsRoot z := by
    rw [← PerfectField.separable_iff_squarefree, ← separable_map (algebraMap ℚ ℂ)]
    exact oma_common G G.derivative
  have hres {t : ℂ} (ht : t ≠ 0) :
      aeval t (rootQuotientPolynomial f) = 0 ↔
        ∃ b, G.IsRoot b ∧ G.IsRoot (t * b) := oma_resultant g hg t ht
  change (∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ F.IsRoot a ∧ F.IsRoot b ∧
    (a ≠ b ∨ (count = true ∧ F.derivative.IsRoot a)) ∧
    ∃ k : ℕ, 0 < k ∧ (a / b) ^ k = 1) ↔ _
  constructor
  · rintro ⟨a, b, ha, hb, hfa, hfb, hab, n, hn, hpow⟩
    by_cases he : a = b
    · have h := hab.resolve_left (not_not_intro he)
      exact Or.inl ⟨h.1, hrep.mpr
        ⟨a, (hroot ha).mp hfa, (hder ha ((hroot ha).mp hfa)).mp h.2⟩⟩
    · right
      let k := orderOf (a / b)
      have hk : 0 < k := (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow⟩).orderOf_pos
      have hk₁ : k ≠ 1 := by
        intro h
        exact he ((div_eq_one_iff_eq hb).mp (orderOf_eq_one_iff.mp h))
      have hp : IsPrimitiveRoot (a / b) k := IsPrimitiveRoot.orderOf _
      have htot := oma_field_bound P hP a b (hrat hfa) (hrat hfb) k hk hp
      have hdeg : P.natDegree ≤ f.natDegree := natDegree_map_le
      have hbound : k ≤ 2 * f.natDegree ^ 4 := calc
        k ≤ 2 * k.totient ^ 2 := (oma_totient k).1
        _ ≤ 2 * (f.natDegree ^ 2) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (htot.trans (Nat.pow_le_pow_left hdeg 2)) 2)
        _ = 2 * f.natDegree ^ 4 := by ring
      refine ⟨k, by omega, hbound, ?_⟩
      rw [cyclotomic_eq_minpoly_rat hp hk]
      apply minpoly.dvd
      apply (hres (div_ne_zero ha hb)).mpr
      exact ⟨b, (hroot hb).mp hfb, by
        rwa [div_mul_cancel₀ _ hb, ← hroot ha]⟩
  · rintro (⟨hc, hs⟩ | ⟨k, hk, _, hd⟩)
    · obtain ⟨z, hz, hdz⟩ := hrep.mp hs
      have hz₀ : z ≠ 0 := fun h => hzero (h ▸ hz)
      exact ⟨z, z, hz₀, hz₀, (hroot hz₀).mpr hz, (hroot hz₀).mpr hz,
        Or.inr ⟨hc, (hder hz₀ hz).mpr hdz⟩, 1, by decide, by simp [hz₀]⟩
    · let t := Complex.exp (2 * ↑Real.pi * Complex.I / ↑k)
      have hp : IsPrimitiveRoot t k := Complex.isPrimitiveRoot_exp k (by omega)
      have ht : t ≠ 0 := hp.ne_zero (by omega)
      rw [cyclotomic_eq_minpoly_rat hp (by omega)] at hd
      obtain ⟨b, hb, hab⟩ := (hres ht).mp (minpoly.dvd_iff.mp hd)
      have hb₀ : b ≠ 0 := fun h => hzero (h ▸ hb)
      have ha₀ : t * b ≠ 0 := mul_ne_zero ht hb₀
      have hq : t * b / b = t := mul_div_cancel_right₀ _ hb₀
      refine ⟨t * b, b, ha₀, hb₀, (hroot ha₀).mpr hab, (hroot hb₀).mpr hb, Or.inl ?_,
        k, by omega, hq.symm ▸ hp.pow_eq_one⟩
      intro h
      exact hp.ne_one (by omega) (by rw [← hq, h, div_self hb₀])
