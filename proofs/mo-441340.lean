import OMAStatements.S_mo_441340

namespace OMA.S_mo_441340.Aux

open OMA.S_mo_441340 Polynomial

section QuotientIso

lemma quotient_iso (p : ℕ) [Fact p.Prime] (t u : ℤ) :
    Nonempty ((AdjoinRoot (quadratic t u) ⧸
      Ideal.span ({(p : AdjoinRoot (quadratic t u))} : Set (AdjoinRoot (quadratic t u)))) ≃+*
      AdjoinRoot (quadratic (t : ZMod p) (u : ZMod p))) := by
  let fZ := quadratic t u
  let fp := quadratic (t : ZMod p) (u : ZMod p)
  let O := AdjoinRoot fZ
  let A := AdjoinRoot fp
  let ι : ℤ →+* A := (AdjoinRoot.of fp).comp (Int.castRingHom (ZMod p))
  have hφ₀_root : eval₂ ι (AdjoinRoot.root fp) fZ = 0 := by
    have hr : eval₂ (AdjoinRoot.of fp) (AdjoinRoot.root fp) fp = 0 := AdjoinRoot.eval₂_root fp
    change eval₂ (AdjoinRoot.of fp) (AdjoinRoot.root fp) (X ^ 2 - C (t : ZMod p) * X + C (u : ZMod p)) = 0 at hr
    rw [eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_C, eval₂_X] at hr
    change eval₂ ι (AdjoinRoot.root fp) (X ^ 2 - C t * X + C u) = 0
    rw [eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_C, eval₂_X]
    simpa [ι] using hr
  let φ₀ : O →+* A := AdjoinRoot.lift ι (AdjoinRoot.root fp) hφ₀_root
  have hφ₀_p : ∀ z ∈ ({(p : O)} : Set O), φ₀ z = 0 := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    change φ₀ (AdjoinRoot.of fZ (p : ℤ)) = 0
    rw [AdjoinRoot.lift_of]
    change AdjoinRoot.of fp ((p : ℤ) : ZMod p) = 0
    rw [Int.cast_natCast, ZMod.natCast_self, map_zero]
  let I : Ideal O := Ideal.span {(p : O)}
  let φ : (O ⧸ I) →+* A := Ideal.Quotient.lift I φ₀ (fun z hz => by
    rw [Ideal.mem_span_singleton] at hz
    rcases hz with ⟨c, rfl⟩
    rw [map_mul, hφ₀_p (p : O) rfl, zero_mul])
  let mkO : O →+* (O ⧸ I) := Ideal.Quotient.mk I
  let j₀ : ℤ →+* (O ⧸ I) := mkO.comp (AdjoinRoot.of fZ)
  have hj₀_p : ∀ z ∈ Ideal.span ({(p : ℤ)} : Set ℤ), j₀ z = 0 := by
    intro z hz
    rw [Ideal.mem_span_singleton] at hz
    rcases hz with ⟨c, rfl⟩
    rw [map_mul]
    have hp0 : j₀ (p : ℤ) = 0 := by
      change Ideal.Quotient.mk I (p : O) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    rw [hp0, zero_mul]
  let j₁ : (ℤ ⧸ Ideal.span ({(p : ℤ)} : Set ℤ)) →+* (O ⧸ I) :=
    Ideal.Quotient.lift (Ideal.span ({(p : ℤ)} : Set ℤ)) j₀ hj₀_p
  let eZ : (ℤ ⧸ Ideal.span ({(p : ℤ)} : Set ℤ)) ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
  let j : ZMod p →+* (O ⧸ I) := j₁.comp eZ.symm.toRingHom
  have hj_int : ∀ n : ℤ, j (n : ZMod p) = mkO (AdjoinRoot.of fZ n) := by
    intro n
    have heZ_n : eZ (Ideal.Quotient.mk (Ideal.span ({(p : ℤ)} : Set ℤ)) n) = (n : ZMod p) := by
      simp
    have hsymm : eZ.symm (n : ZMod p) = Ideal.Quotient.mk (Ideal.span ({(p : ℤ)} : Set ℤ)) n := by
      rw [← heZ_n, RingEquiv.symm_apply_apply]
    change j₁ (eZ.symm (n : ZMod p)) = mkO (AdjoinRoot.of fZ n)
    rw [hsymm]
    rfl
  have hψ_root : eval₂ j (mkO (AdjoinRoot.root fZ)) fp = 0 := by
    simp only [fp, quadratic, eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X]
    rw [hj_int t, hj_int u, ← map_pow, ← map_mul, ← map_sub, ← map_add]
    have hr : eval₂ (AdjoinRoot.of fZ) (AdjoinRoot.root fZ) (X ^ 2 - C t * X + C u) = 0 :=
      AdjoinRoot.eval₂_root fZ
    simp only [eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X] at hr
    rw [hr, map_zero]
  let ψ : A →+* (O ⧸ I) := AdjoinRoot.lift j (mkO (AdjoinRoot.root fZ)) hψ_root
  have hφψ : φ.comp ψ = RingHom.id A := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro c
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.id_comp]
      change φ (ψ (AdjoinRoot.of fp c)) = AdjoinRoot.of fp c
      rw [AdjoinRoot.lift_of]
      have hc : c = ((c.val : ℤ) : ZMod p) := by simp
      rw [hc, hj_int (c.val : ℤ)]
      change φ₀ (AdjoinRoot.of fZ (c.val : ℤ)) = AdjoinRoot.of fp ((c.val : ℤ) : ZMod p)
      rw [AdjoinRoot.lift_of]
      rfl
    · rw [RingHom.comp_apply, RingHom.id_apply]
      change φ (ψ (AdjoinRoot.root fp)) = AdjoinRoot.root fp
      rw [AdjoinRoot.lift_root]
      change φ₀ (AdjoinRoot.root fZ) = AdjoinRoot.root fp
      rw [AdjoinRoot.lift_root]
  have hψφ : ψ.comp φ = RingHom.id (O ⧸ I) := by
    apply Ideal.Quotient.ringHom_ext
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro n
      change ψ (φ (mkO (AdjoinRoot.of fZ n))) = mkO (AdjoinRoot.of fZ n)
      change ψ (φ₀ (AdjoinRoot.of fZ n)) = mkO (AdjoinRoot.of fZ n)
      rw [AdjoinRoot.lift_of]
      change ψ (AdjoinRoot.of fp (n : ZMod p)) = mkO (AdjoinRoot.of fZ n)
      rw [AdjoinRoot.lift_of, hj_int n]
    · change ψ (φ (mkO (AdjoinRoot.root fZ))) = mkO (AdjoinRoot.root fZ)
      change ψ (φ₀ (AdjoinRoot.root fZ)) = mkO (AdjoinRoot.root fZ)
      rw [AdjoinRoot.lift_root]
      rw [AdjoinRoot.lift_root]
  exact ⟨{
    toFun := φ
    invFun := ψ
    left_inv := fun x => RingHom.congr_fun hψφ x
    right_inv := fun x => RingHom.congr_fun hφψ x
    map_mul' := map_mul φ
    map_add' := map_add φ
  }⟩

end QuotientIso

section PolyStructure

lemma quadratic_natDegree {R : Type*} [CommRing R] [Nontrivial R] (t u : R) :
    (quadratic t u).natDegree = 2 := by
  unfold quadratic
  compute_degree!

lemma quadratic_monic {R : Type*} [CommRing R] [Nontrivial R] (t u : R) :
    (quadratic t u).Monic := by
  unfold quadratic Monic
  have h : X ^ 2 - C t * X + C u = (C u - C t * X) + X ^ 2 := by ring
  have hdeg : (C u - C t * X).degree < (X ^ 2 : R[X]).degree := by
    compute_degree!
  rw [h, leadingCoeff_add_of_degree_lt hdeg]
  simp

lemma quadratic_eval {R : Type*} [CommRing R] (t u x : R) :
    (quadratic t u).eval x = x ^ 2 - t * x + u := by
  simp [quadratic]

lemma linear_rep {p : ℕ} [Fact p.Prime] (t u : ZMod p)
    (a : AdjoinRoot (quadratic t u)) :
    ∃ c₀ c₁ : ZMod p,
      a = AdjoinRoot.of (quadratic t u) c₀ +
        AdjoinRoot.of (quadratic t u) c₁ * AdjoinRoot.root (quadratic t u) := by
  let f := quadratic t u
  have hf_monic : f.Monic := quadratic_monic t u
  have hf_deg : f.natDegree = 2 := quadratic_natDegree t u
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective a
  let Q := P %ₘ f
  have hQ_mk : AdjoinRoot.mk f P = AdjoinRoot.mk f Q := by
    rw [AdjoinRoot.mk_eq_mk]
    have hdiv : P - Q = f * (P /ₘ f) := by
      have h := modByMonic_add_div P f
      dsimp only [Q]
      linear_combination -h
    rw [hdiv]
    exact dvd_mul_right f (P /ₘ f)
  have hf_ne_one : f ≠ 1 := by
    intro h1
    have := congr_arg natDegree h1
    simp [hf_deg] at this
  have hQ_deg : Q.natDegree < 2 := by
    rw [← hf_deg]
    exact natDegree_modByMonic_lt P hf_monic hf_ne_one
  have hQ_eq : Q = C (Q.coeff 0) + C (Q.coeff 1) * X := by
    ext n
    rcases lt_trichotomy n 1 with hn0 | rfl | hn1
    · have hn : n = 0 := by omega
      subst hn; simp
    · simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp only [coeff_add, coeff_C, coeff_C_mul_X]
      split_ifs <;> simp_all <;> omega
  refine ⟨Q.coeff 0, Q.coeff 1, ?_⟩
  change AdjoinRoot.mk f P = AdjoinRoot.of f (Q.coeff 0) + AdjoinRoot.of f (Q.coeff 1) * AdjoinRoot.root f
  rw [hQ_mk, hQ_eq]
  simp [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]

lemma linear_rep_unique {p : ℕ} [Fact p.Prime] (t u : ZMod p) (c₀ c₁ : ZMod p)
    (h : AdjoinRoot.of (quadratic t u) c₀ +
      AdjoinRoot.of (quadratic t u) c₁ * AdjoinRoot.root (quadratic t u) = 0) :
    c₀ = 0 ∧ c₁ = 0 := by
  let f := quadratic t u
  have hmk : AdjoinRoot.mk f (C c₀ + C c₁ * X) = 0 := by
    simpa [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X] using h
  rw [AdjoinRoot.mk_eq_zero] at hmk
  have hzero : C c₀ + C c₁ * X = 0 := by
    by_contra hne
    have hle := natDegree_le_of_dvd hmk hne
    have hlt : (C c₀ + C c₁ * X).natDegree ≤ 1 := by compute_degree!
    have hf_deg : f.natDegree = 2 := quadratic_natDegree t u
    omega
  constructor
  · have := congr_arg (fun q => q.coeff 0) hzero
    simpa using this
  · have := congr_arg (fun q => q.coeff 1) hzero
    simpa using this

lemma quadratic_factor_of_root {R : Type*} [CommRing R] {t u x : R}
    (hx : x ^ 2 - t * x + u = 0) :
    quadratic t u = (X - C x) * (X - C (t - x)) := by
  have hu : u = t * x - x ^ 2 := by linear_combination hx
  rw [quadratic, hu]
  simp only [map_sub, map_mul, map_pow]
  ring

lemma irreducible_of_no_root {p : ℕ} [Fact p.Prime] {t u : ZMod p}
    (hno : ¬ ∃ x : ZMod p, x ^ 2 - t * x + u = 0) :
    Irreducible (quadratic t u) := by
  let f := quadratic t u
  have hf_deg : f.natDegree = 2 := quadratic_natDegree t u
  have hf_ne : f ≠ 0 := (quadratic_monic t u).ne_zero
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have := natDegree_eq_zero_of_isUnit hu
    change f.natDegree = 0 at this
    omega
  · intro g h hgh
    have hgh' : f = g * h := hgh
    have hg0 : g ≠ 0 := left_ne_zero_of_mul (hgh' ▸ hf_ne)
    have hh0 : h ≠ 0 := right_ne_zero_of_mul (hgh' ▸ hf_ne)
    have hsum : g.natDegree + h.natDegree = 2 := by
      rw [← natDegree_mul hg0 hh0, ← hgh]
      exact hf_deg
    by_cases hg_deg : g.natDegree = 0
    · left
      rw [eq_C_of_natDegree_eq_zero hg_deg]
      refine isUnit_C.mpr (Ne.isUnit ?_)
      intro hc
      apply hg0
      rw [eq_C_of_natDegree_eq_zero hg_deg, hc, map_zero]
    · by_cases hh_deg : h.natDegree = 0
      · right
        rw [eq_C_of_natDegree_eq_zero hh_deg]
        refine isUnit_C.mpr (Ne.isUnit ?_)
        intro hc
        apply hh0
        rw [eq_C_of_natDegree_eq_zero hh_deg, hc, map_zero]
      · exfalso
        have hg1 : g.natDegree = 1 := by omega
        have hg_eq := eq_X_add_C_of_natDegree_le_one hg1.le
        have hlc : g.coeff 1 ≠ 0 := by
          intro hc
          have : g.natDegree = 0 := by
            rw [hg_eq, hc, C_0, zero_mul, zero_add]
            exact natDegree_C _
          omega
        let r := -(g.coeff 0) * (g.coeff 1)⁻¹
        have hr_g : g.eval r = 0 := by
          conv_lhs => rw [hg_eq]
          simp only [eval_add, eval_mul, eval_C, eval_X, r]
          field_simp [hlc]; ring
        have hr_f : f.eval r = 0 := by
          change (quadratic t u).eval r = 0
          rw [hgh, eval_mul, hr_g, zero_mul]
        rw [quadratic_eval] at hr_f
        exact hno ⟨r, hr_f⟩

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod2_four : (4 : ZMod 2) = 0 := by decide

lemma zmod2_two : (2 : ZMod 2) = 0 := by decide

lemma dvd_disc_iff_sq {p : ℕ} [Fact p.Prime] (t u : ℤ) :
    (p : ℤ) ∣ (t ^ 2 - 4 * u) ↔ ∃ x : ZMod p, quadratic (t : ZMod p) (u : ZMod p) = (X - C x) ^ 2 := by
  have hdvd : (p : ℤ) ∣ (t ^ 2 - 4 * u) ↔ ((t : ZMod p) ^ 2 - 4 * (u : ZMod p) = 0) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rfl
  rw [hdvd]
  constructor
  · intro hdisc
    by_cases hp2 : p = 2
    · subst hp2
      have ht0 : (t : ZMod 2) = 0 := by
        rw [zmod2_four, zero_mul, sub_zero] at hdisc
        rcases zmod2_cases (t : ZMod 2) with ht | ht
        · exact ht
        · exfalso; rw [ht] at hdisc; norm_num at hdisc
      refine ⟨(u : ZMod 2), ?_⟩
      rw [ht0]
      have hxsq : ∀ x : ZMod 2, (X - C x) ^ 2 = X ^ 2 - C 0 * X + C (x ^ 2) := by
        intro x
        calc (X - C x) ^ 2 = X ^ 2 - C (2 * x) * X + C (x ^ 2) := by
              simp only [map_mul, map_ofNat, map_pow]; ring
          _ = X ^ 2 - C 0 * X + C (x ^ 2) := by rw [zmod2_two, zero_mul]
      rw [hxsq, quadratic]
      rcases zmod2_cases (u : ZMod 2) with hu | hu <;> simp [hu]
    · have hp_ne : (2 : ZMod p) ≠ 0 := by
        intro h2
        have hd : (p : ℤ) ∣ 2 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          simpa using h2
        have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hd)
        have hge : 2 ≤ p := Fact.out (p := Nat.Prime p) |>.two_le
        omega
      let x : ZMod p := (t : ZMod p) * (2 : ZMod p)⁻¹
      have hx2 : 2 * x = (t : ZMod p) := by
        dsimp only [x]
        rw [mul_comm, mul_assoc, inv_mul_cancel₀ hp_ne, mul_one]
      have hxu : x ^ 2 = (u : ZMod p) := by
        have h4 : (4 : ZMod p) ≠ 0 := by
          rw [show (4 : ZMod p) = 2 * 2 by norm_num]
          exact mul_ne_zero hp_ne hp_ne
        apply mul_left_cancel₀ h4
        calc 4 * x ^ 2 = (2 * x) ^ 2 := by ring
          _ = (t : ZMod p) ^ 2 := by rw [hx2]
          _ = 4 * (u : ZMod p) := sub_eq_zero.mp hdisc
      refine ⟨x, ?_⟩
      rw [quadratic, ← hx2, ← hxu]
      simp only [map_mul, map_ofNat, map_pow]
      ring
  · rintro ⟨x, hx⟩
    have hxsq : (X - C x) ^ 2 = X ^ 2 - C (2 * x) * X + C (x ^ 2) := by
      simp only [map_mul, map_ofNat, map_pow]
      ring
    have h2 : 2 * x = (t : ZMod p) := by
      have h1 := congr_arg (fun q => q.coeff 1) hx
      rw [hxsq, quadratic] at h1
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C] at h1
      have h1' : -(t : ZMod p) = -(2 * x) := by simpa using h1
      exact (neg_inj.mp h1').symm
    have hu : x ^ 2 = (u : ZMod p) := by
      have h0 := congr_arg (fun q => q.coeff 0) hx
      rw [hxsq, quadratic] at h0
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C] at h0
      have h0' : (u : ZMod p) = x ^ 2 := by simpa using h0
      exact h0'.symm
    rw [← h2, ← hu]
    ring

lemma split_of_two_roots {p : ℕ} [Fact p.Prime] {t u x y : ZMod p}
    (hxy : x ≠ y) (hx : x ^ 2 - t * x + u = 0) (hy : y ^ 2 - t * y + u = 0) :
    Nonempty (AdjoinRoot (quadratic t u) ≃+* (ZMod p × ZMod p)) := by
  let ι : ZMod p →+* (ZMod p × ZMod p) := RingHom.prod (RingHom.id _) (RingHom.id _)
  have hroot : eval₂ ι (x, y) (quadratic t u) = 0 := by
    simp only [quadratic, eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X]
    ext
    · simpa [ι] using hx
    · simpa [ι] using hy
  let φ : AdjoinRoot (quadratic t u) →+* (ZMod p × ZMod p) := AdjoinRoot.lift ι (x, y) hroot
  have hφ_lin : ∀ a b : ZMod p,
      φ (AdjoinRoot.of (quadratic t u) a +
        AdjoinRoot.of (quadratic t u) b * AdjoinRoot.root (quadratic t u)) =
      (a + b * x, a + b * y) := by
    intro a b
    dsimp only [φ]
    rw [map_add, map_mul, AdjoinRoot.lift_of, AdjoinRoot.lift_of, AdjoinRoot.lift_root]
    ext <;> simp [ι]
  have hbij : Function.Bijective φ := by
    constructor
    · intro a b hab
      rw [← sub_eq_zero]
      obtain ⟨c₀, c₁, hc⟩ := linear_rep t u (a - b)
      have h0 : φ (a - b) = (0, 0) := by rw [map_sub, hab, sub_self]; rfl
      rw [hc, hφ_lin] at h0
      have h01 : c₀ + c₁ * x = 0 := congr_arg Prod.fst h0
      have h02 : c₀ + c₁ * y = 0 := congr_arg Prod.snd h0
      have hc1 : c₁ * (x - y) = 0 := by linear_combination h01 - h02
      have hc1_0 : c₁ = 0 := (mul_eq_zero.mp hc1).resolve_right (sub_ne_zero.mpr hxy)
      have hc0_0 : c₀ = 0 := by linear_combination h01 - x * hc1_0
      rw [hc, hc0_0, hc1_0, map_zero, zero_mul, add_zero]
    · rintro ⟨a, b⟩
      let c₁ : ZMod p := (a - b) * (x - y)⁻¹
      let c₀ : ZMod p := a - c₁ * x
      refine ⟨AdjoinRoot.of (quadratic t u) c₀ +
        AdjoinRoot.of (quadratic t u) c₁ * AdjoinRoot.root (quadratic t u), ?_⟩
      rw [hφ_lin]
      have hc1 : c₁ * (x - y) = a - b := by
        dsimp only [c₁]
        rw [mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hxy), mul_one]
      ext
      · dsimp only [c₀]; ring
      · dsimp only [c₀]; linear_combination -hc1
  exact ⟨RingEquiv.ofBijective φ hbij⟩

lemma not_reduced_of_sq {p : ℕ} [Fact p.Prime] {t u x : ZMod p}
    (hx : quadratic t u = (X - C x) ^ 2) :
    ¬ IsReduced (AdjoinRoot (quadratic t u)) := by
  let f := quadratic t u
  let ε : AdjoinRoot f := AdjoinRoot.root f - AdjoinRoot.of f x
  have hne : ε ≠ 0 := by
    intro h0
    have hlin : AdjoinRoot.of f (-x) + AdjoinRoot.of f 1 * AdjoinRoot.root f = 0 := by
      simpa [ε, map_neg, map_one, one_mul, sub_eq_add_neg, add_comm] using h0
    exact one_ne_zero (linear_rep_unique t u (-x) 1 hlin).2
  have hsq : ε ^ 2 = 0 := by
    have hr : eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) ((X - C x) ^ 2) = 0 := by
      rw [← hx]
      exact AdjoinRoot.eval₂_root f
    rw [eval₂_pow, eval₂_sub, eval₂_X, eval₂_C] at hr
    exact hr
  intro hred
  haveI : IsReduced (AdjoinRoot (quadratic t u)) := hred
  exact hne (IsNilpotent.eq_zero ⟨2, hsq⟩)

lemma prod_not_domain {p : ℕ} [Fact p.Prime] :
    ¬ IsDomain (ZMod p × ZMod p) := by
  intro hdom
  have hmul : ((1, 0) : ZMod p × ZMod p) * (0, 1) = 0 := by simp
  rcases eq_zero_or_eq_zero_of_mul_eq_zero hmul with h1 | h2
  · exact one_ne_zero (congr_arg Prod.fst h1)
  · exact one_ne_zero (congr_arg Prod.snd h2)

lemma isReduced_prod_zmod {p : ℕ} [Fact p.Prime] :
    IsReduced (ZMod p × ZMod p) := by
  refine ⟨fun x ⟨n, hn⟩ => ?_⟩
  ext
  · have hn1 : x.1 ^ n = 0 := congr_arg Prod.fst hn
    exact IsNilpotent.eq_zero ⟨n, hn1⟩
  · have hn2 : x.2 ^ n = 0 := congr_arg Prod.snd hn
    exact IsNilpotent.eq_zero ⟨n, hn2⟩

end PolyStructure

section Legendre

lemma root_iff_isSquare_disc {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (t u : ℤ) :
    (∃ x : ZMod p, x ^ 2 - (t : ZMod p) * x + (u : ZMod p) = 0) ↔
      IsSquare ((t ^ 2 - 4 * u : ℤ) : ZMod p) := by
  have hp_ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hd : (p : ℤ) ∣ 2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hd)
    have hge : 2 ≤ p := Fact.out (p := Nat.Prime p) |>.two_le
    omega
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]
    exact mul_ne_zero hp_ne hp_ne
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨2 * x - t, ?_⟩
    push_cast
    linear_combination -4 * hx
  · rintro ⟨y, hy⟩
    refine ⟨(y + t) * (2 : ZMod p)⁻¹, ?_⟩
    apply mul_left_cancel₀ h4
    rw [mul_zero]
    have h2 : 2 * ((y + t) * (2 : ZMod p)⁻¹) = y + t := by
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ hp_ne, mul_one]
    calc 4 * (((y + t) * (2 : ZMod p)⁻¹) ^ 2 - (t : ZMod p) * ((y + t) * (2 : ZMod p)⁻¹) + (u : ZMod p))
        = (2 * ((y + t) * (2 : ZMod p)⁻¹) - t) ^ 2 - ((t : ZMod p) ^ 2 - 4 * (u : ZMod p)) := by ring
      _ = y ^ 2 - ((t ^ 2 - 4 * u : ℤ) : ZMod p) := by rw [h2]; push_cast; ring
      _ = 0 := by rw [hy, sq, sub_self]

lemma two_roots_iff_disc_ne_zero_and_isSquare {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (t u : ℤ) :
    (∃ x y : ZMod p, x ≠ y ∧
        x ^ 2 - (t : ZMod p) * x + (u : ZMod p) = 0 ∧
        y ^ 2 - (t : ZMod p) * y + (u : ZMod p) = 0) ↔
      ((t ^ 2 - 4 * u : ℤ) : ZMod p) ≠ 0 ∧ IsSquare ((t ^ 2 - 4 * u : ℤ) : ZMod p) := by
  have hp_ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hd : (p : ℤ) ∣ 2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp hd)
    have hge : 2 ≤ p := Fact.out (p := Nat.Prime p) |>.two_le
    omega
  constructor
  · rintro ⟨x, y, hxy, hx, hy⟩
    refine ⟨?_, (root_iff_isSquare_disc hp2 t u).mp ⟨x, hx⟩⟩
    intro hdisc
    have hdvd : (p : ℤ) ∣ t ^ 2 - 4 * u := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hdisc
    obtain ⟨z, hz⟩ := (dvd_disc_iff_sq t u).mp hdvd
    have hzx : (quadratic (t : ZMod p) (u : ZMod p)).eval x = 0 := by simpa [quadratic] using hx
    have hzy : (quadratic (t : ZMod p) (u : ZMod p)).eval y = 0 := by simpa [quadratic] using hy
    rw [hz] at hzx hzy
    simp only [eval_pow, eval_sub, eval_X, eval_C, sq_eq_zero_iff] at hzx hzy
    exact hxy (by linear_combination hzx - hzy)
  · rintro ⟨hdisc_ne, ⟨y, hy⟩⟩
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hdisc_ne
      rw [hy, hy0, mul_zero]
    let x₁ := (y + t) * (2 : ZMod p)⁻¹
    let x₂ := (-y + t) * (2 : ZMod p)⁻¹
    have hx_ne : x₁ ≠ x₂ := by
      intro heq
      have h1 : x₁ - x₂ = y := by
        dsimp only [x₁, x₂]
        rw [← sub_mul]
        have : y + (t : ZMod p) - (-y + (t : ZMod p)) = 2 * y := by ring
        rw [this, mul_assoc, mul_comm y, ← mul_assoc, mul_inv_cancel₀ hp_ne, one_mul]
      rw [heq, sub_self] at h1
      exact hy_ne h1.symm
    have h4 : (4 : ZMod p) ≠ 0 := by
      rw [show (4 : ZMod p) = 2 * 2 by norm_num]
      exact mul_ne_zero hp_ne hp_ne
    have hroot : ∀ s : ZMod p, s ^ 2 = ((t ^ 2 - 4 * u : ℤ) : ZMod p) →
        ((s + t) * (2 : ZMod p)⁻¹) ^ 2 - (t : ZMod p) * ((s + t) * (2 : ZMod p)⁻¹) + (u : ZMod p) = 0 := by
      intro s hs
      apply mul_left_cancel₀ h4
      rw [mul_zero]
      have h2 : 2 * ((s + t) * (2 : ZMod p)⁻¹) = s + t := by
        rw [mul_comm, mul_assoc, inv_mul_cancel₀ hp_ne, mul_one]
      calc 4 * (((s + t) * (2 : ZMod p)⁻¹) ^ 2 - (t : ZMod p) * ((s + t) * (2 : ZMod p)⁻¹) + (u : ZMod p))
          = (2 * ((s + t) * (2 : ZMod p)⁻¹) - t) ^ 2 - ((t : ZMod p) ^ 2 - 4 * (u : ZMod p)) := by ring
        _ = s ^ 2 - ((t ^ 2 - 4 * u : ℤ) : ZMod p) := by rw [h2]; push_cast; ring
        _ = 0 := by rw [hs, sub_self]
    refine ⟨x₁, x₂, hx_ne, hroot y (by rw [hy, sq]), hroot (-y) (by rw [neg_sq, hy, sq])⟩

end Legendre

end OMA.S_mo_441340.Aux

theorem OMA.solution : type_of% @OMA.S_mo_441340.main := by
  intro p hp t u _
  dsimp only
  let D := t ^ 2 - 4 * u
  let O := AdjoinRoot (OMA.S_mo_441340.quadratic t u)
  let A := AdjoinRoot (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p))
  let root := fun x : ZMod p => x ^ 2 - (t : ZMod p) * x + (u : ZMod p) = 0
  have h1 : Nonempty ((O ⧸ Ideal.span ({(p : O)} : Set O)) ≃+* A) :=
    OMA.S_mo_441340.Aux.quotient_iso p t u
  have h_trichotomy :
      (¬ ∃ x, root x) ∨
      (∃ x y, x ≠ y ∧ root x ∧ root y) ∨
      (∃ x, OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p) = (Polynomial.X - Polynomial.C x) ^ 2) := by
    by_cases hno : ∃ x, root x
    · by_cases htwo : ∃ x y, x ≠ y ∧ root x ∧ root y
      · exact Or.inr (Or.inl htwo)
      · right; right
        rcases hno with ⟨x, hx⟩
        have hfac := OMA.S_mo_441340.Aux.quadratic_factor_of_root hx
        have htx_root : root ((t : ZMod p) - x) := by
          have := congr_arg (Polynomial.eval ((t : ZMod p) - x)) hfac
          simpa [OMA.S_mo_441340.Aux.quadratic_eval, root] using this
        have hxy : x = (t : ZMod p) - x := by
          by_contra hne
          exact htwo ⟨x, (t : ZMod p) - x, hne, hx, htx_root⟩
        refine ⟨x, ?_⟩
        rw [hfac, ← hxy, sq]
    · exact Or.inl hno
  have h_red_iff_sq : ¬ IsReduced A ↔
      ∃ x, OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p) = (Polynomial.X - Polynomial.C x) ^ 2 := by
    constructor
    · intro hnred
      rcases h_trichotomy with hno | ⟨x, y, hxy, hx, hy⟩ | hsq
      · exfalso
        have : Fact (Irreducible (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p))) :=
          ⟨OMA.S_mo_441340.Aux.irreducible_of_no_root hno⟩
        letI : Field A := AdjoinRoot.instField
        exact hnred inferInstance
      · exfalso
        obtain ⟨e⟩ := OMA.S_mo_441340.Aux.split_of_two_roots hxy hx hy
        apply hnred
        refine ⟨fun a ⟨n, hn⟩ => ?_⟩
        have hn' : (e a) ^ n = 0 := by rw [← map_pow, hn, map_zero]
        exact e.injective ((IsNilpotent.eq_zero (R := ZMod p × ZMod p) ⟨n, hn'⟩).trans (map_zero e).symm)
      · exact hsq
    · rintro ⟨x, hx⟩
      exact OMA.S_mo_441340.Aux.not_reduced_of_sq hx
  have h2 : ¬ IsReduced A ↔ (p : ℤ) ∣ D :=
    h_red_iff_sq.trans (OMA.S_mo_441340.Aux.dvd_disc_iff_sq t u).symm
  have h3 : IsDomain A ↔ ¬ ∃ x, root x := by
    constructor
    · intro hdom ⟨x, hx⟩
      have hfac := OMA.S_mo_441340.Aux.quadratic_factor_of_root hx
      let f := OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p)
      have ha : AdjoinRoot.root f - AdjoinRoot.of f x ≠ 0 := by
        intro h0
        have hlin : AdjoinRoot.of f (-x) + AdjoinRoot.of f 1 * AdjoinRoot.root f = 0 := by
          simpa [map_neg, map_one, one_mul, sub_eq_add_neg, add_comm] using h0
        exact one_ne_zero (OMA.S_mo_441340.Aux.linear_rep_unique (t : ZMod p) (u : ZMod p) (-x) 1 hlin).2
      have hb : AdjoinRoot.root f - AdjoinRoot.of f ((t : ZMod p) - x) ≠ 0 := by
        intro h0
        have hlin : AdjoinRoot.of f (-((t : ZMod p) - x)) + AdjoinRoot.of f 1 * AdjoinRoot.root f = 0 := by
          simpa [map_neg, map_one, one_mul, sub_eq_add_neg, add_comm] using h0
        exact one_ne_zero (OMA.S_mo_441340.Aux.linear_rep_unique (t : ZMod p) (u : ZMod p) (-((t : ZMod p) - x)) 1 hlin).2
      have hmul : (AdjoinRoot.root f - AdjoinRoot.of f x) *
          (AdjoinRoot.root f - AdjoinRoot.of f ((t : ZMod p) - x)) = 0 := by
        have hr : Polynomial.eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f)
            ((Polynomial.X - Polynomial.C x) * (Polynomial.X - Polynomial.C ((t : ZMod p) - x))) = 0 := by
          rw [← hfac]
          exact AdjoinRoot.eval₂_root f
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_sub,
          Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C] at hr
        exact hr
      rcases eq_zero_or_eq_zero_of_mul_eq_zero hmul with h0 | h0
      · exact ha h0
      · exact hb h0
    · intro hno
      have : Fact (Irreducible (OMA.S_mo_441340.quadratic (t : ZMod p) (u : ZMod p))) :=
        ⟨OMA.S_mo_441340.Aux.irreducible_of_no_root hno⟩
      letI : Field A := AdjoinRoot.instField
      infer_instance
  have h4 : Nonempty (A ≃+* (ZMod p × ZMod p)) ↔ ∃ x y, x ≠ y ∧ root x ∧ root y := by
    constructor
    · rintro ⟨e⟩
      rcases h_trichotomy with hno | htwo | ⟨x, hx⟩
      · exfalso
        have hdom : IsDomain A := h3.mpr hno
        have hdom_prod : IsDomain (ZMod p × ZMod p) := e.symm.toMulEquiv.isDomain A
        exact OMA.S_mo_441340.Aux.prod_not_domain hdom_prod
      · exact htwo
      · exfalso
        have hnred : ¬ IsReduced A := OMA.S_mo_441340.Aux.not_reduced_of_sq hx
        apply hnred
        refine ⟨fun a ⟨n, hn⟩ => ?_⟩
        have hn' : (e a) ^ n = 0 := by rw [← map_pow, hn, map_zero]
        exact e.injective ((IsNilpotent.eq_zero (R := ZMod p × ZMod p) ⟨n, hn'⟩).trans (map_zero e).symm)
    · rintro ⟨x, y, hxy, hx, hy⟩
      exact OMA.S_mo_441340.Aux.split_of_two_roots hxy hx hy
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro hp2
  refine ⟨?_, ?_, ?_⟩
  · rw [h3, OMA.S_mo_441340.Aux.root_iff_isSquare_disc hp2 t u]
    rw [legendreSym.eq_neg_one_iff]
  · rw [h4, OMA.S_mo_441340.Aux.two_roots_iff_disc_ne_zero_and_isSquare hp2 t u]
    constructor
    · rintro ⟨hne, hsq⟩
      rw [legendreSym.eq_one_iff p hne]
      exact hsq
    · intro hleg
      have hne : ((D : ZMod p) ≠ 0) := by
        intro hz
        have h0 : legendreSym p D = 0 := (legendreSym.eq_zero_iff p D).mpr hz
        rw [h0] at hleg
        norm_num at hleg
      exact ⟨hne, (legendreSym.eq_one_iff p hne).mp hleg⟩
  · intro f d hD hpf
    rw [hD, sq, legendreSym.mul, legendreSym.mul]
    have hfn : (f : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hsq : legendreSym p f * legendreSym p f = 1 := by
      have hpm := legendreSym.eq_one_or_neg_one p hfn
      rcases hpm with h | h <;> simp [h]
    rw [hsq, one_mul]
