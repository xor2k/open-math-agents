import OMAStatements.S_mo_381274

namespace OMA.S_mo_381274

open MvPolynomial CategoryTheory

section general

variable {R : Type} [CommRing R] {F : Type} [AddCommGroup F] [Module R F]

lemma ses (f g : F →ₗ[R] F) (h : LinearMap.ker f = LinearMap.range g)
    (hF : Module.Projective R F) (hF' : Projective (ModuleCat.of R F)) (n : ℕ)
    (hn : HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.range f)) (n + 2)) :
    HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.range g)) (n + 1) := by
  have hz : ModuleCat.ofHom (LinearMap.range g).subtype ≫ ModuleCat.ofHom f.rangeRestrict = 0 := by
    ext ⟨x, hx⟩
    rw [← h] at hx
    exact hx
  let S := ShortComplex.mk _ _ hz
  have hS : S.ShortExact :=
    { exact := by
        rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        have hx' : x ∈ LinearMap.ker f := congrArg Subtype.val hx
        rw [h] at hx'
        exact ⟨⟨x, hx'⟩, rfl⟩
      mono_f := (ModuleCat.mono_iff_injective _).2 (Submodule.injective_subtype _)
      epi_g := (ModuleCat.epi_iff_surjective _).2 f.surjective_rangeRestrict }
  exact (hS.hasProjectiveDimensionLT_X₃_iff n hF').1 hn

lemma infinite_pd (f g : F →ₗ[R] F) (hfg : LinearMap.ker f = LinearMap.range g)
    (hgf : LinearMap.ker g = LinearMap.range f)
    (hF : Module.Projective R F) (hF' : Projective (ModuleCat.of R F))
    (hf : ¬ Projective (ModuleCat.of R (LinearMap.range f)))
    (hg : ¬ Projective (ModuleCat.of R (LinearMap.range g))) (n : ℕ) :
    ¬ HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.range f)) n := by
  have key : ∀ m : ℕ,
      ¬ HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.range f)) (m + 1) ∧
      ¬ HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.range g)) (m + 1) := by
    intro m
    induction m with
    | zero =>
      exact ⟨fun h => hf ((projective_iff_hasProjectiveDimensionLT_one).2 h),
        fun h => hg ((projective_iff_hasProjectiveDimensionLT_one).2 h)⟩
    | succ m ih =>
      exact ⟨fun h => ih.2 (ses f g hfg hF hF' m h), fun h => ih.1 (ses g f hgf hF hF' m h)⟩
  intro h
  have : HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.range f)) (n + 1) :=
    hasProjectiveDimensionLT_of_ge _ n (n + 1) (by omega)
  exact (key n).1 this

/-- If the image of `f` is projective, the kernel of `f` is a retract of the free module. -/
lemma retraction (f : F →ₗ[R] F) (hF : Module.Projective R F)
    (h : Projective (ModuleCat.of R (LinearMap.range f))) :
    ∃ P : F →ₗ[R] F, (∀ v, f (P v) = 0) ∧ (∀ v, f v = 0 → P v = v) := by
  have : Module.Projective R (LinearMap.range f) :=
    (IsProjective.iff_projective (LinearMap.range f)).2 h
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict LinearMap.id
    f.surjective_rangeRestrict
  refine ⟨LinearMap.id - s.comp f.rangeRestrict, ?_, ?_⟩
  · intro v
    have h1 := congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict v))
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.codRestrict_apply] at h1
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
    rw [h1, sub_self]
  · intro v hv
    have h1 : f.rangeRestrict v = 0 := Subtype.ext hv
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, h1, map_zero,
      sub_zero]

end general

section cone

variable (k : Type) [Field k]

noncomputable def xx : Cone k := ⟨X 0, 0⟩
noncomputable def yy : Cone k := ⟨X 1, 0⟩
noncomputable def zz : Cone k := ⟨0, 1⟩

noncomputable def mA : (Fin 2 → Cone k) →ₗ[Cone k] (Fin 2 → Cone k) :=
  Matrix.mulVecLin !![xx k, zz k; zz k, yy k]

noncomputable def mB : (Fin 2 → Cone k) →ₗ[Cone k] (Fin 2 → Cone k) :=
  Matrix.mulVecLin !![yy k, -zz k; -zz k, xx k]

lemma mA_apply (v : Fin 2 → Cone k) :
    mA k v = ![xx k * v 0 + zz k * v 1, zz k * v 0 + yy k * v 1] := by
  ext i : 1
  fin_cases i <;> simp [mA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma mB_apply (v : Fin 2 → Cone k) :
    mB k v = ![yy k * v 0 - zz k * v 1, -(zz k * v 0) + xx k * v 1] := by
  ext i : 1
  fin_cases i <;> simp [mB, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

lemma zz_sq : zz k * zz k = xx k * yy k := by
  apply QuadraticAlgebra.ext <;> simp [zz, xx, yy]

lemma two_eq (w : Fin 2 → Cone k) : w = 0 ↔ w 0 = 0 ∧ w 1 = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1⟩
    ext i : 1
    fin_cases i <;> simpa

lemma AB (v : Fin 2 → Cone k) : mA k (mB k v) = 0 := by
  rw [two_eq]
  simp only [mA_apply, mB_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · linear_combination (-(v 0)) * zz_sq k
  · linear_combination (-(v 1)) * zz_sq k

lemma BA (v : Fin 2 → Cone k) : mB k (mA k v) = 0 := by
  rw [two_eq]
  simp only [mA_apply, mB_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · linear_combination (-(v 0)) * zz_sq k
  · linear_combination (-(v 1)) * zz_sq k

lemma key_solve (a b : Cone k) (h1 : xx k * a + zz k * b = 0) :
    a.re = -(X 1 * b.im) ∧ b.re = -(X 0 * a.im) := by
  have hr := congrArg QuadraticAlgebra.re h1
  have hi := congrArg QuadraticAlgebra.im h1
  simp [xx, zz] at hr hi
  have hX : (X 0 : MvPolynomial (Fin 2) k) ≠ 0 := X_ne_zero 0
  constructor
  · have : X 0 * (a.re + X 1 * b.im) = 0 := by linear_combination hr
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left hX)
  · linear_combination hi

lemma kerA : LinearMap.ker (mA k) = LinearMap.range (mB k) := by
  apply le_antisymm
  · intro v hv
    rw [LinearMap.mem_ker, two_eq] at hv
    simp only [mA_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hv
    obtain ⟨ha, hb⟩ := key_solve k _ _ hv.1
    refine ⟨![⟨-(v 1).im, 0⟩, ⟨-(v 0).im, 0⟩], ?_⟩
    rw [mB_apply]
    ext i : 1
    fin_cases i <;> apply QuadraticAlgebra.ext <;>
      simp [xx, yy, zz, ha, hb]
  · rintro _ ⟨v, rfl⟩
    exact AB k v

lemma kerB : LinearMap.ker (mB k) = LinearMap.range (mA k) := by
  apply le_antisymm
  · intro v hv
    rw [LinearMap.mem_ker, two_eq] at hv
    simp only [mB_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hv
    have h2 : xx k * v 1 + zz k * (-(v 0)) = 0 := by linear_combination hv.2
    obtain ⟨ha, hb⟩ := key_solve k _ _ h2
    have hb' : (v 0).re = X 0 * (v 1).im := by
      have := congrArg Neg.neg hb
      simpa using this
    have ha' : (v 1).re = X 1 * (v 0).im := by simpa using ha
    refine ⟨![⟨(v 1).im, 0⟩, ⟨(v 0).im, 0⟩], ?_⟩
    rw [mA_apply]
    ext i : 1
    fin_cases i <;> apply QuadraticAlgebra.ext <;>
      simp [xx, yy, zz, ha', hb']
  · rintro _ ⟨v, rfl⟩
    exact BA k v

/-- The test map to the dual numbers: x, z to 0 and y to eps. -/
noncomputable def ev : MvPolynomial (Fin 2) k →ₐ[k] DualNumber k :=
  aeval ![0, DualNumber.eps]

noncomputable def phi : Cone k →+* DualNumber k where
  toFun c := ev k c.re
  map_one' := by
    change ev k 1 = 1
    exact map_one _
  map_mul' a b := by
    have h : ev k (X 0 * X 1) = 0 := by simp [ev]
    simp only [QuadraticAlgebra.re_mul]
    rw [map_add, map_mul, mul_assoc, map_mul (ev k) (X 0 * X 1), h, zero_mul, add_zero]
  map_zero' := by
    change ev k 0 = 0
    exact map_zero _
  map_add' a b := by
    change ev k (a.re + b.re) = ev k a.re + ev k b.re
    exact map_add _ _ _

lemma phi_x : phi k (xx k) = 0 := by simp [phi, xx, ev]
lemma phi_y : phi k (yy k) = DualNumber.eps := by simp [phi, yy, ev]
lemma phi_z : phi k (zz k) = 0 := by simp [phi, zz]

lemma eps_ne : (DualNumber.eps : DualNumber k) ≠ 0 := by
  intro h
  have := congrArg TrivSqZeroExt.snd h
  simp at this

lemma phi_mB (w : Fin 2 → Cone k) (i : Fin 2) :
    ∃ c, phi k (mB k w i) = DualNumber.eps * c := by
  rw [mB_apply]
  fin_cases i
  · exact ⟨phi k (w 0), by simp [phi_y, phi_z]⟩
  · exact ⟨0, by simp [phi_x, phi_z]⟩

lemma phi_mA (w : Fin 2 → Cone k) (i : Fin 2) :
    ∃ c, phi k (mA k w i) = DualNumber.eps * c := by
  rw [mA_apply]
  fin_cases i
  · exact ⟨0, by simp [phi_x, phi_z]⟩
  · exact ⟨phi k (w 1), by simp [phi_y, phi_z]⟩

lemma not_proj (f g : (Fin 2 → Cone k) →ₗ[Cone k] (Fin 2 → Cone k))
    (hfg : LinearMap.ker f = LinearMap.range g)
    (hg : ∀ w i, ∃ c, phi k (g w i) = DualNumber.eps * c)
    (w : Fin 2 → Cone k) (j : Fin 2) (hw : phi k (g w j) = DualNumber.eps) :
    ¬ Projective (ModuleCat.of (Cone k) (LinearMap.range f)) := by
  intro hp
  obtain ⟨P, hP0, hPid⟩ := retraction f inferInstance hp
  have hPm : ∀ u i, ∃ c, phi k (P u i) = DualNumber.eps * c := by
    intro u i
    have : P u ∈ LinearMap.range g := by rw [← hfg]; exact hP0 u
    obtain ⟨t, ht⟩ := this
    rw [← ht]; exact hg t i
  have hv : f (g w) = 0 := by
    have : g w ∈ LinearMap.ker f := by rw [hfg]; exact ⟨w, rfl⟩
    exact this
  have hdec : g w = ∑ i, g w i • Pi.single i (1 : Cone k) := by
    conv_lhs => rw [pi_eq_sum_univ' (g w)]
  have h1 : P (g w) j = ∑ i, g w i * P (Pi.single i 1) j := by
    conv_lhs => rw [hdec]
    simp [map_sum, map_smul, Finset.sum_apply]
  rw [hPid _ hv] at h1
  have h2 := congrArg (phi k) h1
  rw [hw, map_sum] at h2
  have h3 : ∑ i, phi k (g w i * P (Pi.single i 1) j) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨c, hc⟩ := hg w i
    obtain ⟨c', hc'⟩ := hPm (Pi.single i 1) j
    rw [map_mul, hc, hc', mul_mul_mul_comm, DualNumber.eps_mul_eps, zero_mul]
  exact eps_ne k (h2.trans h3)

lemma cone_infinite (n : ℕ) :
    ¬ HasProjectiveDimensionLT (ModuleCat.of (Cone k) (LinearMap.range (mA k))) n := by
  refine infinite_pd (mA k) (mB k) (kerA k) (kerB k) inferInstance
    (ModuleCat.projective_of_free (Pi.basisFun (Cone k) (Fin 2))) ?_ ?_ n
  · refine not_proj k (mA k) (mB k) (kerA k) (phi_mB k) (Pi.single 0 1) 0 ?_
    rw [mB_apply]; simp [phi_y]
  · refine not_proj k (mB k) (mA k) (kerB k) (phi_mA k) (Pi.single 1 1) 1 ?_
    rw [mA_apply]; simp [phi_y]

/-- The inclusion into k[s,t]: x to s^2, y to t^2, z to s t. -/
noncomputable def emb : Cone k →+* MvPolynomial (Fin 2) k where
  toFun c := expand 2 c.re + expand 2 c.im * (X 0 * X 1)
  map_one' := by
    change expand 2 (1 : MvPolynomial (Fin 2) k) + expand 2 0 * (X 0 * X 1) = 1
    simp
  map_mul' a b := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul,
      expand_X, zero_mul, add_zero]
    ring
  map_zero' := by
    change expand 2 (0 : MvPolynomial (Fin 2) k) + expand 2 0 * (X 0 * X 1) = 0
    simp
  map_add' a b := by
    change expand 2 (a.re + b.re) + expand 2 (a.im + b.im) * (X 0 * X 1) =
      (expand 2 a.re + expand 2 a.im * (X 0 * X 1)) +
      (expand 2 b.re + expand 2 b.im * (X 0 * X 1))
    rw [map_add, map_add]; ring

lemma st_eq : (X 0 * X 1 : MvPolynomial (Fin 2) k) =
    monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
  rw [X, X, monomial_mul, mul_one]

lemma coeff_even (p q : MvPolynomial (Fin 2) k) (m : Fin 2 →₀ ℕ) :
    coeff (2 • m) (expand 2 p + expand 2 q * (X 0 * X 1)) = coeff m p := by
  rw [coeff_add, coeff_expand_smul 2 two_ne_zero p m, st_eq, coeff_mul_monomial']
  split
  · rename_i h
    have hd : ¬ 2 ∣ (2 • m - (Finsupp.single 0 1 + Finsupp.single 1 1) : Fin 2 →₀ ℕ) 0 := by
      have h0 := h 0
      simp [Finsupp.single_apply] at h0 ⊢
      omega
    rw [coeff_expand_of_not_dvd q (i := 0) hd, zero_mul, add_zero]
  · rw [add_zero]

lemma coeff_odd (p q : MvPolynomial (Fin 2) k) (m : Fin 2 →₀ ℕ) :
    coeff (2 • m + (Finsupp.single 0 1 + Finsupp.single 1 1))
      (expand 2 p + expand 2 q * (X 0 * X 1)) = coeff m q := by
  rw [coeff_add, st_eq, coeff_mul_monomial, coeff_expand_smul 2 two_ne_zero q m, mul_one,
    add_eq_right]
  refine coeff_expand_of_not_dvd p (i := 0) ?_
  simp [Finsupp.single_apply]

lemma emb_inj : Function.Injective (emb k) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  change expand 2 c.re + expand 2 c.im * (X 0 * X 1) = 0 at hc
  apply QuadraticAlgebra.ext
  · apply MvPolynomial.ext
    intro m
    have := congrArg (coeff (2 • m)) hc
    rw [coeff_even, coeff_zero] at this
    simpa using this
  · apply MvPolynomial.ext
    intro m
    have := congrArg (coeff (2 • m + (Finsupp.single 0 1 + Finsupp.single 1 1))) hc
    rw [coeff_odd, coeff_zero] at this
    simpa using this

lemma emb_C (a : k) : emb k ⟨C a, 0⟩ = C a := by simp [emb]

lemma emb_xx : emb k (xx k) = X 0 ^ 2 := by simp [emb, xx]
lemma emb_yy : emb k (yy k) = X 1 ^ 2 := by simp [emb, yy]
lemma emb_zz : emb k (zz k) = X 0 * X 1 := by simp [emb, zz]

lemma mono2 (m : Fin 2 →₀ ℕ) (a : k) : monomial m a = C a * X 0 ^ (m 0) * X 1 ^ (m 1) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two, mul_assoc]

lemma emb_range (p : MvPolynomial (Fin 2) k) :
    p ∈ Set.range (emb k) ↔ ∀ m ∈ p.support, Even (m 0 + m 1) := by
  constructor
  · rintro ⟨c, rfl⟩ m hm
    change m ∈ (expand 2 c.re + expand 2 c.im * (X 0 * X 1)).support at hm
    generalize c.re = p at hm
    generalize c.im = q at hm
    rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with h | h
    · have hd : ∀ i, 2 ∣ m i := by
        intro i
        by_contra hn
        exact MvPolynomial.mem_support_iff.1 h (coeff_expand_of_not_dvd _ hn)
      obtain ⟨a, ha⟩ := hd 0
      obtain ⟨b, hb⟩ := hd 1
      exact ⟨a + b, by omega⟩
    · rw [MvPolynomial.mem_support_iff, st_eq, coeff_mul_monomial'] at h
      split at h
      · rename_i hle
        have hd : ∀ i, 2 ∣ (m - (Finsupp.single 0 1 + Finsupp.single 1 1) : Fin 2 →₀ ℕ) i := by
          intro i
          by_contra hn
          exact h (by rw [coeff_expand_of_not_dvd _ hn, zero_mul])
        have h0 := hle 0
        have h1 := hle 1
        obtain ⟨a, ha⟩ := hd 0
        obtain ⟨b, hb⟩ := hd 1
        simp [Finsupp.single_apply] at h0 h1 ha hb
        exact ⟨a + b + 1, by omega⟩
      · exact absurd rfl h
  · intro h
    have : p ∈ (emb k).range := by
      rw [p.as_sum]
      refine Subring.sum_mem _ (fun m hm => ?_)
      have hx : (X 0 : MvPolynomial (Fin 2) k) ^ 2 ∈ (emb k).range := ⟨_, emb_xx k⟩
      have hy : (X 1 : MvPolynomial (Fin 2) k) ^ 2 ∈ (emb k).range := ⟨_, emb_yy k⟩
      have hz : (X 0 * X 1 : MvPolynomial (Fin 2) k) ∈ (emb k).range := ⟨_, emb_zz k⟩
      have hc : (C (coeff m p) : MvPolynomial (Fin 2) k) ∈ (emb k).range := ⟨_, emb_C k _⟩
      rw [mono2]
      have he := h m hm
      rcases Nat.even_or_odd (m 0) with ⟨a, ha⟩ | ⟨a, ha⟩
      · obtain ⟨b, hb⟩ : Even (m 1) := by
          rw [Nat.even_add] at he; exact he.1 ⟨a, ha⟩
        have : (C (coeff m p) * X 0 ^ (m 0) * X 1 ^ (m 1) : MvPolynomial (Fin 2) k) =
            C (coeff m p) * (X 0 ^ 2) ^ a * (X 1 ^ 2) ^ b := by
          rw [ha, hb, ← pow_mul, ← pow_mul, two_mul, two_mul]
        rw [this]
        exact mul_mem (mul_mem hc (pow_mem hx _)) (pow_mem hy _)
      · obtain ⟨b, hb⟩ : Odd (m 1) := by
          rw [← Nat.not_even_iff_odd]
          intro h1
          rw [Nat.even_add] at he
          exact (Nat.not_even_iff_odd.2 ⟨a, ha⟩) (he.2 h1)
        have : (C (coeff m p) * X 0 ^ (m 0) * X 1 ^ (m 1) : MvPolynomial (Fin 2) k) =
            C (coeff m p) * (X 0 ^ 2) ^ a * (X 1 ^ 2) ^ b * (X 0 * X 1) := by
          rw [ha, hb, ← pow_mul, ← pow_mul, pow_succ, pow_succ]; ring
        rw [this]
        exact mul_mem (mul_mem (mul_mem hc (pow_mem hx _)) (pow_mem hy _)) hz
    exact this

end cone

section fat

variable (k : Type) [Field k] (r : ℕ)

noncomputable def uu : Fat k r := AdjoinRoot.root _

lemma uu_pow : uu k r ^ r = 0 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ r : Polynomial k)
  simpa [uu] using h

lemma uu_pow_ne (hr : 2 ≤ r) : uu k r ^ (r - 1) ≠ 0 := by
  have h : uu k r ^ (r - 1) = AdjoinRoot.mk (Polynomial.X ^ r : Polynomial k)
      (Polynomial.X ^ (r - 1)) := by
    rw [map_pow, AdjoinRoot.mk_X, uu]
  rw [h, Ne, AdjoinRoot.mk_eq_zero, pow_dvd_pow_iff Polynomial.X_ne_zero Polynomial.not_isUnit_X]
  omega

lemma ker_mul (a b : ℕ) (hab : a + b = r) :
    LinearMap.ker (LinearMap.mulLeft (Fat k r) (uu k r ^ a)) =
      LinearMap.range (LinearMap.mulLeft (Fat k r) (uu k r ^ b)) := by
  apply le_antisymm
  · intro v hv
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective v
    have h : AdjoinRoot.mk (Polynomial.X ^ r : Polynomial k) (Polynomial.X ^ a * p) = 0 := by
      rw [map_mul, map_pow, AdjoinRoot.mk_X]
      exact hv
    rw [AdjoinRoot.mk_eq_zero, ← hab, pow_add,
      mul_dvd_mul_iff_left (pow_ne_zero a Polynomial.X_ne_zero)] at h
    obtain ⟨q, hq⟩ := h
    refine ⟨AdjoinRoot.mk _ q, ?_⟩
    rw [hq, map_mul, map_pow, AdjoinRoot.mk_X, LinearMap.mulLeft_apply, uu]
  · rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← mul_assoc,
      ← pow_add, hab, uu_pow, zero_mul]

lemma fat_not_proj (a b : ℕ) (hab : a + b = r) (ha : 1 ≤ a) (hb : 1 ≤ b) (hr : 2 ≤ r) :
    ¬ Projective (ModuleCat.of (Fat k r)
      (LinearMap.range (LinearMap.mulLeft (Fat k r) (uu k r ^ a)))) := by
  intro hp
  obtain ⟨P, hP0, hPid⟩ := retraction _ inferInstance hp
  have h1 : P 1 ∈ LinearMap.range (LinearMap.mulLeft (Fat k r) (uu k r ^ b)) := by
    rw [← ker_mul k r a b hab]; exact hP0 1
  obtain ⟨c, hc⟩ := h1
  rw [LinearMap.mulLeft_apply] at hc
  have h2 : LinearMap.mulLeft (Fat k r) (uu k r ^ a) (uu k r ^ b) = 0 := by
    rw [LinearMap.mulLeft_apply, ← pow_add, hab, uu_pow]
  have h3 := hPid _ h2
  have h4 : P (uu k r ^ b) = uu k r ^ b * P 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [h4, ← hc] at h3
  have hnil : IsNilpotent (uu k r ^ b * c) :=
    Commute.isNilpotent_mul_right (Commute.all _ _)
      (IsNilpotent.pow_of_pos ⟨r, uu_pow k r⟩ (by omega))
  have hunit : IsUnit (1 - uu k r ^ b * c) := hnil.isUnit_one_sub
  have h5 : uu k r ^ b * (1 - uu k r ^ b * c) = 0 := by
    rw [mul_sub, mul_one, h3, sub_self]
  have h6 : uu k r ^ b = 0 := (hunit.mul_left_eq_zero).1 h5
  apply uu_pow_ne k r hr
  have : r - 1 = b + (r - 1 - b) := by omega
  rw [this, pow_add, h6, zero_mul]

lemma fat_infinite (hr : 2 ≤ r) (n : ℕ) :
    ¬ HasProjectiveDimensionLT (ModuleCat.of (Fat k r)
      (LinearMap.range (LinearMap.mulLeft (Fat k r) (uu k r ^ 1)))) n :=
  infinite_pd _ (LinearMap.mulLeft (Fat k r) (uu k r ^ (r - 1)))
    (ker_mul k r 1 (r - 1) (by omega)) (ker_mul k r (r - 1) 1 (by omega)) inferInstance
    (ModuleCat.projective_of_free (Module.Basis.singleton Unit (Fat k r)))
    (fat_not_proj k r 1 (r - 1) (by omega) le_rfl (by omega) hr)
    (fat_not_proj k r (r - 1) 1 (by omega) (by omega) le_rfl hr) n

end fat

end OMA.S_mo_381274

theorem OMA.solution : type_of% @OMA.S_mo_381274.main := by
  refine ⟨fun k _ => ⟨⟨OMA.S_mo_381274.emb k, OMA.S_mo_381274.emb_inj k,
      OMA.S_mo_381274.emb_range k⟩,
    LinearMap.range (OMA.S_mo_381274.mA k), ?_, OMA.S_mo_381274.cone_infinite k⟩,
    fun k _ r hr => ⟨LinearMap.range (LinearMap.mulLeft (OMA.S_mo_381274.Fat k r)
      (OMA.S_mo_381274.uu k r ^ 1)), ?_, OMA.S_mo_381274.fat_infinite k r hr⟩⟩
  · rw [LinearMap.range_eq_map]
    exact Submodule.FG.map _ Module.Finite.fg_top
  · rw [LinearMap.range_eq_map]
    exact Submodule.FG.map _ Module.Finite.fg_top
