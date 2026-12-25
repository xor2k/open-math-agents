import OMAStatements.S_mo_320271

open OMA.S_mo_320271 Matrix Polynomial

namespace OMA.P320271

lemma W_open (i : Fin 3) : IsOpen (W i) :=
  isOpen_ne_fun (continuous_apply i) continuous_const

/-! ### The bundle -/

/-- the exponents -/
def ex (a : Fin 3 → ℕ) (d : ℤ) : Fin 3 → ℤ := fun l => d + a l

/-- the section `(x^a, y^b, z^c)` in the chart `i` -/
noncomputable def sec (a : Fin 3 → ℕ) (i : Fin 3) (p : Fin 3 → ℂ) (l : Fin 3) : ℂ := (p l / p i) ^ a l

noncomputable def phi (a : Fin 3 → ℕ) : Fin 3 → (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 1) ℂ :=
  fun i p => Matrix.of fun l _ => sec a i p l

noncomputable def Q (a : Fin 3 → ℕ) : Fin 3 → (Fin 3 → ℂ) → Matrix (Fin 2) (Fin 3) ℂ :=
  fun i p => Matrix.of fun k l => (if l = i.succAbove k then 1 else 0)
    - sec a i p (i.succAbove k) * (if l = i then 1 else 0)

def S (j : Fin 3) : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun l k => if l = j.succAbove k then 1 else 0

noncomputable def G (a : Fin 3 → ℕ) (d : ℤ) : Cocycle 2 :=
  fun i j p => Q a i p * splitBundle (ex a d) i j p * S j

def row (j : Fin 3) : Matrix (Fin 1) (Fin 3) ℂ := Matrix.of fun _ l => if l = j then 1 else 0

lemma sec_self (a : Fin 3 → ℕ) (i : Fin 3) (p : Fin 3 → ℂ) (hp : p ∈ W i) : sec a i p i = 1 := by
  have : p i ≠ 0 := hp
  simp [sec, div_self this]

lemma QS (a : Fin 3 → ℕ) (i : Fin 3) (p : Fin 3 → ℂ) : Q a i p * S i = 1 := by
  ext k l
  simp only [Matrix.mul_apply, Q, S, Matrix.of_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases k <;> fin_cases l <;> simp [Fin.succAbove, Fin.ext_iff]

lemma SQ (a : Fin 3 → ℕ) (i : Fin 3) (p : Fin 3 → ℂ) (hp : p ∈ W i) :
    S i * Q a i p = 1 - phi a i p * row i := by
  have h := sec_self a i p hp
  ext k l
  simp only [Matrix.mul_apply, Q, S, phi, row, Matrix.of_apply, Fin.sum_univ_two, Matrix.sub_apply,
    Finset.univ_unique, Finset.sum_singleton]
  fin_cases i <;> fin_cases k <;> fin_cases l <;>
    simp_all [Fin.succAbove, Fin.ext_iff, Matrix.one_apply]

lemma Qphi (a : Fin 3 → ℕ) (i : Fin 3) (p : Fin 3 → ℂ) (hp : p ∈ W i) : Q a i p * phi a i p = 0 := by
  have h := sec_self a i p hp
  ext k l
  simp only [Matrix.mul_apply, Q, phi, Matrix.of_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases k <;> simp_all [Fin.succAbove, Fin.ext_iff]

lemma split_mul {r : ℕ} (e : Fin r → ℤ) (i j k : Fin 3) (p : Fin 3 → ℂ) (hi : p ∈ W i) (hj : p ∈ W j) :
    splitBundle e i j p * splitBundle e j k p = splitBundle e i k p := by
  have hi : p i ≠ 0 := hi
  have hj : p j ≠ 0 := hj
  simp only [splitBundle, Matrix.diagonal_mul_diagonal]
  congr 1
  funext l
  rw [← mul_zpow]
  congr 1
  field_simp

lemma split_one {r : ℕ} (e : Fin r → ℤ) (i : Fin 3) (p : Fin 3 → ℂ) (hi : p ∈ W i) :
    splitBundle e i i p = 1 := by
  have hi : p i ≠ 0 := hi
  simp [splitBundle, div_self hi]

lemma phi_inter (a : Fin 3 → ℕ) (d : ℤ) (i j : Fin 3) (p : Fin 3 → ℂ) (hi : p ∈ W i) (hj : p ∈ W j) :
    phi a i p * splitBundle (fun _ : Fin 1 => d) i j p = splitBundle (ex a d) i j p * phi a j p := by
  have hi : p i ≠ 0 := hi
  have hj : p j ≠ 0 := hj
  ext l k
  simp only [splitBundle, Matrix.mul_diagonal, Matrix.diagonal_mul, phi, Matrix.of_apply, sec, ex]
  rw [zpow_add₀ (div_ne_zero hj hi), zpow_natCast]
  have : p l / p i = (p j / p i) * (p l / p j) := by field_simp
  rw [this, mul_pow]
  ring

lemma Q_inter (a : Fin 3 → ℕ) (d : ℤ) (i j : Fin 3) (p : Fin 3 → ℂ) (hi : p ∈ W i) (hj : p ∈ W j) :
    Q a i p * splitBundle (ex a d) i j p = G a d i j p * Q a j p := by
  have h := phi_inter a d i j p hi hj
  rw [G, Matrix.mul_assoc _ (S j), SQ a j p hj, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc _ (phi a j p), Matrix.mul_assoc (Q a i p) _ (phi a j p), ← h,
    ← Matrix.mul_assoc (Q a i p), Qphi a i p hi]
  simp

lemma sec_smul (a : Fin 3 → ℕ) (i : Fin 3) (p : Fin 3 → ℂ) (c : ℂ) (hc : c ≠ 0) :
    sec a i (c • p) = sec a i p := by
  funext l
  simp only [sec, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

lemma split_smul {r : ℕ} (e : Fin r → ℤ) (i j : Fin 3) (p : Fin 3 → ℂ) (c : ℂ) (hc : c ≠ 0) :
    splitBundle e i j (c • p) = splitBundle e i j p := by
  simp only [splitBundle, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

lemma sec_diff (a : Fin 3 → ℕ) (i l : Fin 3) : DifferentiableOn ℂ (fun p => sec a i p l) (W i) := by
  intro p hp
  have hi : p i ≠ 0 := hp
  have h1 : DifferentiableAt ℂ (fun q : Fin 3 → ℂ => q l) p := by fun_prop
  have h2 : DifferentiableAt ℂ (fun q : Fin 3 → ℂ => q i) p := by fun_prop
  have h3 : DifferentiableAt ℂ (fun q : Fin 3 → ℂ => q l / q i) p := by
    simp only [div_eq_mul_inv]
    exact h1.mul (h2.inv hi)
  exact (h3.pow (a l)).differentiableWithinAt

lemma split_diff {r : ℕ} (e : Fin r → ℤ) (i j : Fin 3) (a b : Fin r) :
    DifferentiableOn ℂ (fun p => splitBundle e i j p a b) (W i ∩ W j) := by
  by_cases h : a = b
  · subst h
    simp only [splitBundle, Matrix.diagonal_apply_eq]
    intro p hp
    have hi : p i ≠ 0 := hp.1
    have hj : p j ≠ 0 := hp.2
    have h1 : DifferentiableAt ℂ (fun q : Fin 3 → ℂ => q j) p := by fun_prop
    have h2 : DifferentiableAt ℂ (fun q : Fin 3 → ℂ => q i) p := by fun_prop
    have h3 : DifferentiableAt ℂ (fun q : Fin 3 → ℂ => q j / q i) p := by
      simp only [div_eq_mul_inv]
      exact h1.mul (h2.inv hi)
    exact (h3.zpow (Or.inl (div_ne_zero hj hi))).differentiableWithinAt
  · simp only [splitBundle, Matrix.diagonal_apply_ne _ h]
    exact differentiableOn_const _

lemma Q_diff (a : Fin 3 → ℕ) (i : Fin 3) (k : Fin 2) (l : Fin 3) :
    DifferentiableOn ℂ (fun p => Q a i p k l) (W i) := by
  simp only [Q, Matrix.of_apply]
  exact (differentiableOn_const _).sub ((sec_diff a i _).mul (differentiableOn_const _))

lemma G_bundle (a : Fin 3 → ℕ) (d : ℤ) : IsHolomorphicBundle (G a d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j k l
    simp only [G, Matrix.mul_apply]
    refine DifferentiableOn.fun_sum fun x _ => ?_
    refine DifferentiableOn.mul ?_ (differentiableOn_const _)
    refine DifferentiableOn.fun_sum fun y _ => ?_
    exact ((Q_diff a i k y).mono Set.inter_subset_left).mul (split_diff _ i j y x)
  · intro i j p c hc
    simp only [G, split_smul _ i j p c hc]
    congr 2
    ext k l
    simp only [Q, Matrix.of_apply, sec_smul a i p c hc]
  · intro i p hp
    rw [G, split_one _ i p hp, Matrix.mul_one, QS]
  · intro i j k p hi hj hk
    have h : G a d i j p * G a d j k p = G a d i j p * (Q a j p * splitBundle (ex a d) j k p) * S k := by
      simp only [G, Matrix.mul_assoc]
    rw [h, ← Matrix.mul_assoc, ← Q_inter a d i j p hi hj, Matrix.mul_assoc (Q a i p),
      split_mul _ i j k p hi hj]
    rfl

lemma chern_poly (d a b c : ℤ) :
    (X : ℤ[X]) ^ 3 ∣ (1 + C (2 * d + a + b + c) * X +
        C (d ^ 2 + d * (a + b + c) + a * b + a * c + b * c) * X ^ 2) *
        (1 + C d * X) - (1 + C (d + a) * X) * (1 + C (d + b) * X) * (1 + C (d + c) * X) := by
  refine ⟨C ((d ^ 2 + d * (a + b + c) + a * b + a * c + b * c) * d - (d + a) * (d + b) * (d + c)), ?_⟩
  simp only [map_add, map_mul, map_sub, map_pow, map_ofNat]
  ring

lemma G_chern (a : Fin 3 → ℕ) (d : ℤ) :
    HasChernNumbers (G a d) (2 * d + a 0 + a 1 + a 2)
      (d ^ 2 + d * (a 0 + a 1 + a 2) + a 0 * a 1 + a 0 * a 2 + a 1 * a 2) := by
  refine ⟨1, fun _ => d, ex a d, phi a, Q a, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i l k
    exact sec_diff a i l
  · intro i p c hc
    ext l k
    simp only [phi, Matrix.of_apply, sec_smul a i p c hc]
  · exact fun i j p hi hj => phi_inter a d i j p hi hj
  · exact fun i k l => Q_diff a i k l
  · intro i p c hc
    ext k l
    simp only [Q, Matrix.of_apply, sec_smul a i p c hc]
  · exact fun i j p hi hj => Q_inter a d i j p hi hj
  · intro i p hp
    refine ⟨?_, ?_, ?_⟩
    · intro u v huv
      have := congrFun huv i
      simp only [Matrix.mulVec, dotProduct, phi, Matrix.of_apply, Finset.univ_unique,
        Finset.sum_singleton, sec_self a i p hp, one_mul] at this
      funext k
      rw [Subsingleton.elim k default]
      exact this
    · intro v
      constructor
      · intro hv
        refine ⟨row i *ᵥ v, ?_⟩
        have h := congrArg (fun M => M *ᵥ v) (SQ a i p hp)
        simp only [← Matrix.mulVec_mulVec, hv, Matrix.sub_mulVec, Matrix.one_mulVec,
          Matrix.mulVec_zero] at h
        exact (sub_eq_zero.mp h.symm).symm
      · rintro ⟨u, rfl⟩
        rw [Matrix.mulVec_mulVec, Qphi a i p hp, Matrix.zero_mulVec]
    · intro v
      exact ⟨S i *ᵥ v, by rw [Matrix.mulVec_mulVec, QS, Matrix.one_mulVec]⟩
  · have h := chern_poly d (a 0) (a 1) (a 2)
    have e : (∏ l : Fin (1 + 2), (1 + C (ex a d l) * (X : ℤ[X]))) =
        (1 + C (d + a 0) * X) * (1 + C (d + a 1) * X) * (1 + C (d + a 2) * X) :=
      Fin.prod_univ_three _
    rw [e]
    simpa using h

lemma exists_bundle (c₁ c₂ : ℤ) : ∃ g : Cocycle 2, IsHolomorphicBundle g ∧ HasChernNumbers g c₁ c₂ := by
  -- `(x^a, y, z^c)` with these exponents, twisted by `d`
  set u : ℤ := |c₁| + |c₂| + 1 with hu
  have h1 : c₁ ≤ |c₁| := le_abs_self _
  have h2 : -|c₂| ≤ c₂ := neg_abs_le _
  have h3 : 0 ≤ |c₁| := abs_nonneg _
  have h4 : 0 ≤ |c₂| := abs_nonneg _
  have ha : 0 ≤ u ^ 2 - u * c₁ + c₂ := by nlinarith
  obtain ⟨A, hA⟩ := Int.eq_ofNat_of_zero_le ha
  have hc : 0 ≤ (A : ℤ) + 1 - c₁ + 2 * u := by linarith [Int.natCast_nonneg A]
  obtain ⟨B, hB⟩ := Int.eq_ofNat_of_zero_le hc
  let a : Fin 3 → ℕ := ![A, 1, B]
  refine ⟨G a (c₁ - A - 1 - u), G_bundle _ _, ?_⟩
  have h := G_chern a (c₁ - A - 1 - u)
  have a0 : (a 0 : ℤ) = A := rfl
  have a1 : (a 1 : ℤ) = 1 := rfl
  have a2 : (a 2 : ℤ) = B := rfl
  rw [a0, a1, a2, ← hB] at h
  convert h using 1
  · ring
  · have hA' : c₂ = A - u ^ 2 + u * c₁ := by linarith
    rw [hA']
    ring

/-! ### The operator -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma dbar_congr {f g : (Fin 3 → ℂ) → E} {p : Fin 3 → ℂ} (h : f =ᶠ[nhds p] g) (v : Fin 3 → ℂ) :
    dbar f p v = dbar g p v := by
  simp only [dbar, h.fderiv_eq]

lemma dbar_holo {f : (Fin 3 → ℂ) → E} {p : Fin 3 → ℂ} (h : DifferentiableAt ℂ f p)
    (v : Fin 3 → ℂ) : dbar f p v = 0 := by
  have : fderiv ℝ f p = (fderiv ℂ f p).restrictScalars ℝ :=
    (h.hasFDerivAt.restrictScalars ℝ).fderiv
  simp only [dbar, this, ContinuousLinearMap.coe_restrictScalars', map_smul, smul_smul,
    Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]

lemma holo_of_dbar {f : (Fin 3 → ℂ) → E} {p : Fin 3 → ℂ} (h : DifferentiableAt ℝ f p)
    (h0 : ∀ v, dbar f p v = 0) : DifferentiableAt ℂ f p := by
  have hI : ∀ v, fderiv ℝ f p (Complex.I • v) = Complex.I • fderiv ℝ f p v := by
    intro v
    have h1 := h0 v
    simp only [dbar] at h1
    have h2 := (smul_eq_zero.mp h1).resolve_left (by norm_num)
    have h3 := congrArg (fun w => Complex.I • w) h2
    simp only [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, smul_zero] at h3
    exact (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h3)).symm
  have hlin : ∀ (c : ℂ) v, fderiv ℝ f p (c • v) = c • fderiv ℝ f p v := by
    intro c v
    have e1 : c • v = (c.re : ℝ) • v + (c.im : ℝ) • (Complex.I • v) := by
      conv_lhs => rw [← Complex.re_add_im c]
      rw [add_smul, mul_smul]
      rfl
    have e2 : c • fderiv ℝ f p v = (c.re : ℝ) • fderiv ℝ f p v
        + (c.im : ℝ) • (Complex.I • fderiv ℝ f p v) := by
      conv_lhs => rw [← Complex.re_add_im c]
      rw [add_smul, mul_smul]
      simp only [Complex.coe_smul]
    rw [e1, e2, map_add, map_smul, map_smul, hI]
  let L : (Fin 3 → ℂ) →L[ℂ] E :=
    { toFun := fderiv ℝ f p
      map_add' := map_add _
      map_smul' := hlin
      cont := (fderiv ℝ f p).continuous }
  have hL : HasFDerivAt f L p := by
    have h1 := h.hasFDerivAt
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at h1 ⊢
    exact h1
  exact hL.differentiableAt

lemma dbar_smul {f : (Fin 3 → ℂ) → ℂ} {s : (Fin 3 → ℂ) → E} {p : Fin 3 → ℂ}
    (hf : DifferentiableAt ℝ f p) (hs : DifferentiableAt ℝ s p) (v : Fin 3 → ℂ) :
    dbar (fun q => f q • s q) p v = dbar f p v • s p + f p • dbar s p v := by
  have h := (hf.hasFDerivAt.smul hs.hasFDerivAt).fderiv
  have h' : fderiv ℝ (fun q => f q • s q) p
      = f p • fderiv ℝ s p + (fderiv ℝ f p).smulRight (s p) := h
  simp only [dbar, h', ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply]
  module

lemma dbar_apply {r : ℕ} {s : (Fin 3 → ℂ) → Fin r → ℂ} {p : Fin 3 → ℂ}
    (hs : DifferentiableAt ℝ s p) (v : Fin 3 → ℂ) (a : Fin r) :
    dbar s p v a = dbar (fun q => s q a) p v := by
  have h : fderiv ℝ (fun q => s q a) p = (ContinuousLinearMap.proj a).comp (fderiv ℝ s p) :=
    (hasFDerivAt_pi'.mp hs.hasFDerivAt a).fderiv
  simp only [dbar, h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply,
    Pi.add_apply]

lemma dbar_sum {r : ℕ} {s : Fin r → (Fin 3 → ℂ) → ℂ} {p : Fin 3 → ℂ}
    (hs : ∀ a, DifferentiableAt ℝ (s a) p) (v : Fin 3 → ℂ) :
    dbar (fun q => ∑ a, s a q) p v = ∑ a, dbar (s a) p v := by
  have h : fderiv ℝ (fun q => ∑ a, s a q) p = ∑ a, fderiv ℝ (s a) p :=
    fderiv_fun_sum fun a _ => hs a
  simp only [dbar, h, ContinuousLinearMap.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib]

end

lemma dbar_glue {r : ℕ} (g : Cocycle r) (hg : IsHolomorphicBundle g)
    (s : Fin 3 → (Fin 3 → ℂ) → Fin r → ℂ) (hs : IsSmoothSection g s)
    (hd : ∀ i, ∀ p ∈ W i, DifferentiableAt ℝ (s i) p) (i j : Fin 3) (p v : Fin 3 → ℂ)
    (hi : p ∈ W i) (hj : p ∈ W j) : dbar (s i) p v = g i j p *ᵥ dbar (s j) p v := by
  have hopen : W i ∩ W j ∈ nhds p := ((W_open i).inter (W_open j)).mem_nhds ⟨hi, hj⟩
  have hgd : ∀ a b, DifferentiableAt ℂ (fun q => g i j q a b) p := fun a b =>
    (hg.1 i j a b).differentiableAt hopen
  have hsd : ∀ b, DifferentiableAt ℝ (fun q => s j q b) p := fun b =>
    (differentiableAt_pi.mp (hd j p hj)) b
  funext a
  rw [dbar_apply (hd i p hi)]
  have hev : (fun q => s i q a) =ᶠ[nhds p] fun q => ∑ b, g i j q a b • s j q b := by
    filter_upwards [hopen] with q hq
    rw [hs.2.2 i j q hq.1 hq.2]
    rfl
  have hsum := dbar_sum (s := fun b q => g i j q a b • s j q b) (p := p)
    (fun b => ((hgd a b).restrictScalars ℝ).smul (hsd b)) v
  rw [dbar_congr hev, hsum]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [dbar_smul ((hgd a b).restrictScalars ℝ) (hsd b), dbar_holo (hgd a b), zero_smul, zero_add,
    dbar_apply (hd j p hj), smul_eq_mul]

end OMA.P320271

open OMA.P320271 in
theorem OMA.solution : type_of% @OMA.S_mo_320271.main := by
  refine ⟨exists_bundle, ?_⟩
  intro r g hg s hs
  have hd : ∀ i, ∀ p ∈ W i, DifferentiableAt ℝ (s i) p := fun i p hp =>
    ((hs.1 i).differentiableOn (by simp)).differentiableAt ((W_open i).mem_nhds hp)
  refine ⟨fun i j p v hi hj => dbar_glue g hg s hs hd i j p v hi hj, ?_, ?_⟩
  · intro f hf i p hp v
    have hp0 : p ≠ 0 := by
      rintro rfl
      exact hp rfl
    have hfd : DifferentiableAt ℝ f p :=
      (hf.differentiableOn (by simp)).differentiableAt (isOpen_ne.mem_nhds hp0)
    exact dbar_smul hfd (hd i p hp) v
  · constructor
    · intro h i p hp
      exact (holo_of_dbar (hd i p hp) (h i p hp)).differentiableWithinAt
    · intro h i p hp v
      exact dbar_holo ((h i).differentiableAt ((W_open i).mem_nhds hp)) v
