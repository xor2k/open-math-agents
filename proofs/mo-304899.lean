import OMAStatements.S_mo_304899

open OMA.S_mo_304899 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_304899.main := by
  intro F _ _ _ hchar
  have cmul : ∀ a b : F, chi F (a * b) = chi F a * chi F b := by
    intro a b; simp [chi, map_mul]
  have c0 : chi F 0 = 0 := by simp [chi]
  have c1 : chi F 1 = 1 := by simp [chi]
  have csq : ∀ a : F, a ≠ 0 → chi F a * chi F a = 1 := by
    intro a ha
    have h := quadraticChar_sq_one (F := F) ha
    unfold chi
    rw [← sq]
    exact_mod_cast h
  have cinv : ∀ a : F, chi F a⁻¹ = chi F a := by
    intro a
    by_cases ha : a = 0
    · simp [ha]
    have h1 : chi F a * chi F a⁻¹ = 1 := by rw [← cmul, mul_inv_cancel₀ ha, c1]
    calc chi F a⁻¹ = (chi F a * chi F a) * chi F a⁻¹ := by rw [csq a ha, one_mul]
      _ = chi F a := by rw [mul_assoc, h1, mul_one]
  have csum : ∑ a : F, chi F a = 0 := by
    have h := quadraticChar_sum_zero (F := F) hchar
    unfold chi
    exact_mod_cast h
  have vmem : ∀ (φ : V F) (t : F) (w : F × F), φ.1 (t • w) = chi F t * φ.1 w :=
    fun φ => φ.2
  have v0 : ∀ φ : V F, φ.1 0 = 0 := by
    intro φ
    have := vmem φ 0 0
    rwa [zero_smul, c0, zero_mul] at this
  -- the operators
  let S : (F × F → ℂ) → (F × F → ℂ) := fun f v => ∑ w : F × F, if det2 F v w = 1 then f w else 0
  have S0 : ∀ f, S f 0 = 0 := by
    intro f
    simp [S, det2]
  have dsm : ∀ (t : F) (v w : F × F), det2 F (t • v) w = t * det2 F v w := by
    intro t v w; simp [det2]; ring
  have dsm' : ∀ (t : F) (v w : F × F), det2 F v (t • w) = t * det2 F v w := by
    intro t v w; simp [det2]; ring
  have Smem : ∀ φ : V F, S φ.1 ∈ V F := by
    intro φ t v
    by_cases ht : t = 0
    · subst ht
      rw [zero_smul, S0, c0, zero_mul]
    have hbij : Function.Bijective (fun w : F × F => t⁻¹ • w) :=
      (MulAction.bijective₀ (inv_ne_zero ht))
    show S φ.1 (t • v) = chi F t * S φ.1 v
    simp only [S]
    rw [Finset.mul_sum, ← (Equiv.ofBijective _ hbij).sum_comp]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Equiv.ofBijective_apply]
    have : det2 F (t • v) (t⁻¹ • w) = det2 F v w := by
      rw [dsm, dsm', ← mul_assoc, mul_inv_cancel₀ ht, one_mul]
    rw [this, vmem, cinv, mul_ite, mul_zero]
  let T : V F →ₗ[ℂ] V F :=
    { toFun := fun φ => ⟨S φ.1, Smem φ⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        funext v
        show S (a.1 + b.1) v = S a.1 v + S b.1 v
        simp only [S, Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs <;> simp
      map_smul' := by
        intro c a
        apply Subtype.ext
        funext v
        show S (c • a.1) v = c * S a.1 v
        simp only [S, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [mul_ite, mul_zero] }
  have asm : ∀ (g : Matrix (Fin 2) (Fin 2) F) (t : F) (w : F × F),
      act F g (t • w) = t • act F g w := by
    intro g t w
    ext <;> simp [act] <;> ring
  let ρ : Matrix (Fin 2) (Fin 2) F → (V F →ₗ[ℂ] V F) := fun g =>
    { toFun := fun φ => ⟨fun v => φ.1 (act F g v), by
        intro t w
        show φ.1 (act F g (t • w)) = chi F t * φ.1 (act F g w)
        rw [asm, vmem]⟩
      map_add' := fun a b => rfl
      map_smul' := fun c a => rfl }
  have dact : ∀ (g : Matrix (Fin 2) (Fin 2) F) (v w : F × F), g.det = 1 →
      det2 F (act F g v) (act F g w) = det2 F v w := by
    intro g v w hg
    rw [det_fin_two] at hg
    simp only [det2, act]
    linear_combination (v.1 * w.2 - v.2 * w.1) * hg
  have abij : ∀ g : Matrix (Fin 2) (Fin 2) F, g.det = 1 → Function.Bijective (act F g) := by
    intro g hg
    apply Finite.injective_iff_bijective.1
    refine Function.LeftInverse.injective (g := fun u : F × F =>
      (u.1 * g 1 1 - u.2 * g 1 0, u.2 * g 0 0 - u.1 * g 0 1)) ?_
    intro w
    rw [det_fin_two] at hg
    ext
    · simp only [act]; linear_combination w.1 * hg
    · simp only [act]; linear_combination w.2 * hg
  have comm : ∀ g : Matrix (Fin 2) (Fin 2) F, g.det = 1 → T ∘ₗ ρ g = ρ g ∘ₗ T := by
    intro g hg
    refine LinearMap.ext fun φ => Subtype.ext (funext fun v => ?_)
    show S (fun u => φ.1 (act F g u)) v = S φ.1 (act F g v)
    simp only [S]
    conv_rhs => rw [← (Equiv.ofBijective _ (abij g hg)).sum_comp]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Equiv.ofBijective_apply, dact g v w hg]
  -- the square of T
  have line : ∀ (v w0 : F × F), det2 F v w0 = 1 → ∀ f : F × F → ℂ,
      S f v = ∑ s : F, f (w0 + s • v) := by
    intro v w0 h f
    have h' : v.1 * w0.2 - v.2 * w0.1 = 1 := h
    have hinj : Function.Injective (fun s : F => w0 + s • v) := by
      intro a b hab
      have hv : v ≠ 0 := by
        rintro rfl
        simp at h'
      exact smul_left_injective F hv (add_left_cancel hab)
    have himg : (Finset.univ.filter fun w => det2 F v w = 1)
        = Finset.univ.image (fun s : F => w0 + s • v) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hw
        have hw' : v.1 * w.2 - v.2 * w.1 = 1 := hw
        refine ⟨det2 F w w0, ?_⟩
        ext
        · simp only [det2, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          linear_combination w.1 * h' - w0.1 * hw'
        · simp only [det2, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          linear_combination w.2 * h' - w0.2 * hw'
      · rintro ⟨s, rfl⟩
        simp only [det2, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linear_combination h'
    simp only [S]
    rw [← Finset.sum_filter, himg, Finset.sum_image (fun a _ b _ hab => hinj hab)]
  have TT : T ∘ₗ T = (chi F (-1) * (Fintype.card F : ℂ)) • LinearMap.id := by
    refine LinearMap.ext fun φ => Subtype.ext (funext fun v => ?_)
    show S (S φ.1) v = (chi F (-1) * (Fintype.card F : ℂ)) * φ.1 v
    by_cases hv : v = 0
    · subst hv
      rw [S0, v0, mul_zero]
    obtain ⟨w0, hw0⟩ : ∃ w0, det2 F v w0 = 1 := by
      by_cases h1 : v.1 = 0
      · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h1 h2)
        refine ⟨(-v.2⁻¹, 0), ?_⟩
        simp [det2, h1, h2]
      · refine ⟨(0, v.1⁻¹), ?_⟩
        simp [det2, h1]
    rw [line v w0 hw0]
    have inner : ∀ s : F, S φ.1 (w0 + s • v) = ∑ r : F, φ.1 (-v + r • (w0 + s • v)) := by
      intro s
      refine line _ (-v) ?_ φ.1
      have h' : v.1 * w0.2 - v.2 * w0.1 = 1 := hw0
      simp only [det2, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
        Prod.fst_neg, Prod.snd_neg]
      linear_combination h'
    simp only [inner]
    rw [Finset.sum_comm]
    set C : ℂ := ∑ b : F, φ.1 (b • v + w0) with hC
    have term : ∀ r : F, (∑ s : F, φ.1 (-v + r • (w0 + s • v)))
        = chi F r * C + (if r = 0 then (Fintype.card F : ℂ) * (chi F (-1) * φ.1 v) else 0) := by
      intro r
      by_cases hr : r = 0
      · subst hr
        have : -v = (-1 : F) • v := by simp
        simp only [zero_smul, add_zero, if_true, c0, zero_mul, zero_add]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, this, vmem]
      rw [if_neg hr, add_zero]
      have e1 : ∀ s : F, -v + r • (w0 + s • v) = (r * s - 1) • v + r • w0 := by
        intro s
        rw [smul_add, smul_smul, sub_smul, one_smul]
        abel
      simp only [e1]
      have hb1 : Function.Bijective (fun s : F => r * s - 1) := by
        apply Finite.injective_iff_bijective.1
        intro a b hab
        exact mul_left_cancel₀ hr (sub_left_injective hab)
      have r1 := (Equiv.ofBijective _ hb1).sum_comp (fun a : F => φ.1 (a • v + r • w0))
      simp only [Equiv.ofBijective_apply] at r1
      rw [r1]
      have hb2 : Function.Bijective (fun b : F => r * b) := MulAction.bijective₀ hr
      have r2 := (Equiv.ofBijective _ hb2).sum_comp (fun a : F => φ.1 (a • v + r • w0))
      simp only [Equiv.ofBijective_apply] at r2
      rw [← r2, hC, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_smul, ← smul_add, vmem]
    rw [Finset.sum_congr rfl (fun r _ => term r), Finset.sum_add_distrib, ← Finset.sum_mul,
      csum, zero_mul, zero_add, Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
    ring
  -- coordinates on the projective line
  let ℓ : Option F → F × F := fun i => i.elim (0, 1) (fun x => (1, x))
  let ext' : (Option F → ℂ) → (F × F → ℂ) := fun f w =>
    if w.1 = 0 then chi F w.2 * f none else chi F w.1 * f (some (w.2 / w.1))
  have extmem : ∀ f, ext' f ∈ V F := by
    intro f t w
    by_cases ht : t = 0
    · subst ht
      simp [ext', c0]
    by_cases h1 : w.1 = 0
    · simp [ext', h1, cmul, mul_assoc]
    · have h2 : t * w.1 ≠ 0 := mul_ne_zero ht h1
      simp only [ext', Prod.smul_fst, Prod.smul_snd, smul_eq_mul, if_neg h1, if_neg h2]
      rw [mul_div_mul_left _ _ ht, cmul, mul_assoc]
  let e : V F ≃ₗ[ℂ] (Option F → ℂ) :=
    { toFun := fun φ i => φ.1 (ℓ i)
      map_add' := fun a b => rfl
      map_smul' := fun c a => rfl
      invFun := fun f => ⟨ext' f, extmem f⟩
      left_inv := by
        intro φ
        apply Subtype.ext
        funext w
        show ext' (fun i => φ.1 (ℓ i)) w = φ.1 w
        by_cases h1 : w.1 = 0
        · simp only [ext', if_pos h1]
          have : w = w.2 • ℓ none := by
            ext <;> simp [ℓ, h1]
          conv_rhs => rw [this]
          rw [vmem]
        · simp only [ext', if_neg h1]
          have : w = w.1 • ℓ (some (w.2 / w.1)) := by
            ext
            · simp [ℓ]
            · simp [ℓ, mul_div_cancel₀ _ h1]
          conv_rhs => rw [this]
          rw [vmem]
      right_inv := by
        intro f
        funext i
        cases i with
        | none => simp [ext', ℓ, c1]
        | some x => simp [ext', ℓ, c1] }
  have rk : Module.finrank ℂ (V F) = Fintype.card F + 1 := by
    rw [e.finrank_eq, Module.finrank_pi, Fintype.card_option]
  have _fd : FiniteDimensional ℂ (V F) := e.symm.finiteDimensional
  have tr : ∀ f : V F →ₗ[ℂ] V F,
      LinearMap.trace ℂ (V F) f = ∑ i : Option F, (f (e.symm (Pi.single i 1))).1 (ℓ i) := by
    intro f
    rw [LinearMap.trace_eq_matrix_trace ℂ (Module.Basis.ofEquivFun e), Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply,
      Module.Basis.coe_ofEquivFun]
    rfl
  have tr' : ∀ g : Matrix (Fin 2) (Fin 2) F, g.det = 1 →
      LinearMap.trace ℂ (V F) (T ∘ₗ ρ g) = ∑ i : Option F, chi F (det2 F (act F g (ℓ i)) (ℓ i)) := by
    intro g hg
    rw [tr]
    refine Finset.sum_congr rfl fun i _ => ?_
    set δ := e.symm (Pi.single i 1) with hδ
    have δℓ : ∀ j, δ.1 (ℓ j) = (Pi.single i 1 : Option F → ℂ) j := by
      intro j
      have := congrFun (e.apply_symm_apply (Pi.single i 1)) j
      exact this
    have ℓne : ℓ i ≠ 0 := by
      cases i <;> simp [ℓ, Prod.ext_iff]
    have supp : ∀ u : F × F, δ.1 u ≠ 0 → ∃ t : F, t • ℓ i = u := by
      intro u hu
      by_cases h1 : u.1 = 0
      · have : u = u.2 • ℓ none := by
          ext <;> simp [ℓ, h1]
        rw [this, vmem, δℓ] at hu
        have hi : (none : Option F) = i := by
          by_contra h
          rw [Pi.single_eq_of_ne h, mul_zero] at hu
          exact hu rfl
        exact ⟨u.2, by rw [← hi]; exact this.symm⟩
      · have : u = u.1 • ℓ (some (u.2 / u.1)) := by
          ext
          · simp [ℓ]
          · simp [ℓ, mul_div_cancel₀ _ h1]
        rw [this, vmem, δℓ] at hu
        have hi : some (u.2 / u.1) = i := by
          by_contra h
          rw [Pi.single_eq_of_ne h, mul_zero] at hu
          exact hu rfl
        exact ⟨u.1, by rw [← hi]; exact this.symm⟩
    show S (fun u => δ.1 (act F g u)) (ℓ i) = _
    set d := det2 F (act F g (ℓ i)) (ℓ i) with hd
    have step : S (fun u => δ.1 (act F g u)) (ℓ i)
        = ∑ u : F × F, if det2 F (act F g (ℓ i)) u = 1 then δ.1 u else 0 := by
      simp only [S]
      conv_rhs => rw [← (Equiv.ofBijective _ (abij g hg)).sum_comp]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Equiv.ofBijective_apply, dact g (ℓ i) w hg]
    have step2 : (∑ u : F × F, if det2 F (act F g (ℓ i)) u = 1 then δ.1 u else 0)
        = ∑ t : F, if t * d = 1 then chi F t else 0 := by
      refine (Finset.sum_of_injOn (fun t : F => t • ℓ i)
        (smul_left_injective F ℓne).injOn (fun _ _ => Finset.mem_univ _) ?_ ?_).symm
      · intro u _ hu
        split_ifs with h
        · by_contra h0
          obtain ⟨t, ht⟩ := supp u h0
          exact hu ⟨t, Finset.mem_coe.2 (Finset.mem_univ _), ht⟩
        · rfl
      · intro t _
        rw [dsm', vmem, δℓ, Pi.single_eq_same, mul_one, ← hd]
    rw [step, step2]
    by_cases h0 : d = 0
    · simp [h0, c0]
    · have : ∀ t : F, (t * d = 1) ↔ t = d⁻¹ := by
        intro t
        constructor
        · exact eq_inv_of_mul_eq_one_left
        · rintro rfl; exact inv_mul_cancel₀ h0
      simp only [this]
      rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _), cinv]
  have trT : LinearMap.trace ℂ (V F) T = 0 := by
    have h1 : ρ 1 = LinearMap.id := by
      refine LinearMap.ext fun φ => Subtype.ext (funext fun v => ?_)
      show φ.1 (act F 1 v) = φ.1 v
      have h2 : act F 1 v = v := by
        refine Prod.ext ?_ ?_ <;> simp [act]
      rw [h2]
    have := tr' 1 det_one
    rw [h1, LinearMap.comp_id] at this
    rw [this]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : det2 F (act F 1 (ℓ i)) (ℓ i) = 0 := by
      have h2 : act F 1 (ℓ i) = ℓ i := by
        refine Prod.ext ?_ ?_ <;> simp [act]
      rw [h2]
      simp only [det2]
      ring
    rw [this, c0]
  have tru : ∀ b : F, LinearMap.trace ℂ (V F) (T ∘ₗ ρ !![1, b; 0, 1])
      = (Fintype.card F : ℂ) * chi F (-b) := by
    intro b
    rw [tr' _ (by simp [det_fin_two]), Fintype.sum_option]
    have h0 : det2 F (act F !![1, b; 0, 1] (ℓ none)) (ℓ none) = 0 := by
      simp [det2, act, ℓ]
    have h1 : ∀ x, det2 F (act F !![1, b; 0, 1] (ℓ (some x))) (ℓ (some x)) = -b := by
      intro x
      simp [det2, act, ℓ]
    simp only [h0, h1, c0, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have trt : ∀ a : F, a ≠ 0 → a ^ 2 ≠ 1 →
      LinearMap.trace ℂ (V F) (T ∘ₗ ρ !![a, 0; 0, a⁻¹]) = 0 := by
    intro a ha ha2
    rw [tr' _ (by simp [det_fin_two, ha]), Fintype.sum_option]
    have h0 : det2 F (act F !![a, 0; 0, a⁻¹] (ℓ none)) (ℓ none) = 0 := by
      simp [det2, act, ℓ]
    have h1 : ∀ x, det2 F (act F !![a, 0; 0, a⁻¹] (ℓ (some x))) (ℓ (some x)) = (a - a⁻¹) * x := by
      intro x
      simp [det2, act, ℓ]
      ring
    simp only [h0, h1, c0, zero_add, cmul]
    rw [← Finset.mul_sum, csum, mul_zero]
  refine ⟨T, ρ, fun φ v => rfl, fun g φ v _ => rfl, comm, TT, rk, trT, tru, trt, ?_⟩
  intro lam hlam
  have m1 : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have lam0 : lam ≠ 0 := by
    intro h
    rw [h] at hlam
    have h1 : chi F (-1) ≠ 0 := by
      intro h2
      have := csq (-1) m1
      rw [h2, mul_zero] at this
      exact zero_ne_one this
    have h2 : (Fintype.card F : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    exact mul_ne_zero h1 h2 (by rw [← hlam]; ring)
  have TTa : ∀ φ : V F, T (T φ) = (lam ^ 2) • φ := by
    intro φ
    have := congrArg (fun f : V F →ₗ[ℂ] V F => f φ) TT
    rw [hlam]
    exact this
  have proj : ∀ μ : ℂ, μ ≠ 0 → μ ^ 2 = lam ^ 2 →
      LinearMap.IsProj (Module.End.eigenspace T μ)
        ((2⁻¹ : ℂ) • (LinearMap.id + μ⁻¹ • T)) := by
    intro μ hμ hsq
    constructor
    · intro φ
      rw [Module.End.mem_eigenspace_iff]
      simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul,
        map_add, TTa, ← hsq]
      match_scalars <;> field_simp
    · intro φ hφ
      rw [Module.End.mem_eigenspace_iff] at hφ
      simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, hφ, smul_smul,
        inv_mul_cancel₀ hμ, one_smul]
      match_scalars
      ring
  have dim : ∀ μ : ℂ, μ ≠ 0 → μ ^ 2 = lam ^ 2 →
      2 * Module.finrank ℂ (Module.End.eigenspace T μ) = Fintype.card F + 1 := by
    intro μ hμ hsq
    have key : ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
        (p : Submodule ℂ M) (f : M →ₗ[ℂ] M), LinearMap.IsProj p f →
        LinearMap.trace ℂ M f = (Module.finrank ℂ p : ℂ) := by
      intro M _ _ _ p f hf
      exact hf.trace
    have h := key (V F) _ _ (proj μ hμ hsq)
    rw [map_smul, map_add, map_smul, trT, smul_zero, add_zero, LinearMap.trace_id, rk] at h
    have h2 : ((2 * Module.finrank ℂ (Module.End.eigenspace T μ) : ℕ) : ℂ)
        = ((Fintype.card F + 1 : ℕ) : ℂ) := by
      rw [Nat.cast_mul, ← h, smul_eq_mul]
      push_cast
      ring
    exact_mod_cast h2
  have nl : -lam ≠ 0 := neg_ne_zero.2 lam0
  refine ⟨lam0, ⟨?_, ?_⟩, ?_, dim lam lam0 rfl, dim (-lam) nl (by ring), ?_⟩
  · refine Module.End.disjoint_genEigenspace T (μ₁ := lam) (μ₂ := -lam) ?_ 1 1
    intro h
    have : (2 : ℂ) * lam = 0 := by linear_combination h
    exact lam0 ((mul_eq_zero.1 this).resolve_left two_ne_zero)
  · rw [codisjoint_iff, eq_top_iff]
    intro φ _
    rw [Submodule.mem_sup]
    refine ⟨_, (proj lam lam0 rfl).map_mem φ, _, (proj (-lam) nl (by ring)).map_mem φ, ?_⟩
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, inv_neg, neg_smul]
    match_scalars <;> ring
  · intro g hg
    have inv : ∀ μ : ℂ, ∀ φ ∈ Module.End.eigenspace T μ, ρ g φ ∈ Module.End.eigenspace T μ := by
      intro μ φ hφ
      rw [Module.End.mem_eigenspace_iff] at hφ ⊢
      have := congrArg (fun f : V F →ₗ[ℂ] V F => f φ) (comm g hg)
      simp only [LinearMap.comp_apply] at this
      rw [this, hφ, map_smul]
    exact ⟨inv lam, inv (-lam)⟩
  · intro b
    rw [tru, div_eq_iff lam0]
    have h1 : chi F (-b) = chi F (-1) * chi F b := by rw [← cmul, neg_one_mul]
    rw [h1]
    linear_combination -(chi F b) * hlam
