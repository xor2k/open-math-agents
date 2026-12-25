import OMAStatements.S_mo_293870

open MvPolynomial OMA.S_mo_293870

namespace OMA.P293870

noncomputable def psi (k : Type) [Field k] (d : ℕ) :
    MvPolynomial (Fin d) k →ₐ[k] TrivSqZeroExt k (Fin d → k) :=
  aeval fun i => TrivSqZeroExt.inr (Pi.single i 1)

variable {k : Type} [Field k] {d : ℕ}

theorem psi_C (a : k) : psi k d (C a) = TrivSqZeroExt.inl a := by
  rw [psi, aeval_C]
  first
    | rfl
    | simp [TrivSqZeroExt.algebraMap_eq_inl]

theorem psi_X (i : Fin d) : psi k d (X i) = TrivSqZeroExt.inr (Pi.single i 1) := by
  rw [psi, aeval_X]

theorem linForm_add (b c : Fin d → k) :
    linForm k d (b + c) = linForm k d b + linForm k d c := by
  simp only [linForm, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem linForm_smul (a : k) (b : Fin d → k) : linForm k d (a • b) = a • linForm k d b := by
  simp only [linForm, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem linForm_zero : linForm k d 0 = 0 := by simp [linForm]

theorem psi_lin (c : Fin d → k) : psi k d (linForm k d c) = TrivSqZeroExt.inr c := by
  rw [linForm, map_sum]
  simp_rw [map_smul, psi_X]
  refine TrivSqZeroExt.ext ?_ ?_
  · simp [TrivSqZeroExt.fst_sum]
  · funext j
    simp [TrivSqZeroExt.snd_sum, Finset.sum_apply, Pi.single_apply]

theorem fst_psi_of_mem {p : MvPolynomial (Fin d) k} (hp : p ∈ originIdeal k d) :
    (psi k d p).fst = 0 := by
  have hp' : p ∈ Submodule.span (MvPolynomial (Fin d) k)
      (Set.range (X : Fin d → MvPolynomial (Fin d) k)) := hp
  clear hp
  induction hp' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [psi_X]
    rfl
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hx]

theorem psi_sq {p : MvPolynomial (Fin d) k} (hp : p ∈ originIdeal k d ^ 2) : psi k d p = 0 := by
  have h : originIdeal k d ^ 2 ≤ RingHom.ker (psi k d) := by
    rw [pow_two, Ideal.mul_le]
    intro r hr s hs
    rw [RingHom.mem_ker, map_mul]
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [fst_psi_of_mem hr, fst_psi_of_mem hs]
    · simp [TrivSqZeroExt.snd_mul, fst_psi_of_mem hr, fst_psi_of_mem hs]
  exact h hp

theorem lin_mem (c : Fin d → k) : linForm k d c ∈ originIdeal k d := by
  rw [linForm]
  refine Ideal.sum_mem _ (fun i _ => ?_)
  rw [smul_eq_C_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem linForm_single (i : Fin d) (a : k) : linForm k d (Pi.single i a) = C a * X i := by
  rw [linForm, ← smul_eq_C_mul, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem decomp (p : MvPolynomial (Fin d) k) :
    ∃ (a : k) (b : Fin d → k) (q : MvPolynomial (Fin d) k), q ∈ originIdeal k d ^ 2 ∧
      p = C a + linForm k d b + q := by
  induction p using MvPolynomial.induction_on
  next a =>
    exact ⟨a, 0, 0, Submodule.zero_mem _, by simp [linForm_zero]⟩
  next p q hp hq =>
    obtain ⟨a, b, r, hr, rfl⟩ := hp
    obtain ⟨a', b', r', hr', rfl⟩ := hq
    exact ⟨a + a', b + b', r + r', add_mem hr hr', by rw [C_add, linForm_add]; ring⟩
  next p i hp =>
    obtain ⟨a, b, r, hr, rfl⟩ := hp
    refine ⟨0, Pi.single i a, linForm k d b * X i + r * X i, add_mem ?_ ?_, ?_⟩
    · rw [pow_two]
      exact Ideal.mul_mem_mul (lin_mem b) (Ideal.subset_span ⟨i, rfl⟩)
    · exact Ideal.mul_mem_right _ _ hr
    · rw [linForm_single, C_0]
      ring

noncomputable def T (W : Submodule k (Fin d → k)) : Ideal (MvPolynomial (Fin d) k) where
  carrier := {p | (psi k d p).fst = 0 ∧ (psi k d p).snd ∈ W}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq, map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add] at *
    exact ⟨by rw [hx.1, hy.1, add_zero], W.add_mem hx.2 hy.2⟩
  zero_mem' := by simp
  smul_mem' := by
    intro r x hx
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.snd_mul] at *
    refine ⟨by rw [hx.1, mul_zero], ?_⟩
    rw [hx.1]
    simp only [MulOpposite.op_zero, zero_smul, add_zero]
    exact W.smul_mem _ hx.2

theorem mem_T {W : Submodule k (Fin d → k)} {p : MvPolynomial (Fin d) k} :
    p ∈ T W ↔ (psi k d p).fst = 0 ∧ (psi k d p).snd ∈ W := Iff.rfl

theorem fat_eq_T (W : Submodule k (Fin d → k)) : fatIdeal k d W = T W := by
  apply le_antisymm
  · refine sup_le (Ideal.span_le.2 ?_) (fun p hp => ?_)
    · rintro _ ⟨w, hw, rfl⟩
      show (psi k d (linForm k d w)).fst = 0 ∧ (psi k d (linForm k d w)).snd ∈ W
      rw [psi_lin]
      exact ⟨rfl, hw⟩
    · rw [mem_T, psi_sq hp]
      exact ⟨rfl, W.zero_mem⟩
  · intro p hp
    obtain ⟨a, b, q, hq, rfl⟩ := decomp p
    rw [mem_T, map_add, map_add, psi_C, psi_lin, psi_sq hq] at hp
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero, add_zero, zero_add] at hp
    obtain ⟨rfl, hb⟩ := hp
    rw [C_0, zero_add]
    unfold fatIdeal
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span ⟨b, hb, rfl⟩))
      (Ideal.mem_sup_right hq)

theorem mem_fat_lin {W : Submodule k (Fin d → k)} (w : Fin d → k) :
    linForm k d w ∈ fatIdeal k d W ↔ w ∈ W := by
  rw [fat_eq_T, mem_T, psi_lin]
  simp

noncomputable def g (W : Submodule k (Fin d → k)) :
    MvPolynomial (Fin d) k →ₗ[k] k × ((Fin d → k) ⧸ W) where
  toFun p := ((psi k d p).fst, W.mkQ (psi k d p).snd)
  map_add' p q := by simp
  map_smul' c p := by simp

theorem ker_g (W : Submodule k (Fin d → k)) :
    LinearMap.ker (g W) = (fatIdeal k d W).restrictScalars k := by
  ext p
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, fat_eq_T, mem_T]
  simp [g, Prod.ext_iff, Submodule.Quotient.mk_eq_zero]

theorem g_surj (W : Submodule k (Fin d → k)) : Function.Surjective (g W) := by
  rintro ⟨a, v⟩
  obtain ⟨b, rfl⟩ := W.mkQ_surjective v
  refine ⟨C a + linForm k d b, ?_⟩
  have e1 : psi k d (C a + linForm k d b) = TrivSqZeroExt.inl a + TrivSqZeroExt.inr b := by
    rw [map_add, psi_C, psi_lin]
  show ((psi k d (C a + linForm k d b)).fst, W.mkQ (psi k d (C a + linForm k d b)).snd) =
    (a, W.mkQ b)
  rw [e1]
  simp

theorem finrank_fat (W : Submodule k (Fin d → k)) :
    Module.finrank k (MvPolynomial (Fin d) k ⧸ fatIdeal k d W) + Module.finrank k W = d + 1 := by
  have e : (MvPolynomial (Fin d) k ⧸ fatIdeal k d W) ≃ₗ[k] k × ((Fin d → k) ⧸ W) :=
    ((Submodule.Quotient.restrictScalarsEquiv k (fatIdeal k d W)).symm.trans
      (Submodule.quotEquivOfEq _ _ (ker_g W).symm)).trans
      ((g W).quotKerEquivOfSurjective (g_surj W))
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have := Submodule.finrank_quotient_add_finrank W
  rw [Module.finrank_fin_fun] at this
  omega

theorem converse (I : Ideal (MvPolynomial (Fin d) k))
    (h3 : Module.finrank k (MvPolynomial (Fin d) k ⧸ I) = 3)
    (ht : 3 ≤ Module.finrank k (MvPolynomial (Fin d) k ⧸ (I ⊔ originIdeal k d ^ 2))) :
    ∃ W : Submodule k (Fin d → k), Module.finrank k W + 2 = d ∧ I = fatIdeal k d W := by
  haveI : Module.Finite k (MvPolynomial (Fin d) k ⧸ I) := Module.finite_of_finrank_pos (by omega)
  let f := (Ideal.Quotient.factorₐ k (le_sup_left : I ≤ I ⊔ originIdeal k d ^ 2)).toLinearMap
  have hf : ∀ x, f (Ideal.Quotient.mk I x) = Ideal.Quotient.mk (I ⊔ originIdeal k d ^ 2) x :=
    fun x => rfl
  have fs : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk I x, hf x⟩
  haveI : Module.Finite k (MvPolynomial (Fin d) k ⧸ (I ⊔ originIdeal k d ^ 2)) :=
    Module.Finite.of_surjective f fs
  have hle := LinearMap.finrank_range_le f
  rw [LinearMap.range_eq_top.2 fs, finrank_top] at hle
  have fi : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).2 fs
  have hm2 : originIdeal k d ^ 2 ≤ I := by
    intro x hx
    have h0 : f (Ideal.Quotient.mk I x) = f 0 := by
      rw [hf, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right hx)
    exact Ideal.Quotient.eq_zero_iff_mem.1 (fi h0)
  have hI : I ≠ ⊤ := by
    rintro rfl
    haveI : Subsingleton (MvPolynomial (Fin d) k ⧸ (⊤ : Ideal (MvPolynomial (Fin d) k))) :=
      ⟨fun a b => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
        exact Ideal.Quotient.eq.2 Submodule.mem_top⟩
    rw [Module.finrank_zero_of_subsingleton] at h3
    exact absurd h3 (by norm_num)
  let L : (Fin d → k) →ₗ[k] MvPolynomial (Fin d) k :=
    { toFun := linForm k d, map_add' := linForm_add, map_smul' := linForm_smul }
  let W : Submodule k (Fin d → k) := (I.restrictScalars k).comap L
  have hW : ∀ b, b ∈ W ↔ linForm k d b ∈ I := fun b => Iff.rfl
  have hIW : I = fatIdeal k d W := by
    apply le_antisymm
    · intro p hp
      obtain ⟨a, b, q, hq, rfl⟩ := decomp p
      have hab : C a + linForm k d b ∈ I := by
        have := I.sub_mem hp (hm2 hq)
        simpa using this
      have ha : a = 0 := by
        by_contra ha
        apply hI
        have h1 : (C a + linForm k d b) * (C a - linForm k d b) ∈ I := I.mul_mem_right _ hab
        have h2 : linForm k d b * linForm k d b ∈ I :=
          hm2 (by rw [pow_two]; exact Ideal.mul_mem_mul (lin_mem b) (lin_mem b))
        have h3' : C (a * a) ∈ I := by
          have := I.add_mem h1 h2
          rw [C_mul]
          convert this using 1
          ring
        have h4 : C ((a * a)⁻¹) * C (a * a) ∈ I := I.mul_mem_left _ h3'
        rw [← C_mul, inv_mul_cancel₀ (mul_ne_zero ha ha), C_1] at h4
        exact (Ideal.eq_top_iff_one I).2 h4
      subst ha
      have hb : linForm k d b ∈ I := by simpa using hab
      rw [C_0, zero_add]
      unfold fatIdeal
      exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span ⟨b, (hW b).2 hb, rfl⟩))
        (Ideal.mem_sup_right hq)
    · unfold fatIdeal
      refine sup_le (Ideal.span_le.2 ?_) hm2
      rintro _ ⟨w, hw, rfl⟩
      exact (hW w).1 hw
  refine ⟨W, ?_, hIW⟩
  have := finrank_fat W
  rw [← hIW, h3] at this
  omega

end OMA.P293870

open OMA.P293870 in
theorem OMA.solution : type_of% @OMA.S_mo_293870.main := by
  intro k _ d
  refine ⟨fun W hW => ?_, fun W W' h => ?_, fun I h3 ht => converse I h3 ht⟩
  · have hle : originIdeal k d ^ 2 ≤ fatIdeal k d W := le_sup_right
    have h3 : Module.finrank k (MvPolynomial (Fin d) k ⧸ fatIdeal k d W) = 3 := by
      have := finrank_fat W
      omega
    refine ⟨hle, ?_, h3, ?_⟩
    · unfold fatIdeal
      refine sup_le (Ideal.span_le.2 ?_) (Ideal.pow_le_self two_ne_zero)
      rintro _ ⟨w, _, rfl⟩
      exact lin_mem w
    · rw [sup_eq_left.2 hle]
      exact h3
  · ext w
    rw [← mem_fat_lin (W := W), h, mem_fat_lin]
