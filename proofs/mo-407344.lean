import OMAStatements.S_mo_407344

open OMA.S_mo_407344

namespace OMA.P407344

open TensorProduct

section words
variable {K V κ : Type} [Field K] [AddCommGroup V] [Module K V] (b : Module.Basis κ K V)

/-- the product of basis vectors along a word -/
noncomputable def word (w : List κ) : TensorAlgebra K V := (w.map fun i => TensorAlgebra.ι K (b i)).prod

theorem word_append (u v : List κ) : word b (u ++ v) = word b u * word b v := by
  unfold word
  rw [List.map_append, List.prod_append]

theorem basis_word (w : FreeMonoid κ) : b.tensorAlgebra w = word b (FreeMonoid.toList w) := by
  have h1 : b.tensorAlgebra w = (TensorAlgebra.equivFreeAlgebra b).symm (FreeAlgebra.basisFreeMonoid K κ w) := rfl
  have h2 : FreeAlgebra.basisFreeMonoid K κ w = FreeMonoid.lift (FreeAlgebra.ι K) w := by
    have h3 : FreeAlgebra.basisFreeMonoid K κ w =
        FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (MonoidAlgebra.of K (FreeMonoid κ) w) := rfl
    rw [h3]
    change MonoidAlgebra.lift K (FreeAlgebra K κ) (FreeMonoid κ) (FreeMonoid.lift (FreeAlgebra.ι K))
      (MonoidAlgebra.of K (FreeMonoid κ) w) = _
    rw [MonoidAlgebra.lift_of]
  rw [h1, h2, FreeMonoid.lift_apply, map_list_prod, List.map_map]
  unfold word
  congr 1
  refine List.map_congr_left fun i _ => ?_
  exact TensorAlgebra.equivFreeAlgebra_symm_ι b i

theorem word_indep : LinearIndependent K (word b) := by
  have h := b.tensorAlgebra.linearIndependent
  have e : (word b) = (fun w : FreeMonoid κ => b.tensorAlgebra w) ∘ (FreeMonoid.ofList (α := κ)) := by
    funext w
    exact (basis_word b (FreeMonoid.ofList w)).symm
  rw [e]
  exact h.comp _ (FreeMonoid.ofList (α := κ)).injective

/-- the span of a set of words -/
noncomputable def Sp (s : Set (List κ)) : Submodule K (TensorAlgebra K V) := Submodule.span K (word b '' s)

theorem Sp_sup (s t : Set (List κ)) : Sp b s ⊔ Sp b t = Sp b (s ∪ t) := by
  unfold Sp
  rw [Set.image_union, Submodule.span_union]

theorem Sp_inf (s t : Set (List κ)) : Sp b s ⊓ Sp b t = Sp b (s ∩ t) := by
  apply le_antisymm
  · rintro x ⟨h1, h2⟩
    have h1' : x ∈ Submodule.span K (word b '' s) := h1
    have h2' : x ∈ Submodule.span K (word b '' t) := h2
    rw [Finsupp.mem_span_image_iff_linearCombination] at h1' h2'
    obtain ⟨f, hf, hfx⟩ := h1'
    obtain ⟨g, hg, hgx⟩ := h2'
    have hfg : f = g := word_indep b (hfx.trans hgx.symm)
    subst hfg
    change x ∈ Submodule.span K (word b '' (s ∩ t))
    rw [Finsupp.mem_span_image_iff_linearCombination]
    refine ⟨f, ?_, hfx⟩
    rw [Finsupp.mem_supported] at hf hg ⊢
    exact Set.subset_inter hf hg
  · exact le_inf (Submodule.span_mono (Set.image_mono Set.inter_subset_left))
      (Submodule.span_mono (Set.image_mono Set.inter_subset_right))

theorem Sp_mul (s t : Set (List κ)) : Sp b s * Sp b t = Sp b (Set.image2 (fun u v => u ++ v) s t) := by
  unfold Sp
  rw [Submodule.span_mul_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u ++ v, ⟨u, hu, v, hv, rfl⟩, word_append b u v⟩
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, (word_append b u v).symm⟩

theorem range_Sp : LinearMap.range (TensorAlgebra.ι K (M := V)) = Sp b (Set.range fun i => [i]) := by
  unfold Sp
  rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨[i], ⟨i, rfl⟩, by simp [word]⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨b i, ⟨i, rfl⟩, by simp [word]⟩

theorem pow_Sp (n : ℕ) : ∃ s, (LinearMap.range (TensorAlgebra.ι K (M := V))) ^ n = Sp b s := by
  induction n with
  | zero =>
    refine ⟨{[]}, ?_⟩
    rw [pow_zero, Submodule.one_eq_span]
    unfold Sp
    rw [Set.image_singleton]
    simp [word]
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨_, by rw [pow_succ, hs, range_Sp b, Sp_mul]⟩

/-- monomial relations give distributive lattices -/
theorem koszul_of_Sp (R : Submodule K (TensorAlgebra K V)) (s : Set (List κ)) (hR : R = Sp b s) : IsKoszul R := by
  intro n
  let L : Sublattice (Submodule K (TensorAlgebra K V)) :=
    { carrier := {W | ∃ t, W = Sp b t}
      supClosed' := by
        rintro _ ⟨t, rfl⟩ _ ⟨u, rfl⟩
        exact ⟨_, Sp_sup b t u⟩
      infClosed' := by
        rintro _ ⟨t, rfl⟩ _ ⟨u, rfl⟩
        exact ⟨_, Sp_inf b t u⟩ }
  have hL : generated (slices R n) ≤ L := by
    refine sInf_le ?_
    rintro W ⟨i, j, -, rfl⟩
    obtain ⟨t, ht⟩ := pow_Sp b i
    obtain ⟨u, hu⟩ := pow_Sp b j
    exact ⟨_, by rw [ht, hu, hR, Sp_mul, Sp_mul]⟩
  intro x hx y hy z hz
  obtain ⟨t, rfl⟩ : ∃ t, x = Sp b t := hL hx
  obtain ⟨u, rfl⟩ : ∃ t, y = Sp b t := hL hy
  obtain ⟨v, rfl⟩ : ∃ t, z = Sp b t := hL hz
  rw [Sp_sup, Sp_inf, Sp_inf, Sp_inf, Sp_sup, Set.inter_union_distrib_left]

theorem koszul_monomial (R : Submodule K (TensorAlgebra K V)) (s : Set (κ × κ))
    (hR : R = Submodule.span K ((fun q : κ × κ => TensorAlgebra.ι K (b q.1) * TensorAlgebra.ι K (b q.2)) '' s)) :
    IsKoszul R := by
  apply koszul_of_Sp b R ((fun q : κ × κ => [q.1, q.2]) '' s)
  rw [hR]
  unfold Sp
  rw [Set.image_image]
  congr 1
  refine Set.image_congr fun q _ => ?_
  simp [word]

theorem koszul_full (R : Submodule K (TensorAlgebra K V))
    (hR : R = LinearMap.range (TensorAlgebra.ι K (M := V)) * LinearMap.range (TensorAlgebra.ι K (M := V))) :
    IsKoszul R := by
  let c := Module.Basis.ofVectorSpace K V
  refine koszul_of_Sp c R
    (Set.image2 (fun u v => u ++ v) (Set.range fun i => [i]) (Set.range fun i => [i])) ?_
  rw [hR, range_Sp c, Sp_mul]

theorem koszul_bot : IsKoszul (⊥ : Submodule K (TensorAlgebra K V)) := by
  refine koszul_of_Sp (Module.Basis.ofVectorSpace K V) _ ∅ ?_
  unfold Sp
  rw [Set.image_empty, Submodule.span_empty]

/-- if `V` is spanned by one vector then all degree two relations give a Koszul algebra -/
theorem koszul_cyclic (R : Submodule K (TensorAlgebra K V)) (v : V) (hv : ∀ w : V, ∃ c : K, w = c • v)
    (hR : R ≤ LinearMap.range (TensorAlgebra.ι K (M := V)) * LinearMap.range (TensorAlgebra.ι K (M := V))) :
    IsKoszul R := by
  let x : TensorAlgebra K V := TensorAlgebra.ι K v * TensorAlgebra.ι K v
  have hx : LinearMap.range (TensorAlgebra.ι K (M := V)) * LinearMap.range (TensorAlgebra.ι K (M := V)) ≤
      Submodule.span K {x} := by
    rw [Submodule.mul_le]
    rintro _ ⟨w, rfl⟩ _ ⟨w', rfl⟩
    obtain ⟨c, rfl⟩ := hv w
    obtain ⟨c', rfl⟩ := hv w'
    rw [map_smul, map_smul, smul_mul_smul_comm]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
  by_cases h0 : R = ⊥
  · rw [h0]
    exact koszul_bot
  · apply koszul_full
    apply le_antisymm hR
    refine hx.trans ?_
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hx (hR hr))
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      exact hr0 hc.symm
    rw [Submodule.span_singleton_le_iff_mem]
    have : x = c⁻¹ • r := by
      rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [this]
    exact R.smul_mem _ hr

end words

section fields
variable (l : ℕ) [Fact l.Prime] (F : Type) [Field F]

theorem steinberg_le : steinberg l F ≤
    LinearMap.range (TensorAlgebra.ι (ZMod l) (M := KOne l F)) *
      LinearMap.range (TensorAlgebra.ι (ZMod l) (M := KOne l F)) := by
  unfold steinberg
  rw [Submodule.span_le]
  rintro _ ⟨a, b, -, rfl⟩
  exact Submodule.mul_mem_mul ⟨_, rfl⟩ ⟨_, rfl⟩

theorem span_symb : LinearMap.range (TensorAlgebra.ι (ZMod l) (M := KOne l F)) ≤
    Submodule.span (ZMod l) (Set.range (symb l F)) := by
  rintro _ ⟨w, rfl⟩
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | tmul c a =>
    have : (c ⊗ₜ[ℤ] a : KOne l F) = c • ((1 : ZMod l) ⊗ₜ[ℤ] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Additive.toMul a, rfl⟩)
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

theorem case_two (h : ∀ a b : Fˣ, symb l F a * symb l F b ∈ steinberg l F) : IsKoszul (steinberg l F) := by
  apply koszul_full
  apply le_antisymm (steinberg_le l F)
  refine (mul_le_mul' (span_symb l F) (span_symb l F)).trans ?_
  rw [Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  exact h a b

theorem tmul_int {M : Type} [AddCommGroup M] (c : ZMod l) (n : ℤ) (x : M) :
    c ⊗ₜ[ℤ] (n • x) = (c * (n : ZMod l)) ⊗ₜ[ℤ] x := by
  have h1 : c ⊗ₜ[ℤ] (n • x) = n • (c ⊗ₜ[ℤ] x) := map_zsmul (TensorProduct.mk ℤ (ZMod l) M c) n x
  have h2 : (n • c) ⊗ₜ[ℤ] x = n • (c ⊗ₜ[ℤ] x) := map_zsmul ((TensorProduct.mk ℤ (ZMod l) M).flip x) n c
  rw [h1, ← h2, zsmul_eq_mul, mul_comm]

theorem case_three (h : ∃ g : Fˣ, ∀ a : Fˣ, ∃ (m : ℤ) (c : Fˣ), a = g ^ m * c ^ l) : IsKoszul (steinberg l F) := by
  obtain ⟨g, hg⟩ := h
  apply koszul_cyclic (steinberg l F) ((1 : ZMod l) ⊗ₜ[ℤ] Additive.ofMul g) _ (steinberg_le l F)
  intro w
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, (zero_smul _ _).symm⟩
  | tmul c a =>
    obtain ⟨m, d, hd⟩ := hg (Additive.toMul a)
    have ha : a = m • Additive.ofMul g + (l : ℤ) • Additive.ofMul d := by
      apply Additive.toMul.injective
      rw [hd, toMul_add, toMul_zsmul, toMul_zsmul, zpow_natCast]
      rfl
    refine ⟨c * m, ?_⟩
    have h1 : (c ⊗ₜ[ℤ] ((l : ℤ) • Additive.ofMul d) : KOne l F) = 0 := by
      refine (tmul_int l c l (Additive.ofMul d)).trans ?_
      rw [Int.cast_natCast, ZMod.natCast_self, mul_zero, TensorProduct.zero_tmul]
    rw [ha, TensorProduct.tmul_add, h1, add_zero]
    refine (tmul_int l c m (Additive.ofMul g)).trans ?_
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    exact ⟨c + d, (add_smul _ _ _).symm⟩

theorem case_four [Finite F] : IsKoszul (steinberg l F) := by
  apply case_three
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  refine ⟨g, fun a => ?_⟩
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hg a)
  exact ⟨m, 1, by rw [hm, one_pow, mul_one]⟩

theorem case_five : IsKoszul (steinberg l ℝ) := by
  apply case_three
  have hl : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  have hpos : ∀ x : ℝˣ, 0 < (x : ℝ) → ∃ c : ℝˣ, x = c ^ l := by
    intro x hx
    have hr : (0 : ℝ) < (x : ℝ) ^ ((l : ℝ)⁻¹) := Real.rpow_pos_of_pos hx _
    refine ⟨Units.mk0 _ hr.ne', Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Real.rpow_inv_natCast_pow hx.le hl]
  refine ⟨-1, fun a => ?_⟩
  rcases lt_or_gt_of_ne a.ne_zero with h | h
  · obtain ⟨c, hc⟩ := hpos (-a) (by rw [Units.val_neg]; linarith)
    exact ⟨1, c, by rw [← hc, zpow_one, neg_one_mul, neg_neg]⟩
  · obtain ⟨c, hc⟩ := hpos a h
    exact ⟨0, c, by rw [← hc, zpow_zero, one_mul]⟩

end fields

end OMA.P407344

theorem OMA.solution : type_of% @OMA.S_mo_407344.main := by
  intro l _ F _
  refine ⟨?_, OMA.P407344.case_two l F, OMA.P407344.case_three l F, fun h => ?_, OMA.P407344.case_five l⟩
  · rintro ⟨κ, b, s, hs⟩
    exact OMA.P407344.koszul_monomial b _ s hs
  · haveI := h
    exact OMA.P407344.case_four l F
