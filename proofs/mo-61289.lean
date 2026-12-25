import OMAStatements.S_mo_61289

open TensorProduct IsLocalRing

universe u

lemma eq_of_idem_nil {S : Type*} [CommRing S] (a b : S) (ha : IsIdempotentElem a)
    (hb : IsIdempotentElem b) (h : IsNilpotent (a - b)) : a = b := by
  have h3 : (a - b) ^ 3 = a - b := by
    have ha' : a * a = a := ha
    have hb' : b * b = b := hb
    linear_combination (a - 3 * b + 1) * ha' + (3 * a - b - 1) * hb'
  have hp : ∀ k : ℕ, (a - b) ^ (3 ^ k) = a - b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, h3]
  obtain ⟨n, hn⟩ := h
  have : (a - b) ^ (3 ^ n) = 0 :=
    pow_eq_zero_of_le (Nat.lt_pow_self (by norm_num)).le hn
  rw [hp] at this
  exact sub_eq_zero.mp this

section
variable (A : Type u) [CommRing A] [IsLocalRing A]
variable (R : Type u) [CommRing R] [Algebra A R]

lemma ker_incl_nil (hm : IsNilpotent (maximalIdeal A)) (x : R)
    (hx : (1 : ResidueField A) ⊗ₜ[A] x = 0) : IsNilpotent x := by
  have hmem : x ∈ (maximalIdeal A).map (algebraMap A R) := by
    have h3 : x ⊗ₜ[A] (1 : ResidueField A) = 0 := by
      have := congrArg (TensorProduct.comm A (ResidueField A) R) hx
      simpa using this
    have h4 : (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R (maximalIdeal A))
        (Ideal.Quotient.mk _ x) = x ⊗ₜ[A] (1 : ResidueField A) := rfl
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R (maximalIdeal A)).injective
    rw [map_zero]
    exact h4.trans h3
  obtain ⟨n, hn⟩ := hm
  refine ⟨n, ?_⟩
  have : x ^ n ∈ ((maximalIdeal A).map (algebraMap A R)) ^ n := Ideal.pow_mem_pow hmem n
  rw [← Ideal.map_pow, hn] at this
  simpa using this
end

lemma inj_of_presentation (A R S H : Type u) [CommRing A] [CommRing R] [CommRing S]
    [Algebra A R] [Algebra A S] [Module.Flat A R] [Module.Flat A S] [AddCommGroup H] [Module A H]
    (d : R →ₗ[A] S) (ι : H →ₗ[A] R) (hι : Function.Injective ι) (hdι : ∀ h, d (ι h) = 0)
    (Z F M : Type u) [AddCommGroup Z] [Module A Z] [AddCommGroup F] [Module A F] [Module.Flat A F]
    [AddCommGroup M] [Module A M] (i : Z →ₗ[A] F) (p : F →ₗ[A] M) (hi : Function.Injective i)
    (hp : Function.Surjective p) (hex : Function.Exact i p)
    (hP : ∀ x : Z ⊗[A] R, LinearMap.lTensor Z d x = 0 →
      ∃ z : Z ⊗[A] H, LinearMap.lTensor Z ι z = x) :
    Function.Injective (LinearMap.lTensor M ι) := by
  have hnat : ∀ {M M' Q Q' : Type u} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
      [AddCommGroup Q] [Module A Q] [AddCommGroup Q'] [Module A Q']
      (g : M →ₗ[A] M') (h : Q →ₗ[A] Q') (w : M ⊗[A] Q),
      LinearMap.rTensor Q' g (LinearMap.lTensor M h w) =
        LinearMap.lTensor M' h (LinearMap.rTensor Q g w) := by
    intro M M' Q Q' _ _ _ _ _ _ _ _ g h w
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor]
  have hexd : ∀ (M : Type u) [AddCommGroup M] [Module A M] (z : M ⊗[A] H),
      LinearMap.lTensor M d (LinearMap.lTensor M ι z) = 0 := by
    intro M _ _ z
    have : d ∘ₗ ι = 0 := by
      ext h
      exact hdι h
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, this, LinearMap.lTensor_zero]
    rfl
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, hy⟩ := LinearMap.rTensor_surjective H hp x
  have h0 : LinearMap.rTensor R p (LinearMap.lTensor F ι y) = 0 := by
    rw [hnat, hy, hx]
  obtain ⟨t, ht⟩ := (rTensor_exact R hex hp _).mp h0
  have ht0 : LinearMap.lTensor Z d t = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := S) i hi
    rw [hnat, ht, hexd, map_zero]
  obtain ⟨z, hz⟩ := hP t ht0
  have hyz : y = LinearMap.rTensor H i z := by
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := F) ι hι
    rw [← hnat, hz, ht]
  rw [← hy, hyz, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  have : p ∘ₗ i = 0 := by
    ext w
    exact hex.apply_apply_eq_zero w
  rw [this, LinearMap.rTensor_zero]
  rfl

noncomputable instance instModQ (A : Type u) [CommRing A] [IsLocalRing A] (M : Type u)
    [AddCommGroup M] [Module A M] :
    Module (ResidueField A) (M ⧸ maximalIdeal A • (⊤ : Submodule A M)) :=
  inferInstanceAs (Module (A ⧸ maximalIdeal A) (M ⧸ maximalIdeal A • (⊤ : Submodule A M)))

instance instTowerQ (A : Type u) [CommRing A] [IsLocalRing A] (M : Type u)
    [AddCommGroup M] [Module A M] :
    IsScalarTower A (ResidueField A) (M ⧸ maximalIdeal A • (⊤ : Submodule A M)) :=
  IsScalarTower.of_algebraMap_smul fun a x => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl

set_option maxHeartbeats 1000000 in
lemma core.{v} : type_of% @OMA.S_mo_61289.main.{v} := by
  intro A _ _ hm R S _ _ _ _ _ _ r s hred
  set d : R →ₗ[A] S := r.toLinearMap - s.toLinearMap with hd
  set rK := Algebra.TensorProduct.map (AlgHom.id A (ResidueField A)) r with hrK
  set sK := Algebra.TensorProduct.map (AlgHom.id A (ResidueField A)) s with hsK
  -- idempotents lift to global functions
  have hlift : ∀ e : (ResidueField A) ⊗[A] R, IsIdempotentElem e → rK e = sK e →
      ∃ h : LinearMap.ker d, (1 : (ResidueField A)) ⊗ₜ[A] (h : R) = e := by
    intro e he hrs
    let f : R →+* (ResidueField A) ⊗[A] R := (Algebra.TensorProduct.includeRight : R →ₐ[A] (ResidueField A) ⊗[A] R).toRingHom
    have hf : ∀ x, f x = 1 ⊗ₜ x := fun x => rfl
    have hsurj : Function.Surjective f := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, map_zero f⟩
      | tmul k x =>
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective k
        refine ⟨a • x, ?_⟩
        rw [hf, ← TensorProduct.smul_tmul]
        congr 1
        rw [Algebra.smul_def, mul_one]
        rfl
      | add x y hx hy =>
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        exact ⟨a + b, map_add f a b⟩
    obtain ⟨e', he', hfe⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent f
      (fun x hx => ker_incl_nil A R hm x hx) e (hsurj e) he
    have h1 : (1 : (ResidueField A)) ⊗ₜ[A] (r e' - s e') = 0 := by
      have h2 : rK (1 ⊗ₜ e') = sK (1 ⊗ₜ e') := by rw [← hf, hfe]; exact hrs
      simp only [hrK, hsK, Algebra.TensorProduct.map_tmul, map_one] at h2
      rw [tmul_sub, h2, sub_self]
    have hrs' : r e' = s e' :=
      eq_of_idem_nil _ _ (he'.map r) (he'.map s) (ker_incl_nil A S hm _ h1)
    exact ⟨⟨e', by simp [hd, hrs']⟩, by rw [← hf]; exact hfe⟩
  have hspan : ∀ x : (ResidueField A) ⊗[A] R, rK x = sK x →
      ∃ z : (ResidueField A) ⊗[A] LinearMap.ker d, LinearMap.lTensor (ResidueField A) (LinearMap.ker d).subtype z = x := by
    intro x hx
    have := hred x hx
    refine Submodule.span_induction
      (p := fun x _ => ∃ z : (ResidueField A) ⊗[A] LinearMap.ker d, LinearMap.lTensor (ResidueField A) (LinearMap.ker d).subtype z = x)
      ?_ ?_ ?_ ?_ this
    · rintro e ⟨he, hrs⟩
      obtain ⟨h, rfl⟩ := hlift e he hrs
      exact ⟨1 ⊗ₜ h, rfl⟩
    · exact ⟨0, map_zero _⟩
    · rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a + b, map_add _ _ _⟩
    · rintro k _ _ ⟨a, rfl⟩
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective k
      refine ⟨c • a, ?_⟩
      rw [map_smul]
      exact (IsScalarTower.algebraMap_smul (ResidueField A) c _).symm
  let P : ∀ (M : Type v) [AddCommGroup M] [Module A M], Prop := fun M _ _ =>
    ∀ x : M ⊗[A] R, LinearMap.lTensor M d x = 0 →
      ∃ z : M ⊗[A] LinearMap.ker d, LinearMap.lTensor M (LinearMap.ker d).subtype z = x
  -- the case of vector spaces over the residue field
  have hfield : ∀ (N : Type v) [AddCommGroup N] [Module A N] [Module (ResidueField A) N] [IsScalarTower A (ResidueField A) N],
      P N := by
    intro N _ _ _ _ x hx
    let eR := AlgebraTensorModule.cancelBaseChange A (ResidueField A) (ResidueField A) N R
    let eS := AlgebraTensorModule.cancelBaseChange A (ResidueField A) (ResidueField A) N S
    let dK : (ResidueField A) ⊗[A] R →ₗ[(ResidueField A)] (ResidueField A) ⊗[A] S := d.baseChange (ResidueField A)
    have hcomm : ∀ w : N ⊗[(ResidueField A)] ((ResidueField A) ⊗[A] R),
        eS (LinearMap.lTensor N dK w) = LinearMap.lTensor N d (eR w) := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul n t =>
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
        | tmul k y =>
          simp [eR, eS, dK, AlgebraTensorModule.cancelBaseChange_tmul]
    have hw : eR.symm x ∈ LinearMap.ker (LinearMap.lTensor N dK) := by
      rw [LinearMap.mem_ker]
      apply eS.injective
      rw [hcomm, LinearEquiv.apply_symm_apply, hx, map_zero]
    replace hw : eR.symm x ∈ LinearMap.range (LinearMap.lTensor N (LinearMap.ker dK).subtype) :=
      (Module.Flat.lTensor_exact N (LinearMap.exact_subtype_ker_map dK) _).mp hw
    obtain ⟨v, hv⟩ := hw
    have key : ∀ v : N ⊗[(ResidueField A)] LinearMap.ker dK,
        ∃ z : N ⊗[A] LinearMap.ker d, LinearMap.lTensor N (LinearMap.ker d).subtype z =
          eR (LinearMap.lTensor N (LinearMap.ker dK).subtype v) := by
      intro v
      induction v using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | add a b ha hb =>
        obtain ⟨za, hza⟩ := ha
        obtain ⟨zb, hzb⟩ := hb
        exact ⟨za + zb, by simp only [map_add, hza, hzb]⟩
      | tmul n t =>
        obtain ⟨t, ht⟩ := t
        have ht' : rK t = sK t := by
          have h0 : dK t = 0 := ht
          have h1 : ∀ t, dK t = rK t - sK t := by
            intro t
            induction t using TensorProduct.induction_on with
            | zero => simp
            | add a b ha hb => simp only [map_add, ha, hb]; abel
            | tmul k y => simp [dK, hd, hrK, hsK, tmul_sub]
          rw [h1, sub_eq_zero] at h0
          exact h0
        obtain ⟨z, hz⟩ := hspan t ht'
        have key2 : ∀ (n : N) (z : (ResidueField A) ⊗[A] LinearMap.ker d),
            ∃ w : N ⊗[A] LinearMap.ker d, LinearMap.lTensor N (LinearMap.ker d).subtype w =
              eR (n ⊗ₜ[(ResidueField A)] LinearMap.lTensor (ResidueField A) (LinearMap.ker d).subtype z) := by
          intro n z
          induction z using TensorProduct.induction_on with
          | zero => exact ⟨0, by simp⟩
          | add a b ha hb =>
            obtain ⟨za, hza⟩ := ha
            obtain ⟨zb, hzb⟩ := hb
            exact ⟨za + zb, by simp only [map_add, tmul_add, hza, hzb]⟩
          | tmul k h =>
            refine ⟨(k • n) ⊗ₜ h, ?_⟩
            simp [eR, AlgebraTensorModule.cancelBaseChange_tmul]
        obtain ⟨w, hw⟩ := key2 n z
        refine ⟨w, ?_⟩
        rw [hw, hz]
        rfl
    obtain ⟨z, hz⟩ := key v
    refine ⟨z, ?_⟩
    rw [hz, hv, LinearEquiv.apply_symm_apply]
  have hexd : ∀ (M : Type v) [AddCommGroup M] [Module A M]
      (z : M ⊗[A] LinearMap.ker d),
      LinearMap.lTensor M d (LinearMap.lTensor M (LinearMap.ker d).subtype z) = 0 := by
    intro M _ _ z
    have : d ∘ₗ (LinearMap.ker d).subtype = 0 := by
      ext h
      exact h.2
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, this, LinearMap.lTensor_zero]
    rfl
  have hnat : ∀ {M M' Q Q' : Type v} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
      [AddCommGroup Q] [Module A Q] [AddCommGroup Q'] [Module A Q']
      (g : M →ₗ[A] M') (h : Q →ₗ[A] Q') (w : M ⊗[A] Q),
      LinearMap.rTensor Q' g (LinearMap.lTensor M h w) =
        LinearMap.lTensor M' h (LinearMap.rTensor Q g w) := by
    intro M M' Q Q' _ _ _ _ _ _ _ _ g h w
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor]
  -- extensions
  have hext : ∀ (M' M M'' : Type v) [AddCommGroup M'] [Module A M'] [AddCommGroup M] [Module A M]
      [AddCommGroup M''] [Module A M''] (i : M' →ₗ[A] M) (p : M →ₗ[A] M''),
      Function.Injective i → Function.Surjective p → Function.Exact i p → P M' → P M'' → P M := by
    intro M' M M'' _ _ _ _ _ _ i p hi hp hex h' h'' x hx
    obtain ⟨y'', hy''⟩ := h'' (LinearMap.rTensor R p x) (by rw [← hnat, hx, map_zero])
    obtain ⟨y, hy⟩ := LinearMap.rTensor_surjective (LinearMap.ker d) hp y''
    have h0 : LinearMap.rTensor R p (x - LinearMap.lTensor M (LinearMap.ker d).subtype y) = 0 := by
      rw [map_sub, hnat, hy, hy'', sub_self]
    obtain ⟨z, hz⟩ := (rTensor_exact R hex hp _).mp h0
    have hz0 : LinearMap.lTensor M' d z = 0 := by
      apply Module.Flat.rTensor_preserves_injective_linearMap (M := S) i hi
      rw [hnat, hz, map_sub, hx, hexd, sub_zero, map_zero]
    obtain ⟨w, hw⟩ := h' z hz0
    refine ⟨y + LinearMap.rTensor _ i w, ?_⟩
    rw [map_add, ← hnat, hw, hz]
    abel
  have hind : ∀ (k : ℕ) (M : Type v) [AddCommGroup M] [Module A M],
      (maximalIdeal A) ^ k • (⊤ : Submodule A M) = ⊥ → P M := by
    intro k
    induction k with
    | zero =>
      intro M _ _ h x _
      rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul] at h
      have : Subsingleton M := (Submodule.subsingleton_iff A).mp
        (subsingleton_of_bot_eq_top h.symm)
      exact ⟨0, Subsingleton.elim _ _⟩
    | succ k ih =>
      intro M _ _ h
      set N : Submodule A M := maximalIdeal A • ⊤ with hN
      refine hext N M (M ⧸ N) N.subtype N.mkQ N.injective_subtype N.mkQ_surjective
        (LinearMap.exact_subtype_mkQ N) (ih N ?_) ?_
      · apply Submodule.map_injective_of_injective N.injective_subtype
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, Submodule.map_bot,
          hN, ← Submodule.mul_smul, ← pow_succ]
        exact h
      · exact hfield (M ⧸ maximalIdeal A • (⊤ : Submodule A M))
  have hP : ∀ (M : Type v) [AddCommGroup M] [Module A M], P M := by
    intro M _ _
    obtain ⟨n, hn⟩ := hm
    refine hind n M ?_
    rw [hn, Submodule.zero_eq_bot, Submodule.bot_smul]
  have hrex : ∀ (M' M M'' : Type v) [AddCommGroup M'] [Module A M'] [AddCommGroup M] [Module A M]
      [AddCommGroup M''] [Module A M''] (i : M' →ₗ[A] M) (p : M →ₗ[A] M''),
      Function.Surjective p → Function.Exact i p → ∀ x : M ⊗[A] R,
        LinearMap.rTensor R p x = 0 → ∃ t, LinearMap.rTensor R i t = x := by
    intro M' M M'' _ _ _ _ _ _ i p hp hex x hx
    exact (rTensor_exact R hex hp x).mp hx
  have hdz : ∀ (M' M : Type v) [AddCommGroup M'] [Module A M'] [AddCommGroup M] [Module A M]
      (i : M' →ₗ[A] M), Function.Injective i → ∀ (t : M' ⊗[A] R) (x : M ⊗[A] R),
        LinearMap.rTensor R i t = x → LinearMap.lTensor M d x = 0 → LinearMap.lTensor M' d t = 0 := by
    intro M' M _ _ _ _ i hi t x ht hx
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := S) i hi
    rw [hnat, ht, hx, map_zero]
  -- injectivity of the comparison map
  have hinj : ∀ (M : Type v) [AddCommGroup M] [Module A M],
      Function.Injective (LinearMap.lTensor M (LinearMap.ker d).subtype) := by
    intro M _ _
    let p : (M →₀ A) →ₗ[A] M := Finsupp.linearCombination A id
    have hp : Function.Surjective p := Finsupp.linearCombination_id_surjective A M
    exact inj_of_presentation A R S _ d (LinearMap.ker d).subtype
      (LinearMap.ker d).injective_subtype (fun h => h.2) (LinearMap.ker p) (M →₀ A) M
      (LinearMap.ker p).subtype p (LinearMap.ker p).injective_subtype hp
      (LinearMap.exact_subtype_ker_map p) (hP (LinearMap.ker p))
  refine ⟨?_, fun M _ _ => ⟨hinj M, ?_⟩⟩
  · rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
    intro N N' _ _ _ _ f hf a b hab
    apply hinj N
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := R) f hf
    rw [hnat, hnat, hab]
  · apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      exact hexd M z
    · intro x hx
      exact hP M x hx

theorem OMA.solution : type_of% @OMA.S_mo_61289.main := core
