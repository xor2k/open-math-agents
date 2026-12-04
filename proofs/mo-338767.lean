import OMAStatements.S_mo_338767
open OMA.S_mo_338767
open scoped TensorProduct BigOperators
open Equiv

namespace MOSchur
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

noncomputable def ins (f : I → I) : Power I W →ₗ[ℂ] Power I (WithStandard I W) :=
  PiTensorProduct.map fun i => TensorProduct.mk ℂ (I → ℂ) W (Pi.single (f i) 1)

noncomputable def out (f : I → I) : Power I (WithStandard I W) →ₗ[ℂ] Power I W :=
  PiTensorProduct.map fun i =>
    (TensorProduct.lid ℂ W).toLinearMap ∘ₗ TensorProduct.map (LinearMap.proj (f i)) LinearMap.id

lemma out_act (A : Matrix I I ℂ) (f g : I → I) (x : Power I W) :
    out f (actMatrix A (ins g x)) = (∏ i, A (f i) (g i)) • x := by
  change ((out f).comp ((actMatrix A).comp (ins g))) x =
    ((∏ i, A (f i) (g i)) • (LinearMap.id : Power I W →ₗ[ℂ] Power I W)) x
  congr 1
  apply PiTensorProduct.ext
  ext v : 1
  simp [out, actMatrix, ins, PiTensorProduct.map_tprod, MultilinearMap.map_smul_univ]

lemma out_ins (f g : I → I) (x : Power I W) :
    out f (ins g x) = if f = g then x else 0 := by
  classical
  have h := out_act (1 : Matrix I I ℂ) f g x
  simp only [actMatrix, Matrix.toLin'_one, TensorProduct.map_id, PiTensorProduct.map_id,
    LinearMap.id_apply] at h
  rw [h]
  split_ifs with he
  · subst g
    simp
  · obtain ⟨i, hi⟩ : ∃ i, f i ≠ g i := by
      by_contra! hh
      exact he (funext hh)
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp
    · simp [hi]

lemma reconstruct (x : Power I (WithStandard I W)) :
    (∑ f : I → I, ins f (out f x)) = x := by
  suffices h : (∑ f : I → I, (ins f).comp (out f) :
      Power I (WithStandard I W) →ₗ[ℂ] Power I (WithStandard I W)) = LinearMap.id by
    simpa [LinearMap.sum_apply] using LinearMap.congr_fun h x
  have hslot (z : WithStandard I W) :
      (∑ j : I, TensorProduct.mk ℂ (I → ℂ) W (Pi.single j 1)
        ((TensorProduct.lid ℂ W) (TensorProduct.map (LinearMap.proj j) LinearMap.id z))) = z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.proj_apply, LinearMap.id_apply,
        TensorProduct.lid_tmul, TensorProduct.mk_apply, ← TensorProduct.smul_tmul]
      rw [← TensorProduct.sum_tmul]
      congr 1
      ext k
      simp [Pi.single_apply]
    | add z t hz ht =>
      simp only [map_add, Finset.sum_add_distrib, hz, ht]
  apply PiTensorProduct.ext
  ext v : 1
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.id_apply, ins, out, PiTensorProduct.map_tprod]
  symm
  have h := (PiTensorProduct.tprod ℂ).map_sum (fun (i j : I) =>
      TensorProduct.mk ℂ (I → ℂ) W (Pi.single j 1)
        ((TensorProduct.lid ℂ W) (TensorProduct.map (LinearMap.proj j) LinearMap.id (v i))))
  simp only [hslot] at h
  convert h using 1
  exact Fintype.sum_equiv (Equiv.refl (I → I)) _ _ (fun _ => rfl)

lemma eps_mul (p q : Perm I) : epsilon (p * q) = epsilon p * epsilon q := by
  simp [epsilon, Equiv.Perm.sign_mul]

lemma eps_inv (p : Perm I) : epsilon p⁻¹ = epsilon p := by
  simp [epsilon]

lemma eps_one : epsilon (1 : Perm I) = 1 := by simp [epsilon]

lemma eps_sq (p : Perm I) : epsilon p * epsilon p = 1 := by
  calc
    epsilon p * epsilon p = epsilon p⁻¹ * epsilon p := by rw [eps_inv]
    _ = 1 := by rw [← eps_mul, inv_mul_cancel, eps_one]

noncomputable def lift : Power I W →ₗ[ℂ] Power I (WithStandard I W) :=
  ∑ p : Perm I, epsilon p • ins p

lemma out_lift (f : I → I) (x : Power I W) :
    out f (lift x) = ∑ p : Perm I, epsilon p • (if f = (p : I → I) then x else 0) := by
  simp [lift, LinearMap.sum_apply, out_ins]

lemma out_lift_perm (p : Perm I) (x : Power I W) :
    out p (lift x) = epsilon p • x := by
  classical
  rw [out_lift, Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    have h : (p : I → I) ≠ (q : I → I) :=
      fun h => hq (Equiv.ext (fun i => (congrFun h i).symm))
    simp [h]
  · simp

lemma lift_injective : Function.Injective (lift (I := I) (W := W)) := by
  intro x y h
  have hh : out (1 : Perm I) (lift x) = out (1 : Perm I) (lift y) :=
    congrArg (out (W := W) ((1 : Perm I) : I → I)) h
  rw [out_lift_perm, out_lift_perm, eps_one, one_smul, one_smul] at hh
  exact hh

lemma lift_fixed (x : Power I W) : lift x ∈ fixed := by
  classical
  rw [fixed, Representation.mem_invariants]
  intro A
  change actMatrix A.val (lift x) = lift x
  have h (f : I → I) :
      out f (actMatrix A.val (lift x)) = (A.val.submatrix f id).det • x := by
    rw [← Matrix.det_transpose (A.val.submatrix f id), Matrix.det_apply']
    simp only [lift, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, out_act,
      smul_smul, Finset.sum_smul, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, epsilon]
  calc
    actMatrix A.val (lift x) = ∑ f : I → I, ins f (out f (actMatrix A.val (lift x))) :=
      (reconstruct _).symm
    _ = ∑ f : I → I, ins f (out f (lift x)) := ?_
    _ = lift x := reconstruct _
  apply Finset.sum_congr rfl
  intro f _
  rw [h]
  congr 1
  by_cases hf : Function.Injective f
  · let p : Perm I := Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩
    change (A.val.submatrix (⇑p) id).det • x = out p (lift x)
    rw [Matrix.det_permute, out_lift_perm, A.property, mul_one]
    rfl
  · obtain ⟨i,j,hij,hn⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
      by_contra! hh
      exact hf (fun _ _ h => hh _ _ h)
    rw [Matrix.det_zero_of_row_eq hn (by funext k; exact congrArg (fun t => A.val t k) hij),
      zero_smul, out_lift]
    symm
    apply Finset.sum_eq_zero
    intro p _
    have hne : f ≠ (p : I → I) := by
      intro he
      apply hn
      exact p.injective (by simpa only [he] using hij)
    simp [hne]

noncomputable def monomial (s : Perm I) (d : I → ℂ) : Matrix I I ℂ :=
  (Matrix.diagonal d).submatrix id s

lemma out_monomial (s : Perm I) (d : I → ℂ) (f : I → I)
    (x : Power I (WithStandard I W)) :
    out f (actMatrix (monomial s d) x) =
      (∏ i, d (f i)) • out (fun i => s.symm (f i)) x := by
  classical
  conv_lhs => rw [← reconstruct x]
  simp only [map_sum, out_act]
  rw [Finset.sum_eq_single (fun i => s.symm (f i))]
  · simp [monomial]
  · intro g _ hg
    obtain ⟨i, hi⟩ : ∃ i, f i ≠ s (g i) := by
      by_contra! h
      exact hg (funext fun i => by rw [h i, s.symm_apply_apply])
    rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_smul]
    simp [monomial, Matrix.diagonal_apply_ne _ hi]
  · simp

lemma diagonal_prod (a b : I) (hne : a ≠ b) :
    (∏ i, (Function.update (Function.update (fun _ : I => (1 : ℂ)) b (1/2)) a 2) i) = 1 := by
  rw [Finset.prod_update_of_mem (Finset.mem_univ a),
    Finset.prod_update_of_mem (by simp [Ne.symm hne] : b ∈ Finset.univ \ {a})]
  norm_num

lemma fixed_out_zero (x : Power I (WithStandard I W)) (hx : x ∈ fixed)
    (f : I → I) (hf : ¬ Function.Injective f) : out f x = 0 := by
  classical
  have hn : ¬ Function.Surjective f := fun h => hf (Finite.injective_iff_surjective.mpr h)
  obtain ⟨b,hb⟩ : ∃ b, ∀ i, f i ≠ b := by
    by_contra! h
    exact hn h
  let a := f b
  let d : I → ℂ := Function.update (Function.update (fun _ => 1) b (1/2)) a 2
  have hd : (monomial (1 : Perm I) d).det = 1 := by
    rw [monomial, Matrix.det_permute', Matrix.det_diagonal]
    change epsilon (1 : Perm I) * (∏ i, d i) = 1
    rw [eps_one, one_mul, diagonal_prod a b (hb b)]
  have he := (Representation.mem_invariants _ _).mp hx ⟨monomial 1 d, hd⟩
  change actMatrix (monomial 1 d) x = x at he
  have hc := congrArg (out f) he
  rw [out_monomial] at hc
  change (∏ i, d (f i)) • out f x = out f x at hc
  let r (i : I) : ℝ := if f i = a then 2 else 1
  have hdf (i : I) : d (f i) = Complex.ofReal (r i) := by
    by_cases h : f i = a <;> simp [d, r, h, hb i]
  have hneq : (∏ i, d (f i)) ≠ 1 := by
    have hprod : 1 < ∏ i, r i := by
      have hlt : (∏ _ : I, (1 : ℝ)) < ∏ i, r i := by
        apply Finset.prod_lt_prod
        · intros; norm_num
        · intro i _
          dsimp [r]
          split_ifs <;> norm_num
        · exact ⟨b, Finset.mem_univ _, by simp [r, a]⟩
      simpa using hlt
    have hcprod : (∏ i, d (f i)) = Complex.ofReal (∏ i, r i) := by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl (fun i _ => hdf i)
    intro heq
    apply (ne_of_gt hprod)
    apply Complex.ofReal_injective
    rw [← hcprod, heq, Complex.ofReal_one]
  have hz : ((∏ i, d (f i)) - 1) • out f x = 0 := by
    rw [sub_smul, hc, one_smul, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hneq)

lemma fixed_out_perm [Nonempty I] (x : Power I (WithStandard I W)) (hx : x ∈ fixed)
    (p : Perm I) : out p x = epsilon p • out id x := by
  classical
  let a : I := Classical.choice inferInstance
  let d : I → ℂ := Function.update (fun _ => 1) a (epsilon p)
  have hd : (∏ i, d i) = epsilon p := by
    simp [d, Finset.prod_update_of_mem (Finset.mem_univ a)]
  have hdet : (monomial p d).det = 1 := by
    rw [monomial, Matrix.det_permute', Matrix.det_diagonal, hd]
    exact eps_sq p
  have he := (Representation.mem_invariants _ _).mp hx ⟨monomial p d, hdet⟩
  change actMatrix (monomial p d) x = x at he
  have hc := congrArg (out (p : I → I)) he
  rw [out_monomial, Equiv.prod_comp p d, hd] at hc
  rw [← hc]
  simp only [Equiv.symm_apply_apply]
  rfl

lemma fixed_is_lift [Nonempty I] (x : Power I (WithStandard I W)) (hx : x ∈ fixed) :
    lift (out id x) = x := by
  classical
  calc
    lift (out id x) = ∑ f : I → I, ins f (out f (lift (out id x))) := (reconstruct _).symm
    _ = ∑ f : I → I, ins f (out f x) := by
      apply Finset.sum_congr rfl
      intro f _
      congr 1
      by_cases hf : Function.Injective f
      · let p : Perm I := Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩
        change out p (lift (out id x)) = out p x
        rw [out_lift_perm, fixed_out_perm x hx]
      · rw [fixed_out_zero x hx f hf, fixed_out_zero _ (lift_fixed _) f hf]
    _ = x := reconstruct _

lemma slot_ins (s : Perm I) (f : I → I) (x : Power I W) :
    slot s (ins f x) = ins (fun i => f (s.symm i)) (slot s x) := by
  change ((slot s).comp (ins f)) x = ((ins _).comp (slot s)) x
  congr 1
  apply PiTensorProduct.ext
  ext v : 1
  simp [slot, ins, PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod]

lemma out_slot (s : Perm I) (f : I → I) (x : Power I (WithStandard I W)) :
    out f (slot s x) = slot s (out (fun i => f (s i)) x) := by
  change ((out f).comp (slot s)) x = ((slot s).comp (out _)) x
  congr 1
  apply PiTensorProduct.ext
  ext v : 1
  simp [slot, out, PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod]

lemma slot_lift (s : Perm I) (x : Power I W) :
    slot s (lift x) = epsilon s • lift (slot s x) := by
  classical
  simp only [lift, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    slot_ins, Finset.smul_sum, smul_smul]
  apply Fintype.sum_equiv (Equiv.mulRight s⁻¹)
  intro p
  change epsilon p • ins (fun i => p (s.symm i)) (slot s x) =
    (epsilon s * epsilon (p * s⁻¹)) • ins (⇑(p * s⁻¹)) (slot s x)
  rw [eps_mul, eps_inv]
  have h : epsilon s * (epsilon p * epsilon s) = epsilon p := by
    rw [mul_left_comm, eps_sq, mul_one]
  rw [h]
  rfl

noncomputable def extract : Power I (WithStandard I W) →ₗ[ℂ] Power I W :=
  ∑ p : Perm I, epsilon p • out p

lemma extract_slot (s : Perm I) (x : Power I (WithStandard I W)) :
    extract (slot s x) = epsilon s • slot s (extract x) := by
  classical
  simp only [extract, LinearMap.sum_apply, LinearMap.smul_apply, out_slot, map_sum, map_smul,
    Finset.smul_sum, smul_smul]
  apply Fintype.sum_equiv (Equiv.mulRight s)
  intro p
  change epsilon p • slot s (out (⇑(p * s)) x) =
    (epsilon s * epsilon (p * s)) • slot s (out (⇑(p * s)) x)
  rw [eps_mul, mul_left_comm, eps_sq, mul_one]

lemma extract_lift (x : Power I W) :
    extract (lift x) = (Fintype.card (Perm I) : ℂ) • x := by
  classical
  simp [extract, LinearMap.sum_apply, out_lift_perm, smul_smul, eps_sq, Nat.cast_smul_eq_nsmul]

lemma lift_sym (label : I → ℕ) (b : Bool) (x : Power I W) :
    lift (symmetrize label b x) =
      symmetrize label (!b) (lift x) := by
  classical
  simp only [symmetrize, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    slot_lift, smul_smul]
  apply Finset.sum_congr rfl
  intro p _
  cases b <;> simp [eps_sq]

lemma extract_sym (label : I → ℕ) (b : Bool) (x : Power I (WithStandard I W)) :
    extract (symmetrize label b x) =
      symmetrize label (!b) (extract x) := by
  classical
  simp only [symmetrize, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    extract_slot, smul_smul]
  apply Finset.sum_congr rfl
  intro p _
  cases b <;> simp [eps_sq]

lemma slot_actW (s : Perm I) (g : W →ₗ[ℂ] W) (x : Power I W) :
    slot s (actW g x) = actW g (slot s x) := by
  change ((slot s).comp (actW g)) x = ((actW g).comp (slot s)) x
  congr 1
  apply PiTensorProduct.ext
  ext v : 1
  simp [slot, actW, PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod]

lemma sym_actW (label : I → ℕ) (b : Bool) (g : W →ₗ[ℂ] W) (x : Power I W) :
    actW g (symmetrize label b x) = symmetrize label b (actW g x) := by
  classical
  simp only [symmetrize, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    slot_actW]

lemma ins_actW (f : I → I) (g : W →ₗ[ℂ] W) (x : Power I W) :
    ins f (actW g x) = actRight g (ins f x) := by
  change ((ins f).comp (actW g)) x = ((actRight g).comp (ins f)) x
  congr 1
  apply PiTensorProduct.ext
  ext v : 1
  simp [ins, actW, actRight, PiTensorProduct.map_tprod]

lemma lift_actW (g : W →ₗ[ℂ] W) (x : Power I W) :
    lift (actW g x) = actRight g (lift x) := by
  simp [lift, LinearMap.sum_apply, ins_actW]

lemma mem_invariant (m : ℕ) (x : horizontal m W) :
    lift (x : Power (Fin (2 * m - 1)) W) ∈ invariantSchur m W := by
  refine ⟨?_, lift_fixed _⟩
  obtain ⟨z, hz⟩ := x.property
  refine ⟨lift z, ?_⟩
  change symmetrize (fun i : Fin (2 * m - 1) => i.val % 2) true
    (symmetrize (fun i : Fin (2 * m - 1) => i.val / 2) false (lift z)) = lift x.val
  calc
    _ = symmetrize (fun i : Fin (2 * m - 1) => i.val % 2) true
        (lift (symmetrize (fun i : Fin (2 * m - 1) => i.val / 2) true z)) :=
      congrArg _ (lift_sym _ true z).symm
    _ = lift ((symmetrize _ false ∘ₗ symmetrize _ true) z) :=
      (lift_sym _ false (symmetrize _ true z)).symm
    _ = lift x.val := congrArg lift hz

lemma invariant_preimage (m : ℕ) [Nonempty (Fin (2 * m - 1))] (x : invariantSchur m W) :
    ∃ y : horizontal m W, lift (y : Power (Fin (2 * m - 1)) W) = x.val := by
  classical
  let I := Fin (2 * m - 1)
  let c : ℂ := Fintype.card (Perm I)
  have hc : c ≠ 0 := by
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hx : lift (out id x.val) = x.val := fixed_is_lift _ x.property.2
  obtain ⟨z, hz⟩ := x.property.1
  let R : Power I W →ₗ[ℂ] Power I W :=
    symmetrize (fun i : I => i.val % 2) false ∘ₗ symmetrize (fun i : I => i.val / 2) true
  have he : R (extract z) = c • out id x.val := by
    change symmetrize (fun i : I => i.val % 2) false
      (symmetrize (fun i : I => i.val / 2) true (extract z)) = _
    calc
      _ = symmetrize (fun i : I => i.val % 2) false
          (extract (symmetrize (fun i : I => i.val / 2) false z)) :=
        congrArg _ (extract_sym _ false z).symm
      _ = extract ((symmetrize _ true ∘ₗ symmetrize _ false) z) :=
        (extract_sym _ true (symmetrize _ false z)).symm
      _ = extract x.val := congrArg extract hz
      _ = extract (lift (out id x.val)) := congrArg extract hx.symm
      _ = c • out id x.val := extract_lift _
  refine ⟨⟨out id x.val, ?_⟩, hx⟩
  change out id x.val ∈ LinearMap.range R
  refine ⟨c⁻¹ • extract z, ?_⟩
  rw [map_smul, he, smul_smul, inv_mul_cancel₀ hc, one_smul]

lemma horizontal_act (m : ℕ) (g : W →ₗ[ℂ] W) (x : horizontal m W) :
    actW g x.val ∈ horizontal m W := by
  obtain ⟨z, hz⟩ := x.property
  refine ⟨actW g z, ?_⟩
  rw [← hz]
  simp only [LinearMap.comp_apply, sym_actW]

end MOSchur

theorem OMA.solution : type_of% @OMA.S_mo_338767.main := by
  intro m hm W _ _
  have : Nonempty (Fin (2 * m - 1)) := ⟨⟨0, by omega⟩⟩
  let L : horizontal m W →ₗ[ℂ] invariantSchur m W :=
    (MOSchur.lift.comp (horizontal m W).subtype).codRestrict _ (MOSchur.mem_invariant m)
  have hL : Function.Bijective L := by
    constructor
    · intro x y h
      apply Subtype.ext
      exact MOSchur.lift_injective (congrArg Subtype.val h)
    · intro x
      obtain ⟨y, hy⟩ := MOSchur.invariant_preimage m x
      exact ⟨y, Subtype.ext hy⟩
  refine ⟨LinearEquiv.ofBijective L hL, ?_⟩
  intro g x
  refine ⟨⟨actW g.toLinearMap x.val, MOSchur.horizontal_act m g.toLinearMap x⟩, rfl, ?_⟩
  exact MOSchur.lift_actW g.toLinearMap x.val
