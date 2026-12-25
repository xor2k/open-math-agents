import OMAStatements.S_mo_393702

namespace OMA.P_mo_393702

open OMA.S_mo_393702 Topology Filter

section Quot

variable (A : Gauge)

lemma cont_mkBt : Continuous A.mkBt := continuous_quotient_mk' (s := A.based)
lemma cont_mkB : Continuous A.mkB := continuous_quotient_mk' (s := A.full)
lemma surj_mkBt : Function.Surjective A.mkBt := Quotient.mk_surjective (s := A.based)

lemma mkBt_eq {x y : A.C} : A.mkBt x = A.mkBt y ↔ ∃ g : A.G, A.ev g = 1 ∧ g • x = y :=
  Quotient.eq (r := A.based)
lemma mkB_eq {x y : A.C} : A.mkB x = A.mkB y ↔ ∃ g : A.G, g • x = y := Quotient.eq (r := A.full)

lemma open_mkBt : IsOpenMap A.mkBt := by
  intro U hU
  have h : A.mkBt ⁻¹' (A.mkBt '' U) = ⋃ g ∈ {g : A.G | A.ev g = 1}, (fun x => g • x) ⁻¹' U := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨g, h1, h2⟩ := (mkBt_eq A).1 h.symm
      exact ⟨g, h1, h2 ▸ hx⟩
    · rintro ⟨g, h1, h2⟩
      exact ⟨g • y, h2, ((mkBt_eq A).2 ⟨g, h1, rfl⟩).symm⟩
  have h2 : IsOpen (A.mkBt ⁻¹' (A.mkBt '' U)) := by
    rw [h]
    exact isOpen_biUnion fun g _ => hU.preimage (continuous_const_smul g)
  exact h2

lemma open_mkB : IsOpenMap A.mkB := by
  intro U hU
  have h : A.mkB ⁻¹' (A.mkB '' U) = ⋃ g : A.G, (fun x => g • x) ⁻¹' U := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨g, h2⟩ := (mkB_eq A).1 h.symm
      exact ⟨g, h2 ▸ hx⟩
    · rintro ⟨g, h2⟩
      exact ⟨g • y, h2, ((mkB_eq A).2 ⟨g, rfl⟩).symm⟩
  have h2 : IsOpen (A.mkB ⁻¹' (A.mkB '' U)) := by
    rw [h]
    exact isOpen_iUnion fun g => hU.preimage (continuous_const_smul g)
  exact h2

lemma cont_proj : Continuous A.proj := Continuous.quotient_lift (s := A.based) (cont_mkB A) _

lemma open_proj : IsOpenMap A.proj := by
  intro U hU
  have h : A.proj '' U = A.mkB '' (A.mkBt ⁻¹' U) := by
    ext b
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨x, rfl⟩ := surj_mkBt A e
      exact ⟨x, he, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨A.mkBt x, hx, rfl⟩
  rw [h]
  exact open_mkB A _ (hU.preimage (cont_mkBt A))

lemma cont_rot : Continuous fun p : Circle × A.Bt => A.rot p.1 p.2 := by
  have hq : IsOpenQuotientMap (Prod.map id A.mkBt : Circle × A.C → Circle × A.Bt) :=
    IsOpenQuotientMap.id.prodMap ⟨surj_mkBt A, cont_mkBt A, open_mkBt A⟩
  rw [hq.isQuotientMap.continuous_iff]
  exact (cont_mkBt A).comp ((A.cst_cont.comp continuous_fst).smul continuous_snd)

lemma rot_one (e : A.Bt) : A.rot 1 e = e := by
  obtain ⟨x, rfl⟩ := surj_mkBt A e
  change A.mkBt (A.cst 1 • x) = A.mkBt x
  rw [map_one, one_smul]

lemma rot_mul (z w : Circle) (e : A.Bt) : A.rot (z * w) e = A.rot z (A.rot w e) := by
  obtain ⟨x, rfl⟩ := surj_mkBt A e
  change A.mkBt (A.cst (z * w) • x) = A.mkBt (A.cst z • A.cst w • x)
  rw [map_mul, mul_smul]

lemma proj_rot (z : Circle) (e : A.Bt) : A.proj (A.rot z e) = A.proj e := by
  obtain ⟨x, rfl⟩ := surj_mkBt A e
  exact ((mkB_eq A).2 ⟨A.cst z, rfl⟩).symm

lemma proj_eq {e e' : A.Bt} (h : A.proj e = A.proj e') : ∃ z, A.rot z e = e' := by
  obtain ⟨x, rfl⟩ := surj_mkBt A e
  obtain ⟨y, rfl⟩ := surj_mkBt A e'
  obtain ⟨g, hg⟩ := (mkB_eq A).1 h
  refine ⟨A.ev g, (mkBt_eq A).2 ⟨g * (A.cst (A.ev g))⁻¹, ?_, ?_⟩⟩
  · rw [map_mul, map_inv, A.ev_cst, mul_inv_cancel]
  · rw [mul_smul, inv_smul_smul, hg]

lemma rot_free (hA : A.Free) {z : Circle} {e : A.Bt} (h : A.rot z e = e) : z = 1 := by
  obtain ⟨x, rfl⟩ := surj_mkBt A e
  obtain ⟨g, h1, h2⟩ := (mkBt_eq A).1 h
  rw [← mul_smul] at h2
  have := congrArg A.ev (hA _ _ h2)
  rwa [map_mul, h1, one_mul, A.ev_cst, map_one] at this

end Quot

lemma key_abs {E B E' : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace E'] [T2Space E']
    (a : Circle → E → E) (a' : Circle → E' → E') (ha : Continuous fun p : Circle × E => a p.1 p.2)
    (one : ∀ e, a 1 e = e) (mul : ∀ z w e, a (z * w) e = a z (a w e)) (p : E → B) (hp : IsOpenMap p)
    (hpe : ∀ e e', p e = p e' → ∃ z, a z e = e') (f : E → E') (hf : Continuous f)
    (hfa : ∀ z e, f (a z e) = a' z (f e)) (free : ∀ z e, a' z e = e → z = 1) (e : E) (V : Ultrafilter E)
    (hV1 : Tendsto p V (𝓝 (p e))) (hV2 : Tendsto f V (𝓝 (f e))) : (V : Filter E) ≤ 𝓝 e := by
  let b : Circle × E → E := fun q => a q.1 q.2
  have hne : (comap Prod.snd (V : Filter E) ⊓ comap b (𝓝 e)).NeBot := by
    rw [((V : Filter E).basis_sets.comap Prod.snd).inf_basis_neBot_iff ((𝓝 e).basis_sets.comap b)]
    intro S hS N hN
    have h1 : p ⁻¹' (p '' N) ∈ (V : Filter E) := hV1 (hp.image_mem_nhds hN)
    obtain ⟨e', h2, n, h3, h4⟩ := V.neBot.nonempty_of_mem (inter_mem hS h1)
    obtain ⟨z, hz⟩ := hpe _ _ h4.symm
    exact ⟨(z, e'), h2, by change a z e' ∈ N; rw [hz]; exact h3⟩
  let W := Ultrafilter.of (comap Prod.snd (V : Filter E) ⊓ comap b (𝓝 e))
  have hW : (W : Filter (Circle × E)) ≤ comap Prod.snd (V : Filter E) ⊓ comap b (𝓝 e) := Ultrafilter.of_le _
  have hWs : Tendsto Prod.snd (W : Filter (Circle × E)) (V : Filter E) := tendsto_iff_comap.2 (hW.trans inf_le_left)
  have hWa : Tendsto b (W : Filter (Circle × E)) (𝓝 e) := tendsto_iff_comap.2 (hW.trans inf_le_right)
  obtain ⟨z, -, hz⟩ := isCompact_univ.ultrafilter_le_nhds (W.map Prod.fst) (by simp)
  have hWz : Tendsto Prod.fst (W : Filter (Circle × E)) (𝓝 z) := hz
  have h5 : Tendsto (fun q : Circle × E => a q.1⁻¹ (b q)) (W : Filter (Circle × E)) (𝓝 (a z⁻¹ e)) :=
    (ha.tendsto (z⁻¹, e)).comp (hWz.inv.prodMk_nhds hWa)
  have h6 : (fun q : Circle × E => a q.1⁻¹ (b q)) = Prod.snd := by
    funext q
    change a q.1⁻¹ (a q.1 q.2) = q.2
    rw [← mul, inv_mul_cancel, one]
  rw [h6] at h5
  have h7 : W.map Prod.snd = V := Ultrafilter.coe_le_coe.1 hWs
  have h8 : (V : Filter E) ≤ 𝓝 (a z⁻¹ e) := by rw [← h7]; exact h5
  have h9 : Tendsto f V (𝓝 (f (a z⁻¹ e))) := (hf.tendsto _).comp h8
  have h10 := tendsto_nhds_unique h9 hV2
  rw [hfa] at h10
  rwa [free _ _ h10, one] at h8

section Restr

variable {X K : Gauge} (R : Restr X K)

lemma cont_rBt : Continuous R.rBt := Continuous.quotient_lift (s := X.based) ((cont_mkBt K).comp R.cont) _

lemma rBt_rot (z : Circle) (e : X.Bt) : R.rBt (X.rot z e) = K.rot z (R.rBt e) := by
  obtain ⟨x, rfl⟩ := surj_mkBt X e
  change K.mkBt (R.res (X.cst z • x)) = K.mkBt (K.cst z • R.res x)
  rw [R.equiv, R.ρ_cst]

lemma r_proj (e : X.Bt) : R.r (X.proj e) = K.proj (R.rBt e) := by
  obtain ⟨x, rfl⟩ := surj_mkBt X e
  rfl

/-- The map to the pullback. -/
def toPull (e : X.Bt) : {p : X.B × K.Bt // R.r p.1 = K.proj p.2} := ⟨(X.proj e, R.rBt e), r_proj R e⟩

lemma cont_toPull : Continuous (toPull R) :=
  ((cont_proj X).prodMk (cont_rBt R)).subtype_mk _

lemma bij_toPull (hK : K.Free) : Function.Bijective (toPull R) := by
  constructor
  · intro e e' h
    have h1 : X.proj e = X.proj e' := congrArg (fun p => p.1.1) h
    have h2 : R.rBt e = R.rBt e' := congrArg (fun p => p.1.2) h
    obtain ⟨z, rfl⟩ := proj_eq X h1
    rw [rBt_rot] at h2
    rw [rot_free K hK h2.symm, rot_one]
  · rintro ⟨⟨b, e'⟩, h⟩
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective (s := X.full) b
    have h' : K.proj (R.rBt (X.mkBt x)) = K.proj e' := h
    obtain ⟨z, hz⟩ := proj_eq K h'
    refine ⟨X.rot z (X.mkBt x), Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact proj_rot X z (X.mkBt x)
    · exact (rBt_rot R z _).trans hz

lemma key (hK : K.Free) (hT : T2Space K.Bt) (e : X.Bt) (V : Ultrafilter X.Bt)
    (hV : Tendsto (toPull R) V (𝓝 (toPull R e))) : (V : Filter X.Bt) ≤ 𝓝 e := by
  have c1 : Continuous fun p : {p : X.B × K.Bt // R.r p.1 = K.proj p.2} => p.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have c2 : Continuous fun p : {p : X.B × K.Bt // R.r p.1 = K.proj p.2} => p.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have hV1 : Tendsto X.proj V (𝓝 (X.proj e)) := (c1.tendsto (toPull R e)).comp hV
  have hV2 : Tendsto R.rBt V (𝓝 (R.rBt e)) := (c2.tendsto (toPull R e)).comp hV
  exact key_abs X.rot K.rot (cont_rot X) (rot_one X) (rot_mul X) X.proj (open_proj X) (fun _ _ h => proj_eq X h) R.rBt
    (cont_rBt R) (rBt_rot R) (fun _ _ h => rot_free K hK h) e V hV1 hV2

theorem pullback (hK : K.Free) (hT : T2Space K.Bt) :
    ∃ Φ : X.Bt ≃ₜ {p : X.B × K.Bt // R.r p.1 = K.proj p.2}, ∀ e, (Φ e).1 = (X.proj e, R.rBt e) := by
  let e := Equiv.ofBijective _ (bij_toPull R hK)
  refine ⟨⟨e, cont_toPull R, ?_⟩, fun _ => rfl⟩
  rw [continuous_iff_ultrafilter]
  intro p U hU
  have h1 : Tendsto (toPull R) (U.map e.symm : Ultrafilter X.Bt) (𝓝 (toPull R (e.symm p))) := by
    have h2 : toPull R (e.symm p) = p := e.apply_symm_apply p
    rw [h2]
    intro S hS
    have h3 : S ∈ (U : Filter _) := hU hS
    change {q | e (e.symm q) ∈ S} ∈ (U : Filter _)
    simpa only [Equiv.apply_symm_apply, Set.setOf_mem_eq] using h3
  exact key R hK hT (e.symm p) (U.map e.symm) h1

lemma sections {m : ℕ} (s : K.Bt → Fin m → ℂ) (hs : IsSection K s) :
    IsSection X (s ∘ R.rBt) ∧ zeros X (s ∘ R.rBt) = R.r ⁻¹' zeros K s := by
  refine ⟨⟨hs.1.comp (cont_rBt R), fun z e => ?_⟩, Set.ext fun b => ⟨?_, ?_⟩⟩
  · change s (R.rBt (X.rot z e)) = _
    rw [rBt_rot, hs.2]; rfl
  · rintro ⟨e, rfl, h⟩
    exact ⟨R.rBt e, (r_proj R e).symm, h⟩
  · rintro ⟨e', h1, h2⟩
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective (s := X.full) b
    have h' : K.proj (R.rBt (X.mkBt x)) = K.proj e' := h1.symm
    obtain ⟨z, hz⟩ := proj_eq K h'
    refine ⟨X.mkBt x, rfl, ?_⟩
    have h3 := hs.2 z (R.rBt (X.mkBt x))
    rw [hz, h2] at h3
    exact (smul_eq_zero.1 h3.symm).resolve_left z.coe_ne_zero

lemma inj_iff (hK : K.Free) (Sol : Set X.C) (hg : ∀ g : X.G, ∀ x ∈ Sol, g • x ∈ Sol) (hi : Set.InjOn R.res Sol) :
    Set.InjOn R.r (X.mkB '' Sol) ↔
      ∀ x ∈ Sol, ∀ y ∈ Sol, ∀ u : K.G, u • R.res x = R.res y → ∃ g, R.ρ g = u := by
  constructor
  · intro h x hx y hy u hu
    have h1 : R.r (X.mkB x) = R.r (X.mkB y) := (mkB_eq K).2 ⟨u, hu⟩
    obtain ⟨g, h2⟩ := (mkB_eq X).1 (h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ h1)
    refine ⟨g, ?_⟩
    have h3 : (u⁻¹ * R.ρ g) • R.res x = R.res x := by
      rw [mul_smul, ← R.equiv, h2, ← hu, inv_smul_smul]
    exact (inv_mul_eq_one.1 (hK _ _ h3)).symm
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h1
    obtain ⟨u, hu⟩ := (mkB_eq K).1 h1
    obtain ⟨g, rfl⟩ := h x hx y hy u hu
    exact (mkB_eq X).2 ⟨g, hi (hg g x hx) hy ((R.equiv g x).trans hu)⟩

lemma count (M : Set X.B) (D : Set K.B) (sgn : X.B → ℤ) (sgn' : K.B → ℤ) (h : Set.InjOn R.r M)
    (hs : ∀ b ∈ M, sgn' (R.r b) = sgn b) :
    ∑ᶠ b ∈ M ∩ R.r ⁻¹' D, sgn b = ∑ᶠ y ∈ R.r '' M ∩ D, sgn' y := by
  rw [← Set.image_inter_preimage, finsum_mem_image (h.mono Set.inter_subset_left)]
  exact finsum_mem_congr rfl fun b hb => (hs b hb.1).symm

end Restr

section Example

/-- The abelian group in the example. -/
abbrev T : Type := Circle × ℤˣ

noncomputable abbrev actK : MulAction T T := Monoid.toMulAction T

lemma contK : @ContinuousSMul T T actK.toSMul _ _ := by
  letI := actK
  exact ⟨continuous_fst.mul continuous_snd⟩

noncomputable abbrev actX : MulAction Circle T where
  smul z p := (z * p.1, p.2)
  one_smul p := Prod.ext (one_mul p.1) rfl
  mul_smul z w p := Prod.ext (mul_assoc z w p.1) rfl

lemma contX : @ContinuousSMul Circle T actX.toSMul _ _ := by
  letI := actX
  have h : Continuous fun p : Circle × T => ((p.1 * p.2.1, p.2.2) : T) := by fun_prop
  exact ⟨h⟩

/-- The restricted side of the example. -/
noncomputable def exK : Gauge where
  G := T
  C := T
  grp := inferInstance
  topG := inferInstance
  topC := inferInstance
  act := actK
  cont := contK
  ev := MonoidHom.fst _ _
  cst := MonoidHom.inl _ _
  cst_cont := continuous_id.prodMk continuous_const
  ev_cst _ := rfl
  cst_comm _ _ := mul_comm _ _

/-- The global side of the example: only constant gauge transformations. -/
noncomputable def exX : Gauge where
  G := Circle
  C := T
  grp := inferInstance
  topG := inferInstance
  topC := inferInstance
  act := actX
  cont := contX
  ev := MonoidHom.id _
  cst := MonoidHom.id _
  cst_cont := continuous_id
  ev_cst _ := rfl
  cst_comm _ _ := mul_comm _ _

lemma ex_equiv (g : Circle) (x : T) : ((g * x.1, x.2) : T) = ((g, 1) : T) * x := Prod.ext rfl (one_mul x.2).symm

/-- The restriction in the example. -/
noncomputable def exR : Restr exX exK where
  ρ := MonoidHom.inl Circle ℤˣ
  res := fun x => x
  cont := continuous_id
  equiv g x := ex_equiv g x
  ev_ρ _ := rfl
  ρ_cst _ := rfl

lemma ex_inj : Set.InjOn exR.res Set.univ := by
  intro a _ b _ h
  exact h

lemma ex_free : exK.Free := by
  have h : ∀ g x : T, g * x = x → g = 1 := fun g x h => mul_eq_right.1 h
  exact fun g x => h g x

lemma ex_t2 : T2Space exK.Bt := by
  have k1 : ∀ x y : T, (∃ g : T, g.1 = 1 ∧ g * x = y) → x.1 = y.1 := by
    rintro x _ ⟨g, h, rfl⟩
    rw [Prod.fst_mul, h, one_mul]
  have k2 : ∀ x y : T, x.1 = y.1 → ∃ g : T, g.1 = 1 ∧ g * x = y := fun x y h =>
    ⟨(1, y.2 * x.2⁻¹), rfl, Prod.ext ((one_mul _).trans h) (inv_mul_cancel_right _ _)⟩
  let f : exK.Bt → Circle := Quotient.lift (s := exK.based) (fun x : T => x.1) k1
  have hf : Continuous f := Continuous.quotient_lift (s := exK.based) (continuous_fst : Continuous fun x : T => x.1) k1
  refine T2Space.of_injective_continuous (f := f) ?_ hf
  intro a b h
  obtain ⟨x, rfl⟩ := surj_mkBt exK a
  obtain ⟨y, rfl⟩ := surj_mkBt exK b
  exact (mkBt_eq exK).2 (k2 x y h)

lemma ex_two : (exX.mkB '' Set.univ).ncard = 2 := by
  have k1 : ∀ x y : T, x.2 = y.2 → exX.mkB x = exX.mkB y := fun x y h => by
    have k : ∃ g : Circle, ((g * x.1, x.2) : T) = y := ⟨y.1 * x.1⁻¹, Prod.ext (inv_mul_cancel_right _ _) h⟩
    exact (mkB_eq exX).2 k
  have h : exX.mkB '' Set.univ = {exX.mkB ((1, 1) : T), exX.mkB ((1, -1) : T)} := by
    ext b
    constructor
    · rintro ⟨x, -, rfl⟩
      have k2 : ∀ x : T, exX.mkB x = exX.mkB ((1, 1) : T) ∨ exX.mkB x = exX.mkB ((1, -1) : T) := fun x =>
        (Int.units_eq_one_or x.2).imp (fun h => k1 _ _ h) fun h => k1 _ _ h
      exact k2 x
    · rintro (rfl | rfl)
      · exact ⟨_, trivial, rfl⟩
      · exact ⟨_, trivial, rfl⟩
  rw [h]
  refine Set.ncard_pair fun h => ?_
  have k3 : ¬ ∃ g : Circle, ((g * 1, 1) : T) = (1, -1) := by
    rintro ⟨g, hg⟩
    have k4 : (1 : ℤˣ) ≠ -1 := by decide
    exact k4 (congrArg (fun p : T => p.2) hg)
  exact k3 ((mkB_eq exX).1 h)

lemma ex_one : (exR.r '' (exX.mkB '' Set.univ)).ncard = 1 := by
  have k : ∀ x : T, exK.mkB ((1, 1) : T) = exK.mkB x := fun x => (mkB_eq exK).2 ⟨x, (mul_one x : x * 1 = x)⟩
  rw [Set.ncard_eq_one]
  refine ⟨exK.mkB ((1, 1) : T), Set.eq_singleton_iff_nonempty_unique_mem.2
    ⟨⟨_, _, ⟨((1, 1) : T), trivial, rfl⟩, rfl⟩, ?_⟩⟩
  rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
  exact (k x).symm

end Example

theorem extend (X : Type) [TopologicalSpace X] [NormalSpace X] (K : Set X) (hK : IsClosed K)
    (h1 : SimplyConnectedSpace K) (h2 : LocallyPathConnectedSpace K) (u : C(K, Circle)) :
    ∃ v : C(X, Circle), v.restrict K = u := by
  obtain ⟨a⟩ : Nonempty K := inferInstance
  obtain ⟨t, ht⟩ := Circle.exp_surjective (u a)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts u a t ht
  obtain ⟨g, hg⟩ := F.exists_restrict_eq hK
  refine ⟨⟨fun x => Circle.exp (g x), Circle.exp.continuous.comp g.continuous⟩, ContinuousMap.ext fun x => ?_⟩
  have h3 : g x = F x := congrArg (fun f : C(K, ℝ) => f x) hg
  change Circle.exp (g x) = u x
  rw [h3]
  exact congrFun hF x

end OMA.P_mo_393702

open OMA.P_mo_393702 in
theorem OMA.solution : type_of% @OMA.S_mo_393702.main := by
  refine ⟨fun X K R hK hT => ⟨pullback R hK hT, rBt_rot R, fun m s hs => sections R s hs,
    fun Sol hg hi => inj_iff R hK Sol hg hi, fun M D sgn sgn' h hs => count R M D sgn sgn' h hs⟩,
    ⟨exX, exK, exR, Set.univ, ex_free, ex_t2, fun _ _ _ => trivial, ex_inj, ex_two, ex_one⟩, ?_⟩
  intro X _ _ K hK h1 h2 u
  exact extend X K hK h1 h2 u
