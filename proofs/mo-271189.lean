import OMAStatements.S_mo_271189
open OMA.S_mo_271189 Function Topology Set
open scoped unitInterval ContinuousMap

namespace OMA.Mo271189

noncomputable section

private abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

private lemma gen_ne : c₂Generator ≠ 1 := by decide

private lemma group_cases (g : C₂) : g = 1 ∨ g = c₂Generator := by
  change g.toAdd = (0 : ZMod 2) ∨ g.toAdd = 1
  generalize g.toAdd = n
  fin_cases n <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma antipodal {d : ℕ} (x : Sphere d) : c₂Generator • x = -x := by
  change (if c₂Generator = 1 then x else -x) = -x
  rw [if_neg gen_ne]

private lemma sphere_norm {d : ℕ} (a : Sphere d) : ‖(a : V d)‖ = 1 := by
  rw [← dist_zero_right]
  exact a.property

private lemma antipodal_ne {d : ℕ} (a : Sphere d) : -a ≠ a := by
  intro h
  have he : -(a : V d) = (a : V d) := congrArg Subtype.val h
  have hn : (a : V d) = 0 := by
    have hh : (2 : ℝ) • (a : V d) = 0 := by
      rw [two_smul, ← neg_add_cancel (a : V d), he]
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  have hc := sphere_norm a
  rw [hn, norm_zero] at hc
  exact zero_ne_one hc

private lemma sphere_pc {d : ℕ} (hd : 2 ≤ d) : PathConnectedSpace (Sphere d) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply isPathConnected_sphere _ _ (by norm_num)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast (show 1 < d + 1 by omega)

private abbrev U {d : ℕ} (a : Sphere d) : Set (Sphere d) := {a}ᶜ

private abbrev W {d : ℕ} (a : Sphere d) : Set (Sphere d) := U a ∩ U (-a)

private lemma open_U {d : ℕ} (a : Sphere d) : IsOpen (U a) :=
  isClosed_singleton.isOpen_compl

private def puncture {d : ℕ} (a : Sphere d) : U a ≃ₜ ↥(ℝ ∙ (a : V d))ᗮ :=
  let e := stereographic (sphere_norm a)
  (Homeomorph.setCongr (stereographic_source (sphere_norm a)).symm).trans
    (e.toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic_target (sphere_norm a))).trans (Homeomorph.Set.univ _)))

private lemma puncture_contractible {d : ℕ} (a : Sphere d) : ContractibleSpace (U a) :=
  (puncture a).contractibleSpace

private lemma overlap_pc {d : ℕ} (hd : 2 ≤ d) (a : Sphere d) : PathConnectedSpace (W a) := by
  let e := puncture a
  let b : U a := ⟨-a, antipodal_ne a⟩
  have ha : (a : V d) ≠ 0 := by
    intro h
    simpa [h] using sphere_norm a
  have hdim := (ℝ ∙ (a : V d)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton ha, finrank_euclideanSpace_fin] at hdim
  have hr : 1 < Module.rank ℝ ↥(ℝ ∙ (a : V d))ᗮ := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < Module.finrank ℝ ↥(ℝ ∙ (a : V d))ᗮ by omega)
  have hc := (isPathConnected_compl_singleton_of_one_lt_rank hr (e b)).image
    (continuous_subtype_val.comp e.symm.continuous)
  apply isPathConnected_iff_pathConnectedSpace.mp
  convert hc using 1
  ext x
  constructor
  · intro hx
    refine ⟨e ⟨x, hx.1⟩, ?_, by simp [e]⟩
    exact fun h => hx.2 (congrArg Subtype.val (e.injective h))
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(e.symm y).property, ?_⟩
    intro h
    apply hy
    calc
      y = e (e.symm y) := (e.apply_symm_apply y).symm
      _ = e b := congrArg e (Subtype.ext h)

private lemma orbit_surj (X : Type*) [TopologicalSpace X] [MulAction C₂ X] :
    Surjective (π X) := @Quotient.mk'_surjective X (MulAction.orbitRel C₂ X)

private lemma orbit_smul {X : Type*} [TopologicalSpace X] [MulAction C₂ X]
    (g : C₂) (x : X) : π X (g • x) = π X x :=
  @Quotient.sound X (MulAction.orbitRel C₂ X) _ _ ⟨g, rfl⟩

private lemma orbit_neg {d : ℕ} (x : Sphere d) : π (Sphere d) (-x) = π (Sphere d) x := by
  rw [← antipodal]
  exact orbit_smul _ _

private def descend {d : ℕ} {Y : Type*} [TopologicalSpace Y]
    (F : C(Sphere d, Y)) (h : ∀ x, F (-x) = F x) : C(Projective d, Y) := by
  have hh : ∀ x y, (MulAction.orbitRel C₂ (Sphere d)).r x y → F x = F y := by
    rintro x y ⟨g, hg⟩
    rcases group_cases g with rfl | rfl
    · simpa using congrArg F hg.symm
    · change c₂Generator • y = x at hg
      rw [← hg, antipodal]
      exact h y
  exact ⟨Quotient.lift F hh, F.continuous.quotient_lift hh⟩

private lemma descend_apply {d : ℕ} {Y : Type*} [TopologicalSpace Y]
    (F : C(Sphere d, Y)) (h : ∀ x, F (-x) = F x) (x : Sphere d) :
    descend F h (π (Sphere d) x) = F x := rfl

private instance sphere_cont_action (d : ℕ) : ContinuousConstSMul C₂ (Sphere d) where
  continuous_const_smul g := by
    rcases group_cases g with rfl | rfl
    · simp only [one_smul]
      exact continuous_id
    · simpa only [antipodal] using (continuous_neg : Continuous fun x : Sphere d => -x)

private def punctureOrbit {d : ℕ} (a : Sphere d) : C(U a, Projective d) :=
  (π (Sphere d)).comp ⟨Subtype.val, continuous_subtype_val⟩

private lemma punctureOrbit_quotient {d : ℕ} (a : Sphere d) :
    IsQuotientMap (punctureOrbit a) := by
  apply IsOpenMap.isQuotientMap
  · exact isOpenMap_quotient_mk'_mul.comp (open_U a).isOpenEmbedding_subtypeVal.isOpenMap
  · exact (punctureOrbit a).continuous
  · intro y
    obtain ⟨x, rfl⟩ := orbit_surj (Sphere d) y
    by_cases h : x = a
    · subst x
      exact ⟨⟨-a, antipodal_ne a⟩, orbit_neg a⟩
    · exact ⟨⟨x, h⟩, rfl⟩

private lemma cover_free {E Z G : Type*} [TopologicalSpace E] [TopologicalSpace Z]
    [Group G] [MulAction G E] {p : E → Z} (hp : IsQuotientCoveringMap p G)
    {g : G} {x : E} (h : g • x = x) : g = 1 := by
  obtain ⟨S, hS, hdis⟩ := hp.disjoint x
  have hx : x ∈ S := mem_of_mem_nhds hS
  exact hdis g ⟨x, ⟨x, hx, h⟩, hx⟩

private lemma lift_null {A E Z : Type*} [TopologicalSpace A] [TopologicalSpace E]
    [TopologicalSpace Z] {p : E → Z} (hp : IsCoveringMap p) (hs : Surjective p)
    {f : C(A, Z)} (hf : f.Nullhomotopic) :
    ∃ F : C(A, E), ∀ x, p (F x) = f x := by
  obtain ⟨z, ⟨H⟩⟩ := hf
  obtain ⟨e, he⟩ := hs z
  let L := hp.liftHomotopy H.symm.toContinuousMap (ContinuousMap.const A e)
    (fun x => (H.symm.apply_zero x).trans he.symm)
  refine ⟨⟨fun x => L (1, x), L.continuous.comp (continuous_const.prodMk continuous_id)⟩, ?_⟩
  intro x
  exact (congrFun (hp.liftHomotopy_lifts (H := H.symm.toContinuousMap)
    (f := ContinuousMap.const A e) (fun x => (H.symm.apply_zero x).trans he.symm)) (1, x)).trans
      (H.symm.apply_one x)

private lemma lift_projective {d : ℕ} (hd : 2 ≤ d) {E Z G : Type*}
    [TopologicalSpace E] [TopologicalSpace Z] [Group G] [MulAction G E]
    {p : E → Z} (hp : IsQuotientCoveringMap p G) (ht : ∀ g : G, g * g = 1 → g = 1)
    (q : C(Projective d, Z)) : ∃ F : C(Projective d, E), ∀ x, p (F x) = q x := by
  classical
  let := sphere_pc hd
  let a : Sphere d := Classical.choice (inferInstance : Nonempty (Sphere d))
  let := puncture_contractible a
  let := overlap_pc hd a
  let : ContinuousConstSMul G E := hp.toContinuousConstSMul
  let f := q.comp (punctureOrbit a)
  have hf : f.Nullhomotopic := by
    simpa [f] using ((contractible_iff_id_nullhomotopic (U a)).mp inferInstance).comp_right f
  obtain ⟨L, hL⟩ := lift_null hp.isCoveringMap hp.surjective hf
  let j : W a → U a := fun x => ⟨x.val, x.property.1⟩
  let k : W a → U a := fun x => ⟨-x.val, fun h => x.property.2 (neg_eq_iff_eq_neg.mp h)⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hk : Continuous k := (continuous_neg.comp continuous_subtype_val).subtype_mk _
  have hkj (x : W a) : p (L (k x)) = p (L (j x)) := by
    rw [hL, hL]
    change q (π (Sphere d) (-x.val)) = q (π (Sphere d) x.val)
    rw [orbit_neg]
  let b : W a := Classical.choice (inferInstance : Nonempty (W a))
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp (hkj b)
  have hsm (x : E) : p (g • x) = p x := hp.apply_eq_iff_mem_orbit.mpr ⟨g, rfl⟩
  have heq : ∀ x : W a, L (k x) = g • L (j x) := by
    refine congrFun (hp.isCoveringMap.eq_of_comp_eq (L.continuous.comp hk)
      ((continuous_const_smul g).comp (L.continuous.comp hj)) ?_ b hg.symm)
    exact funext fun x => (hkj x).trans (hsm (L (j x))).symm
  let b' : W a := ⟨-b.val, (k b).property, fun h =>
    b.property.1 (neg_injective h)⟩
  have hg1 : g = 1 := by
    apply ht g
    apply cover_free hp (x := L (j b))
    calc
      (g * g) • L (j b) = g • L (k b) := by rw [mul_smul, heq b]
      _ = L (j b) := by
        have hk' : k b' = j b := Subtype.ext (neg_neg b.val)
        rw [← hk']
        exact (heq b').symm
  have heq' (x : W a) : L (k x) = L (j x) := by simpa [hg1] using heq x
  have hcompat (x y : U a) (h : punctureOrbit a x = punctureOrbit a y) : L x = L y := by
    have hh : (MulAction.orbitRel C₂ (Sphere d)).r x.val y.val := Quotient.exact h
    obtain ⟨r, hr⟩ := hh
    rcases group_cases r with rfl | rfl
    · exact congrArg L (Subtype.ext (by simpa using hr.symm))
    · have hxy : -y.val = x.val := (antipodal y.val).symm.trans hr
      have hy : y.val ∈ U (-a) := fun hya => by
        apply x.property
        change y.val = -a at hya
        change x.val = a
        rw [← hxy, hya, neg_neg]
      let w : W a := ⟨y.val, y.property, hy⟩
      exact (congrArg L (Subtype.ext hxy.symm)).trans (heq' w)
  let s := (punctureOrbit_quotient a).surjective.hasRightInverse.choose
  have hs : RightInverse s (punctureOrbit a) :=
    (punctureOrbit_quotient a).surjective.hasRightInverse.choose_spec
  refine ⟨⟨L ∘ s, (punctureOrbit_quotient a).continuous_iff.mpr ?_⟩, ?_⟩
  · have hh : (L ∘ s) ∘ punctureOrbit a = L := funext fun x => hcompat _ _ (hs _)
    rw [hh]
    exact L.continuous
  · intro x
    exact (hL (s x)).trans (congrArg q (hs x))

private lemma base_not_contractible {E Z G : Type*} [TopologicalSpace E] [TopologicalSpace Z]
    [ContractibleSpace E] [Group G] [MulAction G E] {p : E → Z}
    (hp : IsQuotientCoveringMap p G) (hn : Nontrivial G) : ¬ ContractibleSpace Z := by
  intro hc
  obtain ⟨F, hF⟩ := lift_null hp.isCoveringMap hp.surjective (id_nullhomotopic Z)
  let e : E := Classical.choice (inferInstance : Nonempty E)
  have heq : F ∘ p = id := by
    refine hp.isCoveringMap.eq_of_comp_eq (F.continuous.comp hp.continuous) continuous_id
      (funext fun x => hF (p x)) (F (p e)) ?_
    change F (p (F (p e))) = F (p e)
    rw [hF]
    rfl
  have hi : Injective p := (show LeftInverse F p from congrFun heq).injective
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (cover_free hp (hi (hp.apply_eq_iff_mem_orbit.mpr ⟨g, rfl⟩ : p (g • e) = p e)))

private lemma projective_obstruction {d : ℕ} (hd : 2 ≤ d) {Y E Z G : Type*}
    [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace Z]
    [ContractibleSpace E] [Group G] [MulAction G E] {p : E → Z}
    (hp : IsQuotientCoveringMap p G) (ht : ∀ g : G, g * g = 1 → g = 1)
    (hn : Nontrivial G) (q : C(Projective d, Y))
    (hq : ∀ g : C(Projective d, Y), q.Homotopic g → Surjective g) : IsEmpty (Y ≃ₕ Z) := by
  refine ⟨fun e => ?_⟩
  let f : C(Projective d, Z) := e.toFun.comp q
  obtain ⟨F, hF⟩ := lift_projective hd hp ht f
  have hf : f.Nullhomotopic := by
    have hh : f = (⟨p, hp.continuous⟩ : C(E, Z)).comp F := ContinuousMap.ext fun x => (hF x).symm
    rw [hh]
    exact ((id_nullhomotopic E).comp_left F).comp_right ⟨p, hp.continuous⟩
  have hq' := hf.comp_right e.invFun
  obtain ⟨y, hy⟩ := hq'
  have h : q.Homotopic (ContinuousMap.const (Projective d) y) := by
    refine ContinuousMap.Homotopic.trans ?_ hy
    simpa [f, ContinuousMap.comp_assoc] using e.left_inv.symm.comp (ContinuousMap.Homotopic.refl q)
  have hy' := hq _ h
  have hid : ContinuousMap.id Y = ContinuousMap.const Y y := by
    ext x
    obtain ⟨a, ha⟩ := hy' x
    exact ha.symm
  have : ContractibleSpace Y := (contractible_iff_id_nullhomotopic Y).mpr
    ⟨y, hid ▸ ContinuousMap.Homotopic.refl (ContinuousMap.id Y)⟩
  exact base_not_contractible hp hn (e.symm.contractibleSpace)

private lemma circle_obstruction {d : ℕ} (hd : 2 ≤ d) {Y : Type*} [TopologicalSpace Y]
    (q : C(Projective d, Y)) (hq : ∀ g : C(Projective d, Y), q.Homotopic g → Surjective g) :
    IsEmpty (Y ≃ₕ UnitAddCircle) := by
  let H := AddSubgroup.zmultiples (1 : ℝ)
  let G := Multiplicative H
  have hp : IsQuotientCoveringMap ((↑) : ℝ → UnitAddCircle) G :=
    IsAddQuotientCoveringMap.toMultiplicative _ H (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ))
  refine projective_obstruction hd hp ?_ ?_ q hq
  · intro g hg
    have he := congrArg (fun x : G => (x.toAdd : ℝ)) hg
    change (g.toAdd : ℝ) + (g.toAdd : ℝ) = 0 at he
    change g.toAdd = 0
    apply Subtype.ext
    change (g.toAdd : ℝ) = 0
    linarith
  · let g : G := Multiplicative.ofAdd ⟨1, AddSubgroup.mem_zmultiples (1 : ℝ)⟩
    refine ⟨⟨g, 1, fun h => ?_⟩⟩
    exact one_ne_zero (congrArg (fun x : G => (x.toAdd : ℝ)) h)

universe u v w t

private lemma projective_result {d : ℕ} (hd : 2 ≤ d) (Y : Type u) [TopologicalSpace Y] :
    ProjectiveRestriction.{u, v, w, t} d Y := by
  intro q hq
  let := sphere_pc hd
  exact ⟨(hq q (.refl q)).pathConnectedSpace q.continuous, circle_obstruction hd q hq,
    fun _ _ _ _ _ _ _ _ p hp ht hn => projective_obstruction hd hp ht hn q hq⟩

private lemma equiv_homotopic_surj {d : ℕ} {X : Type*} [TopologicalSpace X]
    [MulAction C₂ X] [ContinuousConstSMul C₂ X]
    (hp : IsQuotientCoveringMap (π X) C₂) {f : C(Sphere d, X)} (hf : Equivariant f)
    (hs : ∀ F : C(Sphere d, X), Equivariant F → Surjective F)
    {q g : C(Projective d, Orbit X)} (hq : ∀ x, q (π (Sphere d) x) = π X (f x))
    (h : q.Homotopic g) : Surjective g := by
  obtain ⟨H⟩ := h
  let cov := hp.isCoveringMap
  let K : C(I × Sphere d, Orbit X) :=
    ⟨fun z => H (z.1, π (Sphere d) z.2),
      H.continuous.comp (continuous_fst.prodMk ((π (Sphere d)).continuous.comp continuous_snd))⟩
  have K₀ (x : Sphere d) : K (0, x) = π X (f x) := (H.apply_zero _).trans (hq _)
  let L := cov.liftHomotopy K f K₀
  have hL (s : I) (x : Sphere d) : π X (L (s, x)) = H (s, π (Sphere d) x) :=
    congrFun (cov.liftHomotopy_lifts (H := K) (f := f) K₀) (s, x)
  let F : C(Sphere d, X) :=
    ⟨fun x => L (1, x), L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have he : Equivariant F := by
    intro x
    have hh : (fun s : I => L (s, -x)) = (fun s : I => c₂Generator • L (s, x)) := by
      refine cov.eq_of_comp_eq
        (L.continuous.comp (continuous_id.prodMk continuous_const))
        ((continuous_const_smul c₂Generator).comp
          (L.continuous.comp (continuous_id.prodMk continuous_const))) ?_ 0 ?_
      · funext s
        change π X (L (s, -x)) = π X (c₂Generator • L (s, x))
        rw [orbit_smul, hL, hL, orbit_neg]
      · rw [cov.liftHomotopy_zero K f K₀, cov.liftHomotopy_zero K f K₀]
        exact hf x
    exact congrFun hh 1
  intro y
  obtain ⟨z, rfl⟩ := orbit_surj X y
  obtain ⟨x, hx⟩ := hs F he z
  exact ⟨π (Sphere d) x, (H.apply_one _).symm.trans ((hL 1 x).symm.trans (congrArg (π X) hx))⟩

private lemma equiv_split {d : ℕ} (hd : 2 ≤ d) {X : Type*} [TopologicalSpace X]
    [MulAction C₂ X] (hp : IsQuotientCoveringMap (π X) C₂)
    {f : C(Sphere d, X)} (hf : Equivariant f) :
    ∃ x : X, ∃ χ : FundamentalGroup (Orbit X) (π X x) →* C₂ᵐᵒᵖ,
      Injective (FundamentalGroup.map (π X) x) ∧
      χ.ker = (FundamentalGroup.map (π X) x).range ∧
      ∃ γ : FundamentalGroup (Orbit X) (π X x), χ γ ≠ 1 ∧ γ * γ = 1 := by
  let := sphere_pc hd
  let a : Sphere d := Classical.choice (inferInstance : Nonempty (Sphere d))
  let := overlap_pc hd a
  let := puncture_contractible a
  let b : W a := Classical.choice (inferInstance : Nonempty (W a))
  let n : W a → W a := fun x => ⟨-x.val,
    fun h => x.property.2 (neg_eq_iff_eq_neg.mp h),
    fun h => x.property.1 (neg_injective h)⟩
  have hn : Continuous n := (continuous_neg.comp continuous_subtype_val).subtype_mk _
  let δ := PathConnectedSpace.somePath b (n b)
  let j : C(W a, U a) :=
    ⟨fun z => ⟨z.val, z.property.1⟩, continuous_subtype_val.subtype_mk _⟩
  let F : C(W a, X) := f.comp ⟨Subtype.val, continuous_subtype_val⟩
  let D : C(U a, Orbit X) := ((π X).comp f).comp ⟨Subtype.val, continuous_subtype_val⟩
  have hex (z : Sphere d) : π X (f (-z)) = π X (f z) := by
    rw [hf z, orbit_smul]
  let r : Path (F b) (F (n b)) := δ.map F.continuous
  let P : Path (π X (F b)) (π X (F b)) := (r.map (π X).continuous).cast rfl (hex b.val).symm
  let γ : FundamentalGroup (Orbit X) (π X (F b)) := Path.Homotopic.Quotient.mk P
  let e : (π X) ⁻¹' {π X (F b)} := ⟨F b, rfl⟩
  let e' : (π X) ⁻¹' {π X (F b)} := ⟨F (n b), hex b.val⟩
  let χ := hp.fundamentalGroupToMulOpposite e
  refine ⟨F b, χ, ?_, ?_, γ, ?_, ?_⟩
  · exact hp.isCoveringMap.injective_path_homotopic_map _ _
  · rw [hp.ker_fundamentalGroupToMulOpposite e, hp.ker_monodromyPerm e]
    congr 1
    ext z
    change FundamentalGroup.mapOfEq (π X) (rfl : π X (F b) = π X (F b)) z = _
    rw [FundamentalGroup.mapOfEq_apply]
    induction z using Quotient.inductionOn with
    | _ p => rfl
  · have hm : hp.isCoveringMap.monodromy γ e = e' := by
      apply hp.isCoveringMap.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk r)
      change Path.Homotopic.Quotient.mk (r.map (π X).continuous) =
        Path.Homotopic.Quotient.mk (P.cast rfl (hex b.val))
      congr 1
    have hc : χ γ = MulOpposite.op c₂Generator := by
      apply hp.fundamentalGroupToMulOpposite_apply_eq_Iff.mpr
      rw [hm]
      exact (hf b.val).symm
    rw [hc]
    exact fun h => gen_ne (congrArg MulOpposite.unop h)
  · have hnn : n (n b) = b := Subtype.ext (neg_neg b.val)
    let δ' : Path (n b) b := (δ.map hn).cast rfl hnn.symm
    let η : Path (j b) (j b) := (δ.trans δ').map j.continuous
    have hη : η.map D.continuous = P.trans P := by
      ext t
      simp only [η, Path.map_trans, Path.trans_apply]
      split
      · rfl
      · rename_i ht
        change π X (f (-(δ ⟨2 * (t : ℝ) - 1, _⟩).val)) =
          π X (f (δ ⟨2 * (t : ℝ) - 1, _⟩).val)
        exact hex _
    have htriv : (Path.Homotopic.Quotient.mk η : FundamentalGroup (U a) (j b)) =
        (1 : FundamentalGroup (U a) (j b)) := Subsingleton.elim _ _
    have heq : γ * γ = FundamentalGroup.map D (j b) (Path.Homotopic.Quotient.mk η) := by
      rw [FundamentalGroup.mul_def]
      change (Path.Homotopic.Quotient.mk P).trans (Path.Homotopic.Quotient.mk P) =
        Path.Homotopic.Quotient.mk (η.map D.continuous)
      rw [← Path.Homotopic.Quotient.mk_trans, hη]
    rw [heq, htriv, map_one]

private lemma equivariant_result : EquivariantRestriction.{u} := by
  intro d hd X _ _ _ _ _ _ f hf hs
  let := sphere_pc hd
  have hx : PathConnectedSpace X := (hs f hf).pathConnectedSpace f.continuous
  have ho : PathConnectedSpace (Orbit X) := (orbit_surj X).pathConnectedSpace (π X).continuous
  have hp : IsQuotientCoveringMap (π X) C₂ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have hinv (x : Sphere d) : ((π X).comp f) (-x) = ((π X).comp f) x := by
    change π X (f (-x)) = π X (f x)
    rw [hf x, orbit_smul]
  let q := descend ((π X).comp f) hinv
  have hq (x : Sphere d) : q (π (Sphere d) x) = π X (f x) := descend_apply _ _ _
  have hqs (g : C(Projective d, Orbit X)) (h : q.Homotopic g) : Surjective g :=
    equiv_homotopic_surj hp hf hs hq h
  refine ⟨hx, ho, ⟨q, hq, hqs⟩, ?_, ?_, equiv_split hd hp hf⟩
  · intro u hu y
    have hh : q.Homotopic (u.comp q) := by
      simpa using hu.comp (ContinuousMap.Homotopic.refl q)
    obtain ⟨z, hz⟩ := hqs _ hh y
    exact ⟨q z, hz⟩
  · intro u hu y
    have hh : Equivariant (u.comp f) := by
      intro x
      change u (f (-x)) = c₂Generator • u (f x)
      rw [hf x, hu]
    obtain ⟨z, hz⟩ := hs _ hh y
    exact ⟨f z, hz⟩

end
end OMA.Mo271189

theorem OMA.solution : type_of% @OMA.S_mo_271189.main :=
  ⟨fun d hd Y _ => OMA.Mo271189.projective_result hd Y, OMA.Mo271189.equivariant_result⟩
