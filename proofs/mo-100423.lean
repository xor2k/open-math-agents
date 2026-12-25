import OMAStatements.S_mo_100423

open OMA.S_mo_100423 Module

section
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

lemma rel_compl (A V : Submodule K E) (h : A ≤ V) :
    ∃ B : Submodule K E, B ≤ V ∧ A ⊓ B = ⊥ ∧ A ⊔ B = V ∧ finrank K A + finrank K B = finrank K V := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl A
  have h1 : A ⊔ (C ⊓ V) = V := by
    rw [← sup_inf_assoc_of_le C h, hC.sup_eq_top, top_inf_eq]
  have h2 : A ⊓ (C ⊓ V) = ⊥ := by
    rw [← inf_assoc, hC.inf_eq_bot, bot_inf_eq]
  refine ⟨C ⊓ V, inf_le_right, h2, h1, ?_⟩
  have := Submodule.finrank_sup_add_finrank_inf_eq A (C ⊓ V)
  rw [h1, h2, finrank_bot] at this
  omega

structure Frame (V W : Submodule K E) where
  A : Submodule K E
  B : Submodule K E
  C : Submodule K E
  D : Submodule K E
  hA : A = V ⊓ W
  AB : A ⊔ B = V
  AC : A ⊔ C = W
  compl : IsCompl (V ⊔ W) D
  e : ((A × B) × (C × D)) ≃ₗ[K] E
  he : ∀ x, e x = (x.1.1 : E) + x.1.2 + (x.2.1 + x.2.2)
  rA : finrank K A = finrank K (V ⊓ W : Submodule K E)
  rB : finrank K B + finrank K (V ⊓ W : Submodule K E) = finrank K V
  rC : finrank K C + finrank K (V ⊓ W : Submodule K E) = finrank K W
  rD : finrank K D + finrank K V + finrank K W
      = finrank K E + finrank K (V ⊓ W : Submodule K E)

lemma frame_exists (V W : Submodule K E) : Nonempty (Frame V W) := by
  obtain ⟨B, _, _, hB, rB⟩ := rel_compl (V ⊓ W) V inf_le_left
  obtain ⟨C, _, _, hC, rC⟩ := rel_compl (V ⊓ W) W inf_le_right
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (V ⊔ W)
  have rD : finrank K D + finrank K V + finrank K W
      = finrank K E + finrank K (V ⊓ W : Submodule K E) := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hD
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq V W
    omega
  let A : Submodule K E := V ⊓ W
  let f : ((A × B) × (C × D)) →ₗ[K] E :=
    (A.subtype.coprod B.subtype).coprod (C.subtype.coprod D.subtype)
  have hrange : LinearMap.range f = ⊤ := by
    simp only [f, LinearMap.range_coprod, Submodule.range_subtype]
    change V ⊓ W ⊔ B ⊔ (C ⊔ D) = ⊤
    rw [hB, ← sup_assoc]
    have : V ⊔ C = V ⊔ W := by
      apply le_antisymm
      · exact sup_le_sup_left (le_sup_right.trans hC.le) _
      · refine sup_le le_sup_left ?_
        calc W = V ⊓ W ⊔ C := hC.symm
          _ ≤ V ⊔ C := sup_le_sup_right inf_le_left _
    rw [this, hD.sup_eq_top]
  have hdim : finrank K ((A × B) × (C × D)) = finrank K E := by
    rw [finrank_prod, finrank_prod, finrank_prod]
    change finrank K (V ⊓ W : Submodule K E) + finrank K B
      + (finrank K C + finrank K D) = finrank K E
    omega
  have hsurj : Function.Surjective f := LinearMap.range_eq_top.mp hrange
  have hinj : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  exact ⟨{ A := A, B := B, C := C, D := D, hA := rfl, AB := hB, AC := hC, compl := hD,
           e := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, he := fun x => rfl,
           rA := rfl, rB := by omega, rC := by omega, rD := rD }⟩

lemma glue {V W V' W' : Submodule K E} (F : Frame V W) (F' : Frame V' W')
    (a : F.A ≃ₗ[K] F'.A) (b : F.B ≃ₗ[K] F'.B) (c : F.C ≃ₗ[K] F'.C) (d : F.D ≃ₗ[K] F'.D)
    (hV : finrank K V = finrank K V') (hW : finrank K W = finrank K W') :
    ∃ g : E ≃ₗ[K] E, V.map (g : E →ₗ[K] E) = V' ∧ W.map (g : E →ₗ[K] E) = W' ∧
      (∀ x : F.A, g x = a x) ∧ (∀ x : F.D, g x = d x) := by
  let g : E ≃ₗ[K] E := (F.e.symm.trans ((a.prodCongr b).prodCongr (c.prodCongr d))).trans F'.e
  have hg : ∀ (x : F.A) (y : F.B) (z : F.C) (w : F.D),
      g ((x : E) + y + (z + w)) = (a x : E) + b y + (c z + d w) := by
    intro x y z w
    have : (x : E) + y + (z + w) = F.e ((x, y), (z, w)) := (F.he ((x, y), (z, w))).symm
    rw [this]
    simp only [g, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rw [F'.he]
    rfl
  have gA : ∀ x : F.A, g x = a x := by
    intro x
    have := hg x 0 0 0
    simpa using this
  have gB : ∀ y : F.B, g y = b y := by
    intro y
    have := hg 0 y 0 0
    simpa using this
  have gC : ∀ z : F.C, g z = c z := by
    intro z
    have := hg 0 0 z 0
    simpa using this
  have gD : ∀ w : F.D, g w = d w := by
    intro w
    have := hg 0 0 0 w
    simpa using this
  have half : ∀ (X X' P Q P' Q' : Submodule K E), P ⊔ Q = X → P' ⊔ Q' = X' →
      (∀ x ∈ P, g x ∈ P') → (∀ x ∈ Q, g x ∈ Q') → finrank K X = finrank K X' →
      X.map (g : E →ₗ[K] E) = X' := by
    intro X X' P Q P' Q' h h' hp hq hr
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [← h, ← h', Submodule.map_sup]
      apply sup_le_sup
      · rintro _ ⟨x, hx, rfl⟩
        exact hp x hx
      · rintro _ ⟨x, hx, rfl⟩
        exact hq x hx
    · rw [LinearEquiv.finrank_map_eq, hr]
  have mA : ∀ x ∈ F.A, g x ∈ F'.A := fun x hx => by
    rw [gA ⟨x, hx⟩]; exact (a _).2
  have mB : ∀ x ∈ F.B, g x ∈ F'.B := fun x hx => by
    rw [gB ⟨x, hx⟩]; exact (b _).2
  have mC : ∀ x ∈ F.C, g x ∈ F'.C := fun x hx => by
    rw [gC ⟨x, hx⟩]; exact (c _).2
  exact ⟨g, half V V' F.A F.B F'.A F'.B F.AB F'.AB mA mB hV,
    half W W' F.A F.C F'.A F'.C F.AC F'.AC mA mC hW, gA, gD⟩

lemma compl_ker {X Y : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (h : X →ₗ[K] Y) (C : Submodule K X) (hC : IsCompl (LinearMap.ker h) C) :
    ∃ i : C ≃ₗ[K] LinearMap.range h, ∀ x : C, (i x : Y) = h x := by
  refine ⟨(Submodule.quotientEquivOfIsCompl _ _ hC).symm.trans h.quotKerEquivRange, fun x => ?_⟩
  simp only [LinearEquiv.trans_apply, Submodule.quotientEquivOfIsCompl_symm_apply]
  rfl

lemma maps_equiv {V V' Q Q' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    [AddCommGroup Q] [Module K Q] [AddCommGroup Q'] [Module K Q']
    [FiniteDimensional K V] [FiniteDimensional K V'] [FiniteDimensional K Q]
    [FiniteDimensional K Q'] (f : V →ₗ[K] Q) (f' : V' →ₗ[K] Q')
    (hV : finrank K V = finrank K V') (hQ : finrank K Q = finrank K Q')
    (hr : finrank K (LinearMap.range f) = finrank K (LinearMap.range f')) :
    ∃ (a : V ≃ₗ[K] V') (b : Q ≃ₗ[K] Q'), ∀ v, f' (a v) = b (f v) := by
  obtain ⟨B, hB⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  obtain ⟨B', hB'⟩ := Submodule.exists_isCompl (LinearMap.ker f')
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (LinearMap.range f)
  obtain ⟨D', hD'⟩ := Submodule.exists_isCompl (LinearMap.range f')
  have n1 := f.finrank_range_add_finrank_ker
  have n2 := f'.finrank_range_add_finrank_ker
  have d1 := Submodule.finrank_add_eq_of_isCompl hD
  have d2 := Submodule.finrank_add_eq_of_isCompl hD'
  have b1 := Submodule.finrank_add_eq_of_isCompl hB
  have b2 := Submodule.finrank_add_eq_of_isCompl hB'
  let k : LinearMap.ker f ≃ₗ[K] LinearMap.ker f' := LinearEquiv.ofFinrankEq _ _ (by omega)
  let β : B ≃ₗ[K] B' := LinearEquiv.ofFinrankEq _ _ (by omega)
  let δ : D ≃ₗ[K] D' := LinearEquiv.ofFinrankEq _ _ (by omega)
  obtain ⟨i, hi⟩ := compl_ker f B hB
  obtain ⟨i', hi'⟩ := compl_ker f' B' hB'
  let ρ : LinearMap.range f ≃ₗ[K] LinearMap.range f' := i.symm.trans (β.trans i')
  let a : V ≃ₗ[K] V' := (Submodule.prodEquivOfIsCompl _ _ hB).symm.trans
    ((k.prodCongr β).trans (Submodule.prodEquivOfIsCompl _ _ hB'))
  let b : Q ≃ₗ[K] Q' := (Submodule.prodEquivOfIsCompl _ _ hD).symm.trans
    ((ρ.prodCongr δ).trans (Submodule.prodEquivOfIsCompl _ _ hD'))
  refine ⟨a, b, fun v => ?_⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl _ _ hB).surjective v
  have ha : a (Submodule.prodEquivOfIsCompl _ _ hB (x, y)) = (k x : V') + (β y : V') := by
    simp only [a, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rfl
  have hfv : f (Submodule.prodEquivOfIsCompl _ _ hB (x, y)) = (i y : Q) := by
    change f ((x : V) + (y : V)) = _
    rw [map_add, LinearMap.mem_ker.mp x.2, zero_add, hi]
  have hb : b (i y : Q) = (ρ (i y) : Q') := by
    have e1 : (i y : Q) = Submodule.prodEquivOfIsCompl _ _ hD (i y, 0) := by
      change _ = (i y : Q) + ((0 : D) : Q)
      simp
    conv_lhs => rw [e1]
    simp only [b, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    change (ρ (i y) : Q') + ((δ 0 : D') : Q') = _
    simp
  have hρ : ρ (i y) = i' (β y) := by simp [ρ]
  rw [ha, hfv, hb, hρ, map_add, LinearMap.mem_ker.mp (k x).2, zero_add, hi']

lemma canon_rank (V W : Submodule K E) :
    finrank K (LinearMap.range (W.mkQ ∘ₗ V.subtype)) + finrank K (V ⊓ W : Submodule K E)
      = finrank K V := by
  have h := (W.mkQ ∘ₗ V.subtype).finrank_range_add_finrank_ker
  have hk : LinearMap.ker (W.mkQ ∘ₗ V.subtype) = Submodule.comap V.subtype (V ⊓ W) := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.comap_inf,
      Submodule.comap_subtype_self, top_inf_eq]
  rw [hk, LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe inf_le_left)] at h
  exact h

lemma meet_le (p : Point K E) : meetDim p ≤ 2 := by
  have := Submodule.finrank_mono (inf_le_left : p.V ⊓ p.W ≤ p.V)
  rw [p.dimV] at this
  exact this

lemma transverse_case (p : Point K E) (h : meetDim p < 2) :
    (∃ t : K, t ≠ 0 ∧ p.W.mkQ ∘ₗ p.V.subtype = t • p.phi) ∧ phiRank p + meetDim p = 2 := by
  obtain ⟨t, ht⟩ := p.incidence
  have hr := canon_rank p.V p.W
  rw [p.dimV] at hr
  have ht0 : t ≠ 0 := by
    intro h0
    rw [ht, h0, zero_smul, LinearMap.range_zero, finrank_bot] at hr
    unfold meetDim at h
    omega
  refine ⟨⟨t, ht0, ht⟩, ?_⟩
  rw [ht, LinearMap.range_smul _ _ ht0] at hr
  exact hr

lemma rank_bounds (p : Point K E) : 0 < phiRank p ∧ phiRank p ≤ 2 := by
  constructor
  · unfold phiRank
    rw [pos_iff_ne_zero]
    intro h
    exact p.phi_ne (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h))
  · have := LinearMap.finrank_range_le p.phi
    rwa [p.dimV] at this

lemma invariants (p q : Point K E) (h : SameOrbit p q) :
    meetDim p = meetDim q ∧ phiRank p = phiRank q := by
  obtain ⟨g, hVm, hV, hW, s, hs, hphi⟩ := h
  constructor
  · unfold meetDim
    rw [← hV, ← hW, ← Submodule.map_inf _ g.injective, LinearEquiv.finrank_map_eq]
  · unfold phiRank
    let gV : p.V ≃ₗ[K] q.V := (g.submoduleMap p.V).trans (LinearEquiv.ofEq _ _ hV)
    let gQ := Submodule.Quotient.equiv p.W q.W g hW
    have hcomp : q.phi ∘ₗ (gV : p.V →ₗ[K] q.V) = s • ((gQ : E ⧸ p.W →ₗ[K] E ⧸ q.W) ∘ₗ p.phi) := by
      ext v
      exact hphi v
    have := congrArg (fun f => finrank K (LinearMap.range f)) hcomp
    beta_reduce at this
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range gV),
      LinearMap.range_smul _ _ hs, LinearMap.range_comp, LinearEquiv.finrank_map_eq] at this
    exact this.symm

lemma transitive (p q : Point K E) (hm : meetDim p = meetDim q) (hr : phiRank p = phiRank q) :
    SameOrbit p q := by
  obtain ⟨F⟩ := frame_exists p.V p.W
  obtain ⟨F'⟩ := frame_exists q.V q.W
  have hV : finrank K p.V = finrank K q.V := by rw [p.dimV, q.dimV]
  have hW : finrank K p.W = finrank K q.W := by
    have := p.dimW; have := q.dimW; omega
  unfold meetDim at hm
  have eA : finrank K F.A = finrank K F'.A := by rw [F.rA, F'.rA, hm]
  have eB : finrank K F.B = finrank K F'.B := by
    have := F.rB; have := F'.rB; omega
  have eC : finrank K F.C = finrank K F'.C := by
    have := F.rC; have := F'.rC; omega
  have eD : finrank K F.D = finrank K F'.D := by
    have := F.rD; have := F'.rD; omega
  let b : F.B ≃ₗ[K] F'.B := LinearEquiv.ofFinrankEq _ _ eB
  let c : F.C ≃ₗ[K] F'.C := LinearEquiv.ofFinrankEq _ _ eC
  have hle := meet_le p
  rcases lt_or_eq_of_le hle with hlt | heq
  · obtain ⟨⟨t, ht, hc⟩, _⟩ := transverse_case p hlt
    have hlt' : meetDim q < 2 := by
      unfold meetDim at hlt ⊢; omega
    obtain ⟨⟨t', ht', hc'⟩, _⟩ := transverse_case q hlt'
    obtain ⟨g, gV, gW, _, _⟩ := glue F F' (LinearEquiv.ofFinrankEq _ _ eA) b c
      (LinearEquiv.ofFinrankEq _ _ eD) hV hW
    have hVm : ∀ v ∈ p.V, g v ∈ q.V := fun v hv => by
      rw [← gV]; exact ⟨v, hv, rfl⟩
    refine ⟨g, hVm, gV, gW, t'⁻¹ * t, mul_ne_zero (inv_ne_zero ht') ht, fun v => ?_⟩
    have h1 : q.W.mkQ (g v) = t' • q.phi ⟨g v, hVm v v.2⟩ :=
      LinearMap.congr_fun hc' ⟨g v, hVm v v.2⟩
    have h2 : p.W.mkQ v = t • p.phi v := LinearMap.congr_fun hc v
    have h3 : Submodule.Quotient.equiv p.W q.W g gW (p.W.mkQ v) = q.W.mkQ (g v) := rfl
    rw [h2, map_smul, h1] at h3
    rw [mul_smul, h3, smul_smul, inv_mul_cancel₀ ht', one_smul]
  · have heq' : finrank K (p.V ⊓ p.W : Submodule K E) = 2 := heq
    have hAV : p.V ⊓ p.W = p.V :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [heq', p.dimV])
    have hAV' : q.V ⊓ q.W = q.V :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [← hm, heq', q.dimV])
    have hVW : p.V ≤ p.W := by rw [← hAV]; exact inf_le_right
    have hVW' : q.V ≤ q.W := by rw [← hAV']; exact inf_le_right
    have hD : IsCompl p.W F.D := by
      have := F.compl; rwa [sup_eq_right.mpr hVW] at this
    have hD' : IsCompl q.W F'.D := by
      have := F'.compl; rwa [sup_eq_right.mpr hVW'] at this
    have hQ : finrank K (E ⧸ p.W) = finrank K (E ⧸ q.W) := by
      rw [LinearEquiv.finrank_eq (Submodule.quotientEquivOfIsCompl _ _ hD),
        LinearEquiv.finrank_eq (Submodule.quotientEquivOfIsCompl _ _ hD'), eD]
    obtain ⟨α, ψ, hαψ⟩ := maps_equiv p.phi q.phi hV hQ hr
    have hFA : F.A = p.V := by rw [F.hA, hAV]
    have hFA' : F'.A = q.V := by rw [F'.hA, hAV']
    let a : F.A ≃ₗ[K] F'.A :=
      (LinearEquiv.ofEq _ _ hFA).trans (α.trans (LinearEquiv.ofEq _ _ hFA'.symm))
    let d : F.D ≃ₗ[K] F'.D :=
      (Submodule.quotientEquivOfIsCompl _ _ hD).symm.trans
        (ψ.trans (Submodule.quotientEquivOfIsCompl _ _ hD'))
    obtain ⟨g, gV, gW, gA, gD⟩ := glue F F' a b c d hV hW
    have hVm : ∀ v ∈ p.V, g v ∈ q.V := fun v hv => by
      rw [← gV]; exact ⟨v, hv, rfl⟩
    refine ⟨g, hVm, gV, gW, 1, one_ne_zero, fun v => ?_⟩
    have hgv : (⟨g v, hVm v v.2⟩ : q.V) = α v := by
      apply Subtype.ext
      exact gA ⟨(v : E), hFA.symm ▸ v.2⟩
    have hquot : ∀ z : E ⧸ p.W, Submodule.Quotient.equiv p.W q.W g gW z = ψ z := by
      intro z
      obtain ⟨x, rfl⟩ := (Submodule.quotientEquivOfIsCompl _ _ hD).symm.surjective z
      have h1 : Submodule.Quotient.equiv p.W q.W g gW
          ((Submodule.quotientEquivOfIsCompl _ _ hD).symm x)
          = Submodule.Quotient.mk (g x) := by
        rw [Submodule.quotientEquivOfIsCompl_symm_apply]
        rfl
      rw [h1, gD x]
      have h2 : ∀ y : F'.D, (Submodule.Quotient.mk (y : E) : E ⧸ q.W)
          = (Submodule.quotientEquivOfIsCompl _ _ hD').symm y := by
        intro y
        rw [Submodule.quotientEquivOfIsCompl_symm_apply]
      rw [h2]
      simp [d]
    rw [one_smul, hgv, hquot, hαψ]

lemma realize (h4 : 4 ≤ finrank K E) (d r : ℕ)
    (h : (d = 0 ∧ r = 2) ∨ (d = 1 ∧ r = 1) ∨ (d = 2 ∧ r = 2) ∨ (d = 2 ∧ r = 1)) :
    ∃ p : Point K E, meetDim p = d ∧ phiRank p = r := by
  set n := finrank K E with hn
  let e : Basis (Fin n) K E := finBasis K E
  let sp : Finset (Fin n) → Submodule K E := fun s => Submodule.span K (e '' (s : Set (Fin n)))
  have dim : ∀ s, finrank K (sp s) = s.card := by
    intro s
    have li : LinearIndependent K (fun i : s => e i) :=
      e.linearIndependent.comp _ Subtype.val_injective
    have := finrank_span_eq_card li
    rw [Fintype.card_coe] at this
    rw [← this]
    have hr : Set.range (fun i : s => e i) = e '' (s : Set (Fin n)) := by
      ext x; simp
    change finrank K (Submodule.span K (e '' (s : Set (Fin n))))
      = finrank K (Submodule.span K (Set.range fun i : s => e i))
    rw [hr]
  have sup : ∀ s t, sp s ⊔ sp t = sp (s ∪ t) := by
    intro s t
    simp only [sp, Finset.coe_union, Set.image_union, Submodule.span_union]
  have meet : ∀ s t, finrank K (sp s ⊓ sp t : Submodule K E) = (s ∩ t).card := by
    intro s t
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (sp s) (sp t)
    rw [sup, dim, dim, dim] at h1
    have h2 := Finset.card_union_add_card_inter s t
    omega
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  have h2 : 2 < n := by omega
  have h3 : 3 < n := by omega
  let V := sp {⟨0, h0⟩, ⟨1, h1⟩}
  have hVc : ({⟨0, h0⟩, ⟨1, h1⟩} : Finset (Fin n)).card = 2 := by
    rw [Finset.card_pair]; simp [Fin.ext_iff]
  have dV : finrank K V = 2 := by rw [dim, hVc]
  have pickT : d ≤ 2 → ∃ T : Finset (Fin n), T.card = n - 2 ∧
      (({⟨0, h0⟩, ⟨1, h1⟩} : Finset (Fin n)) ∩ T).card = d := by
    intro hd
    -- remove from all indices two indices, 2 - d of them outside the plane
    let x : Fin n := if d = 0 then ⟨0, h0⟩ else if d = 1 then ⟨0, h0⟩ else ⟨2, h2⟩
    let y : Fin n := if d = 0 then ⟨1, h1⟩ else if d = 1 then ⟨2, h2⟩ else ⟨3, h3⟩
    have hxy : x ≠ y := by
      simp only [x, y]
      split_ifs <;> simp [Fin.ext_iff]
    refine ⟨Finset.univ \ {x, y}, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hxy,
        Finset.card_univ, Fintype.card_fin]
    · have e1 : ({⟨0, h0⟩, ⟨1, h1⟩} : Finset (Fin n)) ∩ (Finset.univ \ {x, y})
          = ({⟨0, h0⟩, ⟨1, h1⟩} : Finset (Fin n)) \ {x, y} := by
        ext z; simp
      rw [e1]
      have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases this with hd0 | hd1 | hd2
      · have ex : x = ⟨0, h0⟩ := by simp [x, hd0]
        have ey : y = ⟨1, h1⟩ := by simp [y, hd0]
        rw [ex, ey, Finset.sdiff_self, Finset.card_empty, hd0]
      · have ex : x = ⟨0, h0⟩ := by simp [x, hd1]
        have ey : y = ⟨2, h2⟩ := by simp [y, hd1]
        have : ({⟨0, h0⟩, ⟨1, h1⟩} : Finset (Fin n)) \ {x, y} = {⟨1, h1⟩} := by
          rw [ex, ey]
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [this, Finset.card_singleton, hd1]
      · have ex : x = ⟨2, h2⟩ := by simp [x, hd2]
        have ey : y = ⟨3, h3⟩ := by simp [y, hd2]
        have : ({⟨0, h0⟩, ⟨1, h1⟩} : Finset (Fin n)) \ {x, y}
            = ({⟨0, h0⟩, ⟨1, h1⟩} : Finset (Fin n)) := by
          rw [ex, ey]
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [this, hVc, hd2]
  have hd : d ≤ 2 := by omega
  obtain ⟨T, hT, hi⟩ := pickT hd
  clear pickT
  let W := sp T
  have dW : finrank K W + 2 = finrank K E := by
    rw [dim, hT, ← hn]; omega
  have dm : finrank K (V ⊓ W : Submodule K E) = d := by rw [meet, hi]
  have dQ : finrank K (E ⧸ W) = 2 := by
    have := W.finrank_quotient_add_finrank
    omega
  have mk : ∀ (f : V →ₗ[K] E ⧸ W), f ≠ 0 → (∃ t : K, W.mkQ ∘ₗ V.subtype = t • f) →
      finrank K (LinearMap.range f) = r → ∃ p : Point K E, meetDim p = d ∧ phiRank p = r :=
    fun f hf ht hrk => ⟨⟨V, W, f, dV, dW, hf, ht⟩, dm, hrk⟩
  have cr := canon_rank V W
  rw [dm, dV] at cr
  by_cases hd2 : d < 2
  · have hrd : finrank K (LinearMap.range (W.mkQ ∘ₗ V.subtype)) = r := by omega
    refine mk _ ?_ ⟨1, (one_smul _ _).symm⟩ hrd
    intro hz
    rw [hz, LinearMap.range_zero, finrank_bot] at hrd
    omega
  · have hd2' : d = 2 := by omega
    have c0 : W.mkQ ∘ₗ V.subtype = 0 := by
      apply LinearMap.range_eq_bot.mp
      apply Submodule.finrank_eq_zero.mp
      omega
    have hr : r = 2 ∨ r = 1 := by omega
    rcases hr with hr | hr
    · let i : V ≃ₗ[K] E ⧸ W := LinearEquiv.ofFinrankEq _ _ (by rw [dV, dQ])
      have hrk : finrank K (LinearMap.range (i : V →ₗ[K] E ⧸ W)) = r := by
        rw [LinearEquiv.range, finrank_top, dQ, hr]
      refine mk _ ?_ ⟨0, by rw [c0, zero_smul]⟩ hrk
      intro hz
      rw [hz, LinearMap.range_zero, finrank_bot] at hrk
      omega
    · let bV : Basis (Fin 2) K V := finBasisOfFinrankEq K V dV
      let bQ : Basis (Fin 2) K (E ⧸ W) := finBasisOfFinrankEq K (E ⧸ W) dQ
      let f : V →ₗ[K] E ⧸ W := (bV.coord 0).smulRight (bQ 0)
      have hf : f ≠ 0 := by
        intro hz
        have := LinearMap.congr_fun hz (bV 0)
        simp [f] at this
        exact bQ.ne_zero 0 this
      have hrk : finrank K (LinearMap.range f) = r := by
        have hle : LinearMap.range f ≤ Submodule.span K {bQ 0} := by
          rintro _ ⟨v, rfl⟩
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
        have h1' := Submodule.finrank_mono hle
        rw [finrank_span_singleton (bQ.ne_zero 0)] at h1'
        have h2' : finrank K (LinearMap.range f) ≠ 0 := fun h =>
          hf (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h))
        omega
      exact mk f hf ⟨0, by rw [c0, zero_smul]⟩ hrk

end

theorem OMA.solution : type_of% @OMA.S_mo_100423.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K E _ _ _ _
    refine ⟨fun p q => ⟨invariants p q, fun h => transitive p q h.1 h.2⟩, fun h4 d r => ⟨?_, realize h4 d r⟩⟩
    rintro ⟨p, rfl, rfl⟩
    have h1 := meet_le p
    have h2 := rank_bounds p
    rcases lt_or_eq_of_le h1 with h | h
    · have := (transverse_case p h).2
      omega
    · omega
  · intro R _ t a b c
    rw [Matrix.det_smul, Matrix.det_fin_two_of, Fintype.card_fin, mul_one]
  · intro R _
    constructor <;> simp [MvPolynomial.pderiv_X, Pi.single_apply]
