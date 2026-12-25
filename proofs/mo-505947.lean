import OMAStatements.S_mo_505947
import Mathlib

open TensorProduct OMA.S_mo_505947

section
variable {R : Type} [CommRing R]

/-- Data exhibiting `H` as a split cohomology of `U → V → W`. -/
structure Split (U V W H : Type) [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [AddCommGroup H] [Module R H]
    (d : U →ₗ[R] V) (e : V →ₗ[R] W) where
  i : H →ₗ[R] V
  p : V →ₗ[R] H
  s : V →ₗ[R] U
  t : W →ₗ[R] V
  pi : p ∘ₗ i = LinearMap.id
  pd : p ∘ₗ d = 0
  ei : e ∘ₗ i = 0
  id : d ∘ₗ s + i ∘ₗ p + t ∘ₗ e = LinearMap.id

lemma Split.equiv {U V W H : Type} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [AddCommGroup H] [Module R H]
    {d : U →ₗ[R] V} {e : V →ₗ[R] W} (S : Split U V W H d e) (A : Type) [CommRing A] [Algebra R A] :
    ∃ φ : A ⊗[R] H ≃ₗ[A] Coh (d.baseChange A) (e.baseChange A),
      ∀ (x : H) (h : (1 : A) ⊗ₜ[R] S.i x ∈ LinearMap.ker (e.baseChange A)),
        φ (1 ⊗ₜ x) = Submodule.Quotient.mk ⟨(1 : A) ⊗ₜ S.i x, h⟩ := by
  have hpi : S.p.baseChange A ∘ₗ S.i.baseChange A = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, S.pi, LinearMap.baseChange_id]
  have hpd : S.p.baseChange A ∘ₗ d.baseChange A = 0 := by
    rw [← LinearMap.baseChange_comp, S.pd, LinearMap.baseChange_zero]
  have hei : e.baseChange A ∘ₗ S.i.baseChange A = 0 := by
    rw [← LinearMap.baseChange_comp, S.ei, LinearMap.baseChange_zero]
  have hid : d.baseChange A ∘ₗ S.s.baseChange A + S.i.baseChange A ∘ₗ S.p.baseChange A +
      S.t.baseChange A ∘ₗ e.baseChange A = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_add, ← LinearMap.baseChange_add, S.id, LinearMap.baseChange_id]
  have hmem : ∀ x, S.i.baseChange A x ∈ LinearMap.ker (e.baseChange A) := fun x =>
    LinearMap.congr_fun hei x
  let f : A ⊗[R] H →ₗ[A] Coh (d.baseChange A) (e.baseChange A) :=
    (Submodule.mkQ _) ∘ₗ (S.i.baseChange A).codRestrict _ hmem
  let g : Coh (d.baseChange A) (e.baseChange A) →ₗ[A] A ⊗[R] H :=
    Submodule.liftQ _ (S.p.baseChange A ∘ₗ (LinearMap.ker (e.baseChange A)).subtype) (by
      rintro x ⟨y, hy⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, ← hy]
      exact LinearMap.congr_fun hpd y)
  have gf : g ∘ₗ f = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun hpi x
  have fg : f ∘ₗ g = LinearMap.id := by
    apply Submodule.linearMap_qext
    apply LinearMap.ext
    rintro ⟨z, hz⟩
    refine (Submodule.Quotient.eq _).mpr ?_
    refine ⟨-(S.s.baseChange A z), ?_⟩
    have h := LinearMap.congr_fun hid z
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.mem_ker.mp hz, map_zero, add_zero, LinearMap.id_apply] at h
    show d.baseChange A (-(S.s.baseChange A z)) =
      S.i.baseChange A (S.p.baseChange A z) - z
    rw [map_neg]
    conv_rhs => arg 2; rw [← h]
    abel
  refine ⟨LinearEquiv.ofLinear f g fg gf, fun x h => ?_⟩
  rfl

/-- A basis of the reduced image can be chosen among images. -/
lemma reduced_basis [IsLocalRing R] {V W : Type} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [Module.Finite R W] (f : V →ₗ[R] W) :
    ∃ x : Fin (Module.finrank (IsLocalRing.ResidueField R)
        (LinearMap.range (f.baseChange (IsLocalRing.ResidueField R)))) → V,
      LinearIndependent (IsLocalRing.ResidueField R)
        (fun i => (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] f (x i)) := by
  have hmk : Function.Surjective (algebraMap R (IsLocalRing.ResidueField R)) :=
    IsLocalRing.residue_surjective
  have hr : LinearMap.range (f.baseChange (IsLocalRing.ResidueField R)) =
      Submodule.span (IsLocalRing.ResidueField R)
        (Set.range fun v => (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] f v) := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      obtain ⟨v, hv⟩ := TensorProduct.mk_surjective R V (IsLocalRing.ResidueField R) hmk z
      refine Submodule.subset_span ⟨v, ?_⟩
      rw [← hv]
      simp
    · rw [Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      exact ⟨1 ⊗ₜ v, by simp⟩
  rw [hr]
  obtain ⟨g, hg, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq (IsLocalRing.ResidueField R)
    (Set.range fun v => (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] f v)
  choose x hx using hg
  refine ⟨x, ?_⟩
  have : (fun i => (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] f (x i)) = g := funext hx
  rw [this]
  exact hli

/-- Images forming a reduced basis of the image extend to a basis of the target. -/
lemma adapted_basis [IsLocalRing R] {V W : Type} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [Module.Free R W] [Module.Finite R W] (f : V →ₗ[R] W) :
    ∃ (s : ℕ) (x : Fin (Module.finrank (IsLocalRing.ResidueField R)
        (LinearMap.range (f.baseChange (IsLocalRing.ResidueField R)))) → V)
      (c : Module.Basis (Fin (Module.finrank (IsLocalRing.ResidueField R)
        (LinearMap.range (f.baseChange (IsLocalRing.ResidueField R)))) ⊕ Fin s) R W),
      ∀ i, c (Sum.inl i) = f (x i) := by
  classical
  have hmk : Function.Surjective (algebraMap R (IsLocalRing.ResidueField R)) :=
    IsLocalRing.residue_surjective
  obtain ⟨x, hxli⟩ := reduced_basis f
  have hmem : ∀ i, (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] f (x i) ∈
      LinearMap.range (f.baseChange (IsLocalRing.ResidueField R)) :=
    fun i => ⟨1 ⊗ₜ x i, by simp⟩
  have hNk : Submodule.span (IsLocalRing.ResidueField R)
      (Set.range fun i => (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] f (x i)) =
      LinearMap.range (f.baseChange (IsLocalRing.ResidueField R)) := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hmem i
    · rw [finrank_span_eq_card hxli, Fintype.card_fin]
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl
    (Submodule.span (IsLocalRing.ResidueField R)
      (Set.range fun i => (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] f (x i)))
  have : Module.Free (IsLocalRing.ResidueField R) Q :=
    @Module.Free.of_divisionRing _ _ _ (Submodule.addCommGroup Q) _
  let bQ := Module.finBasis (IsLocalRing.ResidueField R) Q
  have hw : ∀ j, ∃ w : W, (bQ j : IsLocalRing.ResidueField R ⊗[R] W) = 1 ⊗ₜ w := by
    intro j
    obtain ⟨w, hw⟩ := TensorProduct.mk_surjective R W (IsLocalRing.ResidueField R) hmk (bQ j).1
    exact ⟨w, by rw [← hw]; rfl⟩
  choose w hw using hw
  let B := ((Module.Basis.span hxli).prod bQ).map (Submodule.prodEquivOfIsCompl _ _ hQ)
  let v := Sum.elim (fun i => f (x i)) w
  have hBv : ∀ t, (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] v t = B t := by
    rintro (i | j)
    · simp [B, v, Module.Basis.span_apply]
    · simp [B, v, hw]
  have hspan : Submodule.span R (Set.range v) = ⊤ := by
    apply IsLocalRing.span_eq_top_of_tmul_eq_basis v B
    exact hBv
  have hcard := (Module.finrank_eq_card_basis B).symm
  rw [Module.finrank_baseChange] at hcard
  let bW := Module.finBasisOfFinrankEq R W hcard.symm
  let bW' := bW.reindex (Fintype.equivFin _).symm
  let T : W →ₗ[R] W := bW'.constr R v
  have hT : ∀ t, T (bW' t) = v t := fun t => by simp [T]
  have hTs : Function.Surjective T := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact ⟨_, hT t⟩
  have hTi : Function.Injective T := OrzechProperty.injective_of_surjective_endomorphism T hTs
  let c := bW'.map (LinearEquiv.ofBijective T ⟨hTi, hTs⟩)
  exact ⟨_, x, c, fun i => hT (Sum.inl i)⟩

/-- Over a local domain, a map of finite free modules whose rank does not jump has a direct
summand as image. -/
lemma range_summand [IsDomain R] [IsLocalRing R] {V W : Type} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [Module.Free R W] [Module.Finite R W] (f : V →ₗ[R] W)
    (h : Module.finrank (FractionRing R) (LinearMap.range (f.baseChange (FractionRing R))) ≤
      Module.finrank (IsLocalRing.ResidueField R)
        (LinearMap.range (f.baseChange (IsLocalRing.ResidueField R)))) :
    ∃ P : Submodule R W, IsCompl (LinearMap.range f) P := by
  classical
  obtain ⟨s, x, c, hc⟩ := adapted_basis f
  let cF := Algebra.TensorProduct.basis (FractionRing R) c
  have hcF : ∀ t, cF t = (1 : FractionRing R) ⊗ₜ[R] c t := fun t => by simp [cF]
  have hNF : LinearMap.range (f.baseChange (FractionRing R)) =
      Submodule.span (FractionRing R) (Set.range fun i => cF (Sum.inl i)) := by
    symm
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨1 ⊗ₜ x i, by simp [hcF, hc]⟩
    · have hli : LinearIndependent (FractionRing R) fun i => cF (Sum.inl i) :=
        cF.linearIndependent.comp Sum.inl Sum.inl_injective
      rw [finrank_span_eq_card hli, Fintype.card_fin]
      exact h
  refine ⟨Submodule.span R (Set.range fun j : Fin s => c (Sum.inr j)), ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro y hy hyP
    have hcoord : ∀ j, c.repr y (Sum.inr j) = 0 := by
      intro j
      have hyF : (1 : FractionRing R) ⊗ₜ[R] y ∈ LinearMap.range (f.baseChange (FractionRing R)) := by
        obtain ⟨u, rfl⟩ := hy
        exact ⟨1 ⊗ₜ u, by simp⟩
      rw [hNF] at hyF
      have h0 : cF.repr (1 ⊗ₜ y) (Sum.inr j) = 0 := by
        have hsub : Submodule.span (FractionRing R) (Set.range fun i => cF (Sum.inl i)) ≤
            LinearMap.ker (cF.coord (Sum.inr j)) := by
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          simp
        exact hsub hyF
      have h1 : cF.repr (1 ⊗ₜ y) (Sum.inr j) =
          algebraMap R (FractionRing R) (c.repr y (Sum.inr j)) := by
        simp [cF, Algebra.algebraMap_eq_smul_one]
      rw [h1] at h0
      exact (FaithfulSMul.algebraMap_eq_zero_iff R (FractionRing R)).mp h0
    have hsupp : y ∈ Submodule.span R (c '' Set.range Sum.inr) := by
      rw [← Set.range_comp]
      exact hyP
    rw [Module.Basis.mem_span_image] at hsupp
    have : c.repr y = 0 := by
      ext t
      by_contra hne
      obtain ⟨j, rfl⟩ := hsupp (Finsupp.mem_support_iff.mpr hne)
      exact hne (by simpa using hcoord j)
    exact c.repr.map_eq_zero_iff.mp this
  · rw [codisjoint_iff, eq_top_iff, ← c.span_eq, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    rcases t with i | j
    · exact Submodule.mem_sup_left ⟨x i, (hc i).symm⟩
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)

lemma coh_finrank {K V1 V2 V3 : Type} [Field K] [AddCommGroup V1] [Module K V1] [AddCommGroup V2]
    [Module K V2] [AddCommGroup V3] [Module K V3] [Module.Finite K V2] (d : V1 →ₗ[K] V2)
    (e : V2 →ₗ[K] V3) (h : e ∘ₗ d = 0) :
    Module.finrank K (Coh d e) + Module.finrank K (LinearMap.range d) +
      Module.finrank K (LinearMap.range e) = Module.finrank K V2 := by
  have hle : LinearMap.range d ≤ LinearMap.ker e := LinearMap.range_le_ker_iff.mpr h
  have h1 : Module.finrank K (Coh d e) + Module.finrank K
      (Submodule.comap (LinearMap.ker e).subtype (LinearMap.range d)) =
      Module.finrank K (LinearMap.ker e) := Submodule.finrank_quotient_add_finrank _
  rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker e
  omega

/-- The rank of a matrix does not drop under passage to the fraction field. -/
lemma rank_le_fraction [IsDomain R] [IsLocalRing R] {m n : ℕ}
    (f : (Fin m → R) →ₗ[R] (Fin n → R)) :
    Module.finrank (IsLocalRing.ResidueField R)
        (LinearMap.range (f.baseChange (IsLocalRing.ResidueField R))) ≤
      Module.finrank (FractionRing R) (LinearMap.range (f.baseChange (FractionRing R))) := by
  classical
  obtain ⟨s, x, c, hc⟩ := adapted_basis f
  let cF := Algebra.TensorProduct.basis (FractionRing R) c
  have hcF : ∀ t, cF t = (1 : FractionRing R) ⊗ₜ[R] c t := fun t => by simp [cF]
  have hsub : Submodule.span (FractionRing R) (Set.range fun i => cF (Sum.inl i)) ≤
      LinearMap.range (f.baseChange (FractionRing R)) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨1 ⊗ₜ x i, by simp [hcF, hc]⟩
  have := Submodule.finrank_mono hsub
  have hli : LinearIndependent (FractionRing R) fun i => cF (Sum.inl i) :=
    cF.linearIndependent.comp Sum.inl Sum.inl_injective
  rw [finrank_span_eq_card hli, Fintype.card_fin] at this
  exact this

end

theorem OMA.solution : type_of% @OMA.S_mo_505947.main := by
  intro R _ _ _ a b c d e hed hconst
  have hk : e.baseChange (IsLocalRing.ResidueField R) ∘ₗ d.baseChange (IsLocalRing.ResidueField R) = 0 := by
    rw [← LinearMap.baseChange_comp, hed, LinearMap.baseChange_zero]
  have hF : e.baseChange (FractionRing R) ∘ₗ d.baseChange (FractionRing R) = 0 := by
    rw [← LinearMap.baseChange_comp, hed, LinearMap.baseChange_zero]
  have h1 := coh_finrank _ _ hk
  have h2 := coh_finrank _ _ hF
  rw [Module.finrank_baseChange] at h1 h2
  have h3 := rank_le_fraction d
  have h4 := rank_le_fraction e
  obtain ⟨P, hP⟩ := range_summand d (by omega)
  obtain ⟨Q, hQ⟩ := range_summand e (by omega)
  -- sections
  have : Module.Projective R (LinearMap.range d) :=
    Module.Projective.of_split (LinearMap.range d).subtype
      (Submodule.linearProjOfIsCompl _ _ hP)
      (LinearMap.ext fun x => Submodule.linearProjOfIsCompl_apply_left hP x)
  have : Module.Projective R (LinearMap.range e) :=
    Module.Projective.of_split (LinearMap.range e).subtype
      (Submodule.linearProjOfIsCompl _ _ hQ)
      (LinearMap.ext fun x => Submodule.linearProjOfIsCompl_apply_left hQ x)
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property d.rangeRestrict LinearMap.id
    d.surjective_rangeRestrict
  obtain ⟨τ, hτ⟩ := Module.projective_lifting_property e.rangeRestrict LinearMap.id
    e.surjective_rangeRestrict
  set s0 := σ ∘ₗ Submodule.linearProjOfIsCompl _ _ hP with hs0
  set t := τ ∘ₗ Submodule.linearProjOfIsCompl _ _ hQ with ht
  have hds : ∀ u, d (s0 (d u)) = d u := by
    intro u
    have h5 : Submodule.linearProjOfIsCompl _ _ hP (d u) = d.rangeRestrict u :=
      Submodule.linearProjOfIsCompl_apply_left hP (d.rangeRestrict u)
    have h6 := LinearMap.congr_fun hσ (d.rangeRestrict u)
    rw [hs0, LinearMap.comp_apply, h5]
    exact congrArg Subtype.val h6
  have hete : ∀ v, e (t (e v)) = e v := by
    intro v
    have h5 : Submodule.linearProjOfIsCompl _ _ hQ (e v) = e.rangeRestrict v :=
      Submodule.linearProjOfIsCompl_apply_left hQ (e.rangeRestrict v)
    have h6 := LinearMap.congr_fun hτ (e.rangeRestrict v)
    rw [ht, LinearMap.comp_apply, h5]
    exact congrArg Subtype.val h6
  have hkmem : ∀ v, (LinearMap.id - t ∘ₗ e : (Fin b → R) →ₗ[R] (Fin b → R)) v ∈ LinearMap.ker e := by
    intro v
    rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.id_apply,
      LinearMap.comp_apply, hete, sub_self]
  let kk : (Fin b → R) →ₗ[R] LinearMap.ker e := (LinearMap.id - t ∘ₗ e : (Fin b → R) →ₗ[R] (Fin b → R)).codRestrict _ hkmem
  have hed' : ∀ u, e (d u) = 0 := fun u => LinearMap.congr_fun hed u
  have hkk : ∀ z : LinearMap.ker e, kk z.1 = z := by
    intro z
    apply Subtype.ext
    show z.1 - t (e z.1) = z.1
    rw [LinearMap.mem_ker.mp z.2, map_zero, sub_zero]
  let p : (Fin b → R) →ₗ[R] Coh d e := Submodule.mkQ _ ∘ₗ kk
  let i : Coh d e →ₗ[R] (Fin b → R) :=
    Submodule.liftQ _ ((LinearMap.id - d ∘ₗ s0 : (Fin b → R) →ₗ[R] (Fin b → R)) ∘ₗ (LinearMap.ker e).subtype) (by
      rintro x ⟨u, hu⟩
      have hu' : d u = x.1 := hu
      rw [LinearMap.mem_ker]
      show x.1 - d (s0 x.1) = 0
      rw [← hu', hds, sub_self])
  have hi : ∀ z : LinearMap.ker e, i (Submodule.Quotient.mk z) = z.1 - d (s0 z.1) :=
    fun z => rfl
  let S : Split (R := R) (Fin a → R) (Fin b → R) (Fin c → R) (Coh d e) d e :=
    { i := i
      p := p
      s := s0 ∘ₗ (LinearMap.ker e).subtype ∘ₗ kk
      t := t
      pi := by
        apply Submodule.linearMap_qext
        apply LinearMap.ext
        intro z
        refine (Submodule.Quotient.eq _).mpr ?_
        refine ⟨-(s0 z.1), ?_⟩
        have hz : e (z.1 - d (s0 z.1)) = 0 := by
          rw [map_sub, hed', LinearMap.mem_ker.mp z.2, sub_zero]
        have := hkk ⟨_, hz⟩
        show d (-(s0 z.1)) = (kk (z.1 - d (s0 z.1))).1 - z.1
        rw [this, map_neg]
        show _ = z.1 - d (s0 z.1) - z.1
        abel
      pd := by
        apply LinearMap.ext
        intro u
        show Submodule.Quotient.mk (kk (d u)) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨u, (congrArg Subtype.val (hkk ⟨d u, hed' u⟩)).symm⟩
      ei := by
        apply Submodule.linearMap_qext
        apply LinearMap.ext
        intro z
        show e (z.1 - d (s0 z.1)) = 0
        rw [map_sub, hed', LinearMap.mem_ker.mp z.2, sub_zero]
      id := by
        apply LinearMap.ext
        intro v
        show d (s0 (kk v).1) + ((kk v).1 - d (s0 (kk v).1)) + t (e v) = v
        show d (s0 (v - t (e v))) + ((v - t (e v)) - d (s0 (v - t (e v)))) + t (e v) = v
        abel }
  have : Module.Projective R (Coh d e) := Module.Projective.of_split S.i S.p S.pi
  have : Module.Finite R (Coh d e) :=
    Module.Finite.of_surjective S.p fun x => ⟨S.i x, LinearMap.congr_fun S.pi x⟩
  have hfree : Module.Free R (Coh d e) := Module.free_of_flat_of_isLocalRing
  refine ⟨hfree, ?_, ?_⟩
  · obtain ⟨φ, -⟩ := S.equiv (IsLocalRing.ResidueField R)
    rw [← φ.finrank_eq, Module.finrank_baseChange]
  · intro A _ _
    obtain ⟨φ, hφ⟩ := S.equiv A
    refine ⟨φ, fun z h => ?_⟩
    have hmem : (1 : A) ⊗ₜ[R] S.i (Submodule.Quotient.mk z) ∈ LinearMap.ker (e.baseChange A) := by
      rw [LinearMap.mem_ker, LinearMap.baseChange_tmul]
      have := LinearMap.congr_fun S.ei (Submodule.Quotient.mk z)
      rw [LinearMap.comp_apply] at this
      rw [this]
      exact TensorProduct.tmul_zero _ _
    rw [hφ _ hmem]
    -- the two representatives differ by a boundary
    refine (Submodule.Quotient.eq _).mpr ?_
    refine ⟨-((1 : A) ⊗ₜ s0 z.1), ?_⟩
    show d.baseChange A (-((1 : A) ⊗ₜ s0 z.1)) =
      (1 : A) ⊗ₜ (z.1 - d (s0 z.1)) - (1 : A) ⊗ₜ z.1
    rw [map_neg, LinearMap.baseChange_tmul, TensorProduct.tmul_sub]
    abel
