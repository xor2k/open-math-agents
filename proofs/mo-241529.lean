import OMAStatements.S_mo_241529

open Function Set Topology
open scoped LinearAlgebra.Projectivization

noncomputable section

namespace OMAHelp

open OMA.S_mo_241529

section gen
variable {H Z : Type*} [Group H] [MulAction H Z]

lemma mk_eq_iff {a b : Z} : orbitMk H a = orbitMk H b ↔ ∃ g : H, g • b = a := by
  constructor
  · intro h; exact MulAction.mem_orbit_iff.1 (Quotient.exact h)
  · rintro ⟨g, rfl⟩; exact Quotient.sound (MulAction.mem_orbit_iff.2 ⟨g, rfl⟩)

variable [TopologicalSpace Z]

lemma mk_open [ContinuousConstSMul H Z] : IsOpenMap (orbitMk H : Z → Orb H Z) :=
  MulAction.isOpenQuotientMap_quotientMk.isOpenMap

lemma mk_cont : Continuous (orbitMk H : Z → Orb H Z) := continuous_quotient_mk'

lemma wander [Finite H] [T2Space Z] [ContinuousConstSMul H Z]
    (hfree : ∀ (h : H) (z : Z), h • z = z → h = 1) (z : Z) :
    ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧ ∀ h : H, ∀ u ∈ U, h • u ∈ U → h = 1 := by
  have : ∀ h : H, ∃ A B : Set Z, h ≠ 1 →
      (IsOpen A ∧ IsOpen B ∧ z ∈ A ∧ h • z ∈ B ∧ Disjoint A B) := by
    intro h
    by_cases hh : h = 1
    · exact ⟨∅, ∅, fun h' => absurd hh h'⟩
    · have hne : z ≠ h • z := fun e => hh (hfree h z e.symm)
      obtain ⟨A, B, hA, hB, hzA, hzB, hAB⟩ := t2_separation hne
      exact ⟨A, B, fun _ => ⟨hA, hB, hzA, hzB, hAB⟩⟩
  choose A B hAB using this
  have ev : ∀ᶠ u in 𝓝 z, ∀ h : H, h ≠ 1 → u ∈ A h ∧ h • u ∈ B h := by
    refine Filter.eventually_all.2 fun h => ?_
    by_cases hh : h = 1
    · exact Filter.Eventually.of_forall fun u h' => absurd hh h'
    · obtain ⟨hA, hB, hzA, hzB, _⟩ := hAB h hh
      exact Filter.Eventually.mono
        (Filter.inter_mem (hA.mem_nhds hzA)
          ((continuous_const_smul h).continuousAt.preimage_mem_nhds (hB.mem_nhds hzB)))
        fun u hu _ => hu
  obtain ⟨U, hU, hUo, hzU⟩ := mem_nhds_iff.1 ev
  refine ⟨U, hUo, hzU, fun h u hu hhu => by_contra fun hh => ?_⟩
  have h1 := (hU hu h hh).2
  have h2 := (hU hhu h hh).1
  exact Set.disjoint_left.1 (hAB h hh).2.2.2.2 h2 h1

lemma homeo_of {W : Type*} [TopologicalSpace W] (f : Orb H Z → W)
    (hc : Continuous (f ∘ orbitMk H)) (ho : IsOpenMap (f ∘ orbitMk H)) (hb : Bijective f) :
    IsHomeomorph f := by
  refine ⟨isQuotientMap_quotient_mk'.continuous_iff.2 hc, fun S hS => ?_, hb⟩
  have : f '' S = (f ∘ orbitMk H) '' (orbitMk H ⁻¹' S) := by
    rw [Set.image_comp, Set.image_preimage_eq S]
    intro q
    induction q using Quotient.inductionOn' with | h x => exact ⟨x, rfl⟩
  rw [this]; exact ho _ (hS.preimage mk_cont)

theorem assoc [Finite H] [T2Space Z] [ContinuousConstSMul H Z] {V : Type*} [TopologicalSpace V]
    [AddCommGroup V] [Module ℝ V] [MulAction H V] [ContinuousConstSMul H V]
    (hfree : ∀ (h : H) (z : Z), h • z = z → h = 1)
    (hlin : ∀ h : H, ∃ L : V ≃ₗ[ℝ] V, ∀ v, L v = h • v) : Associated H Z V := by
  refine ⟨isQuotientMap_quotient_mk'.continuous_iff.2 (mk_cont.comp continuous_fst),
    fun z => ⟨?_, ?_⟩, fun z => ?_, fun z z' hzz' => ?_⟩
  · intro v w hvw
    obtain ⟨h, hh⟩ := mk_eq_iff.1 (congrArg Subtype.val hvw)
    simp only [Prod.smul_mk, Prod.mk.injEq] at hh
    rw [hfree h z hh.1] at hh
    simpa only [one_smul] using hh.2.symm
  · rintro ⟨t, ht⟩
    induction t using Quotient.inductionOn' with | h p => ?_
    obtain ⟨z', v⟩ := p
    obtain ⟨h, hh⟩ := mk_eq_iff.1 (show orbitMk H z' = orbitMk H z from ht)
    refine ⟨h⁻¹ • v, Subtype.ext ?_⟩
    exact mk_eq_iff.2 ⟨h⁻¹, by rw [Prod.smul_mk, ← hh, inv_smul_smul]⟩
  · obtain ⟨U, hUo, hzU, hU⟩ := wander hfree z
    refine ⟨U, hUo, hzU, ?_, ?_, ?_⟩
    · refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        (mk_cont.comp continuous_subtype_val) ?_ (mk_open.comp hUo.isOpenMap_subtype_val)
      intro a b hab
      obtain ⟨h, hh⟩ := mk_eq_iff.1 hab
      have := hU h b b.2 (by rw [hh]; exact a.2)
      rw [this, one_smul] at hh
      exact Subtype.ext hh.symm
    · refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        (mk_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)) ?_
        (mk_open.comp (hUo.isOpenMap_subtype_val.prodMap IsOpenMap.id))
      rintro ⟨a, v⟩ ⟨b, w⟩ hab
      obtain ⟨h, hh⟩ := mk_eq_iff.1 hab
      simp only [Prod.smul_mk, Prod.mk.injEq] at hh
      have := hU h b b.2 (by rw [hh.1]; exact a.2)
      rw [this, one_smul, one_smul] at hh
      rw [Subtype.ext hh.1.symm, hh.2]
    · ext t; constructor
      · rintro ⟨⟨u, v⟩, rfl⟩
        exact ⟨u.1, u.2, rfl⟩
      · intro ht
        induction t using Quotient.inductionOn' with | h p => ?_
        obtain ⟨z', v⟩ := p
        obtain ⟨u, hu, hut⟩ := ht
        obtain ⟨h, hh⟩ := mk_eq_iff.1 (show orbitMk H u = orbitMk H z' from hut)
        exact ⟨(⟨u, hu⟩, h • v), mk_eq_iff.2 ⟨h, by rw [Prod.smul_mk, hh]⟩⟩
  · obtain ⟨h, hh⟩ := mk_eq_iff.1 hzz'
    obtain ⟨L, hL⟩ := hlin h⁻¹
    exact ⟨L, fun v => mk_eq_iff.2 ⟨h, by rw [Prod.smul_mk, hh, hL, smul_inv_smul]⟩⟩

lemma t2_quot {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MulAction G Z]
    [ContinuousSMul G Z] [T2Space Z] : T2Space (Orb G Z) := by
  rw [t2Space_iff_of_isOpenQuotientMap (MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := Z))]
  have : {q : Z × Z | Quotient.mk (MulAction.orbitRel G Z) q.1 = Quotient.mk _ q.2} =
      Prod.snd '' {p : G × (Z × Z) | p.1 • p.2.2 = p.2.1} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro h
      obtain ⟨g, hg⟩ := (mk_eq_iff (H := G)).1 h
      exact ⟨(g, q), hg, rfl⟩
    · rintro ⟨⟨g, q'⟩, hg, rfl⟩
      exact (mk_eq_iff (H := G)).2 ⟨g, hg⟩
  rw [this]
  exact isClosedMap_snd_of_compactSpace _ (isClosed_eq (by fun_prop) (by fun_prop))

end gen

theorem comp_homeo {H Z Y V : Type*} [Group H] [MulAction H Z] [MulAction H Y] [MulAction H V]
    [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace V] [ContinuousConstSMul H Z]
    [ContinuousConstSMul H Y] [ContinuousConstSMul H V] (r : Z → Y)
    (hr : ∀ (h : H) z, r (h • z) = h • r z) (hrc : Continuous r) (hro : IsOpenMap r)
    (hfY : ∀ (h : H) (y : Y), h • y = y → h = 1)
    (hw : ∀ y : Y, ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧ ∀ h : H, ∀ u ∈ W, h • u ∈ W → h = 1) :
    IsHomeomorph (comparison (V := V) r hr) := by
  apply homeo_of
  · show Continuous fun p : Z × V => (⟨(orbitMk H p.1, orbitMk H (r p.1, p.2)), rfl⟩ :
      OMA.S_mo_241529.Pullback (orbitMap r hr) (projection H Y V))
    exact Continuous.subtype_mk ((mk_cont.comp continuous_fst).prodMk
      (mk_cont.comp ((hrc.comp continuous_fst).prodMk continuous_snd))) _
  · intro S hS
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨⟨z, v⟩, hzv, rfl⟩
    obtain ⟨W, hWo, hzW, hW⟩ := hw (r z)
    have hS' : IsOpen (S ∩ (r ⁻¹' W) ×ˢ (univ : Set V)) := hS.inter ((hWo.preimage hrc).prod isOpen_univ)
    obtain ⟨A, B, hA, hB, hzA, hvB, hAB⟩ := isOpen_prod_iff.1 hS' z v ⟨hzv, hzW, trivial⟩
    refine ⟨Subtype.val ⁻¹' ((orbitMk H '' A) ×ˢ (orbitMk H '' ((r '' A) ×ˢ B))), ?_, ?_, ?_⟩
    · rintro ⟨⟨p, q⟩, hpq⟩ ⟨⟨a, ha, rfl⟩, ⟨⟨y, b⟩, ⟨⟨a', ha', rfl⟩, hb⟩, rfl⟩⟩
      have h1 : orbitMk H (r a) = orbitMk H (r a') := hpq
      obtain ⟨τ, hτ⟩ := mk_eq_iff.1 h1
      have hτ1 : τ = 1 := hW τ (r a') (hAB (Set.mk_mem_prod ha' hb)).2.1
        (by rw [hτ]; exact (hAB (Set.mk_mem_prod ha hb)).2.1)
      rw [hτ1, one_smul] at hτ
      refine ⟨(a, b), (hAB (Set.mk_mem_prod ha hb)).1, ?_⟩
      apply Subtype.ext
      show (orbitMk H a, orbitMk H (r a, b)) = (orbitMk H a, orbitMk H (r a', b))
      rw [hτ]
    · exact continuous_subtype_val.isOpen_preimage _
        ((mk_open (H := H) (Z := Z) _ hA).prod (mk_open (H := H) (Z := Y × V) _ ((hro _ hA).prod hB)))
    · exact ⟨⟨z, hzA, rfl⟩, ⟨(r z, v), ⟨⟨z, hzA, rfl⟩, hvB⟩, rfl⟩⟩
  · constructor
    · intro t t' htt'
      induction t using Quotient.inductionOn' with | h p => ?_
      induction t' using Quotient.inductionOn' with | h p' => ?_
      obtain ⟨z, v⟩ := p
      obtain ⟨z', v'⟩ := p'
      have h1 : orbitMk H z = orbitMk H z' := congrArg (fun s => s.val.1) htt'
      have h2 : orbitMk H (r z, v) = orbitMk H (r z', v') := congrArg (fun s => s.val.2) htt'
      obtain ⟨σ, hσ⟩ := mk_eq_iff.1 h1
      obtain ⟨τ, hτ⟩ := mk_eq_iff.1 h2
      simp only [Prod.smul_mk, Prod.mk.injEq] at hτ
      have hts : σ = τ := by
        have h3 : (σ⁻¹ * τ) • r z' = r z' := by
          rw [mul_smul, hτ.1, ← hσ, hr, inv_smul_smul]
        exact inv_mul_eq_one.1 (hfY _ _ h3)
      rw [← hts] at hτ
      exact mk_eq_iff.2 ⟨σ, by rw [Prod.smul_mk, hσ, hτ.2]⟩
    · rintro ⟨⟨p, q⟩, hpq⟩
      induction p using Quotient.inductionOn' with | h z => ?_
      induction q using Quotient.inductionOn' with | h yv => ?_
      obtain ⟨y, v⟩ := yv
      have h1 : orbitMk H (r z) = orbitMk H y := hpq
      obtain ⟨σ, hσ⟩ := mk_eq_iff.1 h1
      refine ⟨orbitMk H (σ⁻¹ • z, v), Subtype.ext ?_⟩
      show (orbitMk H (σ⁻¹ • z), orbitMk H (r (σ⁻¹ • z), v)) = (orbitMk H z, orbitMk H (y, v))
      rw [hr, ← hσ, inv_smul_smul]
      exact Prod.ext (mk_eq_iff.2 ⟨σ⁻¹, rfl⟩) rfl

section conc
variable {P : Type*} [TopologicalSpace P] {k : ℕ}

lemma cfg_cont (σ : Perm k) : Continuous (fun x : Config P k => σ • x) := by
  apply Continuous.subtype_mk
  show Continuous (fun x : Config P k => fun i => x.val (σ.symm i))
  exact continuous_pi fun i => (continuous_apply (σ.symm i)).comp continuous_subtype_val

omit [TopologicalSpace P] in
lemma cfg_free (σ : Perm k) (x : Config P k) (h : σ • x = x) : σ = 1 := by
  apply Equiv.ext
  intro i
  have h2 : x.val (σ.symm (σ i)) = x.val (σ i) := congrFun (congrArg Subtype.val h) (σ i)
  rw [Equiv.symm_apply_apply] at h2
  exact (x.property h2).symm

lemma coord_cont (σ : Perm k) : Continuous (fun v : Coord k => σ • v) :=
  continuous_pi fun i => continuous_apply (σ.symm i)

lemma coord_lin (σ : Perm k) : ∃ L : Coord k ≃ₗ[ℝ] Coord k, ∀ v, L v = σ • v :=
  ⟨LinearEquiv.funCongrLeft ℝ ℝ σ.symm, fun _ => rfl⟩

lemma cfgG_cont {G : Type*} [Group G] [TopologicalSpace G] [MulAction G P] [ContinuousSMul G P] :
    letI := configAction G P k; ContinuousSMul G (Config P k) := by
  let := configAction G P k
  constructor
  apply Continuous.subtype_mk
  show Continuous (fun p : G × Config P k => fun i => p.1 • p.2.val i)
  exact continuous_pi fun i => continuous_fst.smul
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

end conc

lemma rp2_t2 : T2Space RealProjectivePlane := by
  let projMat : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) :=
    fun v i j => (v i * v j) / ∑ l : Fin 3, (v l) ^ 2
  have sum_pos : ∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < ∑ l : Fin 3, (v l) ^ 2 := by
    intro v hv
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    refine Finset.sum_pos' (fun l _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  let f : RealProjectivePlane → (Fin 3 → Fin 3 → ℝ) :=
    Projectivization.lift (fun v => projMat v.1) fun v w c hvw => by
      have hc : c ≠ 0 := by
        intro h
        exact v.2 (by simpa [h] using hvw)
      ext i j
      simp only [projMat]
      have hvw' : ∀ l, v.1 l = c * w.1 l := fun l => congrFun hvw l
      simp only [hvw', mul_pow, ← Finset.mul_sum]
      have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
      field_simp [hc2]
  refine T2Space.of_injective_continuous (f := f) ?_ ?_
  · intro x y hxy
    induction x using Projectivization.ind with | _ v hv =>
    induction y using Projectivization.ind with | _ w hw =>
    change projMat v = projMat w at hxy
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hv
    change v j₀ ≠ 0 at hj₀
    have hSv : ∑ l : Fin 3, (v l) ^ 2 ≠ 0 := (sum_pos v hv).ne'
    have hSw : ∑ l : Fin 3, (w l) ^ 2 ≠ 0 := (sum_pos w hw).ne'
    let c : ℝ := (w j₀ * ∑ l : Fin 3, (v l) ^ 2) / (v j₀ * ∑ l : Fin 3, (w l) ^ 2)
    rw [Projectivization.mk_eq_mk_iff' ℝ v w hv hw]
    refine ⟨c, funext fun i => ?_⟩
    have hieq := congrFun (congrFun hxy i) j₀
    simp only [projMat] at hieq
    dsimp only [Pi.smul_apply, smul_eq_mul, c]
    field_simp [hSv, hSw, hj₀] at hieq ⊢
    <;> nlinarith only [hieq]
  · rw [continuous_coinduced_dom]
    change Continuous (fun v : {v : Fin 3 → ℝ // v ≠ 0} => projMat v.1)
    refine continuous_pi fun i => continuous_pi fun j => ?_
    refine (((continuous_apply i).comp continuous_subtype_val).mul
      ((continuous_apply j).comp continuous_subtype_val)).div
      (continuous_finsetSum Finset.univ fun l _ =>
        ((continuous_apply l).comp continuous_subtype_val).pow 2)
      fun v => (sum_pos v.1 v.2).ne'

lemma prod_orb_homeo {H E A : Type*} [Group H] [TopologicalSpace E] [TopologicalSpace A]
    [MulAction H A] [ContinuousConstSMul H A] :
    letI : MulAction H (E × A) := actOnSecond
    ∃ e : Orb H (E × A) ≃ₜ E × Orb H A, ∀ a x, e (orbitMk H (a, x)) = (a, orbitMk H x) := by
  let : MulAction H (E × A) := actOnSecond
  let f : Orb H (E × A) → E × Orb H A :=
    Quotient.lift (fun p => (p.1, orbitMk H p.2)) fun p q hpq => by
      obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.1 hpq
      have hfst := congrArg (Prod.fst : E × A → E) hh
      have hsnd := congrArg (Prod.snd : E × A → A) hh
      exact Prod.ext hfst.symm (mk_eq_iff.2 ⟨h, hsnd⟩)
  have hf : IsHomeomorph f := by
    refine homeo_of f (continuous_fst.prodMk (mk_cont.comp continuous_snd))
      (IsOpenMap.id.prodMap (mk_open (H := H) (Z := A))) ⟨?_, ?_⟩
    · intro p q hpq
      induction p using Quotient.inductionOn' with | h p =>
      induction q using Quotient.inductionOn' with | h q =>
      change (p.1, orbitMk H p.2) = (q.1, orbitMk H q.2) at hpq
      have h1 := congrArg (Prod.fst : E × Orb H A → E) hpq
      obtain ⟨h, hh⟩ := mk_eq_iff.1 (congrArg Prod.snd hpq)
      exact mk_eq_iff.2 ⟨h, Prod.ext h1.symm hh⟩
    · rintro ⟨a, q⟩
      induction q using Quotient.inductionOn' with | h x =>
      exact ⟨orbitMk H (a, x), rfl⟩
  exact ⟨hf.homeomorph f, fun a x => rfl⟩

lemma prod_orb_homeo2 {H E X V : Type*} [Group H] [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace V] [MulAction H X] [MulAction H V] [ContinuousConstSMul H X]
    [ContinuousConstSMul H V] :
    letI : MulAction H (E × X) := actOnSecond
    ∃ e : Orb H ((E × X) × V) ≃ₜ E × Orb H (X × V),
      ∀ a x v, e (orbitMk H ((a, x), v)) = (a, orbitMk H (x, v)) := by
  let : MulAction H (E × X) := actOnSecond
  let f : Orb H ((E × X) × V) → E × Orb H (X × V) :=
    Quotient.lift (fun p => (p.1.1, orbitMk H (p.1.2, p.2))) fun p q hpq => by
      obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.1 hpq
      have hfst := congrArg (fun z : (E × X) × V => z.1.1) hh
      have hsnd := congrArg (fun z : (E × X) × V => (z.1.2, z.2)) hh
      exact Prod.ext hfst.symm (mk_eq_iff.2 ⟨h, hsnd⟩)
  have hf : IsHomeomorph f := by
    have hcomp : f ∘ orbitMk H = (Prod.map id (orbitMk H)) ∘ (Homeomorph.prodAssoc E X V) := rfl
    refine homeo_of f ?_ ?_ ⟨?_, ?_⟩
    · rw [hcomp]
      exact ((continuous_id.prodMap mk_cont).comp (Homeomorph.prodAssoc E X V).continuous)
    · rw [hcomp]
      exact (IsOpenMap.id.prodMap (mk_open (H := H) (Z := X × V))).comp
        (Homeomorph.prodAssoc E X V).isOpenMap
    · intro p q hpq
      induction p using Quotient.inductionOn' with | h p =>
      induction q using Quotient.inductionOn' with | h q =>
      change (p.1.1, orbitMk H (p.1.2, p.2)) = (q.1.1, orbitMk H (q.1.2, q.2)) at hpq
      have h1 := congrArg (Prod.fst : E × Orb H (X × V) → E) hpq
      obtain ⟨h, hh⟩ := mk_eq_iff.1 (congrArg Prod.snd hpq)
      exact mk_eq_iff.2 ⟨h, Prod.ext (Prod.ext h1.symm (congrArg (Prod.fst : X × V → X) hh))
        (congrArg (Prod.snd : X × V → V) hh)⟩
    · rintro ⟨a, q⟩
      induction q using Quotient.inductionOn' with | h xv =>
      exact ⟨orbitMk H ((a, xv.1), xv.2), rfl⟩
  exact ⟨hf.homeomorph f, fun a x v => rfl⟩

end OMAHelp

open OMA.S_mo_241529 OMAHelp

theorem OMA.solution : type_of% @OMA.S_mo_241529.main := by
  intro G E _ _ _ _ _ _ _ _ _ hfree k
  dsimp only [Diagram]
  let P := RealProjectivePlane
  let X := Config P k
  let H := Perm k
  let V := Coord k
  let : T2Space RealProjectivePlane := rp2_t2
  let : MulAction G X := configAction G P k
  let : ContinuousSMul G X := cfgG_cont
  let : MulAction H (E × X) := actOnSecond
  let : ContinuousConstSMul H X := ⟨cfg_cont⟩
  let : ContinuousConstSMul H V := ⟨coord_cont⟩
  let : ContinuousConstSMul H (E × X) :=
    ⟨fun h => continuous_fst.prodMk ((continuous_const_smul h).comp continuous_snd)⟩
  let Y := Orb G (E × X)
  let : MulAction H Y := quotientAction (fun (_g : G) (_h : H) (_x : E × X) => rfl)
  let : T2Space Y := t2_quot
  let : ContinuousConstSMul H Y :=
    ⟨fun h => isQuotientMap_quotient_mk'.continuous_iff.2 (mk_cont.comp (continuous_const_smul h))⟩
  have hfree_EX : ∀ (h : H) (z : E × X), h • z = z → h = 1 :=
    fun h z hz => cfg_free h z.2 (congrArg Prod.snd hz)
  have hfree_Y : ∀ (h : H) (y : Y), h • y = y → h = 1 := by
    intro h y hy
    induction y using Quotient.inductionOn' with | h z =>
    obtain ⟨g, hg⟩ := (mk_eq_iff (H := G)).1 hy
    have hg1 : g = 1 := hfree g z.1 (congrArg Prod.fst hg)
    rw [hg1, one_smul] at hg
    exact cfg_free h z.2 (congrArg Prod.snd hg).symm
  let r : E × X → Y := orbitMk G
  let hr : ∀ (h : H) z, r (h • z) = h • r z := fun _ _ => rfl
  refine ⟨assoc hfree_EX coord_lin, assoc hfree_Y coord_lin,
    prod_orb_homeo, prod_orb_homeo2, ?_, fun _ _ => rfl⟩
  exact comp_homeo r hr mk_cont (mk_open (H := G) (Z := E × X)) hfree_Y (wander hfree_Y)
