import OMAStatements.S_mo_473281

open OMA.S_mo_473281
open scoped Manifold ContinuousMap
open Bundle

theorem OMA.bundle_he {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (V : B → Type) [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
    [TopologicalSpace (TotalSpace F V)] [∀ b, TopologicalSpace (V b)] [FiberBundle F V]
    [VectorBundle ℝ F V] : Nonempty (TotalSpace F V ≃ₕ B) := by
  let p : C(TotalSpace F V, B) := ⟨TotalSpace.proj, FiberBundle.continuous_proj F V⟩
  have hz : Continuous (fun b : B => (⟨b, 0⟩ : TotalSpace F V)) := by
    rw [continuous_iff_continuousAt]
    intro b
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuousAt_id, ?_⟩
    refine (continuousAt_const (y := (0 : F))).congr ?_
    have hb := (trivializationAt F V b).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' b)
    filter_upwards [hb] with c hc
    exact (congrArg Prod.snd ((trivializationAt F V b).zeroSection ℝ hc)).symm
  let z : C(B, TotalSpace F V) := ⟨_, hz⟩
  have hsm : Continuous (fun q : unitInterval × TotalSpace F V =>
      (⟨q.2.proj, (q.1 : ℝ) • q.2.2⟩ : TotalSpace F V)) := by
    rw [continuous_iff_continuousAt]
    intro q
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨((FiberBundle.continuous_proj F V).comp continuous_snd).continuousAt, ?_⟩
    set e := trivializationAt F V q.2.proj with he
    have hq : q.2 ∈ e.source := by
      rw [e.mem_source]; exact FiberBundle.mem_baseSet_trivializationAt' _
    have h1 : ContinuousAt (fun q : unitInterval × TotalSpace F V => (q.1 : ℝ) • (e q.2).2) q := by
      have a : ContinuousAt (fun q : unitInterval × TotalSpace F V => e q.2) q :=
        ContinuousAt.comp (g := e) (f := Prod.snd) (e.continuousAt hq) continuousAt_snd
      exact ((continuous_subtype_val.comp continuous_fst).continuousAt).smul a.snd
    refine h1.congr ?_
    have hb : {r : unitInterval × TotalSpace F V | r.2.proj ∈ e.baseSet} ∈ nhds q :=
      (e.open_baseSet.preimage ((FiberBundle.continuous_proj F V).comp continuous_snd)).mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' _)
    filter_upwards [hb] with r hr
    exact (e.linear ℝ hr).map_smul _ _ |>.symm
  have H : (z.comp p).Homotopic (ContinuousMap.id (TotalSpace F V)) := by
    refine ⟨{ toFun := fun q => ⟨q.2.proj, (q.1 : ℝ) • q.2.2⟩
              continuous_toFun := hsm
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro v
      simp only [Set.Icc.coe_zero, zero_smul]
      rfl
    · intro v
      simp only [Set.Icc.coe_one, one_smul]
      rfl
  have H2 : p.comp z = ContinuousMap.id B := by
    ext b; rfl
  exact ⟨⟨p, z, H, H2 ▸ ContinuousMap.Homotopic.refl _⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_473281.main := by
  intro E _ _ H _ I M _ _ _
  have h1 : Nonempty (TangentBundle I M ≃ₕ M) := OMA.bundle_he E (TangentSpace I)
  refine ⟨h1, ?_, ?_⟩
  · intro _ hM _ hc
    obtain ⟨x⟩ := hM
    let e := trivializationAt E (TangentSpace I : M → Type _) x
    have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    let S : Set (TangentBundle I M) := TotalSpace.proj ⁻¹' {x}
    have hS : IsCompact S :=
      (isClosed_singleton.preimage
        (FiberBundle.continuous_proj E (TangentSpace I : M → Type _))).isCompact
    have hsub : S ⊆ e.source := by
      intro v hv
      rw [e.mem_source]
      have : v.proj = x := hv
      rw [this]; exact hx
    have himg : (fun v => (e v).2) '' S = Set.univ := by
      refine Set.eq_univ_of_forall (fun w => ?_)
      have hw : (x, w) ∈ e.target := by
        rw [e.target_eq]; exact ⟨hx, Set.mem_univ _⟩
      refine ⟨e.toOpenPartialHomeomorph.symm (x, w), ?_, ?_⟩
      · exact e.proj_symm_apply hw
      · exact congrArg Prod.snd (e.apply_symm_apply hw)
    have hco : IsCompact (Set.univ : Set E) := by
      rw [← himg]
      exact hS.image_of_continuousOn (continuous_snd.comp_continuousOn
        (e.continuousOn.mono hsub))
    exact NoncompactSpace.noncompact_univ (X := E) hco
  · intro E' _ _ H' _ I' M' _ _ _ ⟨φ⟩
    obtain ⟨a⟩ := h1
    obtain ⟨b⟩ := OMA.bundle_he E' (TangentSpace I' : M' → Type _)
    exact ⟨(a.symm.trans φ.toHomotopyEquiv).trans b⟩
