import OMAReductions.R_mo_106971_R1_H1_R1_H3_R1

/-!
# Proof of `mo-106971.R1.H1.R1.H3.R1.H2`

Cone null-homotopy lifting for single-cell based cube loops in the singular geometric realization
of `TOP`.
-/

-- Credit: @GusEllerm

open OMA.S_mo_106971
open scoped Topology unitInterval

namespace OMA.P_mo_106971_R1_H1_R1_H3_R1_H2

noncomputable section

local instance : TopologicalSpace TOP := OMA.S_mo_106971.instTopologicalSpaceTOP

private lemma stdSimplex_coord_le_one {k : ℕ} (w : Delta k) (i : Fin (k + 1)) :
    w.val i ≤ 1 := by
  have hle : w.val i ≤ ∑ j : Fin (k + 1), w.val j :=
    Finset.single_le_sum (fun j _ => w.property.1 j) (Finset.mem_univ i)
  linarith [w.property.2]

private lemma sum_castSucc_eq {n : ℕ} (w : Delta (n + 1)) :
    (∑ i : Fin (n + 1), w.val i.castSucc) = 1 - w.val (Fin.last (n + 1)) := by
  have h := w.property.2
  rw [Fin.sum_univ_castSucc] at h
  linarith

private lemma stdSimplex_map_apply_eq {m k : ℕ} (f : Fin (m + 1) →o Fin (k + 1))
    (s : Delta m) (j : Fin (k + 1)) :
    (stdSimplex.map f s).val j = ∑ i ∈ Finset.univ.filter (fun i => f i = j), s.val i := by
  change (Finsupp.mapDomain f (Finsupp.equivFunOnFinite.symm s.val)) j = _
  rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  rw [Finset.sum_filter]
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, Finsupp.equivFunOnFinite]
  rfl

private lemma stdSimplex_map_apply_of_inj {m k : ℕ} (f : Fin (m + 1) →o Fin (k + 1))
    (hf : Function.Injective f) (s : Delta m) (i : Fin (m + 1)) :
    (stdSimplex.map f s).val (f i) = s.val i := by
  rw [stdSimplex_map_apply_eq]
  have hfilt : Finset.univ.filter (fun x => f x = f i) = {i} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hx => hf hx, fun hx => hx ▸ rfl⟩
  rw [hfilt, Finset.sum_singleton]

private lemma stdSimplex_map_apply_zero {m k : ℕ} (f : Fin (m + 1) →o Fin (k + 1))
    (s : Delta m) (j : Fin (k + 1)) (hj : ∀ i, f i ≠ j) :
    (stdSimplex.map f s).val j = 0 := by
  rw [stdSimplex_map_apply_eq]
  have hfilt : Finset.univ.filter (fun x => f x = j) = ∅ := by
    ext x
    simp [hj x]
  rw [hfilt, Finset.sum_empty]

private lemma stdSimplex_map_const_zero {n : ℕ} (s : Delta n) :
    stdSimplex.map (OrderHom.const (Fin (n + 1)) (0 : Fin 1)) s =
      (⟨fun _ => 1, fun _ => zero_le_one, by simp⟩ : Delta 0) := by
  apply Subtype.ext
  funext j
  fin_cases j
  rw [stdSimplex_map_apply_eq]
  simpa using s.property.2

private def conePoint {n : ℕ} (τ : I) (s : Delta n) : Delta (n + 1) :=
  ⟨Fin.snoc (fun i : Fin (n + 1) => (1 - (τ : ℝ)) * s.val i) (τ : ℝ), by
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simpa only [Fin.snoc_last] using τ.property.1
    · intro i
      simpa only [Fin.snoc_castSucc] using mul_nonneg (sub_nonneg.mpr τ.property.2) (s.property.1 i), by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, ← Finset.mul_sum, s.property.2]
    ring⟩

private lemma continuous_conePoint {n : ℕ} :
    Continuous (fun p : I × Delta n => conePoint p.1 p.2) := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  refine Fin.lastCases ?_ ?_ j
  · simp only [Fin.snoc_last]
    exact continuous_subtype_val.comp continuous_fst
  · intro i
    simp only [Fin.snoc_castSucc]
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

private lemma conePoint_zero {n : ℕ} (s : Delta n) :
    conePoint 0 s = stdSimplex.map Fin.castSuccOrderEmb.toOrderHom s := by
  apply Subtype.ext
  funext j
  refine Fin.lastCases ?_ ?_ j
  · rw [stdSimplex_map_apply_zero]
    · simp [conePoint]
    · intro i; exact Fin.castSucc_ne_last i
  · intro i
    have h := stdSimplex_map_apply_of_inj Fin.castSuccOrderEmb.toOrderHom
      (Fin.castSucc_injective (n + 1)) s i
    simpa [conePoint] using h.symm

private lemma conePoint_one {n : ℕ} (s : Delta n) :
    conePoint 1 s =
      stdSimplex.map (OrderHom.const (Fin 1) (Fin.last (n + 1)))
        (⟨fun _ => 1, fun _ => zero_le_one, by simp⟩ : Delta 0) := by
  apply Subtype.ext
  funext j
  rw [stdSimplex_map_apply_eq]
  refine Fin.lastCases ?_ ?_ j
  · simp [conePoint]
  · intro i
    have hne : Fin.last (n + 1) ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
    simp [conePoint, hne]

private lemma conePoint_mem_face {n : ℕ} (τ : I) (s : Delta n) (j : Fin (n + 1))
    (hj : s.val j = 0) :
    ∃ s' : Delta n,
      conePoint τ s = stdSimplex.map (Fin.succAboveOrderEmb j.castSucc).toOrderHom s' := by
  let f : Fin (n + 1) →o Fin (n + 2) := (Fin.succAboveOrderEmb j.castSucc).toOrderHom
  let w := conePoint τ s
  have hwj : w.val j.castSucc = 0 := by
    simp [w, conePoint, hj]
  let s' : Delta n :=
    ⟨fun i => w.val (j.castSucc.succAbove i),
      fun i => w.property.1 _, by
        have hsum := w.property.2
        rw [Fin.sum_univ_succAbove w.val j.castSucc, hwj, zero_add] at hsum
        exact hsum⟩
  refine ⟨s', ?_⟩
  apply Subtype.ext
  funext k
  by_cases hk : k = j.castSucc
  · subst hk
    rw [stdSimplex_map_apply_zero]
    · exact hwj
    · intro i; exact Fin.succAbove_ne j.castSucc i
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
    have h := stdSimplex_map_apply_of_inj f Fin.succAbove_right_injective s' i
    exact h.symm

end

end OMA.P_mo_106971_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_106971_R1_H1_R1_H3_R1.H2 := by
  let _ : TopologicalSpace TOP := OMA.S_mo_106971.instTopologicalSpaceTOP
  unfold OMA.R_mo_106971_R1_H1_R1_H3_R1.H2
  dsimp only
  intro n _ u ψ hbd hu hnull
  let r : Cells → Cells → Prop := fun a b =>
    ∃ (m k : ℕ) (f : Fin (m + 1) →o Fin (k + 1)) (u : Family k) (t : Delta m),
      a = ⟨m, ⟨fun s => u (stdSimplex.map f s), u.continuous.comp (stdSimplex.continuous_map f)⟩, t⟩ ∧
      b = ⟨k, u, stdSimplex.map f t⟩
  let T := Quot r
  let e0 : Delta 0 := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  let y0 : T := Quot.mk r ⟨0, ContinuousMap.const _ (Homeomorph.refl E), e0⟩
  obtain ⟨F⟩ := hnull
  let K : C(I × Delta n, TOP) :=
    ⟨fun p => F.toHomotopy (p.1, ψ.symm p.2),
      F.toHomotopy.continuous.comp (continuous_fst.prodMk (ψ.symm.continuous.comp continuous_snd))⟩
  have hK0 : ∀ s : Delta n, K (0, s) = u s := fun s => by
    change F.toHomotopy (0, ψ.symm s) = u s
    rw [F.toHomotopy.apply_zero]
    change u (ψ (ψ.symm s)) = u s
    rw [ψ.apply_symm_apply]
  have hK1 : ∀ s : Delta n, K (1, s) = Homeomorph.refl E := fun s => by
    change F.toHomotopy (1, ψ.symm s) = Homeomorph.refl E
    exact F.toHomotopy.apply_one (ψ.symm s)
  have hKbd : ∀ (τ : I) (s : Delta n), (∃ j : Fin (n + 1), s.val j = 0) →
      K (τ, s) = Homeomorph.refl E := by
    intro τ s hs
    have hmem : ψ.symm s ∈ Cube.boundary (Fin n) := by
      rw [hbd]
      simpa only [Homeomorph.apply_symm_apply] using hs
    have hp : F.toHomotopy (τ, ψ.symm s) = (u.comp ⟨ψ, ψ.continuous⟩) (ψ.symm s) :=
      F.prop' τ (ψ.symm s) hmem
    change F.toHomotopy (τ, ψ.symm s) = Homeomorph.refl E
    rw [hp]
    change u (ψ (ψ.symm s)) = Homeomorph.refl E
    rw [ψ.apply_symm_apply]
    exact hu s hs
  let toUnit (w : Delta (n + 1)) : I :=
    ⟨w.val (Fin.last (n + 1)), w.property.1 _,
      OMA.P_mo_106971_R1_H1_R1_H3_R1_H2.stdSimplex_coord_le_one w _⟩
  let proj (w : Delta (n + 1)) (hw : w.val (Fin.last (n + 1)) ≠ 1) : Delta n :=
    have hden_pos : 0 < 1 - w.val (Fin.last (n + 1)) :=
      sub_pos.mpr (lt_of_le_of_ne (OMA.P_mo_106971_R1_H1_R1_H3_R1_H2.stdSimplex_coord_le_one w _) hw)
    ⟨fun i => w.val i.castSucc / (1 - w.val (Fin.last (n + 1))),
      fun i => div_nonneg (w.property.1 _) hden_pos.le, by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, OMA.P_mo_106971_R1_H1_R1_H3_R1_H2.sum_castSucc_eq,
          mul_inv_cancel₀ hden_pos.ne']⟩
  let Ufun : Delta (n + 1) → TOP := fun w =>
    if hw : w.val (Fin.last (n + 1)) = 1 then
      Homeomorph.refl E
    else
      K (toUnit w, proj w hw)
  have hU_cont : Continuous Ufun := by
    rw [continuous_iff_continuousAt]
    intro w₀
    by_cases hw₀ : w₀.val (Fin.last (n + 1)) = 1
    · rw [ContinuousAt]
      simp only [Ufun, dif_pos hw₀]
      intro V hV
      rw [Filter.mem_map]
      obtain ⟨V', hV'sub, hV'open, hV'mem⟩ := mem_nhds_iff.mp hV
      have hKV_open : IsOpen (K ⁻¹' V') := hV'open.preimage K.continuous
      have htube_cov : ({(1 : I)} : Set I) ×ˢ (Set.univ : Set (Delta n)) ⊆ K ⁻¹' V' := by
        rintro ⟨τ, s⟩ ⟨hτ, _⟩
        rw [Set.mem_singleton_iff] at hτ
        subst hτ
        simpa [hK1 s] using hV'mem
      obtain ⟨W, U_del, hWopen, _, h1W, hUsub, hWsub⟩ :=
        generalized_tube_lemma isCompact_singleton isCompact_univ hKV_open htube_cov
      have hW_mem : (1 : I) ∈ W := h1W rfl
      have htoUnit_cont : Continuous toUnit :=
        Continuous.subtype_mk ((continuous_apply (Fin.last (n + 1))).comp continuous_subtype_val) _
      have hpre_open : IsOpen (toUnit ⁻¹' W) := hWopen.preimage htoUnit_cont
      have hpre_mem : w₀ ∈ toUnit ⁻¹' W := by
        change toUnit w₀ ∈ W
        have : toUnit w₀ = 1 := Subtype.ext hw₀
        rw [this]; exact hW_mem
      refine Filter.mem_of_superset (hpre_open.mem_nhds hpre_mem) ?_
      intro w hw
      by_cases h1 : w.val (Fin.last (n + 1)) = 1
      · simp only [Set.mem_preimage, dif_pos h1]
        exact hV'sub hV'mem
      · simp only [Set.mem_preimage, dif_neg h1]
        exact hV'sub (hWsub (Set.mk_mem_prod hw (hUsub (Set.mem_univ (proj w h1)))))
    · have hopen : IsOpen {w : Delta (n + 1) | w.val (Fin.last (n + 1)) ≠ 1} :=
        isOpen_ne.preimage ((continuous_apply (Fin.last (n + 1))).comp continuous_subtype_val)
      have htoUnit_cont : Continuous toUnit :=
        Continuous.subtype_mk ((continuous_apply (Fin.last (n + 1))).comp continuous_subtype_val) _
      have hcont_on : ContinuousOn Ufun {w : Delta (n + 1) | w.val (Fin.last (n + 1)) ≠ 1} := by
        let proj' : {w : Delta (n + 1) | w.val (Fin.last (n + 1)) ≠ 1} → Delta n :=
          fun w => proj w.1 w.2
        have hproj'_cont : Continuous proj' := by
          refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
          have hnum : Continuous fun w : {w : Delta (n + 1) | w.val (Fin.last (n + 1)) ≠ 1} =>
              w.1.val i.castSucc :=
            (continuous_apply i.castSucc).comp (continuous_subtype_val.comp continuous_subtype_val)
          have hden : Continuous fun w : {w : Delta (n + 1) | w.val (Fin.last (n + 1)) ≠ 1} =>
              1 - w.1.val (Fin.last (n + 1)) :=
            continuous_const.sub ((continuous_apply (Fin.last (n + 1))).comp
              (continuous_subtype_val.comp continuous_subtype_val))
          refine hnum.div hden fun w => sub_ne_zero.mpr (Ne.symm w.2)
        rw [continuousOn_iff_continuous_domRestrict]
        have hcomp : Continuous fun w : {w : Delta (n + 1) | w.val (Fin.last (n + 1)) ≠ 1} =>
            K (toUnit w.1, proj' w) :=
          K.continuous.comp ((htoUnit_cont.comp continuous_subtype_val).prodMk hproj'_cont)
        refine hcomp.congr fun w => ?_
        simp only [Set.domRestrict_apply, Ufun, dif_neg w.2, proj']
      exact hcont_on.continuousAt (hopen.mem_nhds hw₀)
  let U : Family (n + 1) := ⟨Ufun, hU_cont⟩
  have hU_cone : ∀ (τ : I) (s : Delta n),
      U (OMA.P_mo_106971_R1_H1_R1_H3_R1_H2.conePoint τ s) = K (τ, s) := by
    intro τ s
    change Ufun (OMA.P_mo_106971_R1_H1_R1_H3_R1_H2.conePoint τ s) = K (τ, s)
    by_cases h1 : (OMA.P_mo_106971_R1_H1_R1_H3_R1_H2.conePoint τ s).val (Fin.last (n + 1)) = 1
    · simp only [Ufun, dif_pos h1]
      have hτ1 : τ = 1 :=
        Subtype.ext (by simpa [OMA.P_mo_106971_R1_H1_R1_H3_R1_H2.conePoint] using h1)
      rw [hτ1, hK1 s]
    · simp only [Ufun, dif_neg h1]
      congr 1
      apply Prod.ext
      · apply Subtype.ext
        simp [toUnit, OMA.P_mo_106971_R1_H1_R1_H3_R1_H2.conePoint]
      · apply Subtype.ext
        funext i
        have hden : (1 : ℝ) - (τ : ℝ) ≠ 0 := by
          intro h0
          apply h1
          simp only [OMA.P_mo_106971_R1_H1_R1_H3_R1_H2.conePoint, Fin.snoc_last]
          linarith
        simp [proj, OMA.P_mo_106971_R1_H1_R1_H3_R1_H2.conePoint, mul_div_cancel_left₀ _ hden]
  let G : C(I × (I^Fin n), T) :=
    ⟨fun p => Quot.mk r ⟨n + 1, U, OMA.P_mo_106971_R1_H1_R1_H3_R1_H2.conePoint p.1 (ψ p.2)⟩,
      continuous_quot_mk.comp (continuous_sigmaMk.comp
        ((continuous_sigmaMk (i := U)).comp
          (OMA.P_mo_106971_R1_H1_R1_H3_R1_H2.continuous_conePoint.comp
            (continuous_fst.prodMk (ψ.continuous.comp continuous_snd)))))⟩
  have hG0 : ∀ t : I^Fin n,
      G (0, t) = Quot.mk r ⟨n, u, ψ t⟩ := by
    intro t
    change Quot.mk r ⟨n + 1, U, OMA.P_mo_106971_R1_H1_R1_H3_R1_H2.conePoint 0 (ψ t)⟩ =
      Quot.mk r ⟨n, u, ψ t⟩
    rw [OMA.P_mo_106971_R1_H1_R1_H3_R1_H2.conePoint_zero]
    have hpull : (⟨fun s => U (stdSimplex.map Fin.castSuccOrderEmb.toOrderHom s),
        U.continuous.comp (stdSimplex.continuous_map Fin.castSuccOrderEmb.toOrderHom)⟩ : Family n) = u := by
      refine ContinuousMap.ext fun s => ?_
      change U (stdSimplex.map Fin.castSuccOrderEmb.toOrderHom s) = u s
      rw [← OMA.P_mo_106971_R1_H1_R1_H3_R1_H2.conePoint_zero, hU_cone 0 s, hK0 s]
    symm
    refine Quot.sound ?_
    refine ⟨n, n + 1, Fin.castSuccOrderEmb.toOrderHom, U, ψ t, ?_, rfl⟩
    rw [hpull]
  have hG1 : ∀ t : I^Fin n, G (1, t) = y0 := by
    intro t
    change Quot.mk r ⟨n + 1, U, OMA.P_mo_106971_R1_H1_R1_H3_R1_H2.conePoint 1 (ψ t)⟩ = y0
    rw [OMA.P_mo_106971_R1_H1_R1_H3_R1_H2.conePoint_one]
    let fLast : Fin 1 →o Fin (n + 2) := OrderHom.const (Fin 1) (Fin.last (n + 1))
    have hpull : (⟨fun s => U (stdSimplex.map fLast s),
        U.continuous.comp (stdSimplex.continuous_map fLast)⟩ : Family 0) =
        ContinuousMap.const _ (Homeomorph.refl E) := by
      refine ContinuousMap.ext fun s => ?_
      have hs : s = e0 := by
        apply Subtype.ext; funext j; fin_cases j; simpa [e0] using s.property.2
      subst hs
      change Ufun (stdSimplex.map fLast e0) = Homeomorph.refl E
      have hlast : (stdSimplex.map fLast e0).val (Fin.last (n + 1)) = 1 := by
        rw [OMA.P_mo_106971_R1_H1_R1_H3_R1_H2.stdSimplex_map_apply_eq]
        simp [fLast, e0]
      simp [Ufun, hlast]
    symm
    refine Quot.sound ?_
    refine ⟨0, n + 1, fLast, U, e0, ?_, rfl⟩
    rw [hpull]
  have hGbd : ∀ (τ : I) (t : I^Fin n), t ∈ Cube.boundary (Fin n) → G (τ, t) = y0 := by
    intro τ t ht
    obtain ⟨j, hj⟩ := (hbd t).mp ht
    obtain ⟨s', hs'⟩ := OMA.P_mo_106971_R1_H1_R1_H3_R1_H2.conePoint_mem_face τ (ψ t) j hj
    let fFace : Fin (n + 1) →o Fin (n + 2) := (Fin.succAboveOrderEmb j.castSucc).toOrderHom
    have hpull : (⟨fun s => U (stdSimplex.map fFace s),
        U.continuous.comp (stdSimplex.continuous_map fFace)⟩ : Family n) =
        ContinuousMap.const _ (Homeomorph.refl E) := by
      refine ContinuousMap.ext fun s => ?_
      change Ufun (stdSimplex.map fFace s) = Homeomorph.refl E
      by_cases h1 : (stdSimplex.map fFace s).val (Fin.last (n + 1)) = 1
      · simp [Ufun, h1]
      · simp only [Ufun, dif_neg h1]
        apply hKbd
        refine ⟨j, ?_⟩
        change (stdSimplex.map fFace s).val j.castSucc /
            (1 - (stdSimplex.map fFace s).val (Fin.last (n + 1))) = 0
        have hzero : (stdSimplex.map fFace s).val j.castSucc = 0 :=
          OMA.P_mo_106971_R1_H1_R1_H3_R1_H2.stdSimplex_map_apply_zero fFace s j.castSucc
            (fun i => Fin.succAbove_ne j.castSucc i)
        rw [hzero, zero_div]
    have hstep1 : G (τ, t) = Quot.mk r ⟨n, ContinuousMap.const _ (Homeomorph.refl E), s'⟩ := by
      change Quot.mk r ⟨n + 1, U, OMA.P_mo_106971_R1_H1_R1_H3_R1_H2.conePoint τ (ψ t)⟩ = _
      rw [hs']
      symm
      refine Quot.sound ?_
      refine ⟨n, n + 1, fFace, U, s', ?_, rfl⟩
      rw [hpull]
    have hstep2 : Quot.mk r ⟨n, ContinuousMap.const _ (Homeomorph.refl E), s'⟩ = y0 := by
      let fCol : Fin (n + 1) →o Fin 1 := OrderHom.const (Fin (n + 1)) (0 : Fin 1)
      have he0 : stdSimplex.map fCol s' = e0 :=
        OMA.P_mo_106971_R1_H1_R1_H3_R1_H2.stdSimplex_map_const_zero s'
      rw [show y0 = Quot.mk r ⟨0, ContinuousMap.const _ (Homeomorph.refl E), stdSimplex.map fCol s'⟩
        by rw [he0]]
      refine Quot.sound ?_
      refine ⟨n, 0, fCol, ContinuousMap.const _ (Homeomorph.refl E), s', rfl, rfl⟩
    exact hstep1.trans hstep2
  refine ⟨{
    toHomotopy := ⟨G, hG0, hG1⟩
    prop' := fun τ t ht => (hGbd τ t ht).trans ((hGbd 0 t ht).symm.trans (hG0 t))
  }⟩
