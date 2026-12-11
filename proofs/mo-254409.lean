import OMAStatements.S_mo_254409

open Set MeasureTheory Topology
open scoped ENNReal unitInterval

namespace OMA.S_mo_254409_proof

open OMA.S_mo_254409

private lemma norm_phase (a : I) : ‖phase a‖ = 1 := by
  have ha0 : (0 : ℝ) ≤ a := a.2.1
  have ha1 : (a : ℝ) ≤ 1 := a.2.2
  have h : 0 ≤ 1 - (a : ℝ) ^ 2 := by nlinarith
  have hsq : Complex.normSq (phase a) = 1 := by
    simp only [phase, Complex.normSq_apply, Real.mul_self_sqrt h]
    ring
  rw [Complex.norm_def, hsq, Real.sqrt_one]

private lemma continuous_phase : Continuous phase := by
  change Continuous (fun a : I =>
    Complex.equivRealProdCLM.symm (Real.sqrt (1 - (a : ℝ) ^ 2), (a : ℝ)))
  apply Complex.equivRealProdCLM.symm.continuous.comp
  fun_prop

private lemma isometry_rotate {k : ℕ} [NeZero k] (u : Fin k → I) :
    Isometry (rotateFiber u) := by
  apply Isometry.of_dist_eq
  intro z w
  simp only [rotateFiber, Prod.dist_eq, dist_self]
  rw [max_eq_left dist_nonneg, Complex.dist_eq, Complex.dist_eq, ← mul_sub,
    Complex.norm_mul, norm_phase, one_mul]

private lemma exists_cube_map {B : Set ℂ} (hB : IsCompact B) (hBc : ¬ B.Countable)
    (k : ℕ) : ∃ u : C(ℂ, Fin k → I), ∀ y, ∃ b ∈ B, u b = y := by
  obtain ⟨g, hgB, hgc, hgi⟩ := hB.isClosed.exists_nat_bool_injection_of_not_countable hBc
  obtain ⟨h, hhc, hhs⟩ := exists_nat_bool_continuous_surjective_of_compact (Fin k → I)
  obtain ⟨u, hu⟩ := ContinuousMap.exists_extension (hgc.isClosedEmbedding hgi) ⟨h, hhc⟩
  refine ⟨u, fun y => ?_⟩
  obtain ⟨t, rfl⟩ := hhs y
  exact ⟨g t, hgB (mem_range_self t), congrArg (fun f => f t) hu⟩

private lemma exists_homeo {k : ℕ} [NeZero k] {B F : Set ℂ}
    (hB : IsCompact B) (hF : IsCompact F) (u : C(ℂ, Fin k → I)) :
    ∃ e : (B × F) ≃ₜ total B F u, ∀ p, (e p).val = placement u p := by
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF
  let f : B × F → total B F u := fun p => ⟨placement u p, mem_range_self p⟩
  have hf : Continuous f := by
    have hb : Continuous (fun p : B × F => (p.1 : ℂ)) :=
      continuous_subtype_val.comp continuous_fst
    have hz : Continuous (fun p : B × F => (p.2 : ℂ)) :=
      continuous_subtype_val.comp continuous_snd
    have hphase (i : Fin k) : Continuous (fun p : B × F => phase (u p.1 i)) :=
      continuous_phase.comp ((continuous_apply i).comp (u.continuous.comp hb))
    exact (hb.prodMk (((hphase 0).mul hz).prodMk (continuous_pi hphase))).subtype_mk _
  have hfi : Function.Injective f := by
    intro p q hpq
    have hv : placement u p = placement u q := congrArg Subtype.val hpq
    have hb : p.1 = q.1 := Subtype.ext (congrArg Prod.fst hv)
    have hz : rotateFiber (u p.1) p.2 = rotateFiber (u p.1) q.2 := by
      simpa only [placement, ← hb] using congrArg Prod.snd hv
    exact Prod.ext hb (Subtype.ext ((isometry_rotate (u p.1)).injective hz))
  have hfs : Function.Surjective f := by
    rintro ⟨y, p, rfl⟩
    exact ⟨p, rfl⟩
  let e := Equiv.ofBijective f ⟨hfi, hfs⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hf, fun p => rfl⟩

private lemma le_dimH_total {k : ℕ} [NeZero k] {B F : Set ℂ}
    (hF : F.Nonempty) (u : C(ℂ, Fin k → I))
    (hu : ∀ y, ∃ b ∈ B, u b = y) : (k : ℝ≥0∞) ≤ dimH (total B F u) := by
  let proj : ℂ × (ℂ × (Fin k → ℂ)) → (Fin k → ℝ) :=
    fun x i => (x.2.2 i).im
  have hproj : LipschitzWith 1 proj := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro i
    have h : dist (proj x i) (proj y i) ≤ dist (x.2.2 i) (y.2.2 i) := by
      simpa only [proj, Real.dist_eq, Complex.dist_eq, Complex.sub_im] using
        Complex.abs_im_le_norm (x.2.2 i - y.2.2 i)
    exact h.trans ((dist_le_pi_dist x.2.2 y.2.2 i).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  let Q : Set (Fin k → ℝ) := Set.pi univ (fun _ => Icc 0 1)
  have hQ : Q ⊆ proj '' total B F u := by
    intro y hy
    obtain ⟨z, hz⟩ := hF
    let yI : Fin k → I := fun i => ⟨y i, hy i (mem_univ i)⟩
    obtain ⟨b, hb, hbu⟩ := hu yI
    refine ⟨placement u (⟨b, hb⟩, ⟨z, hz⟩), mem_range_self _, ?_⟩
    funext i
    change ((phase (u b i)).im) = y i
    rw [hbu]
    rfl
  have hQn : Q ∈ 𝓝 (fun _ : Fin k => (1 / 2 : ℝ)) := by
    have hopen : IsOpen (Set.pi (univ : Set (Fin k)) (fun _ => Ioo (0 : ℝ) 1)) :=
      isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
    refine Filter.mem_of_superset (hopen.mem_nhds (fun i _ => ⟨by norm_num, by norm_num⟩)) ?_
    intro y hy i hi
    exact Ioo_subset_Icc_self (hy i hi)
  have hd : dimH Q = k := by
    rw [Real.dimH_of_mem_nhds hQn, Module.finrank_pi, Fintype.card_fin]
  calc
    (k : ℝ≥0∞) = dimH Q := hd.symm
    _ ≤ dimH (proj '' total B F u) := dimH_mono hQ
    _ ≤ dimH (total B F u) := hproj.dimH_image_le _

private lemma dimH_complex_le (S : Set ℂ) : dimH S ≤ 2 := by
  calc
    dimH S ≤ dimH (univ : Set ℂ) := dimH_mono (subset_univ _)
    _ = 2 := by
      rw [Real.dimH_of_mem_nhds (Filter.univ_mem : (univ : Set ℂ) ∈ 𝓝 (0 : ℂ)),
        Complex.finrank_real_complex]
      norm_num

private lemma dimH_complex_prod_le (S : Set (ℂ × ℂ)) : dimH S ≤ 4 := by
  calc
    dimH S ≤ dimH (univ : Set (ℂ × ℂ)) := dimH_mono (subset_univ _)
    _ = 4 := by
      rw [Real.dimH_of_mem_nhds
        (Filter.univ_mem : (univ : Set (ℂ × ℂ)) ∈ 𝓝 ((0, 0) : ℂ × ℂ)),
        Module.finrank_prod, Complex.finrank_real_complex]
      norm_num

end OMA.S_mo_254409_proof

open OMA.S_mo_254409 OMA.S_mo_254409_proof

theorem OMA.solution : type_of% @OMA.S_mo_254409.main := by
  intro B F hB hBc hF hFn n
  obtain ⟨u, hu⟩ := exists_cube_map hB hBc (n + 5)
  have hd : (n + 5 : ℝ≥0∞) ≤ dimH (total B F u) := by
    simpa using le_dimH_total hFn u hu
  have hn : (4 : ℝ≥0∞) < (n + 5 : ℝ≥0∞) := by
    have h : ((4 : ℕ) : ℝ≥0∞) < ((n + 5 : ℕ) : ℝ≥0∞) :=
      Nat.cast_lt.mpr (by omega)
    simpa using h
  have h4 : (4 : ℝ≥0∞) < dimH (total B F u) := hn.trans_le hd
  refine ⟨u, fun x => isometry_rotate (u x), exists_homeo hB hF u, hd, ?_, ?_⟩
  · have hs : dimH B + dimH F ≤ 4 := by
      calc
        dimH B + dimH F ≤ 2 + 2 := add_le_add (dimH_complex_le B) (dimH_complex_le F)
        _ = 4 := by norm_num
    exact hs.trans_lt h4
  · exact (dimH_complex_prod_le (B ×ˢ F)).trans_lt h4
