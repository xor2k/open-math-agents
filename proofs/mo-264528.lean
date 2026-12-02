import OMAStatements.S_mo_264528
import Mathlib

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace
open OMA.S_mo_264528

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma chamber_antitone {s t : Finset E} (h : s ⊆ t) :
    chamber t ⊆ chamber s :=
  fun _ hx a ha => hx a (h ha)

private lemma exists_exposed_subset (s : Finset E) (hs : (chamber s).Nonempty) :
    ∃ r ⊆ s, chamber r = chamber s ∧ exposed r := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases h : ∃ a ∈ s, chamber (s.erase a) = chamber s
  · obtain ⟨a, ha, heq⟩ := h
    obtain ⟨r, hr, hch, hex⟩ := ih _ (Finset.erase_ssubset ha) (heq ▸ hs)
    exact ⟨r, hr.trans (Finset.erase_subset _ _), hch.trans heq, hex⟩
  · refine ⟨s, Finset.Subset.rfl, rfl, ?_⟩
    intro a ha
    have hn : ¬ chamber (s.erase a) ⊆ chamber s := by
      intro hsub
      exact h ⟨a, ha, Subset.antisymm hsub (chamber_antitone (Finset.erase_subset _ _))⟩
    obtain ⟨y, hy, hys⟩ := Set.not_subset.mp hn
    obtain ⟨p, hp⟩ := hs
    have hya : ⟪a, y⟫ ≤ 0 := by
      apply le_of_not_gt
      intro hay
      apply hys
      intro b hb
      by_cases hba : b = a
      · simpa [hba] using hay
      · exact hy b (Finset.mem_erase.mpr ⟨hba, hb⟩)
    -- The two coefficients make the inner product with a vanish.
    refine ⟨(-⟪a, y⟫) • p + ⟪a, p⟫ • y, ?_, ?_⟩
    · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      ring
    · intro b hb hba
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (neg_nonneg.mpr hya) (hp b hb).le)
        (mul_pos (hp a ha) (hy b (Finset.mem_erase.mpr ⟨hba, hb⟩)))

private lemma isOpen_chamber (s : Finset E) : IsOpen (chamber s) := by
  have heq : chamber s = ⋂ a ∈ s, {x : E | 0 < ⟪a, x⟫} := by
    ext x
    simp [chamber]
  rw [heq]
  exact isOpen_biInter_finset fun a _ => isOpen_lt continuous_const (by fun_prop)

private lemma exists_pos_perturbation {s : Finset E} {x : E} (hx : x ∈ chamber s) (v : E) :
    ∃ c : ℝ, 0 < c ∧ x + c • v ∈ chamber s := by
  have hc : Continuous (fun c : ℝ => x + c • v) := by fun_prop
  have h0 : x + (0 : ℝ) • v ∈ chamber s := by simpa using hx
  have hmem : ∀ᶠ c in 𝓝 (0 : ℝ), x + c • v ∈ chamber s :=
    hc.continuousAt.eventually_mem ((isOpen_chamber s).mem_nhds h0)
  have hpos : ∀ᶠ c in 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ), 0 < c := self_mem_nhdsWithin
  have : NeBot (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact (hpos.and (hmem.filter_mono nhdsWithin_le_nhds)).exists

private lemma normals_subset {s t : Finset E}
    (hs : ∀ a ∈ s, ‖a‖ = 1) (ht : ∀ b ∈ t, ‖b‖ = 1)
    (hex : exposed s) (hch : chamber s = chamber t) : s ⊆ t := by
  classical
  intro a ha
  obtain ⟨x, hax, hx⟩ := hex a ha
  have hxt : x ∉ chamber t := by
    rw [← hch]
    exact fun h => (h a ha).ne' hax
  obtain ⟨b, hb, hbx⟩ : ∃ b ∈ t, ⟪b, x⟫ ≤ 0 := by
    by_contra! h
    exact hxt h
  by_cases hab : a = b
  · exact hab ▸ hb
  have hab' : ⟪a, b⟫ < 1 := (inner_lt_one_iff_real_of_norm_eq_one (hs a ha) (ht b hb)).2 hab
  -- The direction a - b increases the inner product with a and decreases it with b.
  have hapos : 0 < ⟪a, a - b⟫ := by
    rw [inner_sub_right, inner_self_eq_one_of_norm_eq_one (hs a ha)]
    linarith
  have hbneg : ⟪b, a - b⟫ < 0 := by
    rw [inner_sub_right, inner_self_eq_one_of_norm_eq_one (ht b hb), real_inner_comm a b]
    linarith
  have hx' : x ∈ chamber (s.erase a) := fun c hc =>
    hx c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc)
  obtain ⟨ε, hε, hy⟩ := exists_pos_perturbation hx' (a - b)
  have hys : x + ε • (a - b) ∈ chamber s := by
    intro c hc
    by_cases hca : c = a
    · subst c
      rw [inner_add_right, hax, zero_add, real_inner_smul_right]
      exact mul_pos hε hapos
    · exact hy c (Finset.mem_erase.mpr ⟨hca, hc⟩)
  have hyt := (hch ▸ hys) b hb
  rw [inner_add_right, real_inner_smul_right] at hyt
  linarith [mul_neg_of_pos_of_neg hε hbneg]

private lemma normals_unique {s t : Finset E}
    (hs : ∀ a ∈ s, ‖a‖ = 1) (ht : ∀ b ∈ t, ‖b‖ = 1)
    (hes : exposed s) (het : exposed t) (hch : chamber s = chamber t) : s = t :=
  Finset.Subset.antisymm (normals_subset hs ht hes hch) (normals_subset ht hs het hch.symm)

private lemma chamber_smul_iff {s : Finset E} {x : E} {c : ℝ} (hc : 0 < c) :
    c • x ∈ chamber s ↔ x ∈ chamber s := by
  simp only [chamber, mem_ofPred_eq, real_inner_smul_right, mul_pos_iff_of_pos_left hc]

private lemma chambers_eq_of_translate {s t : Finset E} {d : E}
    (h : ∀ x : E, x + d ∈ chamber t ↔ x ∈ chamber s) : chamber s = chamber t := by
  have hsub (x : E) : x - d ∈ chamber s ↔ x ∈ chamber t := by
    simpa only [sub_add_cancel] using (h (x - d)).symm
  ext x
  calc
    x ∈ chamber s ↔ x + d ∈ chamber t := (h x).symm
    _ ↔ (1 / 2 : ℝ) • (x + d) ∈ chamber t := (chamber_smul_iff (by norm_num)).symm
    _ ↔ (1 / 2 : ℝ) • (x + d) - d ∈ chamber s := (hsub _).symm
    _ ↔ (2 : ℝ) • ((1 / 2 : ℝ) • (x + d) - d) ∈ chamber s :=
      (chamber_smul_iff (by norm_num)).symm
    _ ↔ x - d ∈ chamber s := by
      have heq : (2 : ℝ) • ((1 / 2 : ℝ) • (x + d) - d) = x - d := by module
      rw [heq]
    _ ↔ x ∈ chamber t := hsub x

private lemma mem_chamber_map {s : Finset E} (L : E ≃ₗᵢ[ℝ] E) (x : E) :
    L x ∈ chamber (s.map L.toEquiv.toEmbedding) ↔ x ∈ chamber s := by
  constructor
  · intro hx a ha
    have h := hx (L a) (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
    simpa only [L.inner_map_map] using h
  · intro hx b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
    change 0 < ⟪L a, L x⟫
    rw [L.inner_map_map]
    exact hx a ha

private lemma exposed_map {s : Finset E} (L : E ≃ₗᵢ[ℝ] E) (hs : exposed s) :
    exposed (s.map L.toEquiv.toEmbedding) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
  obtain ⟨x, hx, hpos⟩ := hs a ha
  refine ⟨L x, ?_, ?_⟩
  · change ⟪L a, L x⟫ = 0
    rwa [L.inner_map_map]
  · intro c hc hca
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp hc
    change 0 < ⟪L a', L x⟫
    rw [L.inner_map_map]
    exact hpos a' ha' (fun h => hca (congrArg L h))

private lemma gramMatch_of_congruent {s t : Finset E}
    (hs : ∀ a ∈ s, ‖a‖ = 1) (ht : ∀ b ∈ t, ‖b‖ = 1)
    (hes : exposed s) (het : exposed t)
    (hc : ∃ (L : E ≃ₗᵢ[ℝ] E) (d : E), (fun x => L x + d) '' chamber s = chamber t) :
    gramMatch s t := by
  obtain ⟨L, d, h⟩ := hc
  have heq : chamber (s.map L.toEquiv.toEmbedding) = chamber t := by
    apply chambers_eq_of_translate (d := d)
    intro y
    rw [← h]
    constructor
    · rintro ⟨x, hx, hxy⟩
      have hxy' : L x = y := add_right_cancel hxy
      rw [← hxy']
      exact (mem_chamber_map L x).2 hx
    · intro hy
      refine ⟨L.symm y, (mem_chamber_map L (L.symm y)).1 ?_, by simp⟩
      simpa only [L.apply_symm_apply] using hy
  have hnorm : ∀ b ∈ s.map L.toEquiv.toEmbedding, ‖b‖ = 1 := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
    change ‖L a‖ = 1
    rw [L.norm_map, hs a ha]
  have hst := normals_unique hnorm ht (exposed_map L hes) het heq
  subst t
  exact ⟨Finset.equivMap _ _, fun i j => (L.inner_map_map (i : E) (j : E)).symm⟩

private lemma exists_isometry_of_inner_eq [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (v w : ι → E) (h : ∀ i j, ⟪v i, v j⟫ = ⟪w i, w j⟫) :
    ∃ L : E ≃ₗᵢ[ℝ] E, ∀ i, L (v i) = w i := by
  classical
  let A := Fintype.linearCombination ℝ v
  let B := Fintype.linearCombination ℝ w
  have hnorm (c : ι → ℝ) : ‖A c‖ = ‖B c‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [A, B, Fintype.linearCombination_apply, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, h]
  have hker : LinearMap.ker A ≤ LinearMap.ker B := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    exact norm_eq_zero.mp (by simpa only [hc, norm_zero] using (hnorm c).symm)
  -- The second linear combination descends to the range of the first.
  let M := ((LinearMap.ker A).liftQ B hker).comp A.quotKerEquivRange.symm.toLinearMap
  have hM (c : ι → ℝ) : M ⟨A c, LinearMap.mem_range_self A c⟩ = B c := by
    simp [M, A.quotKerEquivRange_symm_apply_image, Submodule.liftQ_apply]
  let I : LinearMap.range A →ₗᵢ[ℝ] E :=
    { toLinearMap := M
      norm_map' := by
        rintro ⟨x, ⟨c, rfl⟩⟩
        change ‖M ⟨A c, _⟩‖ = ‖A c‖
        rw [hM, hnorm] }
  let L := LinearIsometryEquiv.ofSurjective I.extend
    (LinearMap.surjective_of_injective I.extend.injective)
  refine ⟨L, fun i => ?_⟩
  let c : ι → ℝ := Pi.single i 1
  have hv : A c = v i := by simp [A, c, Fintype.linearCombination_apply_single]
  have hw : B c = w i := by simp [B, c, Fintype.linearCombination_apply_single]
  rw [← hv, ← hw]
  change I.extend (A c) = B c
  exact (I.extend_apply ⟨A c, LinearMap.mem_range_self A c⟩).trans (hM c)

private lemma congruent_of_gramMatch [FiniteDimensional ℝ E] {s t : Finset E}
    (hg : gramMatch s t) :
    ∃ (L : E ≃ₗᵢ[ℝ] E) (d : E), (fun x => L x + d) '' chamber s = chamber t := by
  obtain ⟨e, he⟩ := hg
  obtain ⟨L, hL⟩ := exists_isometry_of_inner_eq
    (fun i : s => (i : E)) (fun i : s => (e i : E)) he
  have hmem (x : E) : L x ∈ chamber t ↔ x ∈ chamber s := by
    constructor
    · intro h a ha
      have hb := h (e ⟨a, ha⟩ : E) (e ⟨a, ha⟩).property
      rw [← hL ⟨a, ha⟩, L.inner_map_map] at hb
      exact hb
    · intro h b hb
      obtain ⟨i, hi⟩ := e.surjective ⟨b, hb⟩
      change 0 < ⟪(⟨b, hb⟩ : t).val, L x⟫
      rw [← hi, ← hL i, L.inner_map_map]
      exact h i i.property
  refine ⟨L, 0, ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := L.surjective y
  simp only [add_zero, Set.mem_image, L.injective.eq_iff, exists_eq_right, hmem]

private lemma exposed_of_common_value {s : Finset E} {p : E}
    (hs : ∀ a ∈ s, ‖a‖ = 1) (hp : ∀ a ∈ s, ⟪a, p⟫ = 1) : exposed s := by
  intro a ha
  refine ⟨p - a, ?_, ?_⟩
  · simp [inner_sub_right, hp a ha, hs a ha]
  · intro b hb hba
    rw [inner_sub_right, hp b hb, sub_pos]
    exact (inner_lt_one_iff_real_of_norm_eq_one (hs b hb) (hs a ha)).2 hba

theorem OMA.solution : type_of% @OMA.S_mo_264528.main := by
  intro E _ _ _
  refine ⟨exists_exposed_subset, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ => normals_unique
  · exact fun _ _ hs ht hes het =>
      ⟨gramMatch_of_congruent hs ht hes het, congruent_of_gramMatch⟩
  · exact fun _ _ => exposed_of_common_value
  · decide
  · decide
  · decide

end
