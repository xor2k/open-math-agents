import OMAStatements.S_mo_268772

/-!
Counterexample to commutation of the based loop space functor with sequential colimits
along closed-ray inclusions: an infinite star of rays glued at the origin has the final
topology from its finite sub-stars, each finite stage is Hausdorff, every loop lands in
some stage, yet the complement of a two-parameter family of loops escaping across rays
is open in every stage loop space while failing to be open in the full loop space.
-/

namespace OMA.S_mo_268772_proof

open OMA.S_mo_268772

abbrev Star : Type := Option (ℕ × {r : ℝ // 0 < r})

noncomputable def rayMap (n : ℕ) (r : ℝ) : Star :=
  if h : 0 < r then some (n, ⟨r, h⟩) else none

noncomputable instance instTopologicalSpaceStar : TopologicalSpace Star :=
  ⨆ n : ℕ, TopologicalSpace.coinduced (rayMap n) inferInstance

lemma isOpen_star_iff {U : Set Star} :
    IsOpen U ↔ ∀ n : ℕ, IsOpen (rayMap n ⁻¹' U) := by
  change @IsOpen Star (⨆ n : ℕ, TopologicalSpace.coinduced (rayMap n) inferInstance) U ↔ _
  rw [isOpen_iSup_iff]
  rfl

lemma continuous_rayMap (n : ℕ) : Continuous (rayMap n) := by
  rw [continuous_iff_isClosed]
  intro s hs
  rw [← isOpen_compl_iff] at hs ⊢
  exact (isOpen_star_iff.mp hs) n

lemma isOpen_U_center {δ : ℝ} (hδ : 0 < δ) :
    IsOpen ({z : Star | match z with | none => True | some (_, r) => r.1 < δ}) := by
  rw [isOpen_star_iff]
  intro n
  have heq : rayMap n ⁻¹' {z : Star | match z with | none => True | some (_, r) => r.1 < δ} =
      Set.Iio δ := by
    ext r
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Iio, rayMap]
    split_ifs with hr
    · rfl
    · exact ⟨fun _ => by linarith, fun _ => trivial⟩
  rw [heq]
  exact isOpen_Iio

lemma isOpen_U_ray_gt (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    IsOpen ({z : Star | match z with | none => False | some (m, r) => m = n ∧ a < r.1}) := by
  rw [isOpen_star_iff]
  intro m
  by_cases hmn : m = n
  · subst hmn
    have heq : rayMap m ⁻¹' {z : Star | match z with | none => False | some (k, r) => k = m ∧ a < r.1} =
        Set.Ioi a := by
      ext r
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi, rayMap]
      split_ifs with hr
      · exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
      · exact ⟨fun h => False.elim h, fun h => False.elim (hr (ha.trans_lt h))⟩
    rw [heq]
    exact isOpen_Ioi
  · have heq : rayMap m ⁻¹' {z : Star | match z with | none => False | some (k, r) => k = n ∧ a < r.1} =
        ∅ := by
      ext r
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, rayMap]
      split_ifs with hr
      · exact fun h => hmn h.1
      · exact id
    rw [heq]
    exact isOpen_empty

lemma isOpen_U_ray_band (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) :
    IsOpen ({z : Star | match z with | none => False | some (m, r) => m = n ∧ a < r.1 ∧ r.1 < b}) := by
  rw [isOpen_star_iff]
  intro m
  by_cases hmn : m = n
  · subst hmn
    have heq : rayMap m ⁻¹'
        {z : Star | match z with | none => False | some (k, r) => k = m ∧ a < r.1 ∧ r.1 < b} =
        Set.Ioo a b := by
      ext r
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioo, rayMap]
      split_ifs with hr
      · exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
      · exact ⟨fun h => False.elim h, fun h => False.elim (hr (ha.trans_lt h.1))⟩
    rw [heq]
    exact isOpen_Ioo
  · have heq : rayMap m ⁻¹'
        {z : Star | match z with | none => False | some (k, r) => k = n ∧ a < r.1 ∧ r.1 < b} = ∅ := by
      ext r
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, rayMap]
      split_ifs with hr
      · exact fun h => hmn h.1
      · exact id
    rw [heq]
    exact isOpen_empty

lemma isOpen_Vk (k : ℕ) :
    IsOpen ({z : Star | match z with | some (0, r) => r.1 < (2 * ((k : ℝ) + 1))⁻¹ | _ => True}) := by
  rw [isOpen_star_iff]
  intro m
  by_cases hm0 : m = 0
  · subst hm0
    have heq : rayMap 0 ⁻¹'
        {z : Star | match z with | some (0, r) => r.1 < (2 * ((k : ℝ) + 1))⁻¹ | _ => True} =
        Set.Iio ((2 * ((k : ℝ) + 1))⁻¹) := by
      ext r
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Iio, rayMap]
      split_ifs with hr
      · rfl
      · exact ⟨fun _ => by linarith [show (0 : ℝ) < (2 * ((k : ℝ) + 1))⁻¹ by positivity], fun _ => trivial⟩
    rw [heq]
    exact isOpen_Iio
  · have heq : rayMap m ⁻¹'
        {z : Star | match z with | some (0, r) => r.1 < (2 * ((k : ℝ) + 1))⁻¹ | _ => True} =
        Set.univ := by
      ext r
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true, rayMap]
      split_ifs with hr
      · cases m with
        | zero => exact False.elim (hm0 rfl)
        | succ _ => trivial
      · trivial
    rw [heq]
    exact isOpen_univ

instance instT2SpaceStar : T2Space Star where
  t2 x y hxy := by
    rcases x with _ | ⟨n, r⟩ <;> rcases y with _ | ⟨m, s⟩
    · exact False.elim (hxy rfl)
    · refine ⟨_, _, isOpen_U_center (δ := s.1 / 2) (by linarith [s.2]),
        isOpen_U_ray_gt m (a := s.1 / 2) (by linarith [s.2]),
        trivial, ⟨rfl, by linarith [s.2]⟩, ?_⟩
      rw [Set.disjoint_left]
      rintro (_ | ⟨k, t⟩) h1 h2
      · exact h2
      · change t.1 < s.1 / 2 at h1
        change _ = m ∧ s.1 / 2 < t.1 at h2
        linarith
    · refine ⟨_, _, isOpen_U_ray_gt n (a := r.1 / 2) (by linarith [r.2]),
        isOpen_U_center (δ := r.1 / 2) (by linarith [r.2]),
        ⟨rfl, by linarith [r.2]⟩, trivial, ?_⟩
      rw [Set.disjoint_left]
      rintro (_ | ⟨k, t⟩) h1 h2
      · exact h1
      · change _ = n ∧ r.1 / 2 < t.1 at h1
        change t.1 < r.1 / 2 at h2
        linarith
    · by_cases hnm : n = m
      · subst hnm
        have hrs : r.1 ≠ s.1 := fun h => hxy (by congr 2; exact Subtype.ext h)
        let δ : ℝ := |r.1 - s.1| / 2
        have hδ : 0 < δ := by positivity
        refine ⟨_, _, isOpen_U_ray_band n (a := max 0 (r.1 - δ)) (b := r.1 + δ) (le_max_left _ _),
          isOpen_U_ray_band n (a := max 0 (s.1 - δ)) (b := s.1 + δ) (le_max_left _ _),
          ⟨rfl, max_lt r.2 (by linarith), by linarith⟩,
          ⟨rfl, max_lt s.2 (by linarith), by linarith⟩, ?_⟩
        rw [Set.disjoint_left]
        rintro (_ | ⟨k, t⟩) h1 h2
        · exact h1
        · change _ = n ∧ max 0 (r.1 - δ) < t.1 ∧ t.1 < r.1 + δ at h1
          change _ = n ∧ max 0 (s.1 - δ) < t.1 ∧ t.1 < s.1 + δ at h2
          rcases lt_or_gt_of_ne hrs with hlt | hgt
          · have h1b : t.1 < r.1 + δ := h1.2.2
            have h2a : s.1 - δ < t.1 := (le_max_right _ _).trans_lt h2.2.1
            have : δ = (s.1 - r.1) / 2 := by
              rw [show δ = |r.1 - s.1| / 2 from rfl, abs_sub_comm, abs_of_pos (by linarith)]
            linarith
          · have h2b : t.1 < s.1 + δ := h2.2.2
            have h1a : r.1 - δ < t.1 := (le_max_right _ _).trans_lt h1.2.1
            have : δ = (r.1 - s.1) / 2 := by
              rw [show δ = |r.1 - s.1| / 2 from rfl, abs_of_pos (by linarith)]
            linarith
      · refine ⟨_, _, isOpen_U_ray_gt n le_rfl, isOpen_U_ray_gt m le_rfl,
          ⟨rfl, r.2⟩, ⟨rfl, s.2⟩, ?_⟩
        rw [Set.disjoint_left]
        rintro (_ | ⟨k, t⟩) h1 h2
        · exact h1
        · change k = n ∧ _ at h1
          change k = m ∧ _ at h2
          exact hnm (h1.1.symm.trans h2.1)

def A (k : ℕ) : Set Star :=
  {z | match z with | none => True | some (n, _) => n ≤ k}

lemma A_mono : Monotone A := by
  intro a b hab z hz
  rcases z with _ | ⟨n, r⟩
  · trivial
  · exact le_trans hz hab

lemma A_iUnion : (⋃ k : ℕ, A k) = Set.univ := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  rcases z with _ | ⟨n, r⟩
  · exact ⟨0, trivial⟩
  · exact ⟨n, (le_rfl : n ≤ n)⟩

lemma isOpen_iff_stages (U : Set Star) :
    IsOpen U ↔ ∀ k : ℕ, IsOpen ((fun y : A k => (y : Star)) ⁻¹' U) := by
  constructor
  · intro hU k
    exact hU.preimage continuous_subtype_val
  · intro hU
    rw [isOpen_star_iff]
    intro n
    let g : ℝ → A n := fun r => ⟨rayMap n r, by
      dsimp only [rayMap, A, Set.mem_ofPred_eq]
      split_ifs <;> simp⟩
    have hg : Continuous g := (continuous_rayMap n).subtype_mk _
    exact (hU n).preimage hg

noncomputable def h0 (n m : ℕ) (t : ℝ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ * max 0 (1 - |4 * ((m : ℝ) + 1) * t - 1|)

noncomputable def h1 (m : ℕ) (t : ℝ) : ℝ :=
  ((m : ℝ) + 1)⁻¹ * max 0 (1 - |4 * t - 3|)

noncomputable def pFun (n m : ℕ) (t : ℝ) : Star :=
  if t ≤ 1 / 2 then rayMap 0 (h0 n m t) else rayMap (n + 1) (h1 m t)

lemma continuous_h0 (n m : ℕ) : Continuous (h0 n m) := by
  unfold h0
  fun_prop

lemma continuous_h1 (m : ℕ) : Continuous (h1 m) := by
  unfold h1
  fun_prop

lemma h0_at_half (n m : ℕ) : h0 n m (1 / 2) = 0 := by
  unfold h0
  have hle : (1 : ℝ) ≤ |4 * ((m : ℝ) + 1) * (1 / 2) - 1| := by
    have : 4 * ((m : ℝ) + 1) * (1 / 2) - 1 = 2 * (m : ℝ) + 1 := by ring
    rw [this, abs_of_nonneg (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hle' : 1 - |4 * ((m : ℝ) + 1) * (1 / 2) - 1| ≤ 0 := by linarith
  rw [max_eq_left hle', mul_zero]

lemma h1_at_half (m : ℕ) : h1 m (1 / 2) = 0 := by
  unfold h1
  norm_num

lemma pFun_continuous (n m : ℕ) : Continuous (pFun n m) := by
  unfold pFun
  refine Continuous.if_le ((continuous_rayMap 0).comp (continuous_h0 n m))
    ((continuous_rayMap (n + 1)).comp (continuous_h1 m))
    continuous_id continuous_const ?_
  intro t ht
  rw [ht, h0_at_half, h1_at_half]
  simp [rayMap]

noncomputable def pLoop (n m : ℕ) : Path (none : Star) none where
  toFun t := pFun n m t
  continuous_toFun := (pFun_continuous n m).comp continuous_subtype_val
  source' := by
    change pFun n m 0 = none
    simp [pFun, h0, rayMap]
  target' := by
    change pFun n m 1 = none
    have hnot : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
    have hval : h1 m 1 = 0 := by unfold h1; norm_num
    unfold pFun
    rw [if_neg hnot, hval]
    simp [rayMap]

lemma pLoop_at_peak0 (n m : ℕ) :
    let t0 : unitInterval := ⟨(4 * ((m : ℝ) + 1))⁻¹,
      ⟨by positivity, by
        have h1 : (1 : ℝ) ≤ 4 * ((m : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
        exact inv_le_one_of_one_le₀ h1⟩⟩
    pLoop n m t0 = some (0, ⟨((n : ℝ) + 1)⁻¹, by positivity⟩) := by
  intro t0
  change pFun n m t0.1 = _
  have hle : t0.1 ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ≤ 4 * ((m : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [show t0.1 = (4 * ((m : ℝ) + 1))⁻¹ from rfl, one_div]
    exact inv_anti₀ (by norm_num) h1
  have hval : h0 n m t0.1 = ((n : ℝ) + 1)⁻¹ := by
    unfold h0
    have hm_ne : (4 * ((m : ℝ) + 1) : ℝ) ≠ 0 := by positivity
    have hmul : 4 * ((m : ℝ) + 1) * t0.1 = 1 := by
      change 4 * ((m : ℝ) + 1) * (4 * ((m : ℝ) + 1))⁻¹ = 1
      exact mul_inv_cancel₀ hm_ne
    rw [hmul]
    norm_num
  unfold pFun
  rw [if_pos hle, hval]
  simp [rayMap, show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]

lemma pLoop_at_peak1 (n m : ℕ) :
    let t1 : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    pLoop n m t1 = some (n + 1, ⟨((m : ℝ) + 1)⁻¹, by positivity⟩) := by
  intro t1
  change pFun n m (3 / 4) = _
  have hnot : ¬ ((3 / 4 : ℝ) ≤ 1 / 2) := by norm_num
  have hval : h1 m (3 / 4) = ((m : ℝ) + 1)⁻¹ := by
    unfold h1
    norm_num
  unfold pFun
  rw [if_neg hnot, hval]
  simp [rayMap, show (0 : ℝ) < ((m : ℝ) + 1)⁻¹ by positivity]

lemma h0_le (n m : ℕ) (t : ℝ) : 0 ≤ h0 n m t ∧ h0 n m t ≤ ((n : ℝ) + 1)⁻¹ := by
  unfold h0
  constructor
  · positivity
  · have hmax : max (0 : ℝ) (1 - |4 * ((m : ℝ) + 1) * t - 1|) ≤ 1 := by
      refine max_le (by norm_num) ?_
      linarith [abs_nonneg (4 * ((m : ℝ) + 1) * t - 1)]
    have hpos : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    nlinarith

lemma h1_le (m : ℕ) (t : ℝ) : 0 ≤ h1 m t ∧ h1 m t ≤ ((m : ℝ) + 1)⁻¹ := by
  unfold h1
  constructor
  · positivity
  · have hmax : max (0 : ℝ) (1 - |4 * t - 3|) ≤ 1 := by
      refine max_le (by norm_num) ?_
      linarith [abs_nonneg (4 * t - 3)]
    have hpos : (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ := by positivity
    nlinarith

def F_set : Set (Path (none : Star) none) :=
  Set.range (fun nm : ℕ × ℕ => pLoop nm.1 nm.2)

def W_set : Set (Path (none : Star) none) := F_setᶜ

lemma refl_mem_W : Path.refl (none : Star) ∈ W_set := by
  intro ⟨⟨n, m⟩, hnm⟩
  have hev := congrArg (fun q : Path (none : Star) none => q ⟨3 / 4, by norm_num, by norm_num⟩) hnm
  rw [pLoop_at_peak1] at hev
  simp at hev

lemma not_isOpen_W : ¬ IsOpen W_set := by
  intro hW
  rw [isOpen_induced_iff] at hW
  obtain ⟨V, hV_open, hVW⟩ := hW
  have hrefl_V : (Path.refl (none : Star)).toContinuousMap ∈ V := by
    have hmem : Path.refl (none : Star) ∈ Path.toContinuousMap ⁻¹' V := hVW.symm ▸ refl_mem_W
    exact hmem
  obtain ⟨S, hSf, hS_props, hS_sub⟩ := ContinuousMap.mem_nhds_iff.mp (hV_open.mem_nhds hrefl_V)
  let U : Set Star := ⋂ KU ∈ S, ⋂ (_ : KU.1.Nonempty), KU.2
  have hU_open : IsOpen U := by
    refine hSf.isOpen_biInter ?_
    rintro ⟨K, U'⟩ hKU
    by_cases hKne : K.Nonempty
    · simp only [hKne, Set.iInter_true]
      exact (hS_props K U' hKU).2.1
    · simp only [hKne, Set.iInter_false]
      exact isOpen_univ
  have hU_none : (none : Star) ∈ U := by
    simp only [U, Set.mem_iInter, Prod.forall]
    rintro K U' hKU ⟨t, ht⟩
    have hmaps := (hS_props K U' hKU).2.2
    exact hmaps ht
  have hU_sub : {f : C(unitInterval, Star) | ∀ t, f t ∈ U} ⊆ V := by
    intro f hf
    apply hS_sub
    intro K U' hKU t ht
    have hft := hf t
    simp only [U, Set.mem_iInter, Prod.forall] at hft
    exact hft K U' hKU ⟨t, ht⟩
  have h0_pre : IsOpen (rayMap 0 ⁻¹' U) := (isOpen_star_iff.mp hU_open) 0
  have h0_mem : (0 : ℝ) ∈ rayMap 0 ⁻¹' U := by
    change rayMap 0 0 ∈ U
    simpa [rayMap] using hU_none
  obtain ⟨δ0, hδ0_pos, hδ0_sub⟩ := Metric.isOpen_iff.mp h0_pre 0 h0_mem
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ0_pos
  have hn_inv : ((n : ℝ) + 1)⁻¹ < δ0 := by simpa [one_div] using hn
  have h1_pre : IsOpen (rayMap (n + 1) ⁻¹' U) := (isOpen_star_iff.mp hU_open) (n + 1)
  have h1_mem : (0 : ℝ) ∈ rayMap (n + 1) ⁻¹' U := by
    change rayMap (n + 1) 0 ∈ U
    simpa [rayMap] using hU_none
  obtain ⟨δ1, hδ1_pos, hδ1_sub⟩ := Metric.isOpen_iff.mp h1_pre 0 h1_mem
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ1_pos
  have hm_inv : ((m : ℝ) + 1)⁻¹ < δ1 := by simpa [one_div] using hm
  have hp_U : ∀ t : unitInterval, (pLoop n m).toContinuousMap t ∈ U := by
    intro t
    change pFun n m t.1 ∈ U
    unfold pFun
    split_ifs with ht
    · apply hδ0_sub
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (h0_le n m t.1).1]
      exact (h0_le n m t.1).2.trans_lt hn_inv
    · apply hδ1_sub
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (h1_le m t.1).1]
      exact (h1_le m t.1).2.trans_lt hm_inv
  have hp_V : (pLoop n m).toContinuousMap ∈ V := hU_sub hp_U
  have hp_W : pLoop n m ∈ W_set := by
    rw [← hVW]
    exact hp_V
  exact hp_W ⟨(n, m), rfl⟩

lemma isOpen_stage_W (k : ℕ) :
    IsOpen ((fun q : stageLoops (A k) (none : Star) => (q : Path (none : Star) none)) ⁻¹' W_set) := by
  rw [isOpen_iff_forall_mem_open]
  intro q hq
  let Vk : Set Star :=
    {z | match z with | some (0, r) => r.1 < (2 * ((k : ℝ) + 1))⁻¹ | _ => True}
  have hVk_open : IsOpen Vk := isOpen_Vk k
  have hq0_mem : q.val 0 ∈ Vk := by
    rw [q.val.source]
    trivial
  have hpre_open : IsOpen ((q.val) ⁻¹' Vk) := hVk_open.preimage q.val.continuous
  have h0_mem : (0 : unitInterval) ∈ (q.val) ⁻¹' Vk := hq0_mem
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_mem
  let K : Set unitInterval := {t | (t : ℝ) ≤ δ / 2}
  have hK_closed : IsClosed K :=
    isClosed_le continuous_subtype_val continuous_const
  have hK_compact : IsCompact K := hK_closed.isCompact
  have hN1_open_C : IsOpen {f : C(unitInterval, Star) | Set.MapsTo f K Vk} :=
    ContinuousMap.isOpen_setOfPred_mapsTo hK_compact hVk_open
  let N1 : Set (Path (none : Star) none) := {f | Set.MapsTo f K Vk}
  have hN1_open : IsOpen N1 := hN1_open_C.preimage continuous_induced_dom
  have hq_N1 : q.val ∈ N1 := by
    intro t ht
    apply hδ_sub
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have h0_coe : ((0 : unitInterval) : ℝ) = 0 := rfl
    rw [h0_coe, sub_zero, abs_of_nonneg t.2.1]
    have ht_le : (t : ℝ) ≤ δ / 2 := ht
    linarith
  let M_ceil : ℕ := Nat.ceil (1 / (2 * δ))
  let FinPairs : Finset (ℕ × ℕ) := Finset.range k ×ˢ Finset.range (M_ceil + 1)
  have hne : ∀ nm : ℕ × ℕ, ∃ t : unitInterval, q.val t ≠ pLoop nm.1 nm.2 t := by
    intro nm
    by_contra h_all
    push Not at h_all
    have heq : q.val = pLoop nm.1 nm.2 := Path.ext (funext h_all)
    exact hq ⟨nm, heq.symm⟩
  choose t_sep ht_sep using hne
  let Avoid : Set (stageLoops (A k) (none : Star)) :=
    ⋂ nm ∈ FinPairs, {r | r.val (t_sep nm) ≠ pLoop nm.1 nm.2 (t_sep nm)}
  have hAvoid_open : IsOpen Avoid := by
    refine isOpen_biInter_finset (fun nm _ => ?_)
    have hev : Continuous (fun r : stageLoops (A k) (none : Star) => r.val (t_sep nm)) :=
      (continuous_eval_const (t_sep nm)).comp continuous_subtype_val
    exact (isClosed_singleton (x := pLoop nm.1 nm.2 (t_sep nm))).isOpen_compl.preimage hev
  have hq_Avoid : q ∈ Avoid := by
    simp only [Avoid, Set.mem_iInter, Set.mem_ofPred_eq]
    intro nm _
    exact ht_sep nm
  let W_nbhd : Set (stageLoops (A k) (none : Star)) :=
    ((fun r : stageLoops (A k) (none : Star) => (r : Path (none : Star) none)) ⁻¹' N1) ∩ Avoid
  refine ⟨W_nbhd, ?_, (hN1_open.preimage continuous_subtype_val).inter hAvoid_open, ⟨hq_N1, hq_Avoid⟩⟩
  rintro r ⟨hrN1, hrAvoid⟩ ⟨⟨n, m⟩, hnm⟩
  dsimp only at hnm
  have hn_lt : n < k := by
    have ht1 : r.val ⟨3 / 4, by norm_num, by norm_num⟩ ∈ A k := r.2 _
    rw [← hnm, pLoop_at_peak1] at ht1
    change n + 1 ≤ k at ht1
    omega
  have hm_le : m ≤ M_ceil := by
    by_contra hm_not
    push Not at hm_not
    have hm_ge : M_ceil + 1 ≤ m := hm_not
    have h_ceil : 1 / (2 * δ) ≤ (M_ceil : ℝ) := Nat.le_ceil _
    have hm_gt : 1 / (2 * δ) < (m : ℝ) + 1 := by
      have : (M_ceil : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_ge
      linarith
    have ht0_le : (4 * ((m : ℝ) + 1))⁻¹ ≤ δ / 2 := by
      have h_lt : (2 * δ)⁻¹ < (m : ℝ) + 1 := by simpa [one_div] using hm_gt
      have h_inv : ((m : ℝ) + 1)⁻¹ < 2 * δ :=
        (inv_lt_comm₀ (by positivity) (by positivity)).mp (by simpa [one_div] using h_lt)
      rw [mul_inv, show (4 : ℝ)⁻¹ * ((m : ℝ) + 1)⁻¹ = ((m : ℝ) + 1)⁻¹ / 4 by ring]
      linarith
    let t0 : unitInterval := ⟨(4 * ((m : ℝ) + 1))⁻¹,
      ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])⟩⟩
    have hr_t0 : r.val t0 ∈ Vk := hrN1 ht0_le
    rw [← hnm, pLoop_at_peak0] at hr_t0
    change ((n : ℝ) + 1)⁻¹ < (2 * ((k : ℝ) + 1))⁻¹ at hr_t0
    have hinv_le : (2 * ((k : ℝ) + 1))⁻¹ < ((n : ℝ) + 1)⁻¹ :=
      inv_strictAnti₀ (by positivity) (by
        have : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hn_lt
        linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith
  have hmem : (n, m) ∈ FinPairs :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hn_lt, Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le)⟩
  simp only [Avoid, Set.mem_iInter, Set.mem_ofPred_eq] at hrAvoid
  exact hrAvoid (n, m) hmem (congrArg (fun f : Path (none : Star) none => f (t_sep (n, m))) hnm.symm)

end OMA.S_mo_268772_proof

theorem OMA.solution : type_of% @OMA.S_mo_268772.main := by
  intro hAll
  have hSub := hAll OMA.S_mo_268772_proof.Star OMA.S_mo_268772_proof.A
    OMA.S_mo_268772_proof.A_mono OMA.S_mo_268772_proof.A_iUnion
    (fun _ => inferInstance) OMA.S_mo_268772_proof.isOpen_iff_stages
    (none : OMA.S_mo_268772_proof.Star) trivial
  have hW_open : IsOpen OMA.S_mo_268772_proof.W_set :=
    (hSub.2 OMA.S_mo_268772_proof.W_set).mpr OMA.S_mo_268772_proof.isOpen_stage_W
  exact OMA.S_mo_268772_proof.not_isOpen_W hW_open
