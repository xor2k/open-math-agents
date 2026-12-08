import OMAStatements.S_mo_291812

open Set Metric Filter
open scoped BigOperators Topology

namespace OMA_Helpers

open OMA.S_mo_291812

private abbrev Forms (n : ℕ) := (Space n →L[ℝ] ℝ) × ℝ

private def ev {n : ℕ} (f : Forms n) (x : Space n) : ℝ := f.1 x + f.2

private theorem ev_add {n : ℕ} (f g : Forms n) (x : Space n) :
    ev (f + g) x = ev f x + ev g x := by
  simp [ev]
  ring

private theorem ev_smul {n : ℕ} (a : ℝ) (f : Forms n) (x : Space n) :
    ev (a • f) x = a * ev f x := by
  simp [ev, smul_eq_mul]
  ring

private theorem ev_neg {n : ℕ} (f : Forms n) (x : Space n) :
    ev (-f) x = -ev f x := by
  simp only [ev, Prod.fst_neg, Prod.snd_neg, neg_apply]
  ring

private theorem continuous_ev {n : ℕ} : Continuous (fun z : Forms n × Space n => ev z.1 z.2) := by
  unfold ev
  fun_prop

private theorem body_subset {n m : ℕ} (K : Fin m → Set (Space n))
    {I : Set (Fin m)} {i : Fin m} (hi : i ∈ I) : K i ⊆ hullOf K I := by
  intro x hx
  exact subset_convexHull ℝ _ (mem_iUnion.2 ⟨⟨i, hi⟩, hx⟩)

private theorem compact_join {n : ℕ} {S T : Set (Space n)}
    (hs : IsCompact S) (ht : IsCompact T) : IsCompact (convexJoin ℝ S T) := by
  let f : (Space n × Space n) × ℝ → Space n :=
    fun z => (1 - z.2) • z.1.1 + z.2 • z.1.2
  have hf : Continuous f := by unfold f; fun_prop
  have he : f '' ((S ×ˢ T) ×ˢ Icc (0 : ℝ) 1) = convexJoin ℝ S T := by
    ext x
    simp only [mem_image, mem_convexJoin, segment_eq_image₂]
    constructor
    · rintro ⟨⟨⟨a, b⟩, t⟩, ⟨⟨ha, hb⟩, ht0, ht1⟩, rfl⟩
      exact ⟨a, ha, b, hb, (1 - t, t), ⟨sub_nonneg.mpr ht1, ht0, by ring⟩, rfl⟩
    · rintro ⟨a, ha, b, hb, ⟨u, v⟩, ⟨hu, hv, huv⟩, rfl⟩
      change 0 ≤ u at hu
      change 0 ≤ v at hv
      change u + v = 1 at huv
      have h : 1 - v = u := by linarith
      exact ⟨((a, b), v), ⟨⟨ha, hb⟩, hv, by linarith⟩, by simp [f, h]⟩
  rw [← he]
  exact ((hs.prod ht).prod isCompact_Icc).image hf

private theorem compact_hull {n m : ℕ} (K : Fin m → Set (Space n))
    (hc : ∀ i, IsCompact (K i)) (hv : ∀ i, Convex ℝ (K i)) (I : Set (Fin m)) :
    IsCompact (hullOf K I) := by
  unfold hullOf
  simp only [iUnion_coe_set]
  induction I, (Set.toFinite I) using Set.Finite.induction_on with
  | empty => simp
  | @insert i J hi hJ ih =>
      have he : (⋃ j ∈ insert i J, K j) = K i ∪ (⋃ j ∈ J, K j) := by
        ext x
        simp only [mem_iUnion, mem_insert_iff, mem_union]
        aesop
      rw [he]
      by_cases h₁ : (K i).Nonempty
      · by_cases h₂ : (⋃ j ∈ J, K j).Nonempty
        · rw [convexHull_union h₁ h₂, (hv i).convexHull_eq]
          exact compact_join (hc i) ih
        · rw [Set.not_nonempty_iff_eq_empty.mp h₂, union_empty, (hv i).convexHull_eq]
          exact hc i
      · rw [Set.not_nonempty_iff_eq_empty.mp h₁, empty_union]
        exact ih

private theorem separators {n m : ℕ} (K : Fin m → Set (Space n))
    (hv : ∀ i, Convex ℝ (K i)) (hc : ∀ i, IsCompact (K i)) (hs : IsWellSeparated K)
    (I : Set (Fin m)) :
    ∃ (g : Forms n) (d : ℝ), ‖g‖ = 1 ∧ 0 < d ∧
      (∀ i ∈ I, ∀ x ∈ K i, ev g x ≤ -d) ∧
      (∀ i ∉ I, ∀ x ∈ K i, d ≤ ev g x) := by
  obtain ⟨L, a, b, ha, hab, hb⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ _) (compact_hull K hc hv I)
    (convex_convexHull ℝ _) (compact_hull K hc hv Iᶜ).isClosed (hs I)
  let g : Forms n := (L, -(a + b) / 2)
  let d : ℝ := (b - a) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have h₁ (i : Fin m) (hi : i ∈ I) (x : Space n) (hx : x ∈ K i) : ev g x ≤ -d := by
    have := ha x (body_subset K hi hx)
    dsimp [ev, g, d]
    linarith
  have h₂ (i : Fin m) (hi : i ∉ I) (x : Space n) (hx : x ∈ K i) : d ≤ ev g x := by
    have := hb x (body_subset K (I := Iᶜ) hi hx)
    dsimp [ev, g, d]
    linarith
  by_cases hg : g = 0
  · have hempty (i : Fin m) (x : Space n) (hx : x ∈ K i) : False := by
      by_cases hi : i ∈ I
      · have := h₁ i hi x hx
        rw [hg] at this
        simp [ev] at this
        linarith
      · have := h₂ i hi x hx
        rw [hg] at this
        simp [ev] at this
        linarith
    refine ⟨(0, 1), 1, by simp, zero_lt_one, ?_, ?_⟩
    · exact fun i _ x hx => (hempty i x hx).elim
    · exact fun i _ x hx => (hempty i x hx).elim
  · have hp : 0 < ‖g‖ := norm_pos_iff.mpr hg
    refine ⟨‖g‖⁻¹ • g, ‖g‖⁻¹ * d, ?_, mul_pos (inv_pos.mpr hp) hd, ?_, ?_⟩
    · simp [norm_smul, hp.ne']
    · intro i hi x hx
      rw [ev_smul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (h₁ i hi x hx) (inv_nonneg.mpr hp.le)
    · intro i hi x hx
      rw [ev_smul]
      exact mul_le_mul_of_nonneg_left (h₂ i hi x hx) (inv_nonneg.mpr hp.le)

private theorem independent_choices {n m k : ℕ} (K : Fin m → Set (Space n))
    (hsep : ∀ I : Set (Fin m), ∃ (g : Forms n) (d : ℝ), ‖g‖ = 1 ∧ 0 < d ∧
      (∀ i ∈ I, ∀ x ∈ K i, ev g x ≤ -d) ∧ (∀ i ∉ I, ∀ x ∈ K i, d ≤ ev g x))
    (e : Fin k ↪ Fin m) (q : Fin k → Space n) (hq : ∀ i, q i ∈ K (e i)) :
    AffineIndependent ℝ q := by
  classical
  rw [affineIndependent_iff_of_fintype]
  intro w hw hqsum j
  by_contra hj
  let I : Set (Fin m) := e '' {i | 0 ≤ w i}
  have hi (i : Fin k) : e i ∈ I ↔ 0 ≤ w i := by
    constructor
    · rintro ⟨k, hk, hki⟩
      cases e.injective hki
      exact hk
    · exact fun h => ⟨i, h, rfl⟩
  obtain ⟨g, d, -, hd, hp, hn⟩ := hsep I
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw (0 : Space n),
    Finset.weightedVSubOfPoint_apply] at hqsum
  simp only [vsub_eq_sub, sub_zero] at hqsum
  have hsum : ∑ i, w i * ev g (q i) = 0 := by
    simp only [ev, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, zero_mul, add_zero]
    have h := congrArg (fun x => g.1 x) hqsum
    simpa [map_sum, smul_eq_mul] using h
  have hneg (i : Fin k) (hwi : w i ≠ 0) : w i * ev g (q i) < 0 := by
    by_cases h : 0 ≤ w i
    · exact mul_neg_of_pos_of_neg (lt_of_le_of_ne h (Ne.symm hwi))
        ((hp _ ((hi i).2 h) _ (hq i)).trans_lt (neg_neg_of_pos hd))
    · exact mul_neg_of_neg_of_pos (lt_of_not_ge h)
        (hd.trans_le (hn _ (fun he => h ((hi i).1 he)) _ (hq i)))
  have ht : ∑ i, w i * ev g (q i) < ∑ _i : Fin k, (0 : ℝ) := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases h : w i = 0
      · simp [h]
      · exact (hneg i h).le
    · exact ⟨j, Finset.mem_univ _, hneg j hj⟩
  simp [hsum] at ht

private theorem initial_form {n m : ℕ} (hn : 0 < n) (hm : m ≤ n + 1)
    (e : Fin n ↪ Fin m) (p : Fin m → Space n)
    (hp : AffineIndependent ℝ (p ∘ e)) :
    ∃ f : Forms n, ‖f‖ = 1 ∧ (∀ i, ev f (p i) ≤ 0) ∧ (∀ i, ev f (p (e i)) = 0) := by
  classical
  let q : Fin n → Space n := p ∘ e
  let j : Fin n := ⟨0, hn⟩
  let W := (affineSpan ℝ (range q)).direction
  have hc : Fintype.card (Fin n) = n - 1 + 1 := by simp; omega
  have hW : Module.finrank ℝ W = n - 1 := by
    rw [show W = vectorSpan ℝ (range q) from direction_affineSpan _ _]
    exact hp.finrank_vectorSpan hc
  have htop : W < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h => ?_
    have h' : Module.finrank ℝ W = n := by rw [h, finrank_top, finrank_euclideanSpace_fin]
    omega
  obtain ⟨l, hl, hker⟩ := W.exists_le_ker_of_lt_top htop
  let f : Forms n := (l.toContinuousLinearMap, -l (q j))
  have hz (i : Fin n) : ev f (q i) = 0 := by
    have h := hker (AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ (range q) (mem_range_self i))
      (subset_affineSpan ℝ (range q) (mem_range_self j)))
    change l (q i - q j) = 0 at h
    rw [map_sub] at h
    change l (q i) + -l (q j) = 0
    linarith
  have hf : f ≠ 0 := by
    intro he
    apply hl
    have he' := congrArg Prod.fst he
    ext x
    exact congrArg (fun L : Space n →L[ℝ] ℝ => L x) he'
  let J := range e
  have hc' : Fintype.card (↥Jᶜ) ≤ 1 := by
    rw [Fintype.card_compl_set, show Fintype.card J = n by
      exact (Set.card_range_of_injective e.injective).trans (Fintype.card_fin n)]
    simp
    omega
  have huniq : Subsingleton (↥Jᶜ) := Fintype.card_le_one_iff_subsingleton.mp hc'
  have orient : ∃ v : Forms n, v ≠ 0 ∧ (∀ i, ev v (p i) ≤ 0) ∧
      (∀ i, ev v (q i) = 0) := by
    by_cases h : ∀ i, ev f (p i) ≤ 0
    · exact ⟨f, hf, h, hz⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have hi' : i ∉ J := by
        rintro ⟨k, rfl⟩
        exact hi.ne (hz k).symm
      refine ⟨-f, neg_ne_zero.mpr hf, ?_, ?_⟩
      · intro k
        rw [ev_neg]
        by_cases hk : k ∈ J
        · obtain ⟨a, rfl⟩ := hk
          simp [show ev f (p (e a)) = 0 from hz a]
        · have hki : k = i := congrArg Subtype.val
            (huniq.elim (⟨k, hk⟩ : ↥Jᶜ) ⟨i, hi'⟩)
          exact neg_nonpos.mpr (hki ▸ hi).le
      · intro k
        rw [ev_neg, hz, neg_zero]
  obtain ⟨v, hv, hle, hzero⟩ := orient
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hvp.le, inv_mul_cancel₀ hvp.ne']
  · intro i
    rw [ev_smul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hvp.le) (hle i)
  · intro i
    rw [ev_smul, show ev v (p (e i)) = 0 from hzero i, mul_zero]

section Support

variable {n m : ℕ} (K : Fin m → Set (Space n)) (p : Fin m → Space n)

private def moved (t : ℝ) (i : Fin m) (x : Space n) : Space n :=
  (1 - t) • p i + t • x

private noncomputable def support (z : ℝ × Forms n) (i : Fin m) : ℝ :=
  sSup ((fun x => ev z.2 (moved p z.1 i x)) '' K i)

private theorem attain (hc : ∀ i, IsCompact (K i)) (hp : ∀ i, p i ∈ K i)
    (z : ℝ × Forms n) (i : Fin m) :
    (∃ x ∈ K i, ev z.2 (moved p z.1 i x) = support K p z i) ∧
      ∀ x ∈ K i, ev z.2 (moved p z.1 i x) ≤ support K p z i := by
  let f := fun x => ev z.2 (moved p z.1 i x)
  have hf : Continuous f := by
    have h : Continuous (fun x => (z.2, moved p z.1 i x)) := by unfold moved; fun_prop
    exact continuous_ev.comp h
  obtain ⟨x, hx, hmax⟩ := (hc i).exists_isMaxOn ⟨p i, hp i⟩ hf.continuousOn
  have he : support K p z i = f x :=
    IsGreatest.csSup_eq ⟨mem_image_of_mem f hx, fun _ ⟨y, hy, he⟩ => he ▸ hmax hy⟩
  rw [he]
  exact ⟨⟨x, hx, rfl⟩, fun y hy => hmax hy⟩

private theorem continuous_support (hc : ∀ i, IsCompact (K i)) (i : Fin m) :
    Continuous (fun z => support K p z i) := by
  apply (hc i).continuous_sSup
  have h : Continuous (fun z : (ℝ × Forms n) × Space n =>
      (z.1.2, moved p z.1.1 i z.2)) := by unfold moved; fun_prop
  exact continuous_ev.comp h

variable (J : Set (Fin m)) [DecidablePred (· ∈ J)] [Nonempty (Fin m)]

private noncomputable def defect (z : ℝ × Forms n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i => max (support K p z i) (if i ∈ J then -support K p z i else 0))

private theorem continuous_defect (hc : ∀ i, IsCompact (K i)) :
    Continuous (defect K p J) := by
  apply Continuous.finset_sup'_apply
  intro i _
  apply (continuous_support K p hc i).max
  by_cases hi : i ∈ J
  · simp only [if_pos hi]
    exact (continuous_support K p hc i).neg
  · simpa only [if_neg hi] using (continuous_const : Continuous fun _ : ℝ × Forms n => (0 : ℝ))

private theorem defect_bounds (z : ℝ × Forms n) (i : Fin m) :
    support K p z i ≤ defect K p J z ∧
      (if i ∈ J then -support K p z i else 0) ≤ defect K p J z := by
  have h := Finset.le_sup'
    (fun i => max (support K p z i) (if i ∈ J then -support K p z i else 0))
    (Finset.mem_univ i)
  exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

private theorem defect_nonneg (z : ℝ × Forms n) : 0 ≤ defect K p J z := by
  let i : Fin m := Classical.choice inferInstance
  obtain ⟨h₁, h₂⟩ := defect_bounds K p J z i
  by_cases hi : i ∈ J
  · simp only [if_pos hi] at h₂
    linarith
  · simpa only [if_neg hi] using h₂

omit [Nonempty (Fin m)] in
private theorem support_smul (hc : ∀ i, IsCompact (K i)) (hp : ∀ i, p i ∈ K i)
    (t : ℝ) (f : Forms n) (a : ℝ) (ha : 0 ≤ a) (i : Fin m) :
    support K p (t, a • f) i = a * support K p (t, f) i := by
  obtain ⟨⟨x, hx, hxe⟩, hbd⟩ := attain K p hc hp (t, f) i
  obtain ⟨⟨y, hy, hye⟩, hbd'⟩ := attain K p hc hp (t, a • f) i
  apply le_antisymm
  · rw [← hye, ev_smul]
    exact mul_le_mul_of_nonneg_left (hbd y hy) ha
  · rw [← hxe, ← ev_smul]
    exact hbd' x hx

private theorem defect_smul (hc : ∀ i, IsCompact (K i)) (hp : ∀ i, p i ∈ K i)
    (t : ℝ) (f : Forms n) (a : ℝ) (ha : 0 ≤ a) :
    defect K p J (t, a • f) = a * defect K p J (t, f) := by
  have hs (i : Fin m) := support_smul K p hc hp t f a ha i
  let c (z : ℝ × Forms n) (i : Fin m) :=
    max (support K p z i) (if i ∈ J then -support K p z i else 0)
  have hce (i : Fin m) : c (t, a • f) i = a * c (t, f) i := by
    unfold c
    rw [hs, mul_max_of_nonneg _ _ ha]
    by_cases hi : i ∈ J <;> simp [hi, mul_neg]
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (c (t, f))
  obtain ⟨j, hj, he'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (c (t, a • f))
  apply le_antisymm
  · change Finset.univ.sup' Finset.univ_nonempty (c (t, a • f)) ≤
      a * Finset.univ.sup' Finset.univ_nonempty (c (t, f))
    rw [he', hce]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' _ hj) ha
  · change a * Finset.univ.sup' Finset.univ_nonempty (c (t, f)) ≤
      Finset.univ.sup' Finset.univ_nonempty (c (t, a • f))
    rw [he, ← hce]
    exact Finset.le_sup' _ hi

private theorem perturbation {t r d : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr : 0 < r)
    (hrd : r < d) {f g : Forms n}
    (hc : ∀ i, IsCompact (K i)) (hp : ∀ i, p i ∈ K i) (hv : ∀ i, Convex ℝ (K i))
    (hf : defect K p J (t, f) = r)
    (hg₁ : ∀ i, support K p (t, f) i = r → ∀ x ∈ K i, ev g x ≤ -d)
    (hg₂ : ∀ i, support K p (t, f) i ≠ r → ∀ x ∈ K i, d ≤ ev g x) :
    ∃ s : ℝ, 0 < s ∧ defect K p J (t, f + s • g) < (1 - s) * r := by
  let z (s : ℝ) : ℝ × Forms n := (t, f + s • g)
  have hz : Continuous z := by unfold z; fun_prop
  have hz0 : z 0 = (t, f) := by simp [z]
  have htar : Continuous (fun s : ℝ => (1 - s) * r) := by fun_prop
  have hm (i : Fin m) (x : Space n) (hx : x ∈ K i) : moved p t i x ∈ K i :=
    hv i (hp i) hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hu (i : Fin m) :
      ∀ᶠ s in 𝓝[>] (0 : ℝ), support K p (z s) i < (1 - s) * r := by
    have hu := (defect_bounds K p J (t, f) i).1.trans_eq hf
    by_cases hi : support K p (t, f) i = r
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      obtain ⟨⟨x, hx, hx'⟩, -⟩ := attain K p hc hp (z s) i
      rw [← hx']
      change ev (f + s • g) (moved p t i x) < (1 - s) * r
      rw [ev_add, ev_smul]
      have h₁ := (attain K p hc hp (t, f) i).2 x hx
      have h₂ := mul_le_mul_of_nonneg_left (hg₁ i hi _ (hm i x hx)) hs.le
      nlinarith [mul_pos hs (sub_pos.mpr hrd)]
    · have hcont := (continuous_support K p hc i).comp hz
      have hzero : support K p (z 0) i < (1 - (0 : ℝ)) * r := by
        rw [hz0, sub_zero, one_mul]
        exact lt_of_le_of_ne hu hi
      exact (hcont.continuousAt.eventually_lt htar.continuousAt hzero).filter_mono nhdsWithin_le_nhds
  have hl (i : Fin m) :
      ∀ᶠ s in 𝓝[>] (0 : ℝ), (if i ∈ J then -support K p (z s) i else 0) < (1 - s) * r := by
    by_cases hJ : i ∈ J
    · simp only [if_pos hJ]
      have hl := (defect_bounds K p J (t, f) i).2.trans_eq hf
      rw [if_pos hJ] at hl
      by_cases hi : -support K p (t, f) i = r
      · have hi' : support K p (t, f) i ≠ r := by intro he; linarith
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        obtain ⟨⟨x, hx, hx'⟩, -⟩ := attain K p hc hp (t, f) i
        have h₁ := (attain K p hc hp (z s) i).2 x hx
        change ev (f + s • g) (moved p t i x) ≤ support K p (z s) i at h₁
        rw [ev_add, ev_smul] at h₁
        have h₂ := mul_le_mul_of_nonneg_left (hg₂ i hi' _ (hm i x hx)) hs.le
        change ev f (moved p t i x) = support K p (t, f) i at hx'
        nlinarith [mul_pos hs (sub_pos.mpr hrd)]
      · have hcont := ((continuous_support K p hc i).comp hz).neg
        have hzero : -support K p (z 0) i < (1 - (0 : ℝ)) * r := by
          rw [hz0, sub_zero, one_mul]
          exact lt_of_le_of_ne hl hi
        exact (hcont.continuousAt.eventually_lt htar.continuousAt hzero).filter_mono nhdsWithin_le_nhds
    · simp only [if_neg hJ]
      have hzero : (0 : ℝ) < (1 - (0 : ℝ)) * r := by simpa using hr
      exact (continuous_const.continuousAt.eventually_lt htar.continuousAt hzero).filter_mono
        nhdsWithin_le_nhds
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  have he : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧
      ∀ i, support K p (z s) i < (1 - s) * r ∧
        (if i ∈ J then -support K p (z s) i else 0) < (1 - s) * r :=
    (show ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s from self_mem_nhdsWithin).and
      (Filter.eventually_all.mpr fun i => (hu i).and (hl i))
  obtain ⟨s, hs, h⟩ := he.exists
  refine ⟨s, hs, ?_⟩
  unfold defect
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i => max (support K p (z s) i) (if i ∈ J then -support K p (z s) i else 0))
  change Finset.univ.sup' Finset.univ_nonempty
    (fun i => max (support K p (z s) i) (if i ∈ J then -support K p (z s) i else 0)) < _
  rw [hi]
  exact max_lt (h i).1 (h i).2

private theorem supporting_form
    (hc : ∀ i, IsCompact (K i)) (hp : ∀ i, p i ∈ K i) (hv : ∀ i, Convex ℝ (K i))
    (hsep : ∀ I : Set (Fin m), ∃ (g : Forms n) (d : ℝ), ‖g‖ = 1 ∧ 0 < d ∧
      (∀ i ∈ I, ∀ x ∈ K i, ev g x ≤ -d) ∧ (∀ i ∉ I, ∀ x ∈ K i, d ≤ ev g x))
    (f₀ : Forms n) (hf₀ : ‖f₀‖ = 1)
    (hu₀ : ∀ i, ev f₀ (p i) ≤ 0) (hl₀ : ∀ i ∈ J, ev f₀ (p i) = 0) :
    ∃ f : Forms n, ‖f‖ = 1 ∧ (∀ i, ∀ x ∈ K i, ev f x ≤ 0) ∧
      (∀ i ∈ J, ∃ x ∈ K i, ev f x = 0) := by
  classical
  let S : Set (Forms n) := sphere 0 1
  have hS : IsCompact S := isCompact_sphere _ _
  have memS (f : Forms n) : f ∈ S ↔ ‖f‖ = 1 := by simp [S]
  let M (t : ℝ) : ℝ := sInf ((fun f => defect K p J (t, f)) '' S)
  have hM : Continuous M := hS.continuous_sInf (continuous_defect K p J hc)
  have hmin (t : ℝ) : ∃ f ∈ S, defect K p J (t, f) = M t ∧
      ∀ g ∈ S, M t ≤ defect K p J (t, g) := by
    have hcont : Continuous fun f => defect K p J (t, f) :=
      (continuous_defect K p J hc).comp (continuous_const.prodMk continuous_id)
    obtain ⟨f, hf, hfm⟩ := hS.exists_isMinOn ⟨f₀, (memS _).mpr hf₀⟩ hcont.continuousOn
    have hEq : M t = defect K p J (t, f) :=
      IsLeast.csInf_eq ⟨mem_image_of_mem _ hf, fun _ ⟨g, hg, he⟩ => he ▸ hfm hg⟩
    exact ⟨f, hf, hEq.symm, fun g hg => hEq.trans_le (hfm hg)⟩
  have hM0 : M 0 = 0 := by
    obtain ⟨f, hf, he, hle⟩ := hmin 0
    refine le_antisymm ((hle f₀ ((memS _).mpr hf₀)).trans ?_)
      (he ▸ defect_nonneg K p J (0, f))
    unfold defect
    apply Finset.sup'_le
    intro i _
    obtain ⟨⟨x, hx, hxe⟩, -⟩ := attain K p hc hp (0, f₀) i
    have hs : support K p (0, f₀) i = ev f₀ (p i) := by
      simpa [moved] using hxe.symm
    rw [hs]
    apply max_le (hu₀ i)
    by_cases hi : i ∈ J <;> simp [hi, hl₀]
  choose g d hgn hd hg₁ hg₂ using hsep
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty d
  have hδ : 0 < δ := by
    obtain ⟨I, -, hI⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
    unfold δ
    rw [hI]
    exact hd I
  have hgap (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hr : 0 < M t) (hrt : M t < δ) : False := by
    obtain ⟨f, hf, he, hle⟩ := hmin t
    let I : Set (Fin m) := {i | support K p (t, f) i = M t}
    have hd' : M t < d I := hrt.trans_le (Finset.inf'_le _ (Finset.mem_univ I))
    obtain ⟨s, hs, hslt⟩ :=
      perturbation K p J ht hr hd' hc hp hv he (hg₁ I) (hg₂ I)
    let v := f + s • g I
    have hsone : 0 < 1 - s := by
      have hh := (defect_nonneg K p J (t, v)).trans_lt hslt
      exact pos_of_mul_pos_left hh hr.le
    have hvn : 1 - s ≤ ‖v‖ := by
      have hh := norm_sub_norm_le f v
      have hfv : f - v = -(s • g I) := by simp [v]
      rw [(memS f).mp hf, hfv, norm_neg, norm_smul, Real.norm_of_nonneg hs.le, hgn I, mul_one] at hh
      linarith
    have hvp : 0 < ‖v‖ := hsone.trans_le hvn
    have hvS : ‖v‖⁻¹ • v ∈ S := by
      apply (memS _).mpr
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hvp.le, inv_mul_cancel₀ hvp.ne']
    have hvle := hle _ hvS
    rw [defect_smul K p J hc hp t v _ (inv_nonneg.mpr hvp.le), ← div_eq_inv_mul] at hvle
    have hvle' := (le_div_iff₀ hvp).mp hvle
    have hcontra := (mul_le_mul_of_nonneg_left hvn hr.le).trans hvle'
    exact (not_lt_of_ge hcontra) (by simpa only [mul_comm] using hslt)
  have hM1 : M 1 = 0 := by
    obtain ⟨f, hf, he, -⟩ := hmin 1
    have hnon := he ▸ defect_nonneg K p J (1, f)
    by_contra hne
    have hpos : 0 < M 1 := lt_of_le_of_ne hnon (Ne.symm hne)
    let r := min (M 1) δ / 2
    have hr : 0 < r := half_pos (lt_min hpos hδ)
    have hr₁ : r ≤ M 1 := (half_lt_self (lt_min hpos hδ)).le.trans (min_le_left _ _)
    have hrδ : r < δ := (half_lt_self (lt_min hpos hδ)).trans_le (min_le_right _ _)
    have hrI : r ∈ Icc (M 0) (M 1) := ⟨hM0.symm ▸ hr.le, hr₁⟩
    obtain ⟨t, ht, htr⟩ := intermediate_value_Icc zero_le_one hM.continuousOn hrI
    exact hgap t ht (htr.symm ▸ hr) (htr.symm ▸ hrδ)
  obtain ⟨f, hf, he, -⟩ := hmin 1
  rw [hM1] at he
  refine ⟨f, (memS _).mp hf, ?_, ?_⟩
  · intro i x hx
    have hb := (attain K p hc hp (1, f) i).2 x hx
    have hle := (defect_bounds K p J (1, f) i).1.trans_eq he
    simpa [moved] using hb.trans hle
  · intro i hi
    obtain ⟨⟨x, hx, hxe⟩, -⟩ := attain K p hc hp (1, f) i
    have hb := defect_bounds K p J (1, f) i
    rw [if_pos hi] at hb
    have hz : support K p (1, f) i = 0 := by rw [he] at hb; linarith [hb.1, hb.2]
    exact ⟨x, hx, by simpa [moved, hz] using hxe⟩

end Support

private theorem face_dimension {n : ℕ} (hn : 0 < n)
    (L : Space n →L[ℝ] ℝ) (hL : L ≠ 0) (c : ℝ) (A : Set (Space n))
    (q : Fin n → Space n) (hq : ∀ i, q i ∈ A ∩ {x | L x = c})
    (hi : AffineIndependent ℝ q) :
    Module.finrank ℝ (affineSpan ℝ (A ∩ {x | L x = c})).direction = n - 1 := by
  let B := A ∩ {x | L x = c}
  let j : Fin n := ⟨0, hn⟩
  have hc : Fintype.card (Fin n) = n - 1 + 1 := by simp; omega
  have hqrank := hi.finrank_vectorSpan hc
  have hsub : range q ⊆ B := by rintro x ⟨i, rfl⟩; exact hq i
  have hlo := Submodule.finrank_mono (AffineSubspace.direction_le (affineSpan_mono ℝ hsub))
  rw [direction_affineSpan, hqrank] at hlo
  have hker : (affineSpan ℝ B).direction ≤ L.toLinearMap.ker := by
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (show q j ∈ B from hq j),
      Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    change L (x - q j) = 0
    rw [map_sub, hx.2, (hq j).2, sub_self]
  have hne : L.toLinearMap ≠ 0 := by
    intro he
    apply hL
    ext x
    exact congrArg (fun l : Space n →ₗ[ℝ] ℝ => l x) he
  have hu := Submodule.finrank_mono hker
  have hk := Module.Dual.finrank_ker_add_one_of_ne_zero hne
  rw [finrank_euclideanSpace_fin] at hk
  change Module.finrank ℝ (affineSpan ℝ B).direction = n - 1
  omega

end OMA_Helpers

open OMA.S_mo_291812 OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_291812.main := by
  classical
  intro n m K hn hm hK hsep
  have hv (i : Fin m) := (hK i).1
  have hc (i : Fin m) := (hK i).2.1
  have hne (i : Fin m) : (K i).Nonempty := (hK i).2.2.mono interior_subset
  choose p hp using hne
  have hseps := separators K hv hc hsep
  have hi := independent_choices K hseps (Function.Embedding.refl (Fin m)) p hp
  have hm' : m ≤ n + 1 := by
    have h₁ := hi.card_le_finrank_succ
    have h₂ := Submodule.finrank_le (vectorSpan ℝ (range p))
    rw [Fintype.card_fin] at h₁
    rw [finrank_euclideanSpace_fin] at h₂
    omega
  refine ⟨hm', ?_⟩
  intro e
  have : Nonempty (Fin m) := ⟨e ⟨0, hn⟩⟩
  obtain ⟨f₀, hf₀, hu₀, hl₀⟩ := initial_form hn hm' e p
    (independent_choices K hseps e (p ∘ e) (fun i => hp (e i)))
  have hz₀ (i : Fin m) (hi : i ∈ range e) : ev f₀ (p i) = 0 := by
    obtain ⟨j, rfl⟩ := hi
    exact hl₀ j
  obtain ⟨f, hf, hle, hhit⟩ :=
    supporting_form K p (range e) hc hp hv hseps f₀ hf₀ hu₀ hz₀
  choose q hq hqz using fun i : Fin n => hhit (e i) (mem_range_self i)
  have hqeq (i : Fin n) : f.1 (q i) = -f.2 := by
    have h := hqz i
    unfold ev at h
    linarith
  have hL : f.1 ≠ 0 := by
    intro h
    have he := hqeq ⟨0, hn⟩
    rw [h, zero_apply] at he
    have h₂ : f.2 = 0 := by linarith
    have hz : f = 0 := Prod.ext h h₂
    rw [hz, norm_zero] at hf
    exact zero_ne_one hf
  have hHull : ∀ x ∈ hullOf K univ, f.1 x ≤ -f.2 := by
    apply convexHull_min (t := {x | f.1 x ≤ -f.2})
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have hh := hle i.val x hi
      unfold ev at hh
      change f.1 x ≤ -f.2
      linarith
    · exact (convex_Iic _).linear_preimage f.1.toLinearMap
  have hind := independent_choices K hseps e q hq
  refine ⟨f.1, -f.2, q, hL, hHull, fun i => ⟨hq i, hqeq i⟩, hind, ?_⟩
  apply face_dimension hn f.1 hL (-f.2) _ q _ hind
  intro i
  exact ⟨body_subset K (mem_univ (e i)) (hq i), hqeq i⟩
