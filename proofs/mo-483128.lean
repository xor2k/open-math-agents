import OMAStatements.S_mo_483128

namespace OMA.DisproofHelper

open OMA.S_mo_483128 Set
open scoped BigOperators

noncomputable def unitIntervalANR : CompactANR where
  carrier := unitInterval
  compact := inferInstance
  neighborhoodRetract := by
    intro Y _ e he
    refine ⟨Set.univ, fun _ => Set.mem_univ _, isOpen_univ, ?_⟩
    let f : BoundedContinuousFunction unitInterval ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨Subtype.val, continuous_subtype_val⟩
    have hmem : ∀ x : unitInterval, f x ∈ Set.Icc (0 : ℝ) 1 := fun x => x.2
    obtain ⟨g, hg_mem, hge⟩ :=
      BoundedContinuousFunction.exists_extension_forall_mem_Icc_of_isClosedEmbedding
        f hmem (by norm_num) he
    refine ⟨⟨fun y => ⟨g y.1, hg_mem y.1⟩,
      (g.continuous.comp continuous_subtype_val).subtype_mk _⟩, ?_⟩
    intro x
    ext
    exact congr_fun hge x

noncomputable def fReal (x : ℝ) : ℝ :=
  x + x ^ 2 * (1 - x) * Real.sin (Real.pi / x)

lemma fReal_mem_Icc {x : ℝ} (hx : x ∈ unitInterval) : fReal x ∈ unitInterval := by
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hsin : |Real.sin (Real.pi / x)| ≤ 1 := Real.abs_sin_le_one _
  have h1 : -1 ≤ Real.sin (Real.pi / x) := (abs_le.mp hsin).1
  have h2 : Real.sin (Real.pi / x) ≤ 1 := (abs_le.mp hsin).2
  have hsq : 0 ≤ x ^ 2 * (1 - x) := by positivity
  refine ⟨?_, ?_⟩
  · have hlb : x - x ^ 2 * (1 - x) ≤ fReal x := by
      unfold fReal
      nlinarith
    have hnonneg : 0 ≤ x - x ^ 2 * (1 - x) := by
      have : x - x ^ 2 * (1 - x) = x * ((x - 1 / 2) ^ 2 + 3 / 4) := by ring
      rw [this]
      positivity
    linarith
  · have hub : fReal x ≤ x + x ^ 2 * (1 - x) := by
      unfold fReal
      nlinarith
    have hle1 : x + x ^ 2 * (1 - x) ≤ 1 := by
      have : 1 - (x + x ^ 2 * (1 - x)) = (1 - x) * (1 - x ^ 2) := by ring
      have h1x2 : 0 ≤ 1 - x ^ 2 := by nlinarith
      linarith [mul_nonneg (sub_nonneg.mpr hx1) h1x2]
    linarith

lemma continuous_fReal : Continuous fReal := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, fReal]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_one,
      div_zero, Real.sin_zero, mul_zero, add_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ_pos : 0 < min (ε / 4) (1 / 2) := lt_min (by linarith) (by norm_num)
    refine Filter.Eventually.mono (Metric.ball_mem_nhds 0 hδ_pos) ?_
    intro y hy
    rw [Real.dist_eq, sub_zero] at hy ⊢
    have hy1 : |y| < ε / 4 := lt_of_lt_of_le hy (min_le_left _ _)
    have hy2 : |y| < 1 / 2 := lt_of_lt_of_le hy (min_le_right _ _)
    have h1y : |1 - y| ≤ 2 := by
      rw [abs_le]
      have := abs_lt.mp hy2
      constructor <;> linarith
    have hsin : |Real.sin (Real.pi / y)| ≤ 1 := Real.abs_sin_le_one _
    have hpow : |y| ^ 2 ≤ |y| * 1 := by nlinarith [abs_nonneg y]
    calc |fReal y|
        = |y + y ^ 2 * (1 - y) * Real.sin (Real.pi / y)| := rfl
      _ ≤ |y| + |y ^ 2 * (1 - y) * Real.sin (Real.pi / y)| := abs_add_le _ _
      _ = |y| + |y| ^ 2 * |1 - y| * |Real.sin (Real.pi / y)| := by
          simp only [abs_mul, abs_pow]
      _ ≤ |y| + |y| * 1 * 2 * 1 := by gcongr
      _ = 3 * |y| := by ring
      _ < ε := by linarith
  · unfold fReal
    fun_prop (disch := exact hx)

noncomputable def fMap : C(unitIntervalANR.carrier, unitIntervalANR.carrier) :=
  ⟨fun x => ⟨fReal x.1, fReal_mem_Icc x.2⟩,
    (continuous_fReal.comp continuous_subtype_val).subtype_mk _⟩

noncomputable def a (m : ℕ) : ℝ := 2 / (4 * (m : ℝ) + 5)
noncomputable def b (m : ℕ) : ℝ := 2 / (4 * (m : ℝ) + 3)
noncomputable def p (m : ℕ) : ℝ := (a m + b m) / 2

lemma a_pos (m : ℕ) : 0 < a m := by
  unfold a; positivity

lemma a_lt_b (m : ℕ) : a m < b m := by
  unfold a b
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)

lemma b_lt_one (m : ℕ) : b m < 1 := by
  unfold b
  rw [div_lt_one (by positivity)]
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

lemma a_lt_p (m : ℕ) : a m < p m := by
  unfold p; linarith [a_lt_b m]

lemma p_lt_b (m : ℕ) : p m < b m := by
  unfold p; linarith [a_lt_b m]

lemma p_mem_Icc (m : ℕ) : p m ∈ unitInterval :=
  ⟨le_trans (a_pos m).le (a_lt_p m).le, le_trans (p_lt_b m).le (b_lt_one m).le⟩

noncomputable def pp (m : ℕ) : unitInterval := ⟨p m, p_mem_Icc m⟩

lemma b_succ_lt_a (m : ℕ) : b (m + 1) < a m := by
  unfold a b
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by push_cast; linarith)

lemma b_lt_a_of_lt {m n : ℕ} (h : m < n) : b n < a m := by
  have h1 : m + 1 ≤ n := h
  have hb : b n ≤ b (m + 1) := by
    unfold b
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    have : (m + 1 : ℝ) ≤ n := by exact_mod_cast h1
    push_cast
    linarith
  exact lt_of_le_of_lt hb (b_succ_lt_a m)

lemma sin_pi_div_a (m : ℕ) : Real.sin (Real.pi / a m) = 1 := by
  unfold a
  have h : Real.pi / (2 / (4 * (m : ℝ) + 5)) =
      Real.pi / 2 + ↑(m + 1) * (2 * Real.pi) := by
    push_cast
    field_simp
    ring
  rw [h, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]

lemma sin_pi_div_b (m : ℕ) : Real.sin (Real.pi / b m) = -1 := by
  unfold b
  have h : Real.pi / (2 / (4 * (m : ℝ) + 3)) =
      -(Real.pi / 2) + ↑(m + 1) * (2 * Real.pi) := by
    push_cast
    field_simp
    ring
  rw [h, Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]

lemma a_lt_fReal_a (m : ℕ) : a m < fReal (a m) := by
  unfold fReal
  rw [sin_pi_div_a, mul_one]
  have ha0 : 0 < a m := a_pos m
  have ha1 : a m < 1 := lt_trans (a_lt_b m) (b_lt_one m)
  have hsq : 0 < a m ^ 2 * (1 - a m) := mul_pos (sq_pos_of_pos ha0) (sub_pos.mpr ha1)
  linarith

lemma fReal_b_lt_b (m : ℕ) : fReal (b m) < b m := by
  unfold fReal
  rw [sin_pi_div_b]
  have hb0 : 0 < b m := lt_trans (a_pos m) (a_lt_b m)
  have hb1 : b m < 1 := b_lt_one m
  have hsq : 0 < b m ^ 2 * (1 - b m) := mul_pos (sq_pos_of_pos hb0) (sub_pos.mpr hb1)
  linarith

def V (m : ℕ) : Set unitInterval := Subtype.val ⁻¹' Ioo (a m) (b m)

lemma isOpen_V (m : ℕ) : IsOpen (V m) :=
  isOpen_Ioo.preimage continuous_subtype_val

lemma frontier_V_subset (m : ℕ) :
    ∀ x ∈ frontier (V m), x.1 = a m ∨ x.1 = b m := by
  intro x hx
  have hcl : closure (V m) ⊆ Subtype.val ⁻¹' Icc (a m) (b m) :=
    (isClosed_Icc.preimage continuous_subtype_val).closure_subset_iff.mpr
      (preimage_mono Ioo_subset_Icc_self)
  have hxcl : x.1 ∈ Icc (a m) (b m) := hcl hx.1
  have hxint : x ∉ V m := by
    rw [← (isOpen_V m).interior_eq]
    exact hx.2
  have hnot : ¬ (a m < x.1 ∧ x.1 < b m) := hxint
  rcases eq_or_lt_of_le hxcl.1 with h1 | h1
  · exact Or.inl h1.symm
  · rcases eq_or_lt_of_le hxcl.2 with h2 | h2
    · exact Or.inr h2
    · exact absurd ⟨h1, h2⟩ hnot

lemma disjoint_V : Pairwise fun m n : ℕ => Disjoint (V m) (V n) := by
  intro m n hmn
  rw [Set.disjoint_left]
  intro x hxm hxn
  rcases lt_or_gt_of_ne hmn with h | h
  · have := b_lt_a_of_lt h
    linarith [hxm.1, hxn.2]
  · have := b_lt_a_of_lt h
    linarith [hxm.2, hxn.1]

noncomputable def H (m : ℕ) : C(unitInterval × unitIntervalANR.carrier, unitIntervalANR.carrier) where
  toFun tx := ⟨(1 - tx.1.1) * (fMap tx.2).1 + tx.1.1 * p m, by
    have ht0 : 0 ≤ tx.1.1 := tx.1.2.1
    have ht1 : tx.1.1 ≤ 1 := tx.1.2.2
    have hf0 : 0 ≤ (fMap tx.2).1 := (fMap tx.2).2.1
    have hf1 : (fMap tx.2).1 ≤ 1 := (fMap tx.2).2.2
    have hp0 : 0 ≤ p m := (p_mem_Icc m).1
    have hp1 : p m ≤ 1 := (p_mem_Icc m).2
    constructor <;> nlinarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hc1 : Continuous fun tx : unitInterval × unitIntervalANR.carrier => tx.1.1 :=
      continuous_subtype_val.comp continuous_fst
    have hc2 : Continuous fun tx : unitInterval × unitIntervalANR.carrier => (fMap tx.2).1 :=
      continuous_subtype_val.comp (fMap.continuous.comp continuous_snd)
    fun_prop

lemma H_admissible (m : ℕ) (t : unitInterval) :
    Admissible (homotopySlice (H m) t) (V m) := by
  refine ⟨isOpen_V m, ?_⟩
  intro x hx hfix
  have hval : (homotopySlice (H m) t x).1 = x.1 := congrArg Subtype.val hfix
  change (1 - t.1) * fReal x.1 + t.1 * p m = x.1 at hval
  have ht0 : 0 ≤ t.1 := t.2.1
  have ht1 : t.1 ≤ 1 := t.2.2
  rcases frontier_V_subset m x hx with ha | hb
  · rw [ha] at hval
    have hfa := a_lt_fReal_a m
    have hpa := a_lt_p m
    by_cases ht : t.1 = 1
    · rw [ht] at hval; linarith
    · have htlt : 0 < 1 - t.1 := sub_pos.mpr (lt_of_le_of_ne ht1 ht)
      nlinarith
  · rw [hb] at hval
    have hfb := fReal_b_lt_b m
    have hpb := p_lt_b m
    by_cases ht : t.1 = 1
    · rw [ht] at hval; linarith
    · have htlt : 0 < 1 - t.1 := sub_pos.mpr (lt_of_le_of_ne ht1 ht)
      nlinarith

lemma homotopySlice_zero (m : ℕ) : homotopySlice (H m) 0 = fMap := by
  ext x
  apply Subtype.ext
  change (1 - (0 : unitInterval).1) * (fMap x).1 + (0 : unitInterval).1 * p m = (fMap x).1
  simp

lemma homotopySlice_one (m : ℕ) :
    homotopySlice (H m) 1 = ContinuousMap.const unitIntervalANR.carrier (pp m) := by
  ext x
  apply Subtype.ext
  change (1 - (1 : unitInterval).1) * (fMap x).1 + (1 : unitInterval).1 * p m = p m
  simp

lemma fMap_admissible_V (m : ℕ) : Admissible fMap (V m) := by
  have h0 := H_admissible m 0
  rwa [homotopySlice_zero m] at h0

lemma const_admissible_V (m : ℕ) :
    Admissible (ContinuousMap.const unitIntervalANR.carrier (pp m)) (V m) := by
  have h1 := H_admissible m 1
  rwa [homotopySlice_one m] at h1

lemma triple_eq_of_map_eq {X : CompactANR} {f g : C(X.carrier, X.carrier)}
    {U : Set X.carrier} (hf : Admissible f U) (hg : Admissible g U) (h : f = g) :
    (⟨X, f, U, hf⟩ : AdmissibleTriple) = ⟨X, g, U, hg⟩ := by
  subst h
  rfl

lemma hasIndex_V (m : ℕ) :
    HasIndex ⟨unitIntervalANR, fMap, V m, fMap_admissible_V m⟩ 1 := by
  have hH := H_admissible m
  have hrel1 : IndexRelation
      (indexSymbol ⟨unitIntervalANR, homotopySlice (H m) 0, V m, hH 0⟩ -
        indexSymbol ⟨unitIntervalANR, homotopySlice (H m) 1, V m, hH 1⟩) :=
    IndexRelation.homotopy (H m) (V m) hH
  rw [triple_eq_of_map_eq (hH 0) (fMap_admissible_V m) (homotopySlice_zero m),
      triple_eq_of_map_eq (hH 1) (const_admissible_V m) (homotopySlice_one m)] at hrel1
  have hpp : pp m ∈ V m := ⟨a_lt_p m, p_lt_b m⟩
  have hrel2 : IndexRelation
      (indexSymbol ⟨unitIntervalANR, ContinuousMap.const unitIntervalANR.carrier (pp m),
        V m, const_admissible_V m⟩ - integerSymbol 1) :=
    @IndexRelation.normalization unitIntervalANR (pp m) (V m) (const_admissible_V m) hpp
  have hm1 : _ ∈ AddSubgroup.closure {r | IndexRelation r} :=
    AddSubgroup.subset_closure hrel1
  have hm2 : _ ∈ AddSubgroup.closure {r | IndexRelation r} :=
    AddSubgroup.subset_closure hrel2
  have hadd := AddSubgroup.add_mem _ hm1 hm2
  have hsimp :
      (indexSymbol ⟨unitIntervalANR, fMap, V m, fMap_admissible_V m⟩ -
        indexSymbol ⟨unitIntervalANR, ContinuousMap.const unitIntervalANR.carrier (pp m),
          V m, const_admissible_V m⟩) +
      (indexSymbol ⟨unitIntervalANR, ContinuousMap.const unitIntervalANR.carrier (pp m),
        V m, const_admissible_V m⟩ - integerSymbol 1) =
      indexSymbol ⟨unitIntervalANR, fMap, V m, fMap_admissible_V m⟩ - integerSymbol 1 := by
    abel
  rw [hsimp] at hadd
  exact hadd

def U (N : ℕ) : Set unitIntervalANR.carrier := ⋃ i : Fin N, V i.1

lemma admissible_U (N : ℕ) : Admissible fMap (U N) := by
  refine ⟨isOpen_iUnion fun i => isOpen_V i.1, ?_⟩
  intro x hx
  have hcl_sub : closure (U N) ⊆ ⋃ i : Fin N, closure (V i.1) := by
    refine (isClosed_iUnion_of_finite fun i => isClosed_closure).closure_subset_iff.mpr ?_
    exact iUnion_mono fun i => subset_closure
  have hxcl : x ∈ ⋃ i : Fin N, closure (V i.1) := hcl_sub hx.1
  obtain ⟨i, hi⟩ := mem_iUnion.mp hxcl
  have hxnot : x ∉ interior (V i.1) := by
    rw [(isOpen_V i.1).interior_eq]
    intro hmem
    apply hx.2
    change x ∈ interior (⋃ j : Fin N, V j.1)
    rw [(isOpen_iUnion fun j : Fin N => isOpen_V j.1).interior_eq]
    exact mem_iUnion.mpr ⟨i, hmem⟩
  exact (fMap_admissible_V i.1).2 x ⟨hi, hxnot⟩

lemma hasIndex_U (N : ℕ) :
    HasIndex ⟨unitIntervalANR, fMap, U N, admissible_U N⟩ (N : ℤ) := by
  have hadd_rel : IndexRelation
      (indexSymbol ⟨unitIntervalANR, fMap, U N, admissible_U N⟩ -
        ∑ i : Fin N, indexSymbol ⟨unitIntervalANR, fMap, V i.1, fMap_admissible_V i.1⟩) :=
    @IndexRelation.additivity unitIntervalANR fMap (U N) (admissible_U N) N (fun i => V i.1)
      (fun i => fMap_admissible_V i.1) (fun i => subset_iUnion (fun j : Fin N => V j.1) i)
      (fun i j hij => disjoint_V (Fin.val_ne_of_ne hij))
      (fun x hx _ => mem_iUnion.mp hx)
  have hm1 : _ ∈ AddSubgroup.closure {r | IndexRelation r} :=
    AddSubgroup.subset_closure hadd_rel
  have hm2 : (∑ i : Fin N,
      (indexSymbol ⟨unitIntervalANR, fMap, V i.1, fMap_admissible_V i.1⟩ - integerSymbol 1)) ∈
      AddSubgroup.closure {r | IndexRelation r} :=
    AddSubgroup.sum_mem _ fun i _ => hasIndex_V i.1
  have hsum := AddSubgroup.add_mem _ hm1 hm2
  have hsimp1 :
      (∑ i : Fin N,
        (indexSymbol ⟨unitIntervalANR, fMap, V i.1, fMap_admissible_V i.1⟩ - integerSymbol 1)) =
      (∑ i : Fin N, indexSymbol ⟨unitIntervalANR, fMap, V i.1, fMap_admissible_V i.1⟩) -
        ∑ _i : Fin N, integerSymbol 1 := by
    simp only [Finset.sum_sub_distrib]
  have hsimp2 : (∑ _i : Fin N, integerSymbol 1) = integerSymbol (N : ℤ) := by
    unfold integerSymbol
    simp
  rw [hsimp1, hsimp2] at hsum
  have hcancel :
      (indexSymbol ⟨unitIntervalANR, fMap, U N, admissible_U N⟩ -
        ∑ i : Fin N, indexSymbol ⟨unitIntervalANR, fMap, V i.1, fMap_admissible_V i.1⟩) +
      ((∑ i : Fin N, indexSymbol ⟨unitIntervalANR, fMap, V i.1, fMap_admissible_V i.1⟩) -
        integerSymbol (N : ℤ)) =
      indexSymbol ⟨unitIntervalANR, fMap, U N, admissible_U N⟩ - integerSymbol (N : ℤ) := by
    abel
  rw [hcancel] at hsum
  exact hsum

end OMA.DisproofHelper

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483128.main) := by
  intro hmain
  obtain ⟨M, hM⟩ := hmain OMA.DisproofHelper.unitIntervalANR OMA.DisproofHelper.fMap
  let N : ℕ := M.toNat + 1
  have hbound := hM (OMA.DisproofHelper.U N) (OMA.DisproofHelper.admissible_U N) (N : ℤ)
    (OMA.DisproofHelper.hasIndex_U N)
  have hN : |(N : ℤ)| = (N : ℤ) := abs_of_nonneg (Int.natCast_nonneg N)
  have hMlt : M < (N : ℤ) := by
    have : M ≤ (M.toNat : ℤ) := Int.self_le_toNat M
    have : (N : ℤ) = (M.toNat : ℤ) + 1 := by push_cast [N]; rfl
    linarith
  linarith
