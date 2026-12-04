import OMAStatements.S_mo_478953
open OMA.S_mo_478953
open scoped Manifold ContDiff Cardinal
open Subgroup
open Set Cardinal
namespace AffineCounterexample

lemma large_of_hits (C : Set ℂ) (p : ℂ → ℝ) {a b : ℝ} (h : a < b)
    (hp : Ioo a b ⊆ p '' C) : 𝔠 ≤ #C := by
  rw [← Cardinal.mk_Ioo_real h]
  exact (Cardinal.mk_subtype_mono hp).trans Cardinal.mk_image_le

lemma connected_of_hits (S : Set ℂ)
    (hS : ∀ s : Set ℂ, IsCompact s → 𝔠 ≤ #s → (s ∩ S).Nonempty) :
    Dense S ∧ IsConnected S := by
  have hd : Dense S := by
    rw [dense_iff_inter_open]
    intro U hU hUne
    obtain ⟨z, hz⟩ := hUne
    obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.mp hU z hz
    let C := (fun t : ℝ => z + (t : ℂ)) '' Icc (0 : ℝ) (e / 2)
    have hC : IsCompact C :=
      isCompact_Icc.image (continuous_const.add Complex.continuous_ofReal)
    have hc : 𝔠 ≤ #C := by
      apply large_of_hits C (fun w => (w - z).re) (show (0 : ℝ) < e / 2 by positivity)
      intro t ht
      refine ⟨z + (t : ℂ), ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩, ?_⟩
      simp
    obtain ⟨w, hw, hws⟩ := hS C hC hc
    obtain ⟨t, ht, rfl⟩ := hw
    refine ⟨_, hball ?_, hws⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    linarith [ht.2]
  refine ⟨hd, hd.nonempty, ?_⟩
  intro U V hU hV hcover hSU hSV
  by_contra hn
  have huv : Disjoint U V := by
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra h
    obtain ⟨x, hx, hs⟩ := dense_iff_inter_open.mp hd (U ∩ V) (hU.inter hV)
      (Set.nonempty_iff_ne_empty.mpr h)
    exact hn ⟨x, hs, hx.1, hx.2⟩
  obtain ⟨u, _, hu⟩ := hSU
  obtain ⟨v, _, hv⟩ := hSV
  have huv' : v - u ≠ 0 := sub_ne_zero.mpr (fun e => Set.disjoint_left.mp huv (e ▸ hu) hv)
  let path (t s : ℝ) : ℂ := u + (v - u) * ((s : ℂ) + (t : ℂ) * Complex.I)
  have hcU : Continuous (fun t => path t 0) := by
    dsimp [path]
    fun_prop
  have hcV : Continuous (fun t => path t 1) := by
    dsimp [path]
    fun_prop
  have h0 : path 0 0 = u := by simp [path]
  have h1 : path 0 1 = v := by
    simp [path]
  obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.mp ((hU.preimage hcU).inter (hV.preimage hcV)) 0
    (by simpa only [mem_inter_iff, mem_preimage, h0, h1] using And.intro hu hv)
  let D := (fun p : ℝ × ℝ => path p.1 p.2) '' (Icc 0 e ×ˢ Icc 0 1)
  let C := D ∩ (U ∪ V)ᶜ
  have hC : IsCompact C := by
    apply IsCompact.inter_right _ (hU.union hV).isClosed_compl
    apply (isCompact_Icc.prod isCompact_Icc).image
    dsimp [path]
    fun_prop
  have hc : 𝔠 ≤ #C := by
    apply large_of_hits C (fun w => ((w - u) / (v - u)).im) he
    intro t ht
    have ht' : t ∈ Metric.ball (0 : ℝ) e := by
      simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2
    have htU : path t 0 ∈ U := (hb ht').1
    have htV : path t 1 ∈ V := (hb ht').2
    let P := path t '' Icc (0 : ℝ) 1
    have hP : IsPreconnected P := isPreconnected_Icc.image _ (by
      apply Continuous.continuousOn
      dsimp [path]
      fun_prop)
    have hnP : ¬ P ⊆ U ∪ V := by
      intro hp
      have hPU := hP.subset_left_of_subset_union hU hV huv hp
        ⟨path t 0, ⟨0, by simp, rfl⟩, htU⟩
      exact Set.disjoint_left.mp huv (hPU ⟨1, by simp, rfl⟩) htV
    obtain ⟨w, ⟨s, hs, rfl⟩, hw⟩ := Set.not_subset.mp hnP
    refine ⟨path t s, ⟨⟨(t, s), ⟨⟨ht.1.le, ht.2.le⟩, hs⟩, rfl⟩, hw⟩, ?_⟩
    dsimp [path]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ huv']
    simp [Complex.mul_im]
  obtain ⟨w, hwC, hwS⟩ := hS C hC hc
  exact hwC.2 (hcover hwS)

set_option maxHeartbeats 1500000 in
lemma exp_image_large (C : Set ℂ) (hC : 𝔠 ≤ #C) : 𝔠 ≤ #(Complex.exp '' C) := by
  classical
  by_contra! h
  let representative (z : Complex.exp '' C) : ℂ := z.2.choose
  have hr (z : Complex.exp '' C) : Complex.exp (representative z) = z.1 :=
    z.2.choose_spec.2
  let imagePoint (z : C) : Complex.exp '' C := ⟨Complex.exp z.1, ⟨z.1, z.2, rfl⟩⟩
  have hn (z : C) : ∃ n : ℤ, z.1 = representative (imagePoint z) +
      (n : ℂ) * (2 * ↑Real.pi * Complex.I) :=
    Complex.exp_eq_exp_iff_exists_int.mp (hr (imagePoint z)).symm
  let f (z : C) : (Complex.exp '' C) × ℤ := (imagePoint z, (hn z).choose)
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    have h₁ : imagePoint x = imagePoint y := congrArg Prod.fst he
    have h₂ : (hn x).choose = (hn y).choose := congrArg Prod.snd he
    calc
      x.1 = representative (imagePoint x) + ((hn x).choose : ℂ) *
          (2 * ↑Real.pi * Complex.I) := (hn x).choose_spec
      _ = representative (imagePoint y) + ((hn y).choose : ℂ) *
          (2 * ↑Real.pi * Complex.I) := by
        have h₃ := congrArg representative h₁
        exact congrArg₂ (· + ·) h₃
          (congrArg (fun n : ℤ => (n : ℂ) * (2 * ↑Real.pi * Complex.I)) h₂)
      _ = y.1 := (hn y).choose_spec.symm
  have hh := Cardinal.mk_le_of_injective hf
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id] at hh
  exact (not_lt_of_ge (hC.trans hh))
    (Cardinal.mul_lt_of_lt Cardinal.aleph0_lt_continuum.le h
      (Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_continuum))

open scoped IntermediateField

abbrev Stages : Type := (𝔠 : Cardinal).ord.ToType

local instance : IsWellOrder Stages (fun a b => a < b) := IsWellOrder.mk

lemma small_initial_segment (i : Stages) : #{j : Stages // j < i} < 𝔠 := by
  rw [← Ordinal.card_typein (α := Stages) (r := (· < ·)) i, ← Cardinal.lt_ord]
  simpa only [Ordinal.type_toType] using Ordinal.typein_lt_type (α := Stages) (· < ·) i

abbrev Targets := {s : Set ℂ // IsCompact s ∧ 𝔠 ≤ #s}

lemma targets_le : #Targets ≤ 𝔠 := by
  classical
  obtain ⟨B, hB, _, hb⟩ := TopologicalSpace.exists_countable_basis ℂ
  let f (s : Targets) : Set B := {v | v.1 ⊆ s.1ᶜ}
  have hf : Function.Injective f := by
    intro s t e
    apply Subtype.ext
    apply compl_injective
    apply Subset.antisymm
    · obtain ⟨A, hA, hAs⟩ := hb.open_eq_sUnion s.2.1.isClosed.isOpen_compl
      rw [hAs]
      intro x hx
      obtain ⟨a, ha, hxa⟩ := mem_sUnion.mp hx
      have hh : (⟨a, hA ha⟩ : B) ∈ f s := by
        intro y hy
        rw [hAs]
        exact mem_sUnion.mpr ⟨a, ha, hy⟩
      rw [e] at hh
      exact hh hxa
    · obtain ⟨A, hA, hAt⟩ := hb.open_eq_sUnion t.2.1.isClosed.isOpen_compl
      rw [hAt]
      intro x hx
      obtain ⟨a, ha, hxa⟩ := mem_sUnion.mp hx
      have hh : (⟨a, hA ha⟩ : B) ∈ f t := by
        intro y hy
        rw [hAt]
        exact mem_sUnion.mpr ⟨a, ha, hy⟩
      rw [← e] at hh
      exact hh hxa
  let : Countable B := hB.to_subtype
  refine (Cardinal.mk_le_of_injective hf).trans ?_
  rw [Cardinal.mk_set, Cardinal.continuum]
  exact Cardinal.power_le_power_left (by simp) Cardinal.mk_le_aleph0

lemma not_mem_simple {F : Type} [Field F] [Algebra F ℂ] {a x : ℂ}
    (ha : a ∉ range (algebraMap F ℂ)) (hx : ¬ IsAlgebraic (F⟮a⟯ : IntermediateField F ℂ) x) :
    a ∉ F⟮x⟯ := by
  intro h
  obtain ⟨r, s, hs⟩ := (IntermediateField.mem_adjoin_simple_iff F a).mp h
  let E := F⟮a⟯
  let a' : E := ⟨a, IntermediateField.mem_adjoin_of_mem F (by simp)⟩
  have ha0 : a ≠ 0 := fun h => ha ⟨0, by simp [h]⟩
  have hs0 : Polynomial.aeval x s ≠ 0 := by
    intro h0
    exact ha0 (by simp [hs, h0])
  let p : Polynomial E := r.map (algebraMap F E) -
    Polynomial.C a' * s.map (algebraMap F E)
  have heval : Polynomial.aeval x p = 0 := by
    simp [p, a', Polynomial.aeval_map_algebraMap, sub_eq_zero, mul_comm a]
    simpa only [mul_comm a] using ((eq_div_iff hs0).mp hs).symm
  have hp := not_not.mp (fun hnp : p ≠ 0 => hx ⟨p, hnp, heval⟩)
  have hs' : s ≠ 0 := by
    intro e
    apply hs0
    simp [e]
  have hc := Polynomial.leadingCoeff_ne_zero.mpr hs'
  have he := congrArg (fun q : Polynomial E => q.coeff s.natDegree) hp
  simp only [p, Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_C_mul,
    Polynomial.coeff_zero, sub_eq_zero, Polynomial.coeff_natDegree] at he
  have hh := congrArg (algebraMap E ℂ) he
  simp only [map_mul, IntermediateField.algebraMap_apply, a'] at hh
  refine ha ⟨r.coeff s.natDegree / s.leadingCoeff, ?_⟩
  rw [map_div₀, div_eq_iff ((map_ne_zero (algebraMap F ℂ)).2 hc)]
  exact hh

lemma small_algebraic {s : Set ℂ} (hs : #s < 𝔠) :
    #(algebraicClosure (IntermediateField.adjoin ℚ s) ℂ) < 𝔠 := by
  let F := IntermediateField.adjoin ℚ s
  have hF : #F < 𝔠 :=
    (IntermediateField.cardinalMk_adjoin_le ℚ s).trans_lt
      (max_lt (max_lt (Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_continuum) hs)
        Cardinal.aleph0_lt_continuum)
  exact (Algebra.IsAlgebraic.cardinalMk_le_max F (algebraicClosure F ℂ)).trans_lt
    (max_lt hF Cardinal.aleph0_lt_continuum)

lemma exists_stage_point (T : Stages → Targets) (i : Stages)
    (f : {j : Stages // j < i} → ℂ) :
    ∃ x ∈ (T i).1, x ∉ algebraicClosure (IntermediateField.adjoin ℚ (insert Complex.I (range f))) ℂ := by
  have hs : #↑(insert Complex.I (range f)) < 𝔠 := by
    apply Cardinal.mk_insert_le.trans_lt
    exact Cardinal.add_lt_of_lt Cardinal.aleph0_lt_continuum.le
      (Cardinal.mk_range_le.trans_lt (small_initial_segment i))
      (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum)
  by_contra! h
  exact (not_lt_of_ge ((T i).2.2.trans (Cardinal.mk_subtype_mono h))) (small_algebraic hs)

noncomputable def stagePoint (T : Stages → Targets) : Stages → ℂ :=
  (IsWellFounded.wf : WellFounded (fun a b : Stages => a < b)).fix
    (fun i f => (exists_stage_point T i (fun j => f j.1 j.2)).choose)

lemma stagePoint_spec (T : Stages → Targets) (i : Stages) :
    stagePoint T i ∈ (T i).1 ∧ stagePoint T i ∉ algebraicClosure
      (IntermediateField.adjoin ℚ (insert Complex.I (stagePoint T '' Iio i))) ℂ := by
  rw [Set.image_eq_range]
  have h : stagePoint T i = (exists_stage_point T i (fun j => stagePoint T j.1)).choose := by
    conv_lhs => rw [stagePoint, WellFounded.fix_eq]
    rfl
  rw [h]
  exact (exists_stage_point T i (fun j => stagePoint T j.1)).choose_spec

lemma adjoin_image_mono (f : Stages → ℂ) {s t : Set Stages} (h : s ⊆ t) :
    IntermediateField.adjoin ℚ (f '' s) ≤ IntermediateField.adjoin ℚ (f '' t) :=
  IntermediateField.adjoin_le_iff.mpr (fun _ hx =>
    IntermediateField.mem_adjoin_of_mem ℚ (Set.image_mono h hx))

lemma adjoin_bounded (f : Stages → ℂ) {s : Set Stages} (hs : s.Nonempty)
    {x : ℂ} (hx : x ∈ IntermediateField.adjoin ℚ (f '' s)) :
    ∃ j ∈ s, x ∈ IntermediateField.adjoin ℚ (f '' Iic j) := by
  let F (j : Stages) := IntermediateField.adjoin ℚ (f '' Iic j)
  have both {x y : ℂ} (hx : ∃ j ∈ s, x ∈ F j) (hy : ∃ j ∈ s, y ∈ F j) :
      ∃ j ∈ s, x ∈ F j ∧ y ∈ F j := by
    obtain ⟨i, hi, hxi⟩ := hx
    obtain ⟨j, hj, hyj⟩ := hy
    rcases le_total i j with hij | hji
    · exact ⟨j, hj, adjoin_image_mono f (Iic_subset_Iic.mpr hij) hxi, hyj⟩
    · exact ⟨i, hi, hxi, adjoin_image_mono f (Iic_subset_Iic.mpr hji) hyj⟩
  apply IntermediateField.adjoin_induction ℚ (p := fun y _ => ∃ j ∈ s, y ∈ F j) _ _ _ _ _ hx
  · rintro _ ⟨j, hj, rfl⟩
    exact ⟨j, hj, IntermediateField.mem_adjoin_of_mem ℚ ⟨j, Set.mem_Iic.mpr le_rfl, rfl⟩⟩
  · intro q
    obtain ⟨j, hj⟩ := hs
    exact ⟨j, hj, (F j).algebraMap_mem q⟩
  · intro x y _ _ hx hy
    obtain ⟨j, hj, hx, hy⟩ := both hx hy
    exact ⟨j, hj, (F j).add_mem hx hy⟩
  · rintro x _ ⟨j, hj, hx⟩
    exact ⟨j, hj, (F j).inv_mem hx⟩
  · intro x y _ _ hx hy
    obtain ⟨j, hj, hx, hy⟩ := both hx hy
    exact ⟨j, hj, (F j).mul_mem hx hy⟩

lemma imaginary_not_rational : Complex.I ∉ range (algebraMap ℚ ℂ) := by
  rintro ⟨q, hq⟩
  change (q : ℂ) = Complex.I at hq
  have hh := congrArg Complex.im hq
  exact zero_ne_one (by simpa only [Complex.ratCast_im, Complex.I_im] using hh)

lemma initial_omits_imaginary (T : Stages → Targets) (i : Stages) :
    Complex.I ∉ IntermediateField.adjoin ℚ (stagePoint T '' Iic i) := by
  induction i using (IsWellFounded.wf : WellFounded (fun a b : Stages => a < b)).induction with
  | h i ih =>
    let f := stagePoint T
    let P := IntermediateField.adjoin ℚ (f '' Iio i)
    have hP : Complex.I ∉ P := by
      intro h
      by_cases hs : (Iio i).Nonempty
      · obtain ⟨j, hj, hh⟩ := adjoin_bounded f hs h
        exact ih j hj hh
      · have he : Iio i = ∅ := Set.not_nonempty_iff_eq_empty.mp hs
        have hh : Complex.I ∈ (⊥ : IntermediateField ℚ ℂ) := by
          simpa [P, he, IntermediateField.adjoin_empty] using h
        exact imaginary_not_rational (IntermediateField.mem_bot.mp hh)
    have he (a : ℂ) :
        (IntermediateField.adjoin P {a}).restrictScalars ℚ =
          IntermediateField.adjoin ℚ (insert a (f '' Iio i)) := by
      calc
        _ = IntermediateField.adjoin ℚ ((f '' Iio i) ∪ {a}) :=
          IntermediateField.adjoin_adjoin_left ℚ (f '' Iio i) {a}
        _ = _ := by rw [Set.union_singleton]
    have ht : ¬ IsAlgebraic (P⟮Complex.I⟯ : IntermediateField P ℂ) (f i) := by
      intro hh
      have hh' : f i ∈ algebraicClosure ((P⟮Complex.I⟯).restrictScalars ℚ) ℂ :=
        mem_algebraicClosure_iff.mpr hh
      rw [he] at hh'
      exact (stagePoint_spec T i).2 hh'
    have hnot : Complex.I ∉ P⟮f i⟯ := not_mem_simple
      (fun ⟨z, hz⟩ => hP (show Complex.I ∈ P from hz ▸ z.2)) ht
    have himage : f '' Iic i = insert (f i) (f '' Iio i) := by
      ext z
      constructor
      · rintro ⟨j, hj, rfl⟩
        rcases le_iff_eq_or_lt.mp (mem_Iic.mp hj) with rfl | hj
        · exact Or.inl rfl
        · exact Or.inr ⟨j, hj, rfl⟩
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨i, mem_Iic.mpr le_rfl, rfl⟩
        · exact ⟨j, mem_Iic.mpr (mem_Iio.mp hj).le, rfl⟩
    change Complex.I ∉ IntermediateField.adjoin ℚ (f '' Iic i)
    rw [himage, ← he]
    exact hnot

lemma exists_field (hne : Nonempty Targets) :
    ∃ K : Subfield ℂ, Complex.I ∉ K ∧
      ∀ s : Set ℂ, IsCompact s → 𝔠 ≤ #s → (s ∩ (K : Set ℂ)).Nonempty := by
  classical
  have hcard : #Targets ≤ #Stages := by
    rw [show #Stages = 𝔠 from Cardinal.mk_ord_toType _]
    exact targets_le
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hcard
  let T : Stages → Targets := Function.invFun e
  have hT : Function.Surjective T := (Function.leftInverse_invFun e.injective).surjective
  let f := stagePoint T
  let K := IntermediateField.adjoin ℚ (range f)
  refine ⟨K.toSubfield, ?_, ?_⟩
  · intro h
    obtain ⟨j, _, hj⟩ := adjoin_bounded f (s := univ) (show (Set.univ : Set Stages).Nonempty from ⟨e hne.some, Set.mem_univ _⟩)
      (by simpa only [Set.image_univ] using (show Complex.I ∈ K from h))
    exact initial_omits_imaginary T j hj
  · intro s hs hc
    obtain ⟨i, hi⟩ := hT ⟨s, hs, hc⟩
    have hp := (stagePoint_spec T i).1
    rw [hi] at hp
    exact ⟨f i, hp, IntermediateField.mem_adjoin_of_mem ℚ ⟨i, rfl⟩⟩

abbrev Space := EuclideanSpace ℝ (Fin 4)

noncomputable def coords : Space ≃L[ℝ] (ℂ × ℂ) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp [finrank_euclideanSpace, Module.finrank_prod, Complex.finrank_real_complex])

noncomputable def affineMul (u v : ℂ × ℂ) : ℂ × ℂ :=
  (u.1 + Complex.exp u.2 * v.1, u.2 + v.2)

noncomputable def affineInv (u : ℂ × ℂ) : ℂ × ℂ :=
  (-(Complex.exp (-u.2) * u.1), -u.2)

noncomputable local instance affineGroup : Group Space where
  mul x y := coords.symm (affineMul (coords x) (coords y))
  one := coords.symm (0, 0)
  inv x := coords.symm (affineInv (coords x))
  mul_assoc x y z := by
    change coords.symm (affineMul (coords (coords.symm (affineMul (coords x) (coords y)))) (coords z)) =
      coords.symm (affineMul (coords x) (coords (coords.symm (affineMul (coords y) (coords z)))))
    simp [affineMul, Complex.exp_add, add_assoc, mul_add, mul_assoc]
  one_mul x := by
    change coords.symm (affineMul (coords (coords.symm (0, 0))) (coords x)) = x
    simp [affineMul]
  mul_one x := by
    change coords.symm (affineMul (coords x) (coords (coords.symm (0, 0)))) = x
    simp [affineMul]
  inv_mul_cancel x := by
    change coords.symm (affineMul (coords (coords.symm (affineInv (coords x)))) (coords x)) =
      coords.symm (0, 0)
    simp [affineInv, affineMul]

@[simp] lemma coords_mul (x y : Space) :
    coords (x * y) = affineMul (coords x) (coords y) := coords.apply_symm_apply _
@[simp] lemma coords_one : coords (1 : Space) = (0, 0) := coords.apply_symm_apply _
@[simp] lemma coords_inv (x : Space) :
    coords x⁻¹ = affineInv (coords x) := coords.apply_symm_apply _

lemma affineMul_smooth : ContDiff ℝ ∞ (fun p : (ℂ × ℂ) × (ℂ × ℂ) =>
    affineMul p.1 p.2) := by
  dsimp [affineMul]
  exact ((contDiff_fst.comp contDiff_fst).add
    ((Complex.contDiff_exp.comp (contDiff_snd.comp contDiff_fst)).mul
      (contDiff_fst.comp contDiff_snd))).prodMk
    ((contDiff_snd.comp contDiff_fst).add (contDiff_snd.comp contDiff_snd))

lemma affineInv_smooth : ContDiff ℝ ∞ affineInv := by
  change ContDiff ℝ ∞ (fun u : ℂ × ℂ => (-(Complex.exp (-u.2) * u.1), -u.2))
  exact (((Complex.contDiff_exp.comp contDiff_snd.neg).mul contDiff_fst).neg).prodMk
    contDiff_snd.neg

noncomputable local instance affineLieGroup : LieGroup (𝓡 4) ∞ Space where
  contMDiff_mul := by
    have h : ContDiff ℝ ∞ (fun p : Space × Space => p.1 * p.2) :=
      coords.symm.contDiff.comp
        (affineMul_smooth.comp ((coords.contDiff.comp contDiff_fst).prodMk
          (coords.contDiff.comp contDiff_snd)))
    have hid : ContMDiff ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, Space × Space) ∞
        (id : Space × Space → Space × Space) :=
      (contMDiff_prod_module_iff _).2 ⟨contMDiff_fst, contMDiff_snd⟩
    exact h.contMDiff.comp hid
  contMDiff_inv := by
    apply ContDiff.contMDiff
    exact coords.symm.contDiff.comp (affineInv_smooth.comp coords.contDiff)

noncomputable def subgroupFor (K : Subfield ℂ) : Subgroup Space where
  carrier := {x | (coords x).1 ∈ K ∧ Complex.exp (coords x).2 ∈ K}
  one_mem' := by simp
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    change (coords (x * y)).1 ∈ K ∧ Complex.exp (coords (x * y)).2 ∈ K
    rw [coords_mul]
    exact ⟨K.add_mem hx (K.mul_mem hx' hy), by
      simpa [affineMul, Complex.exp_add] using K.mul_mem hx' hy'⟩
  inv_mem' := by
    rintro x ⟨hx, hx'⟩
    change (coords x⁻¹).1 ∈ K ∧ Complex.exp (coords x⁻¹).2 ∈ K
    rw [coords_inv]
    have h := K.inv_mem hx'
    rw [← Complex.exp_neg] at h
    exact ⟨K.neg_mem (K.mul_mem h hx), h⟩

lemma subgroupFor_self_normalizing (K : Subfield ℂ) :
    normalizer (subgroupFor K : Set Space) = subgroupFor K := by
  apply le_antisymm _ (fun _ hx => le_normalizer hx)
  intro x hx
  have conj (u : ℂ × ℂ) (hu : u.1 ∈ K ∧ Complex.exp u.2 ∈ K) :
      (affineMul (affineMul (coords x) u) (affineInv (coords x))).1 ∈ K := by
    have hh := (mem_normalizer_iff.mp hx (coords.symm u)).mp
      (show coords.symm u ∈ subgroupFor K by
        change (coords (coords.symm u)).1 ∈ K ∧ Complex.exp (coords (coords.symm u)).2 ∈ K
        rwa [coords.apply_symm_apply])
    change (coords (x * coords.symm u * x⁻¹)).1 ∈ K ∧ _ at hh
    simpa only [coords_mul, coords_inv, coords.apply_symm_apply] using hh.1
  have hscale : Complex.exp (coords x).2 ∈ K := by
    simpa [affineMul, affineInv, ← mul_assoc, ← Complex.exp_add] using
      conj (1, 0) (by simp)
  have he : Complex.exp ((Real.log 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hb := conj (0, (Real.log 2 : ℝ)) (by
    change (0 : ℂ) ∈ K ∧ Complex.exp (↑(Real.log 2) : ℂ) ∈ K
    rw [he]
    exact ⟨K.zero_mem, by simpa only [one_add_one_eq_two] using K.add_mem K.one_mem K.one_mem⟩)
  have hcancel : Complex.exp ((coords x).2 + (Real.log 2 : ℝ)) *
      Complex.exp (-(coords x).2) = 2 := by
    rw [← Complex.exp_add, add_right_comm, add_neg_cancel, zero_add, he]
  simp only [affineMul, affineInv, mul_zero, add_zero, mul_neg,
    ← mul_assoc, hcancel] at hb
  have hh : (coords x).1 - 2 * (coords x).1 = -(coords x).1 := by ring
  change (coords x).1 + -(2 * (coords x).1) ∈ K at hb
  rw [← sub_eq_add_neg, hh] at hb
  exact ⟨by simpa using K.neg_mem hb, hscale⟩

lemma targets_nonempty : Nonempty Targets := by
  let C := (fun t : ℝ => (t : ℂ)) '' Icc (0 : ℝ) 1
  refine ⟨⟨C, isCompact_Icc.image Complex.continuous_ofReal, ?_⟩⟩
  apply large_of_hits C Complex.re (by norm_num : (0 : ℝ) < 1)
  intro t ht
  exact ⟨(t : ℂ), ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩, Complex.ofReal_re t⟩

lemma counterexample : ∃ H : Subgroup Space, IsConnected (H : Set Space) ∧
    Finite (normalizer H ⧸ H.subgroupOf (normalizer H)) ∧ ¬ IsClosed (H : Set Space) := by
  obtain ⟨K, hI, hK⟩ := exists_field targets_nonempty
  have hE : ∀ s : Set ℂ, IsCompact s → 𝔠 ≤ #s →
      (s ∩ (Complex.exp ⁻¹' (K : Set ℂ))).Nonempty := by
    intro s hc hs
    obtain ⟨z, ⟨w, hw, rfl⟩, hz⟩ :=
      hK (Complex.exp '' s) (hc.image Complex.continuous_exp) (exp_image_large s hs)
    exact ⟨w, hw, hz⟩
  obtain ⟨hdK, hcK⟩ := connected_of_hits (K : Set ℂ) hK
  obtain ⟨hdE, hcE⟩ := connected_of_hits _ hE
  let H := subgroupFor K
  let P := (K : Set ℂ) ×ˢ (Complex.exp ⁻¹' (K : Set ℂ))
  have hpre : (H : Set Space) = coords.toHomeomorph ⁻¹' P := rfl
  refine ⟨H, ?_, ?_, ?_⟩
  · rw [hpre, ← Homeomorph.image_symm]
    exact (hcK.prod hcE).image _ coords.toHomeomorph.symm.continuous.continuousOn
  · have hn := subgroupFor_self_normalizing K
    have ht : H.subgroupOf (normalizer H) = ⊤ := by
      apply top_unique
      intro x _
      change (x : Space) ∈ H
      exact (le_of_eq hn) x.2
    exact @Finite.of_subsingleton _ (QuotientGroup.subsingleton_iff.mpr ht)
  · intro hc
    have hcl : IsClosed P := coords.toHomeomorph.isClosed_preimage.mp (hpre ▸ hc)
    have hall : P = Set.univ := hcl.closure_eq.symm.trans (hdK.prod hdE).closure_eq
    have hh : (Complex.I, (0 : ℂ)) ∈ P := hall.symm ▸ Set.mem_univ _
    exact hI hh.1

end AffineCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478953.main) := by
  intro h
  let : Group AffineCounterexample.Space := AffineCounterexample.affineGroup
  let : LieGroup (𝓡 4) ∞ AffineCounterexample.Space := AffineCounterexample.affineLieGroup
  obtain ⟨H, hc, hf, hn⟩ := AffineCounterexample.counterexample
  exact hn (h 4 AffineCounterexample.Space H hc hf)
