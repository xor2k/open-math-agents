import OMAStatements.S_mo_255850

open OMA.S_mo_255850 Topology

namespace OMA.P255850

abbrev NZ := {v : Fin 2 → ℂ // v ≠ 0}

noncomputable def q (v : NZ) : P1 := Projectivization.mk ℂ v.1 v.2

theorem q_cont : Continuous q := continuous_coinduced_rng

theorem q_surj : Function.Surjective q := fun l => ⟨⟨l.rep, l.rep_nonzero⟩, l.mk_rep⟩

theorem q_eq {v w : NZ} : q v = q w ↔ ∃ c : ℂˣ, c • w.1 = v.1 := Projectivization.mk_eq_mk_iff ℂ _ _ _ _

theorem q_open : IsOpenMap q := by
  intro U hU
  change IsOpen (q ⁻¹' (q '' U))
  have : q ⁻¹' (q '' U) = ⋃ c : ℂˣ, (fun v : NZ => (⟨c • v.1, (smul_ne_zero_iff_ne c).2 v.2⟩ : NZ)) ⁻¹' U := by
    ext v
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨w, hw, h⟩
      obtain ⟨c, hc⟩ := q_eq.1 h
      refine ⟨c, ?_⟩
      have : (⟨c • v.1, (smul_ne_zero_iff_ne c).2 v.2⟩ : NZ) = w := Subtype.ext hc
      rwa [this]
    · rintro ⟨c, hc⟩
      exact ⟨_, hc, q_eq.2 ⟨c, rfl⟩⟩
  rw [this]
  refine isOpen_iUnion fun c => hU.preimage ?_
  exact Continuous.subtype_mk (continuous_subtype_val.const_smul c) _

theorem q_quot : IsOpenQuotientMap q := ⟨q_surj, q_cont, q_open⟩

instance : CompactSpace P1 := by
  have h : IsCompact (Metric.sphere (0 : Fin 2 → ℂ) 1) := isCompact_sphere _ _
  haveI : CompactSpace (Metric.sphere (0 : Fin 2 → ℂ) 1) := isCompact_iff_compactSpace.1 h
  let j : Metric.sphere (0 : Fin 2 → ℂ) 1 → P1 := fun v =>
    q ⟨v.1, fun h0 => by have := v.2; rw [mem_sphere_zero_iff_norm, h0, norm_zero] at this; exact zero_ne_one this⟩
  have hj : Continuous j := q_cont.comp (Continuous.subtype_mk continuous_subtype_val _)
  have hs : Function.Surjective j := by
    intro l
    obtain ⟨v, rfl⟩ := q_surj l
    have hn : ‖v.1‖ ≠ 0 := norm_ne_zero_iff.2 v.2
    have hc : ((‖v.1‖ : ℂ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn)
    refine ⟨⟨((‖v.1‖ : ℂ))⁻¹ • v.1, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hn]
    · exact q_eq.2 ⟨Units.mk0 _ hc, rfl⟩
  exact hs.compactSpace hj

/-- The incidence relation for a vector. -/
def Inc (p : C3 × ℂ) (v : Fin 2 → ℂ) : Prop :=
  p.1.1 * v 1 = (p.2 - p.1.2.2) * v 0 ∧ (p.2 + p.1.2.2) * v 1 = p.1.2.1 * v 0

theorem inc_smul {p : C3 × ℂ} {v : Fin 2 → ℂ} (h : Inc p v) (c : ℂ) : Inc p (c • v) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * h1
  · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * h2

def InR (r : (C3 × ℂ) × P1) : Prop := fam r.1.1 = r.1.2 ^ 2 ∧ ∀ (v : Fin 2 → ℂ) (hv : v ≠ 0),
  Projectivization.mk ℂ v hv = r.2 → r.1.1.1 * v 1 = (r.1.2 - r.1.1.2.2) * v 0 ∧
    (r.1.2 + r.1.1.2.2) * v 1 = r.1.1.2.1 * v 0

theorem inR_iff (p : C3 × ℂ) (v : NZ) : InR (p, q v) ↔ fam p.1 = p.2 ^ 2 ∧ Inc p v.1 := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2 v.1 v.2 rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun w hw h => ?_⟩
    obtain ⟨c, hc⟩ := (q_eq (v := ⟨w, hw⟩) (w := v)).1 h
    have := inc_smul h2 (c : ℂ)
    have e : (c : ℂ) • v.1 = w := hc
    rw [e] at this
    exact this

theorem fam_cont : Continuous fam := by unfold fam; fun_prop

theorem closed_R : IsClosed {r : (C3 × ℂ) × P1 | InR r} := by
  have hq : IsOpenQuotientMap (Prod.map (id : C3 × ℂ → C3 × ℂ) q) := IsOpenQuotientMap.id.prodMap q_quot
  rw [← hq.isQuotientMap.isClosed_preimage]
  have : (Prod.map (id : C3 × ℂ → C3 × ℂ) q) ⁻¹' {r | InR r} =
      {r : (C3 × ℂ) × NZ | fam r.1.1 = r.1.2 ^ 2} ∩ ({r | r.1.1.1 * r.2.1 1 = (r.1.2 - r.1.1.2.2) * r.2.1 0} ∩
        {r | (r.1.2 + r.1.1.2.2) * r.2.1 1 = r.1.1.2.1 * r.2.1 0}) := by
    ext ⟨p, v⟩; exact inR_iff p v
  rw [this]
  have c0 : Continuous fun r : (C3 × ℂ) × NZ => r.2.1 0 := (continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)
  have c1 : Continuous fun r : (C3 × ℂ) × NZ => r.2.1 1 := (continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd)
  refine (isClosed_eq (fam_cont.comp (by fun_prop)) (by fun_prop)).inter ((isClosed_eq ?_ ?_).inter (isClosed_eq ?_ ?_))
  · exact (by fun_prop : Continuous fun r : (C3 × ℂ) × NZ => r.1.1.1).mul c1
  · exact (by fun_prop : Continuous fun r : (C3 × ℂ) × NZ => r.1.2 - r.1.1.2.2).mul c0
  · exact (by fun_prop : Continuous fun r : (C3 × ℂ) × NZ => r.1.2 + r.1.1.2.2).mul c1
  · exact (by fun_prop : Continuous fun r : (C3 × ℂ) × NZ => r.1.1.2.1).mul c0

theorem proper_base : IsProperMap fun r : R => r.1.1 :=
  isProperMap_fst_of_compactSpace.comp (IsClosed.isClosedEmbedding_subtypeVal closed_R).isProperMap

theorem toW_cont : Continuous toW := Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _

theorem toW_proper : IsProperMap toW :=
  isProperMap_of_comp_of_inj (g := (Subtype.val : W → C3 × ℂ)) toW_cont continuous_subtype_val proper_base
    Subtype.val_injective

/-! ### Slopes -/

noncomputable def slope (i j : Fin 2) (l : P1) : ℂ := l.rep i / l.rep j

theorem slope_q (i j : Fin 2) (v : NZ) : slope i j (q v) = v.1 i / v.1 j := by
  obtain ⟨c, hc⟩ := (q_eq (v := ⟨(q v).rep, (q v).rep_nonzero⟩) (w := v)).1 (q v).mk_rep
  have h : ∀ k, (q v).rep k = (c : ℂ) * v.1 k := fun k => (congrFun hc k).symm
  rw [slope, h, h, mul_div_mul_left _ _ c.ne_zero]

def U (j : Fin 2) : Set P1 := {l | l.rep j ≠ 0}

theorem q_mem_U (j : Fin 2) (v : NZ) : q v ∈ U j ↔ v.1 j ≠ 0 := by
  obtain ⟨c, hc⟩ := (q_eq (v := ⟨(q v).rep, (q v).rep_nonzero⟩) (w := v)).1 (q v).mk_rep
  have h : ∀ k, (q v).rep k = (c : ℂ) * v.1 k := fun k => (congrFun hc k).symm
  change (q v).rep j ≠ 0 ↔ _
  rw [h, mul_ne_zero_iff]; exact ⟨fun h => h.2, fun h => ⟨c.ne_zero, h⟩⟩

theorem U_pre (j : Fin 2) : q ⁻¹' U j = {v : NZ | v.1 j ≠ 0} := by ext v; exact q_mem_U j v

theorem U_open (j : Fin 2) : IsOpen (U j) := by
  rw [← q_quot.isQuotientMap.isOpen_preimage, U_pre]
  exact isOpen_ne_fun ((continuous_apply j).comp continuous_subtype_val) continuous_const

theorem slope_cont (i j : Fin 2) : ContinuousOn (slope i j) (U j) := by
  refine (q_quot.isQuotientMap.continuousOn_isOpen_iff (U_open j)).2 ?_
  rw [U_pre]
  have : slope i j ∘ q = fun v : NZ => v.1 i / v.1 j := funext fun v => slope_q i j v
  rw [this]
  exact ContinuousOn.div ((continuous_apply i).comp continuous_subtype_val).continuousOn
    ((continuous_apply j).comp continuous_subtype_val).continuousOn fun v hv => hv

/-! ### Charts -/

def vA (a : ℂ) : NZ := ⟨![a, 1], fun h => one_ne_zero (congrFun h 1)⟩
def vB (b : ℂ) : NZ := ⟨![1, b], fun h => one_ne_zero (congrFun h 0)⟩

theorem vA_cont : Continuous vA := Continuous.subtype_mk (by fun_prop) _
theorem vB_cont : Continuous vB := Continuous.subtype_mk (by fun_prop) _

noncomputable def phi (c : ℂ × ℂ × ℂ) : R := ⟨(((c.1 * (2 * c.2.2 - c.1 * c.2.1), c.2.1, c.1 * c.2.1 - c.2.2), c.2.2), q (vA c.1)), by
  refine (inR_iff _ _).2 ⟨?_, ?_, ?_⟩
  · simp only [fam]; ring
  · simp only [vA, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · simp only [vA, Matrix.cons_val_zero, Matrix.cons_val_one]; ring⟩

noncomputable def psi (c : ℂ × ℂ × ℂ) : R := ⟨(((c.2.1, c.1 * (2 * c.2.2 - c.1 * c.2.1), c.2.2 - c.1 * c.2.1), c.2.2), q (vB c.1)), by
  refine (inR_iff _ _).2 ⟨?_, ?_, ?_⟩
  · simp only [fam]; ring
  · simp only [vB, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · simp only [vB, Matrix.cons_val_zero, Matrix.cons_val_one]; ring⟩

theorem phi_cont : Continuous phi :=
  Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (q_cont.comp (vA_cont.comp continuous_fst))) _
theorem psi_cont : Continuous psi :=
  Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (q_cont.comp (vB_cont.comp continuous_fst))) _

theorem rep_A {v : NZ} (h : v.1 1 ≠ 0) : q v = q (vA (v.1 0 / v.1 1)) := by
  refine q_eq.2 ⟨Units.mk0 _ h, ?_⟩
  funext i
  change v.1 1 * (![v.1 0 / v.1 1, 1] : Fin 2 → ℂ) i = v.1 i
  fin_cases i
  · exact mul_div_cancel₀ _ h
  · exact mul_one _
theorem rep_B {v : NZ} (h : v.1 0 ≠ 0) : q v = q (vB (v.1 1 / v.1 0)) := by
  refine q_eq.2 ⟨Units.mk0 _ h, ?_⟩
  funext i
  change v.1 0 * (![1, v.1 1 / v.1 0] : Fin 2 → ℂ) i = v.1 i
  fin_cases i
  · exact mul_one _
  · exact mul_div_cancel₀ _ h

noncomputable def eA : OpenPartialHomeomorph (ℂ × ℂ × ℂ) R where
  toFun := phi
  invFun r := (slope 0 1 r.1.2, r.1.1.1.2.1, r.1.1.2)
  source := Set.univ
  target := {r | r.1.2 ∈ U 1}
  map_source' c _ := (q_mem_U 1 _).2 (by simp [vA])
  map_target' _ _ := trivial
  left_inv' c _ := by
    change (slope 0 1 (q (vA c.1)), c.2.1, c.2.2) = c
    rw [slope_q]; simp [vA]
  right_inv' := by
    rintro ⟨⟨⟨⟨x, y, w⟩, s⟩, l⟩, hr⟩ hl
    obtain ⟨v, rfl⟩ := q_surj l
    have h1 : v.1 1 ≠ 0 := (q_mem_U 1 v).1 hl
    have hi := ((inR_iff _ _).1 hr).2
    obtain ⟨i1, i2⟩ := hi
    simp only at i1 i2
    apply Subtype.ext
    change (((slope 0 1 (q v) * (2 * s - slope 0 1 (q v) * y), y, slope 0 1 (q v) * y - s), s),
      q (vA (slope 0 1 (q v)))) = (((x, y, w), s), q v)
    rw [slope_q, ← rep_A h1]
    have ew : v.1 0 / v.1 1 * y - s = w := by field_simp; linear_combination -i2
    have ex : v.1 0 / v.1 1 * (2 * s - v.1 0 / v.1 1 * y) = x := by
      have : 2 * s - v.1 0 / v.1 1 * y = s - w := by linear_combination -ew
      rw [this]; field_simp; linear_combination -i1
    rw [ew, ex]
  open_source := isOpen_univ
  open_target := (U_open 1).preimage (continuous_snd.comp continuous_subtype_val)
  continuousOn_toFun := phi_cont.continuousOn
  continuousOn_invFun := by
    refine ContinuousOn.prodMk ?_ (Continuous.continuousOn (by fun_prop))
    exact (slope_cont 0 1).comp (continuous_snd.comp continuous_subtype_val).continuousOn fun r hr => hr

noncomputable def eB : OpenPartialHomeomorph (ℂ × ℂ × ℂ) R where
  toFun := psi
  invFun r := (slope 1 0 r.1.2, r.1.1.1.1, r.1.1.2)
  source := Set.univ
  target := {r | r.1.2 ∈ U 0}
  map_source' c _ := (q_mem_U 0 _).2 (by simp [vB])
  map_target' _ _ := trivial
  left_inv' c _ := by
    change (slope 1 0 (q (vB c.1)), c.2.1, c.2.2) = c
    rw [slope_q]; simp [vB]
  right_inv' := by
    rintro ⟨⟨⟨⟨x, y, w⟩, s⟩, l⟩, hr⟩ hl
    obtain ⟨v, rfl⟩ := q_surj l
    have h1 : v.1 0 ≠ 0 := (q_mem_U 0 v).1 hl
    have hi := ((inR_iff _ _).1 hr).2
    obtain ⟨i1, i2⟩ := hi
    simp only at i1 i2
    apply Subtype.ext
    change (((x, slope 1 0 (q v) * (2 * s - slope 1 0 (q v) * x), s - slope 1 0 (q v) * x), s),
      q (vB (slope 1 0 (q v)))) = (((x, y, w), s), q v)
    rw [slope_q, ← rep_B h1]
    have ew : s - v.1 1 / v.1 0 * x = w := by field_simp; linear_combination -i1
    have ex : v.1 1 / v.1 0 * (2 * s - v.1 1 / v.1 0 * x) = y := by
      have : 2 * s - v.1 1 / v.1 0 * x = s + w := by linear_combination ew
      rw [this]; field_simp; linear_combination i2
    rw [ew, ex]
  open_source := isOpen_univ
  open_target := (U_open 0).preimage (continuous_snd.comp continuous_subtype_val)
  continuousOn_toFun := psi_cont.continuousOn
  continuousOn_invFun := by
    refine ContinuousOn.prodMk ?_ (Continuous.continuousOn (by fun_prop))
    exact (slope_cont 1 0).comp (continuous_snd.comp continuous_subtype_val).continuousOn fun r hr => hr

/-! ### Fibres -/

theorem exists_line (p : C3 × ℂ) (h : fam p.1 = p.2 ^ 2) : ∃ l, InR (p, l) := by
  obtain ⟨⟨x, y, w⟩, s⟩ := p
  simp only [fam] at h
  by_cases h1 : x = 0 ∧ s - w = 0
  · by_cases h2 : s + w = 0 ∧ y = 0
    · refine ⟨q (vA 0), (inR_iff _ _).2 ⟨h, ?_, ?_⟩⟩
      · simp only [h1.1, h1.2]; ring
      · simp only [h2.1, h2.2]; ring
    · have hv : (![s + w, y] : Fin 2 → ℂ) ≠ 0 := fun h0 => h2 ⟨congrFun h0 0, congrFun h0 1⟩
      refine ⟨q ⟨_, hv⟩, (inR_iff _ _).2 ⟨h, ?_, ?_⟩⟩
      · simp only [h1.1, h1.2]; ring
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · have hv : (![x, s - w] : Fin 2 → ℂ) ≠ 0 := fun h0 => h1 ⟨congrFun h0 0, congrFun h0 1⟩
    refine ⟨q ⟨_, hv⟩, (inR_iff _ _).2 ⟨h, ?_, ?_⟩⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination -h

theorem prop_of_det {v w : NZ} (h : v.1 0 * w.1 1 = v.1 1 * w.1 0) : q v = q w := by
  by_cases h1 : w.1 1 = 0
  · have h0 : w.1 0 ≠ 0 := fun h0 => w.2 (by funext i; fin_cases i; exacts [h0, h1])
    have h2 : v.1 1 = 0 := by
      rw [h1, mul_zero] at h; exact (mul_eq_zero.1 h.symm).resolve_right h0
    have h3 : v.1 0 ≠ 0 := fun h3 => v.2 (by funext i; fin_cases i; exacts [h3, h2])
    rw [rep_B h0, rep_B h3, h1, h2, zero_div, zero_div]
  · have h2 : v.1 1 ≠ 0 := fun h2 => by
      rw [h2, zero_mul] at h
      have h3 := (mul_eq_zero.1 h).resolve_right h1
      exact v.2 (by funext i; fin_cases i; exacts [h3, h2])
    rw [rep_A h1, rep_A h2]
    congr 2
    field_simp; linear_combination h

theorem unique_line {p : C3 × ℂ} (hp : p.1 ≠ 0) {l l' : P1} (h : InR (p, l)) (h' : InR (p, l')) : l = l' := by
  obtain ⟨v, rfl⟩ := q_surj l
  obtain ⟨w, rfl⟩ := q_surj l'
  obtain ⟨-, a1, a2⟩ := (inR_iff _ _).1 h
  obtain ⟨-, b1, b2⟩ := (inR_iff _ _).1 h'
  obtain ⟨⟨x, y, z⟩, s⟩ := p
  simp only at a1 a2 b1 b2
  apply prop_of_det
  set D := v.1 0 * w.1 1 - v.1 1 * w.1 0 with hD
  have e1 : x * D = 0 := by linear_combination v.1 0 * b1 - w.1 0 * a1
  have e2 : (s - z) * D = 0 := by linear_combination v.1 1 * b1 - w.1 1 * a1
  have e3 : (s + z) * D = 0 := by linear_combination v.1 0 * b2 - w.1 0 * a2
  have e4 : y * D = 0 := by linear_combination v.1 1 * b2 - w.1 1 * a2
  by_contra hne
  have hD0 : D ≠ 0 := fun h => hne (sub_eq_zero.1 h)
  have x0 := (mul_eq_zero.1 e1).resolve_right hD0
  have m0 := (mul_eq_zero.1 e2).resolve_right hD0
  have p0 := (mul_eq_zero.1 e3).resolve_right hD0
  have y0 := (mul_eq_zero.1 e4).resolve_right hD0
  have z0 : z = 0 := by linear_combination (p0 - m0) / 2
  exact hp (by rw [x0, y0, z0]; rfl)

theorem fam_deriv (p : C3) (v : C3) : fderiv ℂ fam p v = p.1 * v.2.1 + p.2.1 * v.1 + 2 * p.2.2 * v.2.2 := by
  have h1 : HasFDerivAt (fun p : C3 => p.1) (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : C3 => p.2.1) ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have h3 : HasFDerivAt (fun p : C3 => p.2.2) ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))) p :=
    hasFDerivAt_snd.comp p hasFDerivAt_snd
  have h : HasFDerivAt fam _ p := (h1.mul h2).add (h3.pow 2)
  rw [h.fderiv]
  simp

end OMA.P255850

open OMA.P255850 in
theorem OMA.solution : type_of% @OMA.S_mo_255850.main := by
  refine ⟨fun p => ⟨fun h => ?_, fun h => ?_⟩, ⟨phi, psi, eA.to_isOpenEmbedding rfl, eB.to_isOpenEmbedding rfl, ?_,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun a y s ha => ?_, fun c c' h => ?_⟩, ⟨toW_proper, fun w => ?_, ?_, fun l => ?_⟩,
    fun s hs => ?_⟩
  · have h1 : fderiv ℂ fam p (0, 1, 0) = 0 := by rw [h]; rfl
    have h2 : fderiv ℂ fam p (1, 0, 0) = 0 := by rw [h]; rfl
    have h3 : fderiv ℂ fam p (0, 0, 1) = 0 := by rw [h]; rfl
    rw [fam_deriv] at h1 h2 h3
    simp at h1 h2 h3
    exact Prod.ext h1 (Prod.ext h2 h3)
  · refine ContinuousLinearMap.ext fun v => ?_
    rw [fam_deriv, h]; simp
  · refine Set.eq_univ_of_forall fun r => ?_
    obtain ⟨v, hv⟩ := q_surj r.1.2
    by_cases h1 : v.1 1 = 0
    · have h0 : v.1 0 ≠ 0 := fun h0 => v.2 (by funext i; fin_cases i; exacts [h0, h1])
      exact Or.inr ⟨_, eB.right_inv (show r.1.2 ∈ U 0 by rw [← hv]; exact (q_mem_U 0 v).2 h0)⟩
    · exact Or.inl ⟨_, eA.right_inv (show r.1.2 ∈ U 1 by rw [← hv]; exact (q_mem_U 1 v).2 h1)⟩
  · apply Subtype.ext
    have hq : q (vA a) = q (vB a⁻¹) := by
      rw [rep_B (v := vA a) (by simpa [vA] using ha)]
      congr 2; simp [vA]
    change (((a * (2 * s - a * y), y, a * y - s), s), q (vA a)) =
      (((a * (2 * s - a * y), a⁻¹ * (2 * s - a⁻¹ * (a * (2 * s - a * y))), s - a⁻¹ * (a * (2 * s - a * y))), s), q (vB a⁻¹))
    rw [hq, inv_mul_cancel_left₀ ha]
    have e : a⁻¹ * (2 * s - (2 * s - a * y)) = y := by field_simp; ring
    rw [e]
    congr 4
    ring
  · intro h0
    have h1 : q (vA c.1) = q (vB c'.1) := congrArg (fun r : R => r.1.2) h
    have h2 := (q_mem_U 0 (vB c'.1)).2 (by simp [vB])
    rw [← h1, q_mem_U] at h2
    exact h2 (by simpa [vA] using h0)
  · obtain ⟨l, hl⟩ := exists_line w.1 w.2
    exact ⟨⟨(w.1, l), hl⟩, rfl⟩
  · rintro ⟨⟨p, l⟩, h⟩ ⟨⟨p', l'⟩, h'⟩ he hne
    have hp : p = p' := congrArg Subtype.val he
    subst hp
    have : l = l' := unique_line hne h h'
    subst this; rfl
  · obtain ⟨v, rfl⟩ := q_surj l
    refine ⟨⟨((0, 0), q v), (inR_iff _ _).2 ⟨by simp [fam], by simp, by simp⟩⟩, rfl⟩
  · let g : {r : R // r.1.1.2 = s} → {p : C3 // fam p = s ^ 2} := fun r => ⟨r.1.1.1.1, by rw [r.1.2.1, r.2]⟩
    have hne : ∀ p : C3, fam p = s ^ 2 → p ≠ 0 := by
      rintro p hp rfl
      simp [fam] at hp
      exact hs (pow_eq_zero_iff two_ne_zero |>.1 hp.symm)
    have gc : Continuous g := Continuous.subtype_mk (by fun_prop) _
    have gp : IsProperMap g := by
      have hcl : IsClosed {r : R | r.1.1.2 = s} := isClosed_eq (by fun_prop) continuous_const
      have h1 : IsProperMap fun r : {r : R // r.1.1.2 = s} => r.1.1.1 :=
        proper_base.comp hcl.isClosedEmbedding_subtypeVal.isProperMap
      refine isProperMap_of_comp_of_inj (g := fun p : {p : C3 // fam p = s ^ 2} => (p.1, s)) gc (by fun_prop) ?_ ?_
      · convert h1 using 1
        funext r
        exact Prod.ext rfl r.2.symm
      · intro a b hab
        exact Subtype.ext (Prod.ext_iff.1 hab).1
    have gb : Function.Bijective g := by
      constructor
      · rintro ⟨⟨⟨⟨p, t⟩, l⟩, h⟩, ht⟩ ⟨⟨⟨⟨p', t'⟩, l'⟩, h'⟩, ht'⟩ he
        have hp : p = p' := congrArg Subtype.val he
        simp only at ht ht'
        subst hp; subst ht; subst ht'
        have : l = l' := unique_line (hne p h.1) h h'
        subst this; rfl
      · rintro ⟨p, hp⟩
        obtain ⟨l, hl⟩ := exists_line (p, s) hp
        exact ⟨⟨⟨((p, s), l), hl⟩, rfl⟩, rfl⟩
    exact ⟨(Equiv.ofBijective g gb).toHomeomorphOfContinuousClosed gc gp.isClosedMap, fun r => rfl⟩
