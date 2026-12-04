import OMAStatements.S_mo_432716
import Mathlib
open OMA.S_mo_432716
open Set MeasureTheory ProbabilityTheory

lemma oma_432716_measurable_placements (L : Fin 2 → ℝ) :
    MeasurableSet (placements L) := by
  rw [show placements L =
    (⋂ i, {x : Starts 2 | 0 ≤ x i} ∩ {x : Starts 2 | x i + L i ≤ 1}) ∩
    (⋂ i, ⋂ j, ⋂ (_ : i ≠ j),
      {x : Starts 2 | x i + L i < x j} ∪ {x : Starts 2 | x j + L j < x i}) by
      ext x
      simp [placements]]
  refine (MeasurableSet.iInter fun i => ?_).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => ?_)
  · exact (measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le ((measurable_pi_apply i).add measurable_const) measurable_const)
  · exact (measurableSet_lt ((measurable_pi_apply i).add measurable_const)
      (measurable_pi_apply j)).union
      (measurableSet_lt ((measurable_pi_apply j).add measurable_const)
        (measurable_pi_apply i))

lemma oma_432716_box (a b : Fin 2 → ℝ) :
    volume (univ.pi fun i => Icc (a i) (b i)) =
      ENNReal.ofReal (b 0 - a 0) * ENNReal.ofReal (b 1 - a 1) := by
  rw [volume_pi, Measure.pi_pi, Fin.prod_univ_two]
  simp only [Real.volume_Icc]

lemma oma_432716_probability (L : Fin 2 → ℝ) (hL : admissible L) :
    IsProbabilityMeasure (rodLaw L) := by
  have hs : L 0 + L 1 < 1 := by simpa [Fin.sum_univ_two] using hL.2
  have h0 := hL.1 0
  have h1 := hL.1 1
  let e := (1 - L 0 - L 1) / 4
  have he : 0 < e := by dsimp [e]; linarith
  let a : Fin 2 → ℝ := ![0, L 0 + 2 * e]
  let b : Fin 2 → ℝ := ![e, L 0 + 3 * e]
  have hsub : (univ.pi fun i => Icc (a i) (b i)) ⊆ placements L := by
    intro x hx
    have hx0 : x 0 ∈ Icc 0 e := hx 0 (mem_univ _)
    have hx1 : x 1 ∈ Icc (L 0 + 2 * e) (L 0 + 3 * e) := hx 1 (mem_univ _)
    obtain ⟨hx0l, hx0u⟩ := hx0
    obtain ⟨hx1l, hx1u⟩ := hx1
    have heq : 4 * e = 1 - L 0 - L 1 := by dsimp [e]; ring
    have hsep : x 0 + L 0 < x 1 := by linarith
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨hx0l, by change x 0 + L 0 ≤ 1; linarith⟩
      · exact ⟨by change 0 ≤ x 1; linarith, by change x 1 + L 1 ≤ 1; linarith⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact Or.inl hsep
      · exact Or.inr hsep
      · exact (hij rfl).elim
  have hpos : volume (placements L) ≠ 0 := by
    have hh := measure_mono (μ := (volume : Measure (Starts 2))) hsub
    rw [oma_432716_box] at hh
    have hp : 0 < ENNReal.ofReal (b 0 - a 0) * ENNReal.ofReal (b 1 - a 1) := by
      apply pos_iff_ne_zero.mpr
      apply mul_ne_zero <;> rw [← pos_iff_ne_zero, ENNReal.ofReal_pos]
      · change 0 < e - 0
        linarith
      · change 0 < L 0 + 3 * e - (L 0 + 2 * e)
        linarith
    exact (hp.trans_le hh).ne'
  have hsub' : placements L ⊆ univ.pi (fun _ => Icc (0 : ℝ) 1) := by
    intro x hx i _
    exact ⟨(hx.1 i).1, by linarith [(hx.1 i).2, hL.1 i]⟩
  have hfin : volume (placements L) ≠ ⊤ := by
    have hh := measure_mono (μ := (volume : Measure (Starts 2))) hsub'
    rw [oma_432716_box] at hh
    norm_num at hh
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hh
  rw [isProbabilityMeasure_iff, rodLaw, cond_apply (oma_432716_measurable_placements L),
    inter_univ, ENNReal.inv_mul_cancel hpos hfin]

lemma oma_432716_ae (L : Fin 2 → ℝ) :
    ∀ᵐ x ∂rodLaw L, x ∈ placements L := by
  rw [ae_iff]
  change rodLaw L (placements L)ᶜ = 0
  rw [rodLaw, cond_apply (oma_432716_measurable_placements L), inter_compl_self,
    measure_empty, mul_zero]

def oma_432716_hit (L : Fin 2 → ℝ) (i : Fin 2) (p : ℝ) : Set (Starts 2) :=
  {x | p ∈ Icc (x i) (x i + L i)}

lemma oma_432716_measurable_hit (L : Fin 2 → ℝ) (i : Fin 2) (p : ℝ) :
    MeasurableSet (oma_432716_hit L i p) :=
  (measurableSet_le (measurable_pi_apply i) measurable_const).inter
    (measurableSet_le measurable_const ((measurable_pi_apply i).add measurable_const))

lemma oma_432716_miss_eq (L : Fin 2 → ℝ) (P : Fin 1 → ℝ) (i : Fin 2) :
    miss L P i = (oma_432716_hit L i (P 0))ᶜ := by
  ext x
  change (∀ j : Fin 1, P j ∉ Icc (x i) (x i + L i)) ↔
    P 0 ∉ Icc (x i) (x i + L i)
  exact ⟨fun h => h 0, fun h j => by simpa [Subsingleton.elim j 0] using h⟩

lemma oma_432716_trap_probability :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc 0 1)) := by
  rw [isProbabilityMeasure_iff, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Icc]
  norm_num

lemma oma_432716_average (L : Fin 2 → ℝ) (hL : admissible L) (i : Fin 2) :
    let ν : Measure ℝ := volume.restrict (Icc 0 1)
    Integrable (fun p => (rodLaw L).real (miss L (fun _ : Fin 1 => p) i)) ν ∧
      (∫ p, (rodLaw L).real (miss L (fun _ : Fin 1 => p) i) ∂ν) = 1 - L i := by
  classical
  let ν : Measure ℝ := volume.restrict (Icc 0 1)
  change Integrable _ ν ∧ (∫ p, (rodLaw L).real (miss L (fun _ : Fin 1 => p) i) ∂ν) = _
  have : IsProbabilityMeasure (rodLaw L) := oma_432716_probability L hL
  have : IsProbabilityMeasure ν := oma_432716_trap_probability
  let A : Set (Starts 2 × ℝ) := {z | z.2 ∈ Icc (z.1 i) (z.1 i + L i)}
  have hm : MeasurableSet A :=
    (measurableSet_le ((measurable_pi_apply i).comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd
        (((measurable_pi_apply i).comp measurable_fst).add measurable_const))
  let f : Starts 2 × ℝ → ℝ := Aᶜ.indicator (fun _ => 1)
  have hf : Integrable f ((rodLaw L).prod ν) := (integrable_const (1 : ℝ)).indicator hm.compl
  have hr (p : ℝ) :
      (∫ x, f (x, p) ∂rodLaw L) = (rodLaw L).real (miss L (fun _ : Fin 1 => p) i) := by
    have hh : (fun x => f (x, p)) =
        (oma_432716_hit L i p)ᶜ.indicator (fun _ => (1 : ℝ)) := by
      funext x
      simp only [f, Set.indicator, mem_compl_iff, A, oma_432716_hit, mem_ofPred_eq]
    rw [hh, integral_indicator (oma_432716_measurable_hit L i p).compl,
      setIntegral_const, oma_432716_miss_eq]
    simp
  have hl : (fun x => ∫ p, f (x, p) ∂ν) =ᵐ[rodLaw L] fun _ => 1 - L i := by
    filter_upwards [oma_432716_ae L] with x hx
    have hh : (fun p => f (x, p)) =
        (Icc (x i) (x i + L i))ᶜ.indicator (fun _ => (1 : ℝ)) := by
      funext p
      simp only [f, Set.indicator, mem_compl_iff, A, mem_ofPred_eq]
    have hsub : Icc (x i) (x i + L i) ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc (hx.1 i).1 (hx.1 i).2
    rw [hh, integral_indicator measurableSet_Icc.compl, setIntegral_const, smul_eq_mul,
      mul_one, measureReal_compl measurableSet_Icc, probReal_univ]
    congr 1
    change (volume.restrict (Icc (0 : ℝ) 1)).real (Icc (x i) (x i + L i)) = L i
    rw [measureReal_restrict_apply measurableSet_Icc, inter_eq_left.mpr hsub,
      measureReal_def, Real.volume_Icc, add_sub_cancel_left, ENNReal.toReal_ofReal (hL.1 i).le]
  simp_rw [← hr]
  refine ⟨hf.integral_prod_right, ?_⟩
  rw [← integral_integral_swap (f := fun x p => f (x, p)) hf,
    integral_congr_ae hl, integral_const, probReal_univ, one_smul]

lemma oma_432716_allowed (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    allowed (fun _ : Fin 1 => p) :=
  ⟨fun _ => hp, fun _ _ _ => Subsingleton.elim _ _⟩

lemma oma_432716_upper (L : Fin 2 → ℝ) (hL : admissible L) :
    game 1 L < 1 / 2 := by
  by_contra! h
  have hb : BddBelow {v : ℝ | ∃ P : Fin 1 → ℝ, allowed P ∧ v = score (rodLaw L) L P} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨P, _, rfl⟩
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hL.1 i).le measureReal_nonneg
  let ν : Measure ℝ := volume.restrict (Icc 0 1)
  have : IsProbabilityMeasure ν := oma_432716_trap_probability
  let f (i : Fin 2) (p : ℝ) := L i * (rodLaw L).real (miss L (fun _ : Fin 1 => p) i)
  have hf (i : Fin 2) : Integrable (f i) ν :=
    (oma_432716_average L hL i).1.const_mul (L i)
  have hi (i : Fin 2) : (∫ p, f i p ∂ν) = L i * (1 - L i) := by
    exact (integral_const_mul _ _).trans (congrArg (L i * ·) (oma_432716_average L hL i).2)
  have hp : (fun _ : ℝ => (1 / 2 : ℝ)) ≤ᵐ[ν] fun p => f 0 p + f 1 p := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Icc (a := (0 : ℝ)) (b := 1))] with p hp
    have hg : game 1 L ≤ score (rodLaw L) L (fun _ : Fin 1 => p) :=
      csInf_le hb ⟨_, oma_432716_allowed p hp, rfl⟩
    simpa [f, score, Fin.sum_univ_two] using h.trans hg
  have hm := integral_mono_ae (integrable_const (1 / 2 : ℝ)) ((hf 0).add (hf 1)) hp
  change (∫ _ : ℝ, (1 / 2 : ℝ) ∂ν) ≤ (∫ p, f 0 p + f 1 p ∂ν) at hm
  rw [integral_const, probReal_univ, one_smul, integral_add (hf 0) (hf 1),
    hi 0, hi 1] at hm
  have hs : L 0 + L 1 < 1 := by simpa [Fin.sum_univ_two] using hL.2
  have hd : 0 < 1 - (L 0 + L 1) := sub_pos.mpr hs
  nlinarith only [hm, sq_nonneg (L 0 - L 1), mul_pos hd hd]

lemma oma_432716_lower (a : ℝ) (ha : 0 < a) (ha' : a < 1 / 2) :
    a ≤ game 1 (fun _ : Fin 2 => a) := by
  let L : Fin 2 → ℝ := fun _ => a
  change a ≤ game 1 L
  have hL : admissible L := by
    refine ⟨fun _ => ha, ?_⟩
    rw [Fin.sum_univ_two]
    change a + a < 1
    linarith
  have : IsProbabilityMeasure (rodLaw L) := oma_432716_probability L hL
  apply le_csInf
  · exact ⟨_, ⟨fun _ => 0, oma_432716_allowed 0 (by simp), rfl⟩⟩
  rintro _ ⟨P, _, rfl⟩
  let A := oma_432716_hit L 0 (P 0)
  let B := oma_432716_hit L 1 (P 0)
  have hsub : B ∩ placements L ⊆ Aᶜ := by
    rintro x ⟨hxB, hx⟩ hxA
    have hA : P 0 ∈ Icc (x 0) (x 0 + L 0) := hxA
    have hB : P 0 ∈ Icc (x 1) (x 1 + L 1) := hxB
    rcases hx.2 0 1 (by decide) with h | h
    · exact (not_lt_of_ge (hB.1.trans hA.2)) h
    · exact (not_lt_of_ge (hA.1.trans hB.2)) h
  have heq : (rodLaw L).real B = (rodLaw L).real (B ∩ placements L) := by
    apply measureReal_congr
    filter_upwards [oma_432716_ae L] with x hx
    change (x ∈ B) = (x ∈ B ∩ placements L)
    simp [hx]
  have hle : (rodLaw L).real B ≤ (rodLaw L).real Aᶜ :=
    heq.trans_le (measureReal_mono hsub)
  have hc : (rodLaw L).real Bᶜ = 1 - (rodLaw L).real B := by
    rw [measureReal_compl (oma_432716_measurable_hit L 1 (P 0)), probReal_univ]
  rw [score, Fin.sum_univ_two, oma_432716_miss_eq, oma_432716_miss_eq]
  change a ≤ a * (rodLaw L).real Aᶜ + a * (rodLaw L).real Bᶜ
  rw [hc]
  nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr hle)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432716.main) := by
  intro h
  obtain ⟨v, hv, hmax⟩ := h 2 1 (by decide) (by decide) 1 (by norm_num)
  have hvv : v ∈ values 2 1 := by
    obtain ⟨w, hw, hwv⟩ := hv
    have he : w = v := by simpa using hwv
    exact he ▸ hw
  obtain ⟨L, hL, hvL⟩ := hvv
  have hlt : v < 1 / 2 := hvL ▸ oma_432716_upper L hL
  have hm : max v 0 < (1 / 2 : ℝ) := max_lt_iff.mpr ⟨hlt, by norm_num⟩
  obtain ⟨a, ha, ha'⟩ := exists_between hm
  have hap : 0 < a := (le_max_right v 0).trans_lt ha
  have hL' : admissible (fun _ : Fin 2 => a) := by
    refine ⟨fun _ => hap, ?_⟩
    rw [Fin.sum_univ_two]
    linarith
  have hmem : game 1 (fun _ : Fin 2 => a) ∈ physicalValues 2 1 1 := by
    exact ⟨_, ⟨_, hL', rfl⟩, one_mul _⟩
  exact (not_lt_of_ge ((oma_432716_lower a hap ha').trans (hmax hmem)))
    ((le_max_left v 0).trans_lt ha)
