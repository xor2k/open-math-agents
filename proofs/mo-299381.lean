import OMAStatements.S_mo_299381
open OMA.S_mo_299381
open Filter Set Topology

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma oma_derivatives (Φ : ℝ × E → E) (hd : ContDiff ℝ 1 Φ)
    (hz : ∀ x, Φ (0,x) = x)
    (ha : ∀ s t x, Φ (s+t,x) = Φ (s,Φ (t,x))) :
    Continuous (fun p : ℝ × E => flowDeriv Φ p.1 p.2) ∧
    Continuous (flowVec Φ) ∧
    (∀ t x, flowDeriv Φ t x (flowVec Φ x) = flowVec Φ (Φ (t,x))) ∧
    (∀ t x v, flowDeriv Φ (-t) (Φ (t,x)) (flowDeriv Φ t x v) = v) := by
  have H (p : ℝ × E) := (hd.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0) p).hasFDerivAt
  have hD (t : ℝ) (x : E) : HasFDerivAt (fun y => Φ (t,y))
      ((fderiv ℝ Φ (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x := by
    exact (H (t,x)).comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  have hT (t : ℝ) (x : E) : HasDerivAt (fun r => Φ (r,x))
      (fderiv ℝ Φ (t,x) (1,0)) t := by
    exact (H (t,x)).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have hfd : Continuous (fderiv ℝ Φ) := hd.continuous_fderiv (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have eq (p : ℝ × E) : flowDeriv Φ p.1 p.2 =
        (fderiv ℝ Φ p).comp (ContinuousLinearMap.inr ℝ ℝ E) := (hD p.1 p.2).fderiv
    simpa only [eq] using hfd.clm_comp
      (continuous_const : Continuous (fun _ : ℝ × E => ContinuousLinearMap.inr ℝ ℝ E))
  · have eq (x : E) : flowVec Φ x = fderiv ℝ Φ (0,x) (1,0) := (hT 0 x).deriv
    change Continuous (fun x : E => flowVec Φ x)
    simpa only [eq, Function.comp_apply] using (hfd.comp (continuous_const.prodMk continuous_id :
      Continuous (fun x : E => ((0 : ℝ),x)))).clm_apply
      (continuous_const : Continuous (fun _ : E => ((1 : ℝ),(0 : E))))
  · intro t x
    have dX (y : E) : HasDerivAt (fun r => Φ (r,y)) (flowVec Φ y) 0 := by
      rw [flowVec, (hT 0 y).deriv]
      exact hT 0 y
    have A : HasDerivAt (fun r => Φ (t,Φ (r,x)))
        (flowDeriv Φ t x (flowVec Φ x)) 0 := by
      have dd : HasFDerivAt (fun y => Φ (t,y)) (flowDeriv Φ t x) (Φ (0,x)) := by
        rw [hz, flowDeriv, (hD t x).fderiv]
        exact hD t x
      exact dd.comp_hasDerivAt 0 (dX x)
    have B : HasDerivAt (fun r => Φ (r,Φ (t,x))) (flowDeriv Φ t x (flowVec Φ x)) 0 := by
      convert A using 1
      ext r
      rw [← ha, ← ha, add_comm r t]
    exact B.deriv.symm
  · intro t x v
    have d (r : ℝ) (y : E) : HasFDerivAt (fun z => Φ (r,z)) (flowDeriv Φ r y) y := by
      rw [flowDeriv, (hD r y).fderiv]
      exact hD r y
    have hh := (d (-t) (Φ (t,x))).comp x (d t x)
    have eq : ((fun z => Φ (-t,z)) ∘ (fun z => Φ (t,z))) = (fun z : E => z) := by
      funext y
      simp only [Function.comp_apply, ← ha, neg_add_cancel, hz]
    rw [eq] at hh
    exact DFunLike.congr_fun (hh.unique (hasFDerivAt_id x)) v

lemma oma_decay {q : ℝ → ℝ} (hq : Tendsto q atTop (𝓝 0)) (hq0 : ∀ t, 0 ≤ q t)
    {m M : ℝ} (hm : 0 < m)
    (L : ℝ → E →L[ℝ] E) (X : ℝ → E) (a : ℝ) (s u v : E)
    (z : E) (hz : a • z + s + u = v)
    (hX : ∀ t, L t z = X t)
    (hb : ∀ t, m ≤ ‖X t‖ ∧ ‖X t‖ ≤ M)
    (hs : ∀ t ≥ 0, ‖L t s‖ ≤ q t * ‖s‖)
    (hu : ∀ t ≥ 0, ‖u‖ ≤ q t * ‖L t u‖)
    (hd : ∀ t ≥ 0, ‖L t v‖ ≤ q t * ‖v‖) :
    u = 0 ∧ a = 0 := by
  have hu' : u = 0 := by
    have ht : Tendsto (fun t => q t * (‖v‖ + ‖s‖ + ‖a‖ * M)) atTop (𝓝 0) := by
      simpa using hq.mul_const (‖v‖ + ‖s‖ + ‖a‖ * M)
    have bound : ∀ᶠ t in atTop, ‖u‖ ≤ q t * (‖v‖ + ‖s‖ + ‖a‖ * M) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ), hq.eventually (Iio_mem_nhds zero_lt_one)] with t ht htq
      have hq1 : q t ≤ 1 := le_of_lt htq
      have eq : L t u = L t v - L t s - a • X t := by
        have h := congrArg (L t) hz
        rw [map_add, map_add, map_smul, hX] at h
        rw [← h]
        abel
      have hb' : ‖L t u‖ ≤ ‖v‖ + ‖s‖ + ‖a‖ * M := by
        rw [eq]
        calc
          _ ≤ ‖L t v - L t s‖ + ‖a • X t‖ := norm_sub_le _ _
          _ ≤ (‖L t v‖ + ‖L t s‖) + ‖a‖ * ‖X t‖ := by
            rw [norm_smul]
            exact add_le_add (norm_sub_le (L t v) (L t s)) le_rfl
          _ ≤ _ := add_le_add
            (add_le_add ((hd t ht).trans (mul_le_of_le_one_left (norm_nonneg _) hq1))
              ((hs t ht).trans (mul_le_of_le_one_left (norm_nonneg _) hq1)))
            (mul_le_mul_of_nonneg_left (hb t).2 (norm_nonneg _))
      exact (hu t ht).trans (mul_le_mul_of_nonneg_left hb' (hq0 t))
    exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds ht bound)
  refine ⟨hu', ?_⟩
  have ht : Tendsto (fun t => q t * (‖v‖ + ‖s‖)) atTop (𝓝 0) := by
    simpa using hq.mul_const (‖v‖ + ‖s‖)
  have bound : ∀ᶠ t in atTop, ‖a‖ * m ≤ q t * (‖v‖ + ‖s‖) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have eq : a • X t = L t v - L t s := by
      have h := congrArg (L t) hz
      rw [hu', add_zero, map_add, map_smul, hX] at h
      rw [← h, add_sub_cancel_right]
    calc
      _ ≤ ‖a‖ * ‖X t‖ := mul_le_mul_of_nonneg_left (hb t).1 (norm_nonneg _)
      _ = ‖L t v - L t s‖ := by rw [← norm_smul, eq]
      _ ≤ ‖L t v‖ + ‖L t s‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (hd t ht) (hs t ht)
  have hh := le_of_tendsto_of_tendsto tendsto_const_nhds ht bound
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_left hh hm)

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]

lemma oma_split_zero (A S U : Submodule ℝ E)
    (hA : Disjoint A (S ⊔ U)) (hS : Disjoint S U) (w : E × E × E)
    (ha : w.1 ∈ A) (hs : w.2.1 ∈ S) (hu : w.2.2 ∈ U)
    (he : w.1 + w.2.1 + w.2.2 = 0) : w = 0 := by
  have he' : w.1 = -(w.2.1 + w.2.2) := by
    rw [add_assoc] at he
    exact eq_neg_of_add_eq_zero_left he
  have ha0 : w.1 = 0 := Submodule.disjoint_def.mp hA _ ha <| by
    rw [he']
    exact (S ⊔ U).neg_mem (Submodule.mem_sup.mpr ⟨_,hs,_,hu,rfl⟩)
  rw [ha0, zero_add] at he
  have hs0 : w.2.1 = 0 := Submodule.disjoint_def.mp hS _ hs <| by
    rw [eq_neg_of_add_eq_zero_left he]
    exact U.neg_mem hu
  rw [hs0, zero_add] at he
  exact Prod.ext ha0 (Prod.ext hs0 he)

variable [FiniteDimensional ℝ E]

lemma oma_split_exists (A S U : Submodule ℝ E)
    (ht : (A ⊔ S) ⊔ U = ⊤) (hA : Disjoint A (S ⊔ U)) (hS : Disjoint S U) :
    ∃ P : E →L[ℝ] E × E × E, ∀ v, (P v).1 ∈ A ∧ (P v).2.1 ∈ S ∧
      (P v).2.2 ∈ U ∧ (P v).1 + (P v).2.1 + (P v).2.2 = v := by
  classical
  let R (v : E) (w : E × E × E) :=
    w.1 ∈ A ∧ w.2.1 ∈ S ∧ w.2.2 ∈ U ∧ w.1 + w.2.1 + w.2.2 = v
  have ex (v : E) : ∃ w, R v w := by
    have hh : v ∈ (A ⊔ S) ⊔ U := ht.symm ▸ Submodule.mem_top
    obtain ⟨z,hz,u,hu,he⟩ := Submodule.mem_sup.mp hh
    obtain ⟨a,ha,s,hs,rfl⟩ := Submodule.mem_sup.mp hz
    exact ⟨(a,s,u),ha,hs,hu,he⟩
  have un {v w w'} (h : R v w) (h' : R v w') : w = w' := by
    apply sub_eq_zero.mp
    apply oma_split_zero A S U hA hS
      (w-w') (A.sub_mem h.1 h'.1) (S.sub_mem h.2.1 h'.2.1) (U.sub_mem h.2.2.1 h'.2.2.1)
    change (w.1-w'.1) + (w.2.1-w'.2.1) + (w.2.2-w'.2.2) = 0
    rw [show (w.1-w'.1) + (w.2.1-w'.2.1) + (w.2.2-w'.2.2) =
      (w.1+w.2.1+w.2.2) - (w'.1+w'.2.1+w'.2.2) by abel,
      h.2.2.2,h'.2.2.2,sub_self]
  choose P hP using ex
  let L : E →ₗ[ℝ] E × E × E :=
    { toFun := P
      map_add' := fun x y => un (hP _) ⟨A.add_mem (hP x).1 (hP y).1,
        S.add_mem (hP x).2.1 (hP y).2.1, U.add_mem (hP x).2.2.1 (hP y).2.2.1, by
          change ((P x).1+(P y).1)+((P x).2.1+(P y).2.1)+((P x).2.2+(P y).2.2) = x+y
          rw [show ((P x).1+(P y).1)+((P x).2.1+(P y).2.1)+((P x).2.2+(P y).2.2) =
            ((P x).1+(P x).2.1+(P x).2.2)+((P y).1+(P y).2.1+(P y).2.2) by abel,
            (hP x).2.2.2,(hP y).2.2.2]⟩
      map_smul' := fun r x => un (hP _) ⟨A.smul_mem r (hP x).1,
        S.smul_mem r (hP x).2.1, U.smul_mem r (hP x).2.2.1, by
          change r • (P x).1 + r • (P x).2.1 + r • (P x).2.2 = r • x
          rw [← smul_add, ← smul_add, (hP x).2.2.2]⟩ }
  exact ⟨L.toContinuousLinearMap, hP⟩

lemma oma_split_continuous (A S U : B → Submodule ℝ E)
    (ha : IsClosed {p : B × E | p.2 ∈ A p.1})
    (hs : IsClosed {p : B × E | p.2 ∈ S p.1})
    (hu : IsClosed {p : B × E | p.2 ∈ U p.1})
    (hA : ∀ x, Disjoint (A x) (S x ⊔ U x)) (hS : ∀ x, Disjoint (S x) (U x))
    (P : B → E →L[ℝ] E × E × E)
    (hP : ∀ x v, (P x v).1 ∈ A x ∧ (P x v).2.1 ∈ S x ∧
      (P x v).2.2 ∈ U x ∧ (P x v).1 + (P x v).2.1 + (P x v).2.2 = v) :
    Continuous P := by
  let G : Set (B × (E × E × E)) :=
    {p | p.2.1 ∈ A p.1 ∧ p.2.2.1 ∈ S p.1 ∧ p.2.2.2 ∈ U p.1}
  have cg : IsClosed G :=
    (ha.preimage (continuous_fst.prodMk continuous_snd.fst)).inter
      ((hs.preimage (continuous_fst.prodMk continuous_snd.snd.fst)).inter
        (hu.preimage (continuous_fst.prodMk continuous_snd.snd.snd)))
  let sum : E × E × E → E := fun w => w.1 + w.2.1 + w.2.2
  have csum : Continuous sum := (continuous_fst.add continuous_snd.fst).add continuous_snd.snd
  let K := G ∩ (univ ×ˢ Metric.sphere (0 : E × E × E) 1)
  have ck : IsCompact K := (isCompact_univ.prod (isCompact_sphere _ _)).of_isClosed_subset
    (cg.inter (isClosed_univ.prod Metric.isClosed_sphere)) inter_subset_right
  have cz : IsClosed ((sum ∘ Prod.snd) '' K) := (ck.image (csum.comp continuous_snd)).isClosed
  have hzero : (0 : E) ∈ (((sum ∘ Prod.snd) '' K)ᶜ) := by
    rintro ⟨⟨x,w⟩,hw,he⟩
    have hw' : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw.2.2
    have h := oma_split_zero (A x) (S x) (U x) (hA x) (hS x) w hw.1.1 hw.1.2.1 hw.1.2.2 he
    simp [h] at hw'
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp cz.isOpen_compl 0 hzero
  have pb (x : B) : ‖P x‖ ≤ ε⁻¹ := by
    apply (P x).opNorm_le_bound (inv_nonneg.mpr hε.le)
    intro v
    let w := P x v
    change ‖w‖ ≤ ε⁻¹ * ‖v‖
    by_cases hw : w = 0
    · simp [hw, mul_nonneg (inv_nonneg.mpr hε.le) (norm_nonneg v)]
    have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hh : (x, ‖w‖⁻¹ • w) ∈ K := by
      refine ⟨⟨(A x).smul_mem _ (hP x v).1, (S x).smul_mem _ (hP x v).2.1,
        (U x).smul_mem _ (hP x v).2.2.1⟩, mem_univ _, ?_⟩
      simp [norm_smul, inv_mul_cancel₀ hn.ne']
    have hv : ε ≤ ‖‖w‖⁻¹ • v‖ := by
      apply le_of_not_gt
      intro hlt
      have hh' : ‖w‖⁻¹ • v ∈ (sum ∘ Prod.snd) '' K := by
        refine ⟨_,hh,?_⟩
        change ‖w‖⁻¹ • w.1 + ‖w‖⁻¹ • w.2.1 + ‖w‖⁻¹ • w.2.2 = _
        rw [← smul_add, ← smul_add, (hP x v).2.2.2]
      exact hball (by simpa [Metric.mem_ball, dist_zero_right] using hlt) hh'
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le), ← div_eq_inv_mul] at hv
    rw [← div_eq_inv_mul, le_div_iff₀ hε, mul_comm]
    exact (le_div_iff₀ hn).mp hv
  let D := {p : B × (E →L[ℝ] E × E × E) | ∀ v, (p.1,p.2 v) ∈ G ∧ sum (p.2 v) = v}
  have cd : IsClosed D := by
    have eq : D = ⋂ v : E, {p : B × (E →L[ℝ] E × E × E) | (p.1,p.2 v) ∈ G ∧ sum (p.2 v) = v} := by
      ext p
      simp only [D, mem_iInter, Set.mem_ofPred_eq]
    rw [eq]
    · apply isClosed_iInter
      intro v
      have cv : Continuous (fun p : B × (E →L[ℝ] E × E × E) => p.2 v) :=
        continuous_snd.clm_apply continuous_const
      exact (cg.preimage (continuous_fst.prodMk cv)).inter
        (isClosed_eq (csum.comp cv) continuous_const)
  have uniq (x : B) (L : E →L[ℝ] E × E × E) (hl : (x,L) ∈ D) : L = P x := by
    apply ContinuousLinearMap.ext
    intro v
    have hh := hl v
    have hp := hP x v
    have he := oma_split_zero (A x) (S x) (U x) (hA x) (hS x) (L v - P x v)
      ((A x).sub_mem hh.1.1 hp.1) ((S x).sub_mem hh.1.2.1 hp.2.1)
      ((U x).sub_mem hh.1.2.2 hp.2.2.1) (by
        change ((L v).1-(P x v).1)+((L v).2.1-(P x v).2.1)+((L v).2.2-(P x v).2.2)=0
        rw [show ((L v).1-(P x v).1)+((L v).2.1-(P x v).2.1)+((L v).2.2-(P x v).2.2) =
          sum (L v) - sum (P x v) by dsimp [sum]; abel, hh.2, show sum (P x v) = v from hp.2.2.2, sub_self])
    exact sub_eq_zero.mp he
  rw [continuous_iff_isClosed]
  intro F hF
  let J := (D ∩ (univ ×ˢ Metric.closedBall (0 : E →L[ℝ] E × E × E) ε⁻¹)) ∩ (Prod.snd ⁻¹' F)
  have cj : IsCompact J := (isCompact_univ.prod (isCompact_closedBall _ _)).of_isClosed_subset
    ((cd.inter (isClosed_univ.prod Metric.isClosed_closedBall)).inter (hF.preimage continuous_snd))
    (fun _ hp => hp.1.2)
  have eq : P ⁻¹' F = Prod.fst '' J := by
    ext x
    constructor
    · intro hx
      exact ⟨(x,P x), ⟨⟨fun v => ⟨⟨(hP x v).1,(hP x v).2.1,(hP x v).2.2.1⟩,(hP x v).2.2.2⟩,
        ⟨mem_univ _, by simpa [Metric.mem_closedBall, dist_zero_right] using pb x⟩⟩, hx⟩, rfl⟩
    · rintro ⟨⟨y,L⟩,hh,rfl⟩
      have hl := uniq y L hh.1.1
      change P y ∈ F
      rw [← hl]
      exact hh.2
  rw [eq]
  exact (cj.image continuous_fst).isClosed

lemma oma_rank {B : Type} [TopologicalSpace B] (S : B → Submodule ℝ E)
    (P : B → E →L[ℝ] E) (hc : Continuous P)
    (hP : ∀ x v, P x v ∈ S x) (hi : ∀ x v, v ∈ S x → P x v = v) :
    IsLocallyConstant (fun x => Module.finrank ℝ (S x)) := by
  have hr (x y : B) (h : ‖P x - P y‖ < 1) :
      Module.finrank ℝ (S x) ≤ Module.finrank ℝ (S y) := by
    let L : S x →ₗ[ℝ] S y :=
      ((P y).toLinearMap.comp (S x).subtype).codRestrict (S y) (fun v => hP y v)
    apply LinearMap.finrank_le_finrank_of_injective (f := L)
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have he : P y (v : E) = 0 := congrArg Subtype.val hv
    have hb := (P x - P y).le_opNorm (v : E)
    change ‖P x (v : E) - P y (v : E)‖ ≤ _ at hb
    rw [he, sub_zero, hi x v v.property] at hb
    by_contra hn
    have hp : 0 < ‖(v : E)‖ := norm_pos_iff.mpr (fun hh => hn (Subtype.ext hh))
    nlinarith
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have ht : Continuous (fun y => ‖P x - P y‖) := (continuous_const.sub hc).norm
  have hh : ∀ᶠ y in 𝓝 x, ‖P x - P y‖ < 1 :=
    (ht.tendsto x).eventually (Iio_mem_nhds (by simp))
  filter_upwards [hh] with y hy
  exact le_antisymm (hr y x (by rwa [norm_sub_rev])) (hr x y hy)

end

section
variable {B E : Type} [TopologicalSpace B] [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma oma_span_closed (X : B → E) (hc : Continuous X) (hn : ∀ x, X x ≠ 0) :
    IsClosed {p : B × E | p.2 ∈ Submodule.span ℝ {X p.1}} := by
  let L : B × E → E := fun p => ‖X p.1‖ • p.2
  let R : B × E → E := fun p => ‖p.2‖ • X p.1
  have hl : Continuous L := (hc.comp continuous_fst).norm.smul continuous_snd
  have hr : Continuous R := continuous_snd.norm.smul (hc.comp continuous_fst)
  have he : {p : B × E | p.2 ∈ Submodule.span ℝ {X p.1}} =
      {p | L p = R p} ∪ {p | L p = -R p} := by
    ext ⟨x,v⟩
    change v ∈ Submodule.span ℝ {X x} ↔ L (x,v) = R (x,v) ∨ L (x,v) = -R (x,v)
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a,rfl⟩
      change ‖X x‖ • (a • X x) = ‖a • X x‖ • X x ∨
        ‖X x‖ • (a • X x) = -(‖a • X x‖ • X x)
      rw [norm_smul, Real.norm_eq_abs, smul_smul]
      by_cases hh : 0 ≤ a
      · left
        rw [abs_of_nonneg hh, mul_comm]
      · right
        rw [abs_of_neg (lt_of_not_ge hh), neg_mul, neg_smul, neg_neg, mul_comm]
    · have hnx : ‖X x‖ ≠ 0 := norm_ne_zero_iff.mpr (hn x)
      have aux (a : ℝ) (h : ‖X x‖ • v = a • X x) : ∃ b : ℝ, b • X x = v := by
        refine ⟨‖X x‖⁻¹ * a, ?_⟩
        rw [← smul_smul, ← h, smul_smul, inv_mul_cancel₀ hnx, one_smul]
      rintro (h|h)
      · exact aux ‖v‖ h
      · apply aux (-‖v‖)
        rw [neg_smul]
        exact h
  rw [he]
  exact (isClosed_eq hl hr).union (isClosed_eq hl hr.neg)

end

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_299381.main := by
  classical
  intro E _ _ _ Φ Λ Es Eu C lam hd hz ha hΛ hInv hX ht hA hSU hEs hEu hC hlam hStable hUnstable
  let _ : CompactSpace Λ := isCompact_iff_compactSpace.mp hΛ
  obtain ⟨hD,hV,hTransport,hInverse⟩ := oma_derivatives Φ hd hz ha
  let A (x : Λ) := Submodule.span ℝ {flowVec Φ x.1}
  have hClosedA : IsClosed {p : Λ × E | p.2 ∈ A p.1} :=
    oma_span_closed (fun x : Λ => flowVec Φ x.1) (hV.comp continuous_subtype_val)
      (fun x => hX x x.property)
  obtain ⟨m,M,hm,hb⟩ : ∃ m M : ℝ, 0 < m ∧
      ∀ x ∈ Λ, m ≤ ‖flowVec Φ x‖ ∧ ‖flowVec Φ x‖ ≤ M := by
    by_cases hn : Λ.Nonempty
    · obtain ⟨y,hy,hmin⟩ := hΛ.exists_isMinOn hn hV.norm.continuousOn
      obtain ⟨z,hz',hmax⟩ := hΛ.exists_isMaxOn hn hV.norm.continuousOn
      exact ⟨_,_, norm_pos_iff.mpr (hX y hy), fun x hx => ⟨hmin hx,hmax hx⟩⟩
    · exact ⟨1,1,zero_lt_one,fun x hx => (hn ⟨x,hx⟩).elim⟩
  let q (t : ℝ) := C * Real.exp (-lam * t)
  have hq0 (t : ℝ) : 0 ≤ q t := mul_nonneg hC.le (Real.exp_pos _).le
  have hq : Tendsto q atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => lam * t) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hlam).mpr tendsto_id
    have h' := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)).const_mul C
    simpa [q, Function.comp_def, neg_mul] using h'
  have hex (x : Λ) := oma_split_exists (A x) (Es x.1) (Eu x.1)
    (ht x x.property) (hA x x.property) (hSU x x.property)
  choose P hP using hex
  have closedDecay (τ : ℝ → ℝ) (S U : E → Submodule ℝ E)
      (hs : ∀ x ∈ Λ, ∀ t ≥ 0, ∀ v ∈ S x, ‖flowDeriv Φ (τ t) x v‖ ≤ q t * ‖v‖)
      (hu : ∀ x ∈ Λ, ∀ t ≥ 0, ∀ v ∈ U x, ‖flowDeriv Φ (-(τ t)) x v‖ ≤ q t * ‖v‖)
      (hi : ∀ t x, x ∈ Λ → ∀ u ∈ U x, flowDeriv Φ (τ t) x u ∈ U (Φ (τ t,x)))
      (he : ∀ (x : Λ) (v : E), ∃ a : ℝ, ∃ s ∈ S x.1, ∃ u ∈ U x.1,
        a • flowVec Φ x.1 + s + u = v) :
      IsClosed {p : Λ × E | p.2 ∈ S p.1.1} := by
    have eq : {p : Λ × E | p.2 ∈ S p.1.1} =
        ⋂ t : ℝ, ⋂ _ : 0 ≤ t, {p : Λ × E | ‖flowDeriv Φ (τ t) p.1.1 p.2‖ ≤ q t * ‖p.2‖} := by
      ext ⟨x,v⟩
      simp only [mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro hv t ht'
        exact hs x x.property t ht' v hv
      · intro hv
        obtain ⟨a,s,hsm,u,hum,heq⟩ := he x v
        have hInvU (t : ℝ) (ht' : 0 ≤ t) :
            ‖u‖ ≤ q t * ‖flowDeriv Φ (τ t) x.1 u‖ := by
          have h := hu (Φ (τ t,x.1)) (hInv (τ t) x x.property) t ht'
            (flowDeriv Φ (τ t) x.1 u) (hi t x x.property u hum)
          simpa only [hInverse] using h
        obtain ⟨rfl,rfl⟩ := oma_decay hq hq0 hm (fun t => flowDeriv Φ (τ t) x.1)
          (fun t => flowVec Φ (Φ (τ t,x.1))) a s u v (flowVec Φ x.1) heq
          (fun t => hTransport (τ t) x) (fun t => hb _ (hInv (τ t) x x.property))
          (fun t ht' => hs x x.property t ht' s hsm) hInvU hv
        simp at heq
        exact heq ▸ hsm
    rw [eq]
    refine isClosed_iInter fun t => isClosed_iInter fun _ => ?_
    have hf : Continuous (fun p : Λ × E => flowDeriv Φ (τ t) p.1.1) :=
      hD.comp (continuous_const.prodMk (continuous_subtype_val.comp continuous_fst))
    exact isClosed_le (hf.clm_apply continuous_snd).norm (continuous_const.mul continuous_snd.norm)
  have hdS (x : Λ) (v : E) : ∃ a : ℝ, ∃ s ∈ Es x.1, ∃ u ∈ Eu x.1,
      a • flowVec Φ x.1 + s + u = v := by
    obtain ⟨a,ha'⟩ := Submodule.mem_span_singleton.mp (hP x v).1
    exact ⟨a,_,(hP x v).2.1,_,(hP x v).2.2.1,ha' ▸ (hP x v).2.2.2⟩
  have hdU (x : Λ) (v : E) : ∃ a : ℝ, ∃ u ∈ Eu x.1, ∃ s ∈ Es x.1,
      a • flowVec Φ x.1 + u + s = v := by
    obtain ⟨a,s,hs,u,hu,he⟩ := hdS x v
    exact ⟨a,u,hu,s,hs,by rwa [add_right_comm]⟩
  have hClosedS := closedDecay id Es Eu hStable hUnstable (fun t => hEu t) hdS
  have hClosedU := closedDecay (fun t => -t) Eu Es hUnstable
    (by simpa only [neg_neg] using hStable) (fun t => hEs (-t)) hdU
  have hc := oma_split_continuous A (fun x => Es x.1) (fun x => Eu x.1)
    hClosedA hClosedS hClosedU (fun x => hA x x.property) (fun x => hSU x x.property) P hP
  let f0 := ContinuousLinearMap.fst ℝ E (E × E)
  let fs := (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))
  let fu := (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))
  let P0 (x : Λ) := f0.comp (P x)
  let Ps (x : Λ) := fs.comp (P x)
  let Pu (x : Λ) := fu.comp (P x)
  have c0 : Continuous P0 := continuous_const.clm_comp hc
  have cs : Continuous Ps := continuous_const.clm_comp hc
  have cu : Continuous Pu := continuous_const.clm_comp hc
  refine ⟨⟨P0,Ps,Pu,c0,cs,cu,hP⟩, ?_, ?_⟩
  · apply oma_rank (fun x : Λ => Es x.1) Ps cs (fun x v => (hP x v).2.1)
    intro x v hv
    have h := hP x v
    have hz' := oma_split_zero (A x) (Es x.1) (Eu x.1) (hA x x.property) (hSU x x.property)
      ((P x v).1,(P x v).2.1-v,(P x v).2.2) h.1 ((Es x.1).sub_mem h.2.1 hv) h.2.2.1 (by
        change (P x v).1 + ((P x v).2.1 - v) + (P x v).2.2 = 0
        rw [show (P x v).1 + ((P x v).2.1 - v) + (P x v).2.2 =
          ((P x v).1 + (P x v).2.1 + (P x v).2.2) - v by abel, h.2.2.2, sub_self])
    exact sub_eq_zero.mp (congrArg (fun w : E × E × E => w.2.1) hz')
  · apply oma_rank (fun x : Λ => Eu x.1) Pu cu (fun x v => (hP x v).2.2.1)
    intro x v hv
    have h := hP x v
    have hz' := oma_split_zero (A x) (Es x.1) (Eu x.1) (hA x x.property) (hSU x x.property)
      ((P x v).1,(P x v).2.1,(P x v).2.2-v) h.1 h.2.1 ((Eu x.1).sub_mem h.2.2.1 hv) (by
        change (P x v).1 + (P x v).2.1 + ((P x v).2.2 - v) = 0
        rw [← add_sub_assoc, h.2.2.2, sub_self])
    exact sub_eq_zero.mp (congrArg (fun w : E × E × E => w.2.2) hz')
