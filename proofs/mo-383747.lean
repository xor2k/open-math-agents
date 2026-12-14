import OMAStatements.S_mo_383747

open OMA.S_mo_383747 Module
namespace HodgeProof

variable {V R H S : Type} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup R] [Module ℝ R] [AddCommGroup H] [Module ℚ H]
  [AddCommGroup S] [Module ℝ S] {i : V →+ R} {j : H →+ S}
  {J : R →ₗ[ℝ] R} {E : V →ₗ[ℚ] Dual ℚ V} {B : R →ₗ[ℝ] Dual ℝ R}

private lemma dense (hi : IsRealification i) (P : Submodule ℝ R)
    (h : ∀ v, i v ∈ P) (x : R) : x ∈ P := by
  obtain ⟨_, n, b, d, e⟩ := hi
  rw [← d.sum_repr x]
  exact P.sum_mem fun k _ => P.smul_mem _ (e k ▸ h (b k))

private lemma inj (hi : IsRealification i) : Function.Injective i := by
  obtain ⟨hs, n, b, d, e⟩ := hi
  apply (injective_iff_map_eq_zero i).2
  intro v hv
  have t := congrArg i (b.sum_repr v)
  rw [hv, map_sum] at t
  simp only [hs, e] at t
  have z := Fintype.linearIndependent_iff.mp d.linearIndependent _ t
  rw [← b.sum_repr v]
  exact Finset.sum_eq_zero fun k _ => by
    have hk : b.repr v k = 0 := by exact_mod_cast z k
    rw [hk, zero_smul]

private lemma extendMap (hi : IsRealification i) (hj : IsRealification j)
    (f : V →ₗ[ℚ] H) : ∃ F : R →ₗ[ℝ] S, ∀ v, F (i v) = j (f v) := by
  obtain ⟨hs, n, b, d, e⟩ := hi
  refine ⟨d.constr ℝ (fun k => j (f (b k))), fun v => ?_⟩
  rw [← b.sum_repr v]
  simp only [map_sum, hs, e, map_smul, Basis.constr_basis, hj.1]

private lemma kerSpan (hi : IsRealification i) (hj : IsRealification j)
    (f : V →ₗ[ℚ] H) (F : R →ₗ[ℝ] S) (hf : ∀ v, F (i v) = j (f v)) :
    Submodule.span ℝ (i '' (LinearMap.ker f : Set V)) = LinearMap.ker F := by
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨p, hp⟩ := g.exists_extend
  obtain ⟨P, hP⟩ := extendMap hj hi p
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    change f v = 0 at hv
    change F (i v) = 0
    rw [hf, hv, map_zero]
  intro x hx
  let T := Submodule.span ℝ (i '' (LinearMap.ker f : Set V))
  have a : x ∈ T.comap (LinearMap.id - P.comp F) := by
    apply dense hi
    intro v
    change i v - P (F (i v)) ∈ T
    rw [hf, hP, ← map_sub]
    refine Submodule.subset_span ⟨_, LinearMap.mem_ker.mpr ?_, rfl⟩
    rw [map_sub, sub_eq_zero]
    have h : p (f v) = g (f.rangeRestrict v) := LinearMap.congr_fun hp (f.rangeRestrict v)
    rw [h]
    exact (congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict v))).symm
  change x - P (F x) ∈ T at a
  change F x = 0 at hx
  rwa [hx, map_zero, sub_zero] at a

private lemma rb (hp : IsPolarization i J E B) : Function.Injective B := by
  apply (injective_iff_map_eq_zero B).2
  intro x hx
  by_contra hn
  have t := hp.2.2.2 x hn
  rw [hx, LinearMap.zero_apply] at t
  exact lt_irrefl _ t

private lemma bij (hi : IsRealification i) (hp : IsPolarization i J E B) :
    Function.Bijective E := by
  obtain ⟨n,b,d,e⟩ := hi.2
  letI := Module.Finite.of_basis b
  have he : Function.Injective E := by
    apply (injective_iff_map_eq_zero E).2
    intro v hv
    apply inj hi
    rw [map_zero]
    apply rb hp
    rw [map_zero]
    ext x
    apply dense hi (LinearMap.ker (B (i v))) _ x
    intro w
    rw [LinearMap.mem_ker, hp.1, hv, LinearMap.zero_apply, Rat.cast_zero]
  exact ⟨he, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp he⟩

private lemma spans (hi : IsRealification i) (hp : IsPolarization i J E B)
    (U : Submodule ℚ V) :
    realSpanDual i (U.map E) = (Submodule.span ℝ (i '' (U : Set V))).map B := by
  unfold realSpanDual
  rw [Submodule.map_span]
  congr 1
  ext a
  constructor
  · rintro ⟨_, ⟨u,hu,rfl⟩, ha⟩
    refine ⟨_, ⟨u,hu,rfl⟩, ?_⟩
    ext x
    have t : x ∈ LinearMap.ker (B (i u) - a) := by
      apply dense hi
      intro v
      rw [LinearMap.mem_ker, LinearMap.sub_apply, hp.1, ha, sub_self]
    exact sub_eq_zero.mp t
  · rintro ⟨_, ⟨u,hu,rfl⟩, rfl⟩
    exact ⟨_, ⟨u,hu,rfl⟩, hp.1 u⟩

private lemma correspond (hi : IsRealification i) (hc : IsComplexStructure J)
    (hp : IsPolarization i J E B) (U : Submodule ℚ V) :
    IsHodgeSubspace i J U ↔ IsDualHodgeSubspace i J (U.map E) := by
  have eq (x : R) : dualJ J (B x) = B (-(J x)) := by
    ext y
    change B x (J y) = B (-(J x)) y
    rw [← hp.2.2.1 (-(J x)) y, map_neg, hc, neg_neg]
  unfold IsDualHodgeSubspace
  rw [spans hi hp]
  constructor
  · rintro h _ ⟨x,hx,rfl⟩
    exact ⟨_, Submodule.neg_mem _ (h x hx), (eq x).symm⟩
  intro h x hx
  obtain ⟨y,hy,ey⟩ := h _ ⟨x,hx,rfl⟩
  rw [eq] at ey
  rw [rb hp ey] at hy
  exact (Submodule.neg_mem_iff _).mp hy

private lemma reduction (hi : IsRealification i) (hc : IsComplexStructure J)
    (hp : IsPolarization i J E B) (U : Submodule ℚ V) (hu : IsHodgeSubspace i J U) :
    IsHodgeSubspace i J (dualAnn (U.map E)) ∧ IsCompl U (dualAnn (U.map E)) ∧
    Function.Bijective (restrictDual (U.map E) U) := by
  obtain ⟨n,b,d,e⟩ := hi.2
  letI := Module.Finite.of_basis b
  let W := U.map E
  let A := dualAnn W
  let X := Submodule.span ℝ (i '' (U : Set V))
  let Y := Submodule.span ℝ (i '' (A : Set V))
  have ox (x : R) (hx : x ∈ X) (v : V) (hv : v ∈ A) : B x (i v) = 0 := by
    have l : X ≤ LinearMap.ker (B.flip (i v)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u,hu',rfl⟩
      change B (i u) (i v) = 0
      rw [hp.1, show E u v = 0 from hv _ ⟨u,hu',rfl⟩, Rat.cast_zero]
    exact l hx
  have orth (x : R) (hx : x ∈ X) (y : R) (hy : y ∈ Y) : B x y = 0 := by
    have l : Y ≤ LinearMap.ker (B x) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v,hv,rfl⟩
      exact ox x hx v hv
    exact l hy
  have nz (x : R) (hx : x ∈ X) (h : ∀ z ∈ X, B z x = 0) : x = 0 := by
    by_contra hn
    have t := h (J x) (hu x hx)
    rw [← hp.2.2.1, hc, map_neg, LinearMap.neg_apply, neg_eq_zero] at t
    exact (hp.2.2.2 x hn).ne' t
  have dim : finrank ℚ W = finrank ℚ U :=
    (LinearEquiv.ofBijective E (bij hi hp)).finrank_map_eq U
  have co : IsCompl U A := by
    have ea : A = W.dualCoannihilator := by
      ext v
      rw [Submodule.mem_dualCoannihilator]
      rfl
    apply (Submodule.isCompl_iff_disjoint _ _ ?_).mpr
    · apply Submodule.disjoint_def.mpr
      intro v hv ha
      apply inj hi
      rw [map_zero]
      exact nz _ (Submodule.subset_span ⟨v,hv,rfl⟩) (fun z hz => ox z hz v ha)
    · rw [← dim, ea]
      exact (Subspace.finrank_add_finrank_dualCoannihilator_eq W).ge
  have split (v : V) : v ∈ U ⊔ A := co.sup_eq_top.symm ▸ Submodule.mem_top
  refine ⟨?_, co, ?_⟩
  · intro y hy
    have full : J y ∈ X ⊔ Y := by
      apply dense hi
      intro v
      obtain ⟨u,hu',a,ha,rfl⟩ := Submodule.mem_sup.mp (split v)
      exact Submodule.mem_sup.mpr ⟨_, Submodule.subset_span ⟨u,hu',rfl⟩,
        _, Submodule.subset_span ⟨a,ha,rfl⟩, (map_add i u a).symm⟩
    obtain ⟨x,hx,w,hw,eq⟩ := Submodule.mem_sup.mp full
    have z : x = 0 := by
      apply nz x hx
      intro t ht
      have q : B t (J y) = 0 := by
        rw [← hp.2.2.1, hc, map_neg, orth _ (hu t ht) _ hy, neg_zero]
      rwa [← eq, map_add, orth _ ht _ hw, add_zero] at q
    rw [← eq, z, zero_add]
    exact hw
  · have ri : Function.Injective (restrictDual W U) := by
      apply (injective_iff_map_eq_zero _).2
      intro w hw
      apply Subtype.ext
      ext v
      obtain ⟨u,hu',a,ha,rfl⟩ := Submodule.mem_sup.mp (split v)
      change w.val (u + a) = 0
      rw [map_add, show w.val a = 0 from ha _ w.property, add_zero]
      exact LinearMap.congr_fun hw ⟨u,hu'⟩
    exact ⟨ri, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (dim.trans Subspace.dual_finrank_eq.symm)).mp ri⟩

private lemma elliptic :
    IsRealification ellRealify ∧ IsComplexStructure ellJ ∧
    IsPolarization ellRealify ellJ ellE ellER ∧
    ¬ IsHodgeSubspace ellRealify ellJ (Submodule.span ℚ ({![(1 : ℚ), 0]} : Set (Fin 2 → ℚ))) ∧
    (∀ U : Submodule ℚ (Fin 2 → ℚ), IsHodgeSubspace ellRealify ellJ U → U = ⊥ ∨ U = ⊤) := by
  have hi : IsRealification ellRealify := by
    refine ⟨?_, 2, Pi.basisFun ℚ _, Pi.basisFun ℝ _, ?_⟩
    · intro q v
      ext k
      simp [ellRealify]
    · intro k
      ext l
      simp [ellRealify, Pi.basisFun_apply, Pi.single_apply, apply_ite]
  have hc : IsComplexStructure ellJ := by
    intro x
    ext k
    fin_cases k <;> simp [ellJ]
  have hp : IsPolarization ellRealify ellJ ellE ellER := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v
      simp [ellRealify, ellE, ellER]
    · intro x
      simp [ellER, mul_comm]
    · intro x y
      simp [ellER, ellJ]
      ring
    · intro x hx
      simp [ellER, ellJ]
      by_cases h : x 0 = 0
      · have k : x 1 ≠ 0 := fun k => hx (by ext l; fin_cases l <;> assumption)
        nlinarith [sq_pos_of_ne_zero k]
      nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 1)]
  have no (U : Submodule ℚ (Fin 2 → ℚ)) (hu : IsHodgeSubspace ellRealify ellJ U)
      (hd : finrank ℚ U = 1) : False := by
    obtain ⟨v,hv,gen⟩ := finrank_eq_one_iff'.mp hd
    have ha : v.val ∈ dualAnn (U.map ellE) := by
      rintro _ ⟨u,hu',rfl⟩
      obtain ⟨c,eq⟩ := gen ⟨u,hu'⟩
      have e : c • v.val = u := congrArg Subtype.val eq
      rw [← e, map_smul, LinearMap.smul_apply]
      simp [ellE, mul_comm]
    exact hv (Subtype.ext (Submodule.disjoint_def.mp
      (reduction hi hc hp U hu).2.1.disjoint _ v.property ha))
  refine ⟨hi,hc,hp,fun h => no _ h ?_, ?_⟩
  · apply finrank_span_singleton
    intro e
    simpa using congrFun e 0
  intro U hu
  by_contra! h
  have l := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr h.1)
  have r := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h.2)
  simp at l r
  exact no U hu (by omega)

end HodgeProof

open HodgeProof

theorem OMA.solution : type_of% @OMA.S_mo_383747.main := by
  refine ⟨?_, ?_, ?_, elliptic⟩
  · intro V R _ _ _ _ i J E B hi hc hp
    exact ⟨bij hi hp, correspond hi hc hp⟩
  · intro V R _ _ _ _ i J E B hi hc hp W hw
    let U := W.comap E
    have he := bij hi hp
    have em : U.map E = W := Submodule.map_comap_eq_of_surjective he.2 W
    have hu := (correspond hi hc hp U).mpr (em.symm ▸ hw)
    have red := reduction hi hc hp U hu
    rw [em] at red
    refine ⟨hu, fun x _ => hp.2.2.2 x, ?_, red.1, red.2.1, red.2.2, ?_⟩
    · intro v
      constructor
      · intro h w hw'
        obtain ⟨u,rfl⟩ := he.2 w
        exact h u hw'
      · intro h u hu'
        exact h _ hu'
    · intro T _
      constructor
      · intro h
        rw [← h, Submodule.comap_map_eq_of_injective he.1]
      · rintro rfl
        exact em
  · intro V R H S _ _ _ _ _ _ _ _ i J E B j K g G hi hc hp hj hg hk
    let W := LinearMap.ker g
    let U := W.comap E
    have he := bij hi hp
    have em : U.map E = W := Submodule.map_comap_eq_of_surjective he.2 W
    have eq : realSpanDual i W = LinearMap.ker G := by
      have t := spans hi hp U
      rw [em] at t
      rw [t]
      have k := kerSpan hi hj (g.comp E) (G.comp B)
        (fun v => hg (E v) (B (i v)) (hp.1 v))
      change (Submodule.span ℝ (i '' (LinearMap.ker (g.comp E) : Set V))).map B = _
      rw [k]
      have bs : Function.Surjective B := by
        obtain ⟨n,b,d,e⟩ := hi.2
        letI := Module.Finite.of_basis d
        exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          Subspace.dual_finrank_eq.symm).mp (rb hp)
      rw [LinearMap.ker_comp, Submodule.map_comap_eq_of_surjective bs]
    have hw : IsDualHodgeSubspace i J W := by
      unfold IsDualHodgeSubspace
      rw [eq]
      intro a ha
      rw [LinearMap.mem_ker, hk, LinearMap.mem_ker.mp ha, map_zero]
    have hu := (correspond hi hc hp U).mpr (em.symm ▸ hw)
    have red := reduction hi hc hp U hu
    rw [em] at red
    refine ⟨hw, U, ⟨hu, em, red.2.1, red.2.2⟩, ?_⟩
    rintro T ⟨_,ht,_,_⟩
    change T = (LinearMap.ker g).comap E
    rw [← ht, Submodule.comap_map_eq_of_injective he.1]
