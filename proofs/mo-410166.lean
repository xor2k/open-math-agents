import OMAStatements.S_mo_410166

namespace OMA.P_mo_410166

open S_mo_410166 MvPolynomial Projectivization Set Module Submodule
open scoped BigOperators

noncomputable section

private abbrev V := Fin 5 → ℂ
private abbrev H := homogeneousSubmodule (Fin 5) ℂ 2
private abbrev W := Dual ℂ H

private def q (x : V) : W where
  toFun f := eval x f.val
  map_add' f g := map_add (eval x) f.val g.val
  map_smul' c f := by simp [smul_eq_mul]

private def lin (a : Dual ℂ V) : Form :=
  ∑ i : Fin 5, C (a ((Pi.basisFun ℂ (Fin 5)) i)) * X i

private lemma lin_hom (a : Dual ℂ V) : (lin a).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ i

@[simp] private lemma eval_lin (a : Dual ℂ V) (x : V) : eval x (lin a) = a x := by
  have hx := congrArg a ((Pi.basisFun ℂ (Fin 5)).sum_repr x)
  simp only [map_sum, map_smul, smul_eq_mul] at hx
  rw [← hx]
  simp only [lin, map_sum, map_mul, eval_C, eval_X]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
  congr 1

private def coord (i : Fin 5) : Dual ℂ V := LinearMap.proj i

private lemma lin_coord (i : Fin 5) : lin (coord i) = X i := by
  simp [lin, coord, Pi.basisFun_apply, Pi.single_apply, eq_comm (a := i)]

private def mulLin (a b : Dual ℂ V) : H := ⟨lin a * lin b, (lin_hom a).mul (lin_hom b)⟩

@[simp] private lemma q_mulLin (x : V) (a b : Dual ℂ V) :
    q x (mulLin a b) = a x * b x := by
  simp [q, mulLin]

private lemma exponent_pair {d : Fin 5 →₀ ℕ} (h : d.degree = 2) :
    ∃ i j, d = Finsupp.single i 1 + Finsupp.single j 1 := by
  obtain ⟨i, j, hij⟩ := Multiset.card_eq_two.mp
    (show (Finsupp.toMultiset d).card = 2 by
      rw [Finsupp.card_toMultiset]
      exact h)
  refine ⟨i, j, ?_⟩
  have he := congrArg Multiset.toFinsupp hij
  simpa [← Multiset.singleton_add, Multiset.toFinsupp_add] using he

private lemma hFinite : Finite {d : Fin 5 →₀ ℕ // d.degree = 2} := by
  apply Finite.of_equiv (Sym (Fin 5) 2)
  exact Sym.equivNatSum _ _

local instance : Finite {d : Fin 5 →₀ ℕ // d.degree = 2} := hFinite

private def quadEquiv :
    H ≃ₗ[ℂ] ({d : Fin 5 →₀ ℕ // d.degree = 2} →₀ ℂ) := by
  unfold H
  rw [homogeneousSubmodule_eq_finsupp_supported]
  exact AddMonoidAlgebra.supportedEquivFinsupp (R := ℂ) (S := ℂ) {d : Fin 5 →₀ ℕ | d.degree = 2}

local instance : Module.Finite ℂ H := Module.Finite.of_surjective
  quadEquiv.symm.toLinearMap quadEquiv.symm.surjective

private lemma quad_dim : finrank ℂ H = 15 := by
  let e : Sym (Fin 5) 2 ≃ {d : Fin 5 →₀ ℕ // d.degree = 2} := Sym.equivNatSum _ _
  let := Fintype.ofFinite {d : Fin 5 →₀ ℕ // d.degree = 2}
  rw [quadEquiv.finrank_eq, Module.finrank_finsupp_self, ← Fintype.card_congr e,
    Sym.card_sym_eq_choose, Fintype.card_fin]
  decide

private lemma quad_ext (L : W) (h : ∀ i j, L (mulLin (coord i) (coord j)) = 0) : L = 0 := by
  ext f
  change L f = 0
  have hf : (f.val).IsHomogeneous 2 := f.property
  have aux : ∀ d ∈ f.val.support, (monomial d (coeff d f.val) : Form) ∈ H := by
    intro d hd
    exact isHomogeneous_monomial _ (by simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hf (mem_support_iff.mp hd))
  have hs : f = ∑ d ∈ f.val.support.attach,
      (⟨monomial d.val (coeff d.val f.val), aux d.val d.property⟩ : H) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact f.val.support_sum_monomial_coeff.symm.trans (Finset.sum_attach _ _).symm
  rw [hs, map_sum]
  apply Finset.sum_eq_zero
  intro d _
  obtain ⟨i, j, hij⟩ := exponent_pair (by simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hf (mem_support_iff.mp d.property))
  have he : (⟨monomial d.val (coeff d.val f.val), aux d.val d.property⟩ : H) =
      coeff d.val f.val • mulLin (coord i) (coord j) := by
    apply Subtype.ext
    change monomial d.val (coeff d.val f.val) = coeff d.val f.val • (lin (coord i) * lin (coord j))
    rw [lin_coord, lin_coord, X, X, monomial_mul, one_mul, smul_monomial, smul_eq_mul,
      mul_one, ← hij]
  rw [he, map_smul, h, smul_zero]

private lemma q_ne_zero {x : V} (hx : x ≠ 0) : q x ≠ 0 := by
  intro h
  apply hx
  funext i
  have hi := LinearMap.congr_fun h (mulLin (coord i) (coord i))
  simpa [coord, mul_eq_zero] using hi

local instance : TopologicalSpace ProjectiveFourSpace := zariskiTopology

private lemma closed_zero {d : ℕ} {f : Form} (hf : f.IsHomogeneous d) :
    IsClosed (S_mo_410166.zeroLocus f) := by
  apply isOpen_compl_iff.mp
  change @IsOpen ProjectiveFourSpace zariskiTopology _
  unfold zariskiTopology
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨d, f, hf, rfl⟩


private lemma closed_quad (B : Submodule ℂ W) :
    IsClosed {p : ProjectiveFourSpace | q p.rep ∈ B} := by
  have he : {p : ProjectiveFourSpace | q p.rep ∈ B} =
      ⋂ f : B.dualCoannihilator, S_mo_410166.zeroLocus (f.val : H).val := by
    ext p
    have hB := Subspace.dualCoannihilator_dualAnnihilator_eq (W := B)
    change q p.rep ∈ B ↔ _
    conv_lhs => rw [← hB, Submodule.mem_dualAnnihilator]
    simp only [Set.mem_iInter, S_mo_410166.zeroLocus, Set.mem_ofPred_eq]
    exact ⟨fun h f => h f.val f.property, fun h f hf => h ⟨f, hf⟩⟩
  rw [he]
  exact isClosed_iInter fun f => closed_zero f.val.property

private def contract (a : Dual ℂ V) : W →ₗ[ℂ] V :=
  LinearMap.pi fun i => Dual.eval ℂ H (mulLin a (coord i))

@[simp] private lemma contract_q (a : Dual ℂ V) (x : V) :
    contract a (q x) = a x • x := by
  ext i
  exact q_mulLin x a (coord i)

private def combine {ι : Type*} [Fintype ι] (x : ι → V) : (ι → ℂ) →ₗ[ℂ] V where
  toFun c := ∑ i, c i • x i
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c d := by simp [Finset.smul_sum, smul_smul]

private lemma combine_range {ι : Type*} [Fintype ι] (x : ι → V) :
    (combine x).range = span ℂ (Set.range x) := by
  ext v
  exact (mem_span_range_iff_exists_fun ℂ).symm

private def evalFamily {ι : Type*} (x : ι → V) : Dual ℂ V →ₗ[ℂ] (ι → ℂ) :=
  LinearMap.pi fun i => Dual.eval ℂ V (x i)

private lemma evalFamily_rank {ι : Type*} [Fintype ι] (x : ι → V) :
    finrank ℂ (evalFamily x).range = finrank ℂ (combine x).range := by
  classical
  let b := Pi.basisFun ℂ ι
  let D := b.dualBasis.equivFun
  have hD (φ : Dual ℂ (ι → ℂ)) (i : ι) : D φ i = φ (b i) := by
    simp [D, Basis.equivFun_apply]
  have he : evalFamily x = D.toLinearMap.comp (combine x).dualMap := by
    ext φ i
    change φ (x i) = D ((combine x).dualMap φ) i
    rw [hD]
    change φ (x i) = φ (combine x (b i))
    congr 1
    simp [b, Pi.basisFun_apply, combine, Pi.single_apply]
  rw [he, LinearMap.range_comp, D.finrank_map_eq, LinearMap.finrank_range_dualMap_eq_finrank_range]

private lemma span_weighted {ι : Type*} (x : ι → V) (c : ι → ℂ) (hc : ∀ i, c i ≠ 0) :
    span ℂ (Set.range fun i => c i • x i) = span ℂ (Set.range x) := by
  apply le_antisymm <;> rw [span_le] <;> rintro _ ⟨i, rfl⟩
  · exact smul_mem _ _ (subset_span (Set.mem_range_self i))
  · simpa [smul_smul, hc i] using
      (span ℂ (Set.range fun i => c i • x i)).smul_mem (c i)⁻¹
        (subset_span (Set.mem_range_self i))

/-- A nonzero sum of squares supported on the old vector span limits the growth of that span. -/
private lemma rank_step {ι : Type*} [Fintype ι] (E : Submodule ℂ V)
    (x : ι → V) (c : ι → ℂ) (hc : ∀ i, c i ≠ 0)
    (hne : ∑ i, c i • q (x i) ≠ 0)
    (h : ∀ a, contract a (∑ i, c i • q (x i)) ∈ E) :
    2 * finrank ℂ (E ⊔ span ℂ (Set.range x) : Submodule ℂ V) + 1 ≤
      2 * finrank ℂ E + Fintype.card ι := by
  classical
  let B := combine fun i => c i • x i
  let T := span ℂ (Set.range x)
  let A := E.mkQ.comp B
  have hB : B.range = T := (combine_range _).trans (span_weighted x c hc)
  have he (a : Dual ℂ V) :
      B (evalFamily x a) = contract a (∑ i, c i • q (x i)) := by
    simp only [B, combine, evalFamily, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply,
      Dual.eval_apply, map_sum, map_smul, contract_q, smul_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
  have horth : (evalFamily x).range ≤ A.ker := by
    rintro _ ⟨a, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, he]
    exact (Submodule.Quotient.mk_eq_zero E).mpr (h a)
  have hdim := A.finrank_range_add_finrank_ker
  have hrank := Submodule.finrank_mono horth
  rw [evalFamily_rank, combine_range] at hrank
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  have hT : 0 < finrank ℂ (E ⊓ T : Submodule ℂ V) := by
    by_contra! hbot
    have hbot : E ⊓ T = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hbot)
    apply hne
    apply quad_ext
    intro i j
    have hm : contract (coord i) (∑ k, c k • q (x k)) ∈ E ⊓ T :=
      ⟨h _, hB ▸ ⟨evalFamily x (coord i), he _⟩⟩
    rw [hbot, Submodule.mem_bot] at hm
    exact congrFun hm j
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq E T
  have hquot : finrank ℂ A.range + finrank ℂ E = finrank ℂ (E ⊔ T : Submodule ℂ V) := by
    rw [LinearMap.range_comp, hB]
    let B' := E.mkQ.domRestrict (E ⊔ T)
    have hR : B'.range = T.map E.mkQ := by
      rw [LinearMap.range_domRestrict, Submodule.map_sup]
      simp
    have hK : B'.ker = E.comap (E ⊔ T : Submodule ℂ V).subtype := by
      ext v
      change E.mkQ v.val = 0 ↔ v.val ∈ E
      exact Submodule.Quotient.mk_eq_zero E
    have hdim' := B'.finrank_range_add_finrank_ker
    rwa [hR, hK, (Submodule.comapSubtypeEquivOfLe le_sup_left).finrank_eq] at hdim'
  change finrank ℂ T ≤ _ at hrank
  change 2 * finrank ℂ (E ⊔ T : Submodule ℂ V) + 1 ≤ _
  omega

private def vectors (S : Set ProjectiveFourSpace) : Submodule ℂ V :=
  span ℂ (Projectivization.rep '' S)

private def squares (S : Set ProjectiveFourSpace) : Submodule ℂ W :=
  span ℂ ((q ∘ Projectivization.rep) '' S)

private lemma contract_mem (S : Set ProjectiveFourSpace) (a : Dual ℂ V)
    {t : W} (ht : t ∈ squares S) : contract a t ∈ vectors S := by
  apply (span_le (p := (vectors S).comap (contract a))).mpr _ ht
  rintro _ ⟨p, hp, rfl⟩
  change contract a (q p.rep) ∈ vectors S
  rw [contract_q]
  exact smul_mem _ _ (subset_span ⟨p, hp, rfl⟩)

private lemma finrank_sup_disjoint {M : Type*} [AddCommGroup M] [Module ℂ M]
    [Module.Finite ℂ M] {A B : Submodule ℂ M} (h : Disjoint A B) :
    finrank ℂ (A ⊔ B : Submodule ℂ M) = finrank ℂ A + finrank ℂ B := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [h.eq_bot, finrank_bot, add_zero] at he
  exact he

/-- A connected projective set spanning a vector space of dimension $r$ has at least
$2r-1$ independent quadratic evaluation vectors. -/
private lemma connected_rank {C : Set ProjectiveFourSpace} (hC : IsConnected C) :
    2 * finrank ℂ (vectors C) ≤ finrank ℂ (squares C) + 1 := by
  classical
  let good := {n : ℕ | ∃ S : Set ProjectiveFourSpace, S ⊆ C ∧ S.Nonempty ∧
    2 * finrank ℂ (vectors S) ≤ finrank ℂ (squares S) + 1 ∧ finrank ℂ (squares S) = n}
  have hb : BddAbove good := by
    refine ⟨finrank ℂ W, ?_⟩
    rintro n ⟨S, _, _, _, rfl⟩
    exact Submodule.finrank_le _
  have hn : good.Nonempty := by
    obtain ⟨p, hp⟩ := hC.nonempty
    refine ⟨1, {p}, Set.singleton_subset_iff.mpr hp, Set.singleton_nonempty _, ?_, ?_⟩
    · rw [vectors, squares, Set.image_singleton, Set.image_singleton]
      dsimp only [Function.comp_apply]
      rw [finrank_span_singleton p.rep_nonzero, finrank_span_singleton (q_ne_zero p.rep_nonzero)]
    · rw [squares, Set.image_singleton, Function.comp_apply, finrank_span_singleton (q_ne_zero p.rep_nonzero)]
  obtain ⟨n, hn⟩ := hb.exists_isGreatest_of_nonempty hn
  obtain ⟨S, hSC, hS, hgood, hSn⟩ := hn.1
  let B := squares S
  let outside := {p ∈ C | q p.rep ∉ B}
  by_cases hd : Disjoint B (squares outside)
  · let U := {p : ProjectiveFourSpace | q p.rep ∈ B}
    let T := {p : ProjectiveFourSpace | q p.rep ∈ squares outside}
    have hcover : C ⊆ U ∪ T := by
      intro p hp
      by_cases hpB : q p.rep ∈ B
      · exact Or.inl hpB
      · exact Or.inr (subset_span ⟨p, ⟨hp, hpB⟩, rfl⟩)
    have hsep : C ∩ (U ∩ T) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro p ⟨_, hpB, hpT⟩
      exact q_ne_zero p.rep_nonzero (Submodule.disjoint_def.mp hd _ hpB hpT)
    have hCU : C ⊆ U := by
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp hC.isPreconnected U T
        (closed_quad _) (closed_quad _) hcover hsep with h | h
      · exact h
      · obtain ⟨p, hp⟩ := hS
        have hpB : q p.rep ∈ B := subset_span ⟨p, hp, rfl⟩
        exact (q_ne_zero p.rep_nonzero
          (Submodule.disjoint_def.mp hd _ hpB (h (hSC hp)))).elim
    have hV : vectors C ≤ vectors S := by
      rw [vectors, span_le]
      rintro _ ⟨p, hp, rfl⟩
      by_contra hpE
      obtain ⟨a, ha, haE⟩ := (vectors S).exists_dual_map_eq_bot_of_notMem hpE inferInstance
      have hm := contract_mem S a (hCU hp)
      rw [contract_q] at hm
      have hh : a (a p.rep • p.rep) ∈ (vectors S).map a := ⟨_, hm, rfl⟩
      rw [haE, Submodule.mem_bot, map_smul, smul_eq_mul] at hh
      exact (mul_ne_zero ha ha) hh
    have hW : squares S ≤ squares C := span_mono (Set.image_mono hSC)
    have := Submodule.finrank_mono hV
    have := Submodule.finrank_mono hW
    omega
  · have hh : ∃ t, t ∈ B ∧ t ∈ squares outside ∧ t ≠ 0 := by
      rw [Submodule.disjoint_def] at hd
      push Not at hd
      exact hd
    obtain ⟨y, hyB, hyT, hy0⟩ := hh
    obtain ⟨t, hts, _, ht, htli⟩ :=
      exists_finset_span_eq_linearIndepOn ℂ ((q ∘ Projectivization.rep) '' outside)
    have hy : y ∈ span ℂ (t : Set W) := ht.symm ▸ hyT
    obtain ⟨d, hdt, hdy⟩ := mem_span_set.mp hy
    let P (m : ℕ) := ∃ c : W →₀ ℂ, (c.support : Set W) ⊆ (t : Set W) ∧
      c.support.card = m ∧ c.sum (fun v a => a • v) ∈ B ∧ c.sum (fun v a => a • v) ≠ 0
    have hex : ∃ m, P m := ⟨d.support.card, d, hdt, rfl, hdy ▸ hyB, hdy ▸ hy0⟩
    -- A shortest relation meeting the old span loses at most one independent square.
    obtain ⟨c, hct, hcmin, hcB, hc0⟩ := Nat.find_spec hex
    have hcs : c.support.Nonempty := by
      by_contra h
      have he := Finset.not_nonempty_iff_eq_empty.mp h
      exact hc0 (by simp [Finsupp.sum, he])
    obtain ⟨j, hj⟩ := hcs
    let u := c.support.erase j
    have hut : (u : Set W) ⊆ (t : Set W) := fun z hz => hct (Finset.mem_of_mem_erase hz)
    have hul := htli.mono hut
    have hdu : Disjoint B (span ℂ (u : Set W)) := by
      rw [Submodule.disjoint_def]
      intro z hzB hzU
      by_contra hz
      obtain ⟨e, hecard, heU, hez⟩ := mem_span_set_iff_exists_finsupp_le_finrank.mp hzU
      have hmin := Nat.find_min' hex
        (show P e.support.card from ⟨e, heU.trans hut, rfl, hez ▸ hzB, hez ▸ hz⟩)
      rw [finrank_span_finset_eq_card hul] at hecard
      have hu : u.card < c.support.card := Finset.card_erase_lt_of_mem hj
      omega
    have hp (i : c.support) : ∃ p ∈ outside, q p.rep = i.val := hts (hct i.property)
    choose p hpo hpq using hp
    let S' := S ∪ Set.range p
    have hS'C : S' ⊆ C := by
      rintro z (hz | ⟨i, rfl⟩)
      · exact hSC hz
      · exact (hpo i).1
    have hSS' : S ⊆ S' := Set.subset_union_left
    have hBs : B ≤ squares S' := span_mono (Set.image_mono hSS')
    have hnew (i : c.support) : i.val ∈ squares S' :=
      hpq i ▸ subset_span ⟨p i, Or.inr (Set.mem_range_self i), rfl⟩
    have hU : span ℂ (u : Set W) ≤ squares S' := by
      rw [span_le]
      exact fun _ hz => hnew ⟨_, Finset.mem_of_mem_erase hz⟩
    have hcard := Submodule.finrank_mono (sup_le hBs hU)
    rw [finrank_sup_disjoint hdu, finrank_span_finset_eq_card hul] at hcard
    have hv : vectors S' = vectors S ⊔ span ℂ (Set.range fun i => (p i).rep) := by
      change span ℂ (Projectivization.rep '' (S ∪ Set.range p)) = _
      rw [Set.image_union, Submodule.span_union, ← Set.range_comp' Projectivization.rep p]
      rfl
    have hsum : ∑ i : c.support, c i.val • q (p i).rep = c.sum (fun v a => a • v) := by
      simp only [hpq, Finsupp.sum]
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach c.support (fun x : W => c x • x)
    have hr := rank_step (vectors S) (fun i => (p i).rep) (fun i => c i.val)
      (fun i => Finsupp.mem_support_iff.mp i.property) (hsum.symm ▸ hc0)
      (fun a => contract_mem S a (hsum.symm ▸ hcB))
    rw [← hv, Fintype.card_coe] at hr
    have hu : u.card + 1 = c.support.card := Finset.card_erase_add_one hj
    have hgood' : 2 * finrank ℂ (vectors S') ≤ finrank ℂ (squares S') + 1 := by
      change finrank ℂ (squares S) + u.card ≤ _ at hcard
      omega
    have hle := hn.2 (show finrank ℂ (squares S') ∈ good from
      ⟨S', hS'C, hS.mono hSS', hgood', rfl⟩)
    have hlt : B < squares S' := by
      refine lt_of_le_of_ne hBs ?_
      intro he
      let i : c.support := ⟨j, hj⟩
      exact (hpo i).2 (he ▸ (hpq i).symm ▸ hnew i)
    have hfin := Submodule.finrank_lt_finrank_of_lt hlt
    change finrank ℂ (squares S) < _ at hfin
    omega

private lemma upper {k : ℕ} (Q : Fin k → Form) (hli : LinearIndependent ℂ Q)
    (hQ : ∀ i, (Q i).IsHomogeneous 2) (hcomp : HasNondegenerateComponent Q) : k ≤ 6 := by
  classical
  let Z : Set ProjectiveFourSpace := ⋂ i, S_mo_410166.zeroLocus (Q i)
  change ∃ p : Z, _ at hcomp
  obtain ⟨p, _, hnon⟩ := hcomp
  let C := (Subtype.val : Z → ProjectiveFourSpace) '' connectedComponent p
  have hC : IsConnected C :=
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have hV : vectors C = ⊤ := by
    by_contra ht
    obtain ⟨a, ha, haV⟩ := (vectors C).exists_dual_map_eq_bot_of_lt_top
      (lt_top_iff_ne_top.mpr ht) inferInstance
    have hne : lin a ≠ 0 := by
      intro h
      apply ha
      apply LinearMap.ext
      intro x
      change a x = 0
      rw [← eval_lin, h, map_zero]
    obtain ⟨z, hz⟩ := hnon (lin a) hne (lin_hom a)
    have hm : z.val.val.rep ∈ vectors C := subset_span ⟨z.val.val, ⟨z.val, z.property, rfl⟩, rfl⟩
    have hh : a z.val.val.rep ∈ (vectors C).map a := ⟨_, hm, rfl⟩
    rw [haV, Submodule.mem_bot] at hh
    exact hz ((eval_lin _ _).trans hh)
  have hr := connected_rank hC
  rw [hV, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
  let Q' : Fin k → H := fun i => ⟨Q i, hQ i⟩
  have hli' : LinearIndependent ℂ Q' := LinearIndependent.of_comp H.subtype hli
  have hz : span ℂ (Set.range Q') ≤ (squares C).dualCoannihilator := by
    rw [span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_dualCoannihilator]
    intro t ht
    have hs : squares C ≤ (Dual.eval ℂ H (Q' i)).ker := by
      rw [squares, span_le]
      rintro _ ⟨z, ⟨w, hw, rfl⟩, rfl⟩
      exact Set.mem_iInter.mp w.property i
    exact hs ht
  have hk := Submodule.finrank_mono hz
  rw [finrank_span_eq_card hli', Fintype.card_fin] at hk
  have hsum : finrank ℂ (squares C) + finrank ℂ (squares C).dualCoannihilator = 15 :=
    (Subspace.finrank_add_finrank_dualCoannihilator_eq (squares C)).trans quad_dim
  omega

private lemma eval_scale {f : Form} {d : ℕ} (hf : f.IsHomogeneous d)
    (a : ℂ) (x : V) : eval (a • x) f = a ^ d * eval x f := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hd : m.degree = d := by
    simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hf (mem_support_iff.mp hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hd]
  ring

private lemma zero_mk {f : Form} {d : ℕ} (hf : f.IsHomogeneous d) {x : V} (hx : x ≠ 0) :
    Projectivization.mk ℂ x hx ∈ S_mo_410166.zeroLocus f ↔ eval x f = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx
  change eval (Projectivization.mk ℂ x hx).rep f = 0 ↔ _
  rw [← ha]
  change eval ((a : ℂ) • x) f = 0 ↔ _
  rw [eval_scale hf, mul_eq_zero]
  simp [Units.ne_zero a]

private def leftIndex : Fin 6 → Fin 5 := ![1, 1, 1, 2, 2, 3]
private def rightIndex : Fin 6 → Fin 5 := ![2, 3, 4, 3, 4, 4]

private def starQuad (i : Fin 6) : Form := X (leftIndex i) * X (rightIndex i)

private lemma star_hom (i : Fin 6) : (starQuad i).IsHomogeneous 2 :=
  (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)

private lemma star_independent : LinearIndependent ℂ starQuad := by
  classical
  let e (i : Fin 6) : Fin 5 →₀ ℕ := Finsupp.single (leftIndex i) 1 + Finsupp.single (rightIndex i) 1
  have he : Function.Injective e := by
    have hh : Function.Injective (fun i : Fin 6 => fun j : Fin 5 =>
        (if leftIndex i = j then 1 else 0) + (if rightIndex i = j then 1 else 0) : Fin 6 → Fin 5 → ℕ) := by
      decide
    intro i j hij
    apply hh
    funext a
    simpa [e, Finsupp.single_apply] using DFunLike.congr_fun hij a
  have hq (i : Fin 6) : starQuad i = monomial (e i) 1 := by
    simp [starQuad, X, monomial_mul, e]
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hz := congrArg (coeff (e i)) hc
  simpa [hq, coeff_sum, coeff_smul, MvPolynomial.coeff_monomial, he.eq_iff, smul_eq_mul] using hz

private def ray (i : Fin 4) (t : ℂ) : V :=
  Pi.single 0 1 + Pi.single i.succ t

private lemma ray_apply (i : Fin 4) (t : ℂ) (j : Fin 5) :
    ray i t j = if j = 0 then 1 else if j = i.succ then t else 0 := by
  by_cases hj : j = 0
  · subst j
    simp [ray, Fin.succ_ne_zero]
  · simp [ray, Pi.single_apply, hj, eq_comm (a := j)]

private lemma ray_ne (i : Fin 4) (t : ℂ) : ray i t ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [ray_apply] at this

private def linePoint (i : Fin 4) (t : CofiniteTopology ℂ) : ProjectiveFourSpace :=
  Projectivization.mk ℂ (ray i (CofiniteTopology.of.symm t)) (ray_ne _ _)

private lemma ray_zero (i : Fin 4) (t : ℂ) (k : Fin 6) : eval (ray i t) (starQuad k) = 0 := by
  have hl : ∀ k, leftIndex k ≠ 0 := by decide
  have hr : ∀ k, rightIndex k ≠ 0 := by decide
  have hne : ∀ k, leftIndex k ≠ rightIndex k := by decide
  simp only [starQuad, eval_mul, eval_X, ray_apply, hl, hr, if_false]
  by_cases h : leftIndex k = i.succ
  · have hh : rightIndex k ≠ i.succ := fun he => hne k (h.trans he.symm)
    simp [hh]
  · simp [h]

private lemma line_continuous (i : Fin 4) : Continuous (linePoint i) := by
  change @Continuous _ _ _ (TopologicalSpace.generateFrom _) _
  rw [continuous_generateFrom_iff]
  rintro _ ⟨d, f, hf, rfl⟩
  rw [preimage_compl]
  apply isOpen_compl_iff.mpr
  rw [CofiniteTopology.isClosed_iff]
  let g (j : Fin 5) : Polynomial ℂ :=
    if j = 0 then 1 else if j = i.succ then Polynomial.X else 0
  let P := MvPolynomial.eval₂ Polynomial.C g f
  have hP (t : ℂ) : P.eval t = eval (ray i t) f := by
    change (Polynomial.evalRingHom t) (eval₂ Polynomial.C g f) = _
    rw [eval₂_comp_left]
    have hcomp : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ :=
      RingHom.ext fun a => Polynomial.eval_C
    rw [hcomp, eval₂_id]
    have hg : (⇑(Polynomial.evalRingHom t) ∘ g) = ray i t := by
      funext j
      change Polynomial.eval t (g j) = ray i t j
      rw [ray_apply]
      by_cases hj : j = 0 <;> by_cases hi : j = i.succ <;> simp [g, hj, hi]
    rw [hg]
  have hs : linePoint i ⁻¹' S_mo_410166.zeroLocus f =
      CofiniteTopology.of.symm ⁻¹' {t | P.IsRoot t} := by
    ext t
    change Projectivization.mk ℂ _ _ ∈ S_mo_410166.zeroLocus f ↔ P.IsRoot _
    rw [zero_mk hf, Polynomial.IsRoot, hP]
  rw [hs]
  by_cases h : P = 0
  · left
    simp [h, Polynomial.IsRoot]
  · right
    exact (Polynomial.finite_setOfPred_isRoot h).preimage CofiniteTopology.of.symm.injective.injOn

private def origin : ProjectiveFourSpace := linePoint 0 (CofiniteTopology.of 0)

private lemma line_zero (i : Fin 4) : linePoint i (CofiniteTopology.of 0) = origin := by
  unfold origin linePoint
  simp only [Equiv.symm_apply_apply, ray, Pi.single_zero, add_zero]

private lemma line_one_ne_origin (i : Fin 4) : linePoint i (CofiniteTopology.of 1) ≠ origin := by
  rw [← line_zero i]
  intro he
  unfold linePoint at he
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp he
  have hi := congrFun ha i.succ
  simp [ray_apply, Fin.succ_ne_zero] at hi

private lemma closed_origin : IsClosed ({origin} : Set ProjectiveFourSpace) := by
  have he : ({origin} : Set ProjectiveFourSpace) =
      ⋂ i : Fin 4, S_mo_410166.zeroLocus (X i.succ) := by
    ext p
    rw [Set.mem_singleton_iff, Set.mem_iInter]
    change p = origin ↔ ∀ i : Fin 4, eval p.rep (X i.succ) = 0
    simp only [eval_X]
    constructor
    · rintro rfl i
      have he := (zero_mk (isHomogeneous_X ℂ i.succ) (ray_ne 0 0)).mpr
        (by simp [ray_apply, Fin.succ_ne_zero])
      change eval origin.rep (X i.succ) = 0 at he
      simpa only [eval_X] using he
    · intro h
      rw [← p.mk_rep]
      unfold origin linePoint
      apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr
      refine ⟨p.rep 0, ?_⟩
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [ray_apply]
      · simp [ray_apply, h, Fin.succ_ne_zero]
  rw [he]
  exact isClosed_iInter fun i => closed_zero (isHomogeneous_X ℂ i.succ)

private lemma lower : HasNondegenerateComponent starQuad := by
  classical
  let Z : Set ProjectiveFourSpace := ⋂ k, S_mo_410166.zeroLocus (starQuad k)
  have hz (i : Fin 4) (t : CofiniteTopology ℂ) : linePoint i t ∈ Z :=
    Set.mem_iInter.mpr fun k => (zero_mk (star_hom k) _).mpr (ray_zero i _ k)
  let p : Z := ⟨origin, hz 0 (CofiniteTopology.of 0)⟩
  let l (i : Fin 4) (t : CofiniteTopology ℂ) : Z := ⟨linePoint i t, hz i t⟩
  have hl (i : Fin 4) : Continuous (l i) := (line_continuous i).subtype_mk _
  have h0 (i : Fin 4) : l i (CofiniteTopology.of 0) = p := Subtype.ext (line_zero i)
  have hmem (i : Fin 4) (t : CofiniteTopology ℂ) : l i t ∈ connectedComponent p := by
    refine (isConnected_range (hl i)).isPreconnected.subset_connectedComponent ?_ (Set.mem_range_self t)
    exact ⟨CofiniteTopology.of 0, h0 i⟩
  let v (i : Fin 4) (t : CofiniteTopology ℂ) : connectedComponent p := ⟨l i t, hmem i t⟩
  let base : connectedComponent p := ⟨p, mem_connectedComponent⟩
  refine ⟨p, ?_, ?_⟩
  · let D := CofiniteTopology ℂ
    have hv : Continuous (v 0) := (hl 0).subtype_mk _
    have hi : IsIrreducible (Set.range (v 0)) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ D).image _ hv.continuousOn
    have hb : base ∈ Set.range (v 0) := ⟨CofiniteTopology.of 0, Subtype.ext (h0 0)⟩
    have hclosed : IsClosed ({base} : Set (connectedComponent p)) := by
      have he : ({base} : Set (connectedComponent p)) =
          (fun w : connectedComponent p => w.val.val) ⁻¹' {origin} := by
        ext w
        simp only [Set.mem_singleton_iff, Set.mem_preimage]
        exact ⟨fun h => congrArg (fun w : connectedComponent p => w.val.val) h,
          fun h => Subtype.ext (Subtype.ext h)⟩
      rw [he]
      exact closed_origin.preimage (continuous_subtype_val.comp continuous_subtype_val)
    let A : TopologicalSpace.IrreducibleCloseds (connectedComponent p) :=
      ⟨{base}, isIrreducible_singleton, hclosed⟩
    let B : TopologicalSpace.IrreducibleCloseds (connectedComponent p) :=
      ⟨closure (Set.range (v 0)), isIrreducible_iff_closure.mpr hi, isClosed_closure⟩
    refine Order.krullDim_pos_iff.mpr ⟨A, B, lt_of_le_of_ne ?_ ?_⟩
    · exact Set.singleton_subset_iff.mpr (subset_closure hb)
    · intro hab
      have hm : v 0 (CofiniteTopology.of 1) ∈ (B : Set (connectedComponent p)) :=
        subset_closure (Set.mem_range_self _)
      have he : v 0 (CofiniteTopology.of 1) = base := by
        rw [← hab] at hm
        exact Set.mem_singleton_iff.mp hm
      exact line_one_ne_origin 0 (congrArg (fun w : connectedComponent p => w.val.val) he)
  · intro f hf hhom
    by_contra! h
    obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℂ).mp
      (show f ∈ span ℂ (Set.range X) by rwa [← homogeneousSubmodule_one_eq_span_X])
    have he (x : V) : eval x f = ∑ j : Fin 5, c j * x j := by
      rw [← hc]
      simp
    have ha (i : Fin 4) (t : ℂ) : eval (ray i t) f = 0 :=
      (zero_mk hhom _).mp (h (v i (CofiniteTopology.of t)))
    have hc0 : c 0 = 0 := by
      simpa [he, ray_apply, mul_ite] using ha 0 0
    have hcs (i : Fin 4) : c i.succ = 0 := by
      have h := ha i 1
      rw [he, Fin.sum_univ_succ] at h
      simpa [ray_apply, Fin.succ_ne_zero, hc0, mul_ite, Fin.succ_inj] using h
    apply hf
    rw [← hc]
    apply Finset.sum_eq_zero
    intro j _
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [hc0]
    · simp [hcs i]

end
end OMA.P_mo_410166

theorem OMA.solution : type_of% @OMA.S_mo_410166.main := by
  constructor
  · exact ⟨P_mo_410166.starQuad, P_mo_410166.star_independent,
      P_mo_410166.star_hom, P_mo_410166.lower⟩
  · rintro k ⟨Q, hli, hQ, hcomp⟩
    exact P_mo_410166.upper Q hli hQ hcomp
