import OMAStatements.S_mo_432230
import Mathlib

namespace OMA.S_mo_432230.Aux

open OMA.S_mo_432230 SimpleGraph MulAction
open scoped BigOperators

section GraphLemmas

variable {V : Type*} [Fintype V]

def walkInduce {G : SimpleGraph V} {S : Set V} :
    ∀ {a b : V} (p : G.Walk a b),
      (∀ v ∈ p.support, v ∈ S) →
      ∀ (ha : a ∈ S) (hb : b ∈ S), (G.induce S).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons (v := b) h q, hp, _, hc =>
    have hb : b ∈ S := hp b (by simp [q.start_mem_support])
    Walk.cons (show (G.induce S).Adj ⟨_, _⟩ ⟨b, hb⟩ from h)
      (walkInduce q (fun v hv => hp v (by simp [hv])) hb hc)

omit [Fintype V] in
lemma isCycle_map_induce {G : SimpleGraph V} {S : Set V} {v : S}
    {c : (G.induce S).Walk v v} (hc : c.IsCycle) :
    (c.map (Embedding.induce S).toHom).IsCycle :=
  hc.map Subtype.val_injective

lemma spineNeighborhood_isCaterpillar {G : SimpleGraph V} (hT : G.IsTree)
    {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    IsCaterpillarSet G (spineNeighborhood p) := by
  classical
  let S := spineNeighborhood p
  have hmem_p : ∀ v ∈ p.support, v ∈ (S : Set V) := by
    intro v hv
    simp only [S, spineNeighborhood, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inl hv
  refine ⟨⟨{ preconnected := fun x y => ?_, nonempty := ⟨⟨a, hmem_p a p.start_mem_support⟩⟩ }, ?_⟩,
      a, b, p, hp, fun v hv => hmem_p v hv, Finset.Subset.rfl⟩
  · have hreach_a : ∀ z : S, (G.induce (S : Set V)).Reachable ⟨a, hmem_p a p.start_mem_support⟩ z := by
      intro ⟨z, hz⟩
      simp only [S, spineNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rcases hz with hz | ⟨u, hu, huv⟩
      · have hq : ∀ w ∈ (p.takeUntil z hz).support, w ∈ (S : Set V) :=
          fun w hw => hmem_p w (Walk.support_takeUntil_subset_support p hz hw)
        exact ⟨walkInduce (p.takeUntil z hz) hq (hmem_p a p.start_mem_support) (hmem_p z hz)⟩
      · have hq : ∀ w ∈ (p.takeUntil u hu).support, w ∈ (S : Set V) :=
          fun w hw => hmem_p w (Walk.support_takeUntil_subset_support p hu hw)
        have h1 : (G.induce (S : Set V)).Reachable
            ⟨a, hmem_p a p.start_mem_support⟩ ⟨u, hmem_p u hu⟩ :=
          ⟨walkInduce (p.takeUntil u hu) hq (hmem_p a p.start_mem_support) (hmem_p u hu)⟩
        have h2 : (G.induce (S : Set V)).Adj ⟨u, hmem_p u hu⟩ ⟨z, hz⟩ := huv
        exact h1.trans (SimpleGraph.Adj.reachable h2)
    exact (hreach_a x).symm.trans (hreach_a y)
  · intro v c hc
    exact hT.isAcyclic (c.map (Embedding.induce (S : Set V)).toHom) (isCycle_map_induce hc)

lemma caterpillarDistance_eq_pathFormula {G : SimpleGraph V} (hT : G.IsTree) :
    caterpillarDistance G = pathFormula G := by
  classical
  unfold caterpillarDistance pathFormula
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rcases hs with ⟨_, a, b, p, hp, _, hsub⟩
    calc s.card ≤ (spineNeighborhood p).card := Finset.card_le_card hsub
      _ ≤ _ := by
        apply Finset.le_sup
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨a, b, p, hp, rfl⟩
  · apply Finset.sup_le
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rcases hs with ⟨a, b, p, hp, rfl⟩
    apply Finset.le_sup
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact spineNeighborhood_isCaterpillar hT p hp

lemma neighbor_inter_tail_eq_singleton [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {a b c : V} {h : G.Adj a b} {p' : G.Walk b c}
    (hp : (Walk.cons h p').IsPath) :
    G.neighborFinset a ∩ p'.support.toFinset = {b} := by
  ext x
  simp only [Finset.mem_inter, mem_neighborFinset, List.mem_toFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨hax, hx⟩
    by_contra hxb
    let q₁ : G.Walk a x := Walk.cons hax Walk.nil
    have hq₁ : q₁.IsPath := by
      rw [Walk.isPath_def]
      simp [q₁, hax.ne]
    let q₂ : G.Walk a x := Walk.cons h (p'.takeUntil x hx)
    have hp' : p'.IsPath := hp.of_cons
    have ha_not_p' : a ∉ p'.support := by
      have hnd := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hq₂ : q₂.IsPath := by
      rw [Walk.isPath_def]
      simp only [q₂, Walk.support_cons, List.nodup_cons]
      refine ⟨fun ha => ha_not_p' (Walk.support_takeUntil_subset_support p' hx ha), ?_⟩
      exact (hp'.takeUntil hx).support_nodup
    have huniq := (hT.existsUnique_path a x).unique hq₁ hq₂
    have hmem_q₂ : b ∈ q₂.support := by
      simp [q₂, Walk.start_mem_support]
    have hmem_q₁ : b ∈ q₁.support := by
      rw [huniq]
      exact hmem_q₂
    simp only [q₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hmem_q₁
    rcases hmem_q₁ with rfl | rfl
    · exact h.ne rfl
    · exact hxb rfl
  · rintro rfl
    exact ⟨h, p'.start_mem_support⟩

lemma sum_inter_support_eq [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) :
    ∀ {a b : V} (p : G.Walk a b), p.IsPath →
      ∑ u ∈ p.support.toFinset, (G.neighborFinset u ∩ p.support.toFinset).card = 2 * p.length
  | a, _, .nil, _ => by
    simp [Walk.support_nil]
  | a, c, .cons (v := b) h p', hp => by
    have hp' : p'.IsPath := hp.of_cons
    have ha_not : a ∉ p'.support.toFinset := by
      have hnd := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      simpa using hnd.1
    have hsupp : (Walk.cons h p').support.toFinset = insert a p'.support.toFinset := by
      simp [Walk.support_cons]
    have ha_inter : G.neighborFinset a ∩ p'.support.toFinset = {b} :=
      neighbor_inter_tail_eq_singleton hT hp
    have ha_inter' : G.neighborFinset a ∩ insert a p'.support.toFinset = {b} := by
      rw [Finset.inter_insert_of_notMem (by simp)]
      exact ha_inter
    rw [hsupp, Finset.sum_insert ha_not, ha_inter', Finset.card_singleton]
    have hsum_tail : ∑ u ∈ p'.support.toFinset,
        (G.neighborFinset u ∩ insert a p'.support.toFinset).card =
        (∑ u ∈ p'.support.toFinset, (G.neighborFinset u ∩ p'.support.toFinset).card) + 1 := by
      have hb_mem : b ∈ p'.support.toFinset := by simp [p'.start_mem_support]
      have hdiff : ∀ u ∈ p'.support.toFinset,
          (G.neighborFinset u ∩ insert a p'.support.toFinset).card =
            (G.neighborFinset u ∩ p'.support.toFinset).card + (if u = b then 1 else 0) := by
        intro u hu
        by_cases hub : u = b
        · subst hub
          have hmem : a ∈ G.neighborFinset u := by simpa [mem_neighborFinset] using h.symm
          rw [Finset.inter_insert_of_mem hmem, Finset.card_insert_of_notMem]
          · simp
          · simp only [Finset.mem_inter, mem_neighborFinset]
            intro ⟨_, ha⟩
            exact ha_not ha
        · have hnot : a ∉ G.neighborFinset u := by
            intro ha_u
            have hu_a : u ∈ G.neighborFinset a ∩ p'.support.toFinset := by
              simp only [Finset.mem_inter, mem_neighborFinset]
              exact ⟨((mem_neighborFinset G u a).mp ha_u).symm, hu⟩
            rw [ha_inter, Finset.mem_singleton] at hu_a
            exact hub hu_a
          rw [Finset.inter_insert_of_notMem hnot]
          simp [hub]
      rw [Finset.sum_congr rfl hdiff, Finset.sum_add_distrib]
      simp [hb_mem]
    rw [hsum_tail, sum_inter_support_eq hT p' hp', Walk.length_cons]
    ring

open Classical in
lemma card_spineNeighborhood_eq_pathWeight {G : SimpleGraph V}
    (hT : G.IsTree) {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    (spineNeighborhood p).card = pathWeight G p.support.toFinset := by
  let P := p.support.toFinset
  have hP_card : P.card = p.length + 1 := by
    dsimp only [P]
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]
  have h_eq_union : spineNeighborhood p = P ∪ P.biUnion (fun u => G.neighborFinset u \ P) := by
    ext v
    simp only [spineNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_sdiff, mem_neighborFinset, List.mem_toFinset, P]
    constructor
    · rintro (hv | ⟨u, hu, huv⟩)
      · exact Or.inl hv
      · by_cases hvP : v ∈ p.support
        · exact Or.inl hvP
        · exact Or.inr ⟨u, hu, huv, hvP⟩
    · rintro (hv | ⟨u, hu, huv, _⟩)
      · exact Or.inl hv
      · exact Or.inr ⟨u, hu, huv⟩
  have h_disj_top : Disjoint P (P.biUnion (fun u => G.neighborFinset u \ P)) := by
    rw [Finset.disjoint_left]
    intro v hvP hvu
    simp only [Finset.mem_biUnion, Finset.mem_sdiff] at hvu
    rcases hvu with ⟨_, _, _, hvnot⟩
    exact hvnot hvP
  have h_pairwise : (P : Set V).PairwiseDisjoint (fun u => G.neighborFinset u \ P) := by
    intro u₁ hu₁ u₂ hu₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_sdiff, mem_neighborFinset, List.mem_toFinset, P] at hw₁ hw₂
    have h₁ : G.Adj u₁ w := hw₁.1
    have h₂ : G.Adj w u₂ := hw₂.1.symm
    let q₁ : G.Walk u₁ u₂ := Walk.cons h₁ (Walk.cons h₂ Walk.nil)
    have hq₁ : q₁.IsPath := by
      rw [Walk.isPath_def]
      simp [q₁, h₁.ne, h₂.ne, hne]
    have hreach_a : ∀ u (hu : u ∈ p.support),
        (G.induce (P : Set V)).Reachable
          ⟨a, by simp [P, p.start_mem_support]⟩ ⟨u, by simpa [P] using hu⟩ := by
      intro u hu
      have hq : ∀ z ∈ (p.takeUntil u hu).support, z ∈ (P : Set V) :=
        fun z hz => by simpa [P] using Walk.support_takeUntil_subset_support p hu hz
      exact ⟨walkInduce (p.takeUntil u hu) hq (by simp [P, p.start_mem_support]) (by simpa [P] using hu)⟩
    have hu₁' : u₁ ∈ p.support := by simpa [P] using hu₁
    have hu₂' : u₂ ∈ p.support := by simpa [P] using hu₂
    have hreach_u : (G.induce (P : Set V)).Reachable ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ :=
      (hreach_a u₁ hu₁').symm.trans (hreach_a u₂ hu₂')
    obtain ⟨w_ind⟩ := hreach_u
    let p_ind := w_ind.toPath
    let q₂ : G.Walk u₁ u₂ := p_ind.1.map (Embedding.induce (P : Set V)).toHom
    have hq₂ : q₂.IsPath := p_ind.2.map Subtype.val_injective
    have huniq := (hT.existsUnique_path u₁ u₂).unique hq₁ hq₂
    have hw_q₁ : w ∈ q₁.support := by simp [q₁]
    have hw_q₂ : w ∈ (p_ind.1.map (Embedding.induce (P : Set V)).toHom).support := by
      change w ∈ q₂.support
      rw [← huniq]
      exact hw_q₁
    rw [Walk.support_map, List.mem_map] at hw_q₂
    rcases hw_q₂ with ⟨⟨z, hzP⟩, _, rfl⟩
    have hzp : z ∈ p.support := by simpa [P] using hzP
    exact hw₁.2 hzp
  have hcard_union : (spineNeighborhood p).card =
      P.card + ∑ u ∈ P, (G.neighborFinset u \ P).card := by
    rw [h_eq_union, Finset.card_union_of_disjoint h_disj_top, Finset.card_biUnion h_pairwise]
  have hsdiff : ∀ u ∈ P, (G.neighborFinset u \ P).card =
      G.degree u - (G.neighborFinset u ∩ P).card := by
    intro u _
    have hadd := Finset.card_sdiff_add_card_inter (G.neighborFinset u) P
    have hdeg : (G.neighborFinset u).card = G.degree u := by simp [card_neighborFinset_eq_degree]
    rw [hdeg] at hadd
    omega
  have hle_deg : ∀ u ∈ P, (G.neighborFinset u ∩ P).card ≤ G.degree u := by
    intro u _
    calc (G.neighborFinset u ∩ P).card ≤ (G.neighborFinset u).card :=
          Finset.card_le_card Finset.inter_subset_left
      _ = G.degree u := by simp [card_neighborFinset_eq_degree]
  have hsum_sdiff : ∑ u ∈ P, (G.neighborFinset u \ P).card =
      (∑ u ∈ P, G.degree u) - 2 * p.length := by
    rw [Finset.sum_congr rfl hsdiff]
    have h_sum_sub : ∀ (S : Finset V) (f g : V → ℕ), (∀ u ∈ S, g u ≤ f u) →
        ∑ u ∈ S, (f u - g u) = (∑ u ∈ S, f u) - ∑ u ∈ S, g u := by
      intro S f g hfg
      induction S using Finset.induction_on with
      | empty => simp
      | insert x s hx ihs =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx,
          ihs (fun u hu => hfg u (Finset.mem_insert_of_mem hu))]
        have hfx := hfg x (Finset.mem_insert_self x s)
        have hsle : ∑ u ∈ s, g u ≤ ∑ u ∈ s, f u :=
          Finset.sum_le_sum (fun u hu => hfg u (Finset.mem_insert_of_mem hu))
        omega
    rw [h_sum_sub P (fun u => G.degree u) (fun u => (G.neighborFinset u ∩ P).card) hle_deg]
    rw [sum_inter_support_eq hT p hp]
  have h_sum_ge : 2 * p.length ≤ ∑ u ∈ P, G.degree u := by
    calc 2 * p.length = ∑ u ∈ P, (G.neighborFinset u ∩ P).card :=
          (sum_inter_support_eq hT p hp).symm
      _ ≤ ∑ u ∈ P, G.degree u := Finset.sum_le_sum hle_deg
  rw [hcard_union, hsum_sdiff]
  dsimp only [pathWeight]
  dsimp only [P] at hP_card h_sum_ge ⊢
  rw [hP_card]
  omega

lemma pathFormula_eq_weightedPathFormula {G : SimpleGraph V} (hT : G.IsTree) :
    pathFormula G = weightedPathFormula G := by
  classical
  unfold pathFormula weightedPathFormula
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rcases hs with ⟨a, b, p, hp, rfl⟩
    rw [card_spineNeighborhood_eq_pathWeight hT p hp]
    apply Finset.le_sup
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨a, b, p, hp, rfl⟩
  · apply Finset.sup_le
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rcases hs with ⟨a, b, p, hp, rfl⟩
    rw [← card_spineNeighborhood_eq_pathWeight hT p hp]
    apply Finset.le_sup
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨a, b, p, hp, rfl⟩

lemma caterpillarDistance_eq_weightedPathFormula {G : SimpleGraph V} (hT : G.IsTree) :
    caterpillarDistance G = weightedPathFormula G :=
  (caterpillarDistance_eq_pathFormula hT).trans (pathFormula_eq_weightedPathFormula hT)

end GraphLemmas

section IsoLemmas

lemma pathWeight_map_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (s : Finset V₁) :
    pathWeight G₂ (s.map e.toEquiv.toEmbedding) = pathWeight G₁ s := by
  classical
  unfold pathWeight
  rw [Finset.card_map, Finset.sum_map]
  congr 2
  refine Finset.sum_congr rfl fun v _ => ?_
  exact e.degree_eq v

lemma weightedPathFormula_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    weightedPathFormula G₁ = weightedPathFormula G₂ := by
  classical
  unfold weightedPathFormula
  rw [Fintype.card_congr e.toEquiv]
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rcases hs with ⟨a, b, p, hp, rfl⟩
    let p' := p.map e.toHom
    have hp' : p'.IsPath := hp.map e.injective
    have hsupp : p'.support.toFinset = p.support.toFinset.map e.toEquiv.toEmbedding := by
      ext y
      simp only [List.mem_toFinset, Walk.support_map, List.mem_map, Finset.mem_map,
        RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding, p']
      rfl
    rw [← pathWeight_map_iso e p.support.toFinset, ← hsupp]
    apply Finset.le_sup
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨e a, e b, p', hp', rfl⟩
  · apply Finset.sup_le
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rcases hs with ⟨a, b, p, hp, rfl⟩
    let p' := p.map e.symm.toHom
    have hp' : p'.IsPath := hp.map e.symm.injective
    have hsupp : p.support.toFinset = p'.support.toFinset.map e.toEquiv.toEmbedding := by
      ext y
      simp only [List.mem_toFinset, Walk.support_map, List.mem_map, Finset.mem_map,
        RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding, p']
      constructor
      · intro hy; exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
      · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
    rw [hsupp, pathWeight_map_iso e p'.support.toFinset]
    apply Finset.le_sup
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨e.symm a, e.symm b, p', hp', rfl⟩

lemma weightedPathFormula_smul {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : LabelledTree n) :
    weightedPathFormula (σ • T).val = weightedPathFormula T.val :=
  weightedPathFormula_iso (SimpleGraph.Iso.comap σ.symm T.val)

lemma deletion_mk_eq_weightedPathFormula {n : ℕ} (T : LabelledTree n) :
    deletion (Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) T) =
      weightedPathFormula T.val := by
  let t : FreeTree n := Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) T
  have heq : Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) t.out = t :=
    Quotient.out_eq t
  have horb : t.out ∈ orbit (Equiv.Perm (Fin n)) T :=
    Quotient.exact heq
  rcases horb with ⟨σ, hσ⟩
  unfold deletion
  rw [caterpillarDistance_eq_weightedPathFormula t.out.property]
  change weightedPathFormula t.out.val = weightedPathFormula T.val
  rw [← hσ, weightedPathFormula_smul]

end IsoLemmas

section OrbitStabilizer

open Classical in
lemma sum_automorphisms_fiber {n : ℕ} (t : FreeTree n) :
    letI : Fintype (LabelledTree n) := Fintype.ofFinite _
    ∑ T ∈ Finset.univ.filter (fun T : LabelledTree n =>
        Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) T = t),
      automorphisms T = Fintype.card (Equiv.Perm (Fin n)) := by
  letI : Fintype (LabelledTree n) := Fintype.ofFinite _
  let F := Finset.univ.filter (fun T : LabelledTree n =>
    Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) T = t)
  have hF_ne : F.Nonempty := by
    refine ⟨t.out, ?_⟩
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Quotient.out_eq t
  have h_orbit : ∀ T ∈ F,
      (orbit (Equiv.Perm (Fin n)) T : Set (LabelledTree n)) = (F : Set (LabelledTree n)) := by
    intro T hT
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    ext U
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, F]
    rw [mem_orbit_iff]
    constructor
    · rintro ⟨σ, rfl⟩
      rw [← hT]
      exact Quotient.sound ⟨σ, rfl⟩
    · intro hU
      have hrel : Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) U =
          Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) T := hU.trans hT.symm
      exact Quotient.exact hrel
  have h_prod : ∀ T ∈ F, F.card * automorphisms T = Fintype.card (Equiv.Perm (Fin n)) := by
    intro T hT
    have hcard_orb : Fintype.card (orbit (Equiv.Perm (Fin n)) T) = F.card := by
      have heq : (orbit (Equiv.Perm (Fin n)) T : Set (LabelledTree n)) = (F : Set (LabelledTree n)) :=
        h_orbit T hT
      have e : (orbit (Equiv.Perm (Fin n)) T) ≃ F := Equiv.setCongr heq
      rw [Fintype.card_congr e, Fintype.card_coe]
    rw [← hcard_orb]
    unfold automorphisms
    rw [Nat.card_eq_fintype_card (α := ↥(stabilizer (Equiv.Perm (Fin n)) T))]
    exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Equiv.Perm (Fin n)) T
  have h_sum : F.card * (∑ T ∈ F, automorphisms T) = F.card * Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Finset.mul_sum]
    calc ∑ T ∈ F, F.card * automorphisms T
        = ∑ _T ∈ F, Fintype.card (Equiv.Perm (Fin n)) := Finset.sum_congr rfl h_prod
      _ = F.card * Fintype.card (Equiv.Perm (Fin n)) := by simp
  exact Nat.eq_of_mul_eq_mul_left hF_ne.card_pos h_sum

open Classical in
lemma orbit_stabilizer_weighted_sum {n : ℕ} (f : FreeTree n → ℚ) :
    letI : Fintype (LabelledTree n) := Fintype.ofFinite _
    letI : Fintype (FreeTree n) := Fintype.ofFinite _
    (∑ T : LabelledTree n, (automorphisms T : ℚ) *
        f (Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) T)) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℚ) * ∑ t : FreeTree n, f t := by
  letI : Fintype (LabelledTree n) := Fintype.ofFinite _
  letI : Fintype (FreeTree n) := Fintype.ofFinite _
  let π : LabelledTree n → FreeTree n :=
    Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n))
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := π) (fun _ _ => Finset.mem_univ _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hcongr : (∑ T ∈ Finset.univ.filter (fun T => π T = t),
      (automorphisms T : ℚ) * f (π T)) =
      (∑ T ∈ Finset.univ.filter (fun T => π T = t), (automorphisms T : ℚ)) * f t := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun T hT => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    rw [hT]
  rw [hcongr, ← Nat.cast_sum, sum_automorphisms_fiber t]

end OrbitStabilizer

end OMA.S_mo_432230.Aux

theorem OMA.solution : type_of% @OMA.S_mo_432230.main := by
  classical
  intro n _ positiveOnly
  unfold OMA.S_mo_432230.freeMean OMA.S_mo_432230.weightedMean
  dsimp only
  letI : Fintype (OMA.S_mo_432230.FreeTree n) := Fintype.ofFinite _
  letI : Fintype (OMA.S_mo_432230.LabelledTree n) := Fintype.ofFinite _
  let π : OMA.S_mo_432230.LabelledTree n → OMA.S_mo_432230.FreeTree n :=
    Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (OMA.S_mo_432230.LabelledTree n))
  let fNum : OMA.S_mo_432230.FreeTree n → ℚ := fun t =>
    if positiveOnly = false ∨ 0 < OMA.S_mo_432230.deletion t then (OMA.S_mo_432230.deletion t : ℚ) else 0
  let fDen : OMA.S_mo_432230.FreeTree n → ℚ := fun t =>
    if positiveOnly = false ∨ 0 < OMA.S_mo_432230.deletion t then 1 else 0
  have hNum : (∑ T ∈ (Finset.univ : Finset (OMA.S_mo_432230.LabelledTree n)).filter
        (fun T => positiveOnly = false ∨ 0 < OMA.S_mo_432230.weightedPathFormula T.val),
      (OMA.S_mo_432230.automorphisms T : ℚ) * (OMA.S_mo_432230.weightedPathFormula T.val : ℚ)) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℚ) *
        ∑ t ∈ (Finset.univ : Finset (OMA.S_mo_432230.FreeTree n)).filter
          (fun t => positiveOnly = false ∨ 0 < OMA.S_mo_432230.deletion t),
          (OMA.S_mo_432230.deletion t : ℚ) := by
    have hsumF : (∑ t ∈ (Finset.univ : Finset (OMA.S_mo_432230.FreeTree n)).filter
          (fun t => positiveOnly = false ∨ 0 < OMA.S_mo_432230.deletion t),
          (OMA.S_mo_432230.deletion t : ℚ)) =
        ∑ t : OMA.S_mo_432230.FreeTree n, fNum t := by
      dsimp only [fNum]
      rw [← Finset.sum_filter]
    rw [hsumF, ← OMA.S_mo_432230.Aux.orbit_stabilizer_weighted_sum fNum]
    have hsumL : (∑ T ∈ (Finset.univ : Finset (OMA.S_mo_432230.LabelledTree n)).filter
          (fun T => positiveOnly = false ∨ 0 < OMA.S_mo_432230.weightedPathFormula T.val),
        (OMA.S_mo_432230.automorphisms T : ℚ) * (OMA.S_mo_432230.weightedPathFormula T.val : ℚ)) =
        ∑ T : OMA.S_mo_432230.LabelledTree n,
          (if positiveOnly = false ∨ 0 < OMA.S_mo_432230.weightedPathFormula T.val then
            (OMA.S_mo_432230.automorphisms T : ℚ) * (OMA.S_mo_432230.weightedPathFormula T.val : ℚ)
          else 0) := by
      rw [← Finset.sum_filter]
    rw [hsumL]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hdel : OMA.S_mo_432230.deletion (π T) = OMA.S_mo_432230.weightedPathFormula T.val :=
      OMA.S_mo_432230.Aux.deletion_mk_eq_weightedPathFormula T
    dsimp only [fNum]
    rw [hdel]
    split_ifs <;> ring
  have hDen : (∑ T ∈ (Finset.univ : Finset (OMA.S_mo_432230.LabelledTree n)).filter
        (fun T => positiveOnly = false ∨ 0 < OMA.S_mo_432230.weightedPathFormula T.val),
      (OMA.S_mo_432230.automorphisms T : ℚ)) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℚ) *
        (((Finset.univ : Finset (OMA.S_mo_432230.FreeTree n)).filter
          (fun t => positiveOnly = false ∨ 0 < OMA.S_mo_432230.deletion t)).card : ℚ) := by
    have hsum1 : (((Finset.univ : Finset (OMA.S_mo_432230.FreeTree n)).filter
        (fun t => positiveOnly = false ∨ 0 < OMA.S_mo_432230.deletion t)).card : ℚ) =
        ∑ t : OMA.S_mo_432230.FreeTree n, fDen t := by
      dsimp only [fDen]
      rw [← Finset.sum_filter]
      simp
    rw [hsum1, ← OMA.S_mo_432230.Aux.orbit_stabilizer_weighted_sum fDen]
    have hsumL : (∑ T ∈ (Finset.univ : Finset (OMA.S_mo_432230.LabelledTree n)).filter
          (fun T => positiveOnly = false ∨ 0 < OMA.S_mo_432230.weightedPathFormula T.val),
        (OMA.S_mo_432230.automorphisms T : ℚ)) =
        ∑ T : OMA.S_mo_432230.LabelledTree n,
          (if positiveOnly = false ∨ 0 < OMA.S_mo_432230.weightedPathFormula T.val then
            (OMA.S_mo_432230.automorphisms T : ℚ) else 0) := by
      rw [← Finset.sum_filter]
    rw [hsumL]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hdel : OMA.S_mo_432230.deletion (π T) = OMA.S_mo_432230.weightedPathFormula T.val :=
      OMA.S_mo_432230.Aux.deletion_mk_eq_weightedPathFormula T
    dsimp only [fDen]
    rw [hdel]
    split_ifs <;> ring
  rw [hNum, hDen]
  have hc : (Fintype.card (Equiv.Perm (Fin n)) : ℚ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (mul_div_mul_left _ _ hc).symm
