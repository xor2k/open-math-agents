import OMAStatements.S_mo_403353

/-!
Proof of the finiteness, weight/vertex bounds, and Burnside enumeration formula for
unlabeled weighted linear hypergraphs (`OMA.S_mo_403353`).

The proof establishes the double-counting identity `phi E w = E.card + ∑ x, (w x - degree E x)`,
which yields `w x ≤ n` and `E.card ≤ n`. Vertices of degree at least 2 map injectively into
pairs of edges containing them (at most `n.choose 2`), while vertices of degree at most 1
contribute at least 2 each to `∑ x, (w x - degree E x)` (at most `n / 2`). An explicit
equivalence with `EdgeFamily v × (Fin v → Fin (n + 1))` gives finiteness and the `Equiv.refl`
count, and Burnside's lemma for the permutation action on `Labeled n v` yields `countFormula n`.
-/

namespace OMA.MO403353

open scoped BigOperators
open OMA.S_mo_403353

private lemma two_le_card_of_mem {v : ℕ} {E : EdgeFamily v} {w : Fin v → ℕ}
    (hadm : admissible E w) {e : Finset (Fin v)} (he : e ∈ E) : 2 ≤ e.card := by
  have h := (hadm.2 e he e he).mpr rfl
  simpa using h

private lemma sum_degree_eq_sum_card {v : ℕ} (E : EdgeFamily v) :
    ∑ x : Fin v, degree E x = ∑ e ∈ E, e.card := by
  simp only [degree, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro e _
  simp

private lemma phi_eq_card_add_sum {v : ℕ} {E : EdgeFamily v} {w : Fin v → ℕ}
    (hadm : admissible E w) :
    phi E w = E.card + ∑ x : Fin v, (w x - degree E x) := by
  have hdeg : ∀ x : Fin v, degree E x ≤ w x := fun x => le_trans (le_max_left _ _) (hadm.1 x)
  have hcard : ∀ e ∈ E, 1 ≤ e.card := fun e he => le_trans (by decide) (two_le_card_of_mem hadm he)
  have hsum_w : ∑ x : Fin v, w x = (∑ x : Fin v, (w x - degree E x)) + ∑ x : Fin v, degree E x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro x _
    exact (Nat.sub_add_cancel (hdeg x)).symm
  have hsum_e : ∑ e ∈ E, e.card = E.card + ∑ e ∈ E, (e.card - 1) := by
    have : ∑ e ∈ E, e.card = ∑ e ∈ E, (1 + (e.card - 1)) := by
      refine Finset.sum_congr rfl ?_
      intro e he
      exact (Nat.add_sub_of_le (hcard e he)).symm
    rw [this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  unfold phi
  rw [hsum_w, sum_degree_eq_sum_card, hsum_e]
  have hring : (∑ x : Fin v, (w x - degree E x)) + (E.card + ∑ e ∈ E, (e.card - 1)) =
      (E.card + ∑ x : Fin v, (w x - degree E x)) + ∑ e ∈ E, (e.card - 1) := by ring
  rw [hring, Nat.add_sub_cancel]

private lemma weight_le_of_admissible {v n : ℕ} {E : EdgeFamily v} {w : Fin v → ℕ}
    (hadm : admissible E w) (hphi : phi E w = n) (x : Fin v) : w x ≤ n := by
  have hdeg : degree E x ≤ w x := le_trans (le_max_left _ _) (hadm.1 x)
  have h1 : degree E x ≤ E.card := Finset.card_filter_le _ _
  have h2 : w x - degree E x ≤ ∑ y : Fin v, (w y - degree E y) :=
    Finset.single_le_sum (f := fun y : Fin v => w y - degree E y)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  have h3 := phi_eq_card_add_sum hadm
  omega

private lemma card_le_of_admissible {v n : ℕ} {E : EdgeFamily v} {w : Fin v → ℕ}
    (hadm : admissible E w) (hphi : phi E w = n) : E.card ≤ n := by
  have h3 := phi_eq_card_add_sum hadm
  omega

private lemma vertex_le_of_admissible {v n : ℕ} {E : EdgeFamily v} {w : Fin v → ℕ}
    (hadm : admissible E w) (hphi : phi E w = n) : v ≤ vertexBound n := by
  classical
  let V2 : Finset (Fin v) := Finset.univ.filter (fun x => 2 ≤ degree E x)
  let V1 : Finset (Fin v) := Finset.univ.filter (fun x => ¬ 2 ≤ degree E x)
  have hv_split : V2.card + V1.card = v := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    have hu : V2 ∪ V1 = Finset.univ := by
      ext x
      simp only [V2, V1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em _
    rw [hu, Finset.card_fin]
  have hpair : ∀ x : Fin v, x ∈ V2 → ∃ s : Finset (Finset (Fin v)),
      s ⊆ E.filter (fun e => x ∈ e) ∧ s.card = 2 := by
    intro x hx
    simp only [V2, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.exists_subset_card_eq hx
  let f : Fin v → Finset (Finset (Fin v)) := fun x =>
    if hx : x ∈ V2 then Classical.choose (hpair x hx) else ∅
  have hf_mem : ∀ x ∈ V2, f x ∈ E.powersetCard 2 := by
    intro x hx
    have hs := Classical.choose_spec (hpair x hx)
    simp only [f, dif_pos hx, Finset.mem_powersetCard]
    exact ⟨Finset.Subset.trans hs.1 (Finset.filter_subset _ _), hs.2⟩
  have hf_inc : ∀ x ∈ V2, ∀ e ∈ f x, e ∈ E ∧ x ∈ e := by
    intro x hx e he
    have hs := Classical.choose_spec (hpair x hx)
    simp only [f, dif_pos hx] at he
    have := hs.1 he
    simpa [Finset.mem_filter] using this
  have hf_inj : Set.InjOn f (V2 : Set (Fin v)) := by
    intro x hx y hy hxy
    by_contra hne
    have hsx := Classical.choose_spec (hpair x hx)
    have hcard : (f x).card = 2 := by
      change (if hx' : x ∈ V2 then Classical.choose (hpair x hx') else ∅).card = 2
      rw [dif_pos (Finset.mem_coe.mp hx)]
      exact hsx.2
    rcases Finset.card_eq_two.mp hcard with ⟨e₁, e₂, he12, hfx⟩
    have he1x : e₁ ∈ f x := by rw [hfx]; simp
    have he2x : e₂ ∈ f x := by rw [hfx]; simp
    have he1y : e₁ ∈ f y := by rw [← hxy]; exact he1x
    have he2y : e₂ ∈ f y := by rw [← hxy]; exact he2x
    obtain ⟨he1E, hx1⟩ := hf_inc x hx e₁ he1x
    obtain ⟨he2E, hx2⟩ := hf_inc x hx e₂ he2x
    obtain ⟨_, hy1⟩ := hf_inc y hy e₁ he1y
    obtain ⟨_, hy2⟩ := hf_inc y hy e₂ he2y
    have hsub : ({x, y} : Finset (Fin v)) ⊆ e₁ ∩ e₂ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
    have h2 : 2 ≤ (e₁ ∩ e₂).card := by
      calc 2 = ({x, y} : Finset (Fin v)).card := (Finset.card_pair hne).symm
        _ ≤ (e₁ ∩ e₂).card := Finset.card_le_card hsub
    exact he12 ((hadm.2 e₁ he1E e₂ he2E).mp h2)
  have hV2 : V2.card ≤ n.choose 2 := by
    calc V2.card ≤ (E.powersetCard 2).card := Finset.card_le_card_of_injOn f hf_mem hf_inj
      _ = E.card.choose 2 := Finset.card_powersetCard 2 E
      _ ≤ n.choose 2 := Nat.choose_le_choose 2 (card_le_of_admissible hadm hphi)
  have hV1_sum : 2 * V1.card ≤ ∑ x ∈ V1, (w x - degree E x) := by
    have h1 : ∀ x ∈ V1, 2 ≤ w x - degree E x := by
      intro x hx
      simp only [V1, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
      have hw : 3 ≤ w x := le_trans (le_max_right _ _) (hadm.1 x)
      omega
    calc 2 * V1.card = ∑ _x ∈ V1, 2 := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ V1, (w x - degree E x) := Finset.sum_le_sum h1
  have hsum_le : ∑ x ∈ V1, (w x - degree E x) ≤ n := by
    calc ∑ x ∈ V1, (w x - degree E x) ≤ ∑ x : Fin v, (w x - degree E x) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ phi E w := by rw [phi_eq_card_add_sum hadm]; omega
      _ = n := hphi
  have hV1 : V1.card ≤ n / 2 := by omega
  unfold vertexBound
  omega

private def Data (n v : ℕ) :=
  {d : EdgeFamily v × (Fin v → Fin (n + 1)) //
    admissible d.1 (fun x => (d.2 x : ℕ)) ∧ phi d.1 (fun x => (d.2 x : ℕ)) = n}

private instance (n v : ℕ) : Fintype (Data n v) := by
  unfold Data
  infer_instance

private lemma coe_inj_mem_edges {v : ℕ} (H : Hypergraph (Fin v)) (e : Finset (Fin v)) :
    e ∈ edges H ↔ (e : Set (Fin v)) ∈ H.edgeSet := by
  simp [edges]

private def mkGraph {v : ℕ} (E : EdgeFamily v) : Hypergraph (Fin v) where
  vertexSet := Set.univ
  edgeSet := (fun e : Finset (Fin v) => (e : Set (Fin v))) '' (E : Set (Finset (Fin v)))
  subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _

private lemma edges_mkGraph {v : ℕ} (E : EdgeFamily v) : edges (mkGraph E) = E := by
  ext e
  simp [coe_inj_mem_edges, mkGraph]

private lemma mkGraph_edges {v : ℕ} {H : Hypergraph (Fin v)} (hV : H.vertexSet = Set.univ) :
    mkGraph (edges H) = H := by
  cases H with
  | mk vs es hsub =>
    simp only at hV
    subst hV
    unfold mkGraph
    congr 1
    ext s
    constructor
    · rintro ⟨e, he, rfl⟩
      exact (coe_inj_mem_edges _ e).mp he
    · intro hs
      have hfin : s.Finite := Set.toFinite s
      refine ⟨hfin.toFinset, (coe_inj_mem_edges _ hfin.toFinset).mpr ?_, by simp⟩
      simpa using hs

private noncomputable def labeledEquivData (n v : ℕ) : Labeled n v ≃ Data n v where
  toFun G :=
    ⟨(edges G.val.graph, fun x => ⟨G.val.weight x,
      Nat.lt_succ_of_le (weight_le_of_admissible G.prop.2.1 G.prop.2.2 x)⟩),
     G.prop.2.1, G.prop.2.2⟩
  invFun d :=
    ⟨⟨mkGraph d.val.1, fun x => (d.val.2 x : ℕ)⟩, rfl,
     by simpa [edges_mkGraph] using d.prop.1,
     by simpa [edges_mkGraph] using d.prop.2⟩
  left_inv G := by
    rcases G with ⟨⟨H, w⟩, hV, hadm, hphi⟩
    apply Subtype.ext
    change Weighted.mk (mkGraph (edges H)) _ = Weighted.mk H w
    congr 1
    exact mkGraph_edges hV
  right_inv d := by
    apply Subtype.ext
    ext x
    · simp [edges_mkGraph]
    · simp

private lemma edges_image_perm {v : ℕ} (H : Hypergraph (Fin v)) (σ : Equiv.Perm (Fin v)) :
    edges (H.image σ) = (edges H).image (fun e => e.map σ.toEmbedding) := by
  ext e
  simp only [coe_inj_mem_edges, Hypergraph.image, Finset.mem_image, Set.mem_image]
  constructor
  · rintro ⟨s, hs, hse⟩
    have hfin : s.Finite := Set.toFinite s
    refine ⟨hfin.toFinset, ?_, ?_⟩
    · simpa [Set.Finite.coe_toFinset] using hs
    · apply Finset.coe_injective
      simpa [Finset.coe_map] using hse
  · rintro ⟨e', he', rfl⟩
    refine ⟨(e' : Set (Fin v)), he', ?_⟩
    simp [Finset.coe_map]

private lemma map_perm_injective {v : ℕ} (σ : Equiv.Perm (Fin v)) :
    Function.Injective (fun e : Finset (Fin v) => e.map σ.toEmbedding) := by
  intro a b hab
  ext x
  have := congrArg (σ x ∈ ·) hab
  simpa using this

private lemma degree_image_perm {v : ℕ} (E : EdgeFamily v) (σ : Equiv.Perm (Fin v)) (x : Fin v) :
    degree (E.image (fun e => e.map σ.toEmbedding)) (σ x) = degree E x := by
  unfold degree
  have hfilt : (E.image (fun e => e.map σ.toEmbedding)).filter (fun e => σ x ∈ e) =
      (E.filter (fun e => x ∈ e)).image (fun e => e.map σ.toEmbedding) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hx⟩
      refine ⟨a, ⟨ha, ?_⟩, rfl⟩
      simpa using hx
    · rintro ⟨a, ⟨ha, hx⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, by simpa using hx⟩
  rw [hfilt, Finset.card_image_of_injective _ (map_perm_injective σ)]

private lemma relabel_mem_labeled {n v : ℕ} (G : Labeled n v) (σ : Equiv.Perm (Fin v)) :
    (relabel G.val σ).graph.vertexSet = Set.univ ∧
    admissible (edges (relabel G.val σ).graph) (relabel G.val σ).weight ∧
    phi (edges (relabel G.val σ).graph) (relabel G.val σ).weight = n := by
  have hV : (relabel G.val σ).graph.vertexSet = Set.univ := by
    simp [relabel, Hypergraph.image, G.prop.1]
  have hE : edges (relabel G.val σ).graph = (edges G.val.graph).image (fun e => e.map σ.toEmbedding) :=
    edges_image_perm G.val.graph σ
  have hinj := map_perm_injective σ
  refine ⟨hV, ⟨?_, ?_⟩, ?_⟩
  · intro y
    rw [hE]
    have hy := degree_image_perm (edges G.val.graph) σ (σ.symm y)
    rw [σ.apply_symm_apply] at hy
    rw [hy]
    exact G.prop.2.1.1 (σ.symm y)
  · rw [hE]
    intro e' he' f' hf'
    rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
    rcases Finset.mem_image.mp hf' with ⟨f, hf, rfl⟩
    rw [← Finset.map_inter, Finset.card_map, hinj.eq_iff]
    exact G.prop.2.1.2 e he f hf
  · unfold phi
    rw [hE, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    have hsum1 : ∑ x : Fin v, (relabel G.val σ).weight x = ∑ x : Fin v, G.val.weight x := by
      simpa [relabel] using Equiv.sum_comp σ.symm G.val.weight
    have hsum2 : ∑ e ∈ edges G.val.graph, ((e.map σ.toEmbedding).card - 1) =
        ∑ e ∈ edges G.val.graph, (e.card - 1) := by
      refine Finset.sum_congr rfl ?_
      intro e _
      simp [Finset.card_map]
    rw [hsum1, hsum2]
    exact G.prop.2.2

private lemma relabel_one {v : ℕ} (G : Weighted v) : relabel G (1 : Equiv.Perm (Fin v)) = G := by
  cases G with
  | mk H w =>
    cases H with
    | mk vs es hsub =>
      simp [relabel, Hypergraph.image]
      rfl

private lemma relabel_mul {v : ℕ} (σ τ : Equiv.Perm (Fin v)) (G : Weighted v) :
    relabel G (σ * τ) = relabel (relabel G τ) σ := by
  cases G with
  | mk H w =>
    cases H with
    | mk vs es hsub =>
      simp only [relabel, Hypergraph.image]
      congr 1
      · congr 1
        · exact (Set.image_image σ τ vs).symm
        · rw [Set.image_image]
          refine congrArg (· '' es) (funext fun s => (Set.image_image σ τ s).symm)

private instance instMulActionLabeled (n v : ℕ) :
    MulAction (Equiv.Perm (Fin v)) (Labeled n v) where
  smul σ G := ⟨relabel G.val σ, relabel_mem_labeled G σ⟩
  one_smul G := Subtype.ext (relabel_one G.val)
  mul_smul σ τ G := Subtype.ext (relabel_mul σ τ G.val)

private noncomputable instance instFintypeLabeled (n v : ℕ) : Fintype (Labeled n v) :=
  Fintype.ofEquiv (Data n v) (labeledEquivData n v).symm

private noncomputable instance instFintypeFixedBy (n v : ℕ) (σ : Equiv.Perm (Fin v)) :
    Fintype (MulAction.fixedBy (Labeled n v) σ) := by
  classical
  exact inferInstance

private noncomputable instance instFintypeOrbitQuot (n v : ℕ) :
    Fintype (Quotient (MulAction.orbitRel (Equiv.Perm (Fin v)) (Labeled n v))) := by
  classical
  exact inferInstance

private lemma card_fixedBy_eq_fixedCount (n v : ℕ) (σ : Equiv.Perm (Fin v)) :
    Fintype.card (MulAction.fixedBy (Labeled n v) σ) = fixedCount n v σ := by
  classical
  let S : Finset (EdgeFamily v × (Fin v → Fin (n + 1))) :=
    Finset.univ.filter (fun d : EdgeFamily v × (Fin v → Fin (n + 1)) =>
      admissible d.1 (fun x => (d.2 x : ℕ)) ∧ phi d.1 (fun x => (d.2 x : ℕ)) = n ∧
      d.1.image (fun e => e.map σ.toEmbedding) = d.1 ∧ (∀ x, d.2 (σ x) = d.2 x))
  have e : MulAction.fixedBy (Labeled n v) σ ≃ S :=
    { toFun := fun G =>
        ⟨(labeledEquivData n v G.val).val, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          have hfix : σ • G.val = G.val := G.prop
          have hval : relabel G.val.val σ = G.val.val := congrArg Subtype.val hfix
          have hG : (relabel G.val.val σ).graph = G.val.val.graph := congrArg Weighted.graph hval
          have hW : (relabel G.val.val σ).weight = G.val.val.weight := congrArg Weighted.weight hval
          refine ⟨(labeledEquivData n v G.val).prop.1, (labeledEquivData n v G.val).prop.2, ?_, ?_⟩
          · have hE := congrArg edges hG
            rw [relabel, edges_image_perm] at hE
            exact hE
          · intro x
            have hx := congrFun hW (σ x)
            simp only [relabel, Equiv.symm_apply_apply] at hx
            exact Fin.ext hx.symm⟩
      invFun := fun d =>
        ⟨(labeledEquivData n v).symm ⟨d.val, by
          have hd := (Finset.mem_filter.mp d.prop).2
          exact ⟨hd.1, hd.2.1⟩⟩, by
          have hd := (Finset.mem_filter.mp d.prop).2
          apply Subtype.ext
          change relabel ((labeledEquivData n v).symm _).val σ = ((labeledEquivData n v).symm _).val
          have hgraph : (mkGraph d.val.1).image σ = mkGraph d.val.1 := by
            rw [← mkGraph_edges (H := (mkGraph d.val.1).image σ) (by simp [mkGraph, Hypergraph.image])]
            rw [edges_image_perm, edges_mkGraph, hd.2.2.1]
          have hweight : (fun x => (d.val.2 (σ.symm x) : ℕ)) = (fun x => (d.val.2 x : ℕ)) := by
            ext x
            have hx := hd.2.2.2 (σ.symm x)
            simp only [Equiv.apply_symm_apply] at hx
            exact congrArg Fin.val hx.symm
          cases hgr : ((labeledEquivData n v).symm ⟨d.val, ⟨hd.1, hd.2.1⟩⟩).val with
          | mk G w =>
            simp only [labeledEquivData] at hgr
            injection hgr with hG hw
            simp only [relabel, ← hG, ← hw]
            congr 1⟩
      left_inv := fun G => by
        apply Subtype.ext
        exact (labeledEquivData n v).left_inv G.val
      right_inv := fun d => by
        apply Subtype.ext
        have hd := (Finset.mem_filter.mp d.prop).2
        change ((labeledEquivData n v) ((labeledEquivData n v).symm ⟨d.val, ⟨hd.1, hd.2.1⟩⟩)).val = d.val
        exact congrArg Subtype.val ((labeledEquivData n v).right_inv ⟨d.val, ⟨hd.1, hd.2.1⟩⟩) }
  rw [Fintype.card_congr e, Fintype.card_coe]
  rfl

private def Fiber (n v : ℕ) :=
  {C : Set (Weighted v) // ∃ G : Labeled n v, C = Set.range (relabel G.val)}

private noncomputable def fiberEquivQuotient (n v : ℕ) :
    Fiber n v ≃ Quotient (MulAction.orbitRel (Equiv.Perm (Fin v)) (Labeled n v)) where
  toFun C := Quotient.mk _ (Classical.choose C.prop)
  invFun := Quotient.lift (fun G : Labeled n v => ⟨Set.range (relabel G.val), G, rfl⟩) (by
    intro G₁ G₂ hrel
    rcases hrel with ⟨σ, hσ⟩
    have h1 : relabel G₂.val σ = G₁.val := congrArg Subtype.val hσ
    apply Subtype.ext
    ext W
    constructor
    · rintro ⟨τ, rfl⟩
      exact ⟨τ * σ, by rw [← h1, ← relabel_mul]⟩
    · rintro ⟨τ, rfl⟩
      exact ⟨τ * σ⁻¹, by
        rw [← h1, ← relabel_mul]
        have hmul : (τ * σ⁻¹) * σ = τ := by group
        rw [hmul]⟩)
  left_inv C := by
    apply Subtype.ext
    exact (Classical.choose_spec C.prop).symm
  right_inv q := by
    refine Quotient.inductionOn q ?_
    intro G
    apply Quotient.sound
    let G₀ := Classical.choose (⟨Set.range (relabel G.val), G, rfl⟩ : Fiber n v).prop
    have hspec := Classical.choose_spec (⟨Set.range (relabel G.val), G, rfl⟩ : Fiber n v).prop
    have hmem : G.val ∈ Set.range (relabel G₀.val) := by
      rw [← hspec]
      exact ⟨1, relabel_one G.val⟩
    rcases hmem with ⟨σ, hσ⟩
    refine ⟨σ⁻¹, Subtype.ext ?_⟩
    change relabel G.val σ⁻¹ = G₀.val
    rw [← hσ, ← relabel_mul]
    simp [relabel_one]

private noncomputable instance instFintypeFiber (n v : ℕ) : Fintype (Fiber n v) :=
  Fintype.ofEquiv _ (fiberEquivQuotient n v).symm

private lemma card_fiber_eq (n v : ℕ) :
    Fintype.card (Fiber n v) = (∑ σ : Equiv.Perm (Fin v), fixedCount n v σ) / v.factorial := by
  classical
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Equiv.Perm (Fin v)) (Labeled n v)
  have hsum : ∑ σ : Equiv.Perm (Fin v), Fintype.card (MulAction.fixedBy (Labeled n v) σ) =
      ∑ σ : Equiv.Perm (Fin v), fixedCount n v σ :=
    Finset.sum_congr rfl (fun σ _ => card_fixedBy_eq_fixedCount n v σ)
  rw [hsum, ← Fintype.card_congr (fiberEquivQuotient n v),
    Fintype.card_perm, Fintype.card_fin] at hburn
  rw [hburn, Nat.mul_div_cancel _ (Nat.factorial_pos v)]

private lemma labeled_isEmpty_of_gt {n v : ℕ} (hv : vertexBound n < v) : IsEmpty (Labeled n v) := by
  refine ⟨fun G => ?_⟩
  have h := vertex_le_of_admissible G.prop.2.1 G.prop.2.2
  omega

private lemma fiber_isEmpty_of_gt {n v : ℕ} (hv : vertexBound n < v) : IsEmpty (Fiber n v) := by
  refine ⟨fun C => ?_⟩
  rcases C.prop with ⟨G, _⟩
  exact (labeled_isEmpty_of_gt hv).false G

private noncomputable def unlabeledEquivSigma (n : ℕ) :
    Unlabeled n ≃ Σ v : Fin (vertexBound n + 1), Fiber n v.val where
  toFun x :=
    ⟨⟨x.1, Nat.lt_succ_of_le (by
      by_contra h
      exact (fiber_isEmpty_of_gt (not_le.mp h)).false x.2)⟩, x.2⟩
  invFun y := ⟨y.1.val, y.2⟩
  left_inv x := by
    cases x
    rfl
  right_inv y := by
    rcases y with ⟨⟨v, hv⟩, C⟩
    rfl

end OMA.MO403353

theorem OMA.solution : type_of% @OMA.S_mo_403353.main := by
  intro n
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact Finite.of_equiv _ (OMA.MO403353.unlabeledEquivSigma n).symm
  · rw [Nat.card_congr (OMA.MO403353.unlabeledEquivSigma n), Nat.card_eq_fintype_card,
      Fintype.card_sigma]
    simp only [OMA.MO403353.card_fiber_eq]
    rw [Fin.sum_univ_eq_sum_range (fun v => (∑ σ : Equiv.Perm (Fin v),
      OMA.S_mo_403353.fixedCount n v σ) / v.factorial)]
    rfl
  · intro v
    refine ⟨⟨inferInstance, ?_⟩, ?_⟩
    · rw [Nat.card_eq_fintype_card]
      have h := OMA.MO403353.card_fixedBy_eq_fixedCount n v 1
      have hfixed : Fintype.card (MulAction.fixedBy (OMA.S_mo_403353.Labeled n v) (1 : Equiv.Perm (Fin v))) =
          Fintype.card (OMA.S_mo_403353.Labeled n v) := by
        refine Fintype.card_congr ?_
        exact
          { toFun := fun G => G.val
            invFun := fun G => ⟨G, one_smul _ G⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [← hfixed, h]
      rfl
    · intro G
      exact ⟨OMA.MO403353.vertex_le_of_admissible G.prop.2.1 G.prop.2.2,
        OMA.MO403353.weight_le_of_admissible G.prop.2.1 G.prop.2.2⟩
