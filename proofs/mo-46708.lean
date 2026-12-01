import OMAStatements.S_mo_46708

/-!
Characterization of uniform edge-weight spin models via compactness from the
4-cycle bound, the Fortuin-Kasteleyn expansion of the random cluster polynomial
into Potts spin models, the resulting integer-q realizability criterion, and a
bijective proof of the local-label representation of matching polynomials.
-/

open OMA.S_mo_46708

private lemma edges_bot {n : ℕ} : edges (⊥ : SimpleGraph (Fin n)) = ∅ := by
  ext e
  simp [edges]

private lemma spinValue_bot_one {q : ℕ} (W : Fin q → Fin q → ℝ) :
    spinValue W (⊥ : SimpleGraph (Fin 1)) = (q : ℝ) := by
  simp [spinValue, edges_bot]

private lemma edges_cycle4 :
    edges (SimpleGraph.cycleGraph 4) =
      ({⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩,
        ⟨(2, 3), by decide⟩, ⟨(0, 3), by decide⟩} : Finset (Edge 4)) := by
  ext ⟨⟨a, b⟩, hab⟩
  simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq]
  rw [SimpleGraph.cycleGraph_adj (n := 2)]
  fin_cases a <;> fin_cases b <;> revert hab <;> decide

private lemma spinValue_cycle4_eq {q : ℕ} (W : Fin q → Fin q → ℝ)
    (hW : ∀ i j, W i j = W j i) :
    spinValue W (SimpleGraph.cycleGraph 4) =
      ∑ a : Fin q, ∑ c : Fin q, (∑ b : Fin q, W a b * W b c) ^ 2 := by
  unfold spinValue
  rw [edges_cycle4]
  have h01 : (⟨(0, 1), by decide⟩ : Edge 4) ∉
      ({⟨(1, 2), by decide⟩, ⟨(2, 3), by decide⟩, ⟨(0, 3), by decide⟩} : Finset (Edge 4)) := by
    decide
  have h12 : (⟨(1, 2), by decide⟩ : Edge 4) ∉
      ({⟨(2, 3), by decide⟩, ⟨(0, 3), by decide⟩} : Finset (Edge 4)) := by
    decide
  have h23 : (⟨(2, 3), by decide⟩ : Edge 4) ∉ ({⟨(0, 3), by decide⟩} : Finset (Edge 4)) := by
    decide
  simp_rw [Finset.prod_insert h01, Finset.prod_insert h12, Finset.prod_insert h23,
    Finset.prod_singleton]
  let e4 : (Fin 4 → Fin q) ≃ Fin q × Fin q × Fin q × Fin q :=
    { toFun := fun f => (f 0, f 1, f 2, f 3)
      invFun := fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      left_inv := fun f => by
        funext i
        fin_cases i <;> rfl
      right_inv := fun ⟨a, b, c, d⟩ => rfl }
  rw [Fintype.sum_equiv e4
    (fun f => W (f 0) (f 1) * (W (f 1) (f 2) * (W (f 2) (f 3) * W (f 0) (f 3))))
    (fun t => W t.1 t.2.1 * (W t.2.1 t.2.2.1 * (W t.2.2.1 t.2.2.2 * W t.1 t.2.2.2)))
    (fun f => rfl)]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hW c d, hW a d]
  ring

private lemma abs_le_fourth_root_cycle4 {q : ℕ} (W : Fin q → Fin q → ℝ)
    (hW : ∀ i j, W i j = W j i) (i j : Fin q) :
    |W i j| ≤ Real.sqrt (Real.sqrt (spinValue W (SimpleGraph.cycleGraph 4))) := by
  have h_sum_sq : (∑ b : Fin q, (W i b) ^ 2) ^ 2 ≤ spinValue W (SimpleGraph.cycleGraph 4) := by
    rw [spinValue_cycle4_eq W hW]
    have h_inner : (∑ b : Fin q, W i b * W b i) ^ 2 ≤
        ∑ c : Fin q, (∑ b : Fin q, W i b * W b c) ^ 2 :=
      Finset.single_le_sum (fun c _ => sq_nonneg (∑ b : Fin q, W i b * W b c)) (Finset.mem_univ i)
    have h_eq : (∑ b : Fin q, (W i b) ^ 2) = ∑ b : Fin q, W i b * W b i := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hW b i, sq]
    rw [h_eq]
    exact h_inner.trans
      (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun c _ => sq_nonneg (∑ b : Fin q, W a b * W b c))
        (Finset.mem_univ i))
  have h_term : (W i j) ^ 2 ≤ ∑ b : Fin q, (W i b) ^ 2 :=
    Finset.single_le_sum (fun b _ => sq_nonneg _) (Finset.mem_univ j)
  have h_pow4 : ((W i j) ^ 2) ^ 2 ≤ spinValue W (SimpleGraph.cycleGraph 4) :=
    (pow_le_pow_left₀ (sq_nonneg _) h_term 2).trans h_sum_sq
  have h_sq_le : (W i j) ^ 2 ≤ Real.sqrt (spinValue W (SimpleGraph.cycleGraph 4)) :=
    Real.le_sqrt_of_sq_le h_pow4
  rw [← sq_abs] at h_sq_le
  exact Real.le_sqrt_of_sq_le h_sq_le

private lemma continuous_spinValue {n q : ℕ} (G : SimpleGraph (Fin n)) :
    Continuous (fun W : Fin q → Fin q → ℝ => spinValue W G) := by
  unfold spinValue
  refine continuous_finsetSum _ fun label _ => ?_
  refine continuous_finsetProd _ fun e _ => ?_
  exact (continuous_apply _).comp (continuous_apply _)

private lemma part1 (f : GraphParameter) :
    HasUniformEdgeModel f ↔
      ∃ q : ℕ, f 1 ⊥ = (q : ℝ) ∧ 0 ≤ f 4 (SimpleGraph.cycleGraph 4) ∧
        ∀ N : ℕ, ∃ W : Fin q → Fin q → ℝ,
          (∀ i j, W i j = W j i ∧
            |W i j| ≤ Real.sqrt (Real.sqrt (f 4 (SimpleGraph.cycleGraph 4)))) ∧
          ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n ≤ N →
            |spinValue W G - f n G| ≤ 1 / ((N : ℝ) + 1) := by
  constructor
  · rintro ⟨q, W, hsym, hspin⟩
    refine ⟨q, ?_, ?_, ?_⟩
    · rw [← hspin 1 ⊥, spinValue_bot_one]
    · rw [← hspin 4 (SimpleGraph.cycleGraph 4), spinValue_cycle4_eq W hsym]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    · intro N
      refine ⟨W, fun i j => ⟨hsym i j, ?_⟩, fun n G _ => ?_⟩
      · rw [← hspin 4 (SimpleGraph.cycleGraph 4)]
        exact abs_le_fourth_root_cycle4 W hsym i j
      · rw [hspin n G, sub_self, abs_zero]
        positivity
  · rintro ⟨q, _, hf4, happrox⟩
    let B : ℝ := Real.sqrt (Real.sqrt (f 4 (SimpleGraph.cycleGraph 4)))
    choose Wseq hWbd hWerr using happrox
    let K : Set (Fin q → Fin q → ℝ) :=
      Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-B) B
    have hK : IsCompact K :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have hWmem : ∀ N, Wseq N ∈ K := by
      intro N i _ j _
      exact abs_le.mp (hWbd N i j).2
    obtain ⟨W, _, φ, hφ_mono, hφ_tendsto⟩ := hK.tendsto_subseq hWmem
    refine ⟨q, W, fun i j => ?_, fun n G => ?_⟩
    · have h1 : Filter.Tendsto (fun k => Wseq (φ k) i j) Filter.atTop (nhds (W i j)) :=
        (Continuous.tendsto (by fun_prop : Continuous (fun M : Fin q → Fin q → ℝ => M i j)) W).comp
          hφ_tendsto
      have h2 : Filter.Tendsto (fun k => Wseq (φ k) j i) Filter.atTop (nhds (W j i)) :=
        (Continuous.tendsto (by fun_prop : Continuous (fun M : Fin q → Fin q → ℝ => M j i)) W).comp
          hφ_tendsto
      have h_eq : (fun k => Wseq (φ k) i j) = (fun k => Wseq (φ k) j i) := by
        funext k
        exact (hWbd (φ k) i j).1
      rw [h_eq] at h1
      exact tendsto_nhds_unique h1 h2
    · have h1 : Filter.Tendsto (fun k => spinValue (Wseq (φ k)) G)
          Filter.atTop (nhds (spinValue W G)) :=
        ((continuous_spinValue G).tendsto W).comp hφ_tendsto
      have h2 : Filter.Tendsto (fun k => spinValue (Wseq (φ k)) G)
          Filter.atTop (nhds (f n G)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero_norm' ?_ tendsto_one_div_add_atTop_nhds_zero_nat
        filter_upwards [Filter.eventually_ge_atTop n] with k hk
        have h_le : n ≤ φ k := le_trans hk (hφ_mono.id_le k)
        have h_err := hWerr (φ k) n G h_le
        have h_den : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have h_mono_den : (k : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
          gcongr
          exact hφ_mono.id_le k
        have h_inv : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le h_den h_mono_den
        simpa [Real.norm_eq_abs] using h_err.trans h_inv
      exact tendsto_nhds_unique h1 h2

private lemma spanningGraph_adj_iff {n : ℕ} (A : Finset (Edge n)) (u w : Fin n) :
    (spanningGraph A).Adj u w ↔
      ∃ p ∈ A, (u = p.val.1 ∧ w = p.val.2) ∨ (u = p.val.2 ∧ w = p.val.1) := by
  unfold spanningGraph
  rw [SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨p, hpA, hp_eq⟩, _⟩
    have hp_sym := hp_eq
    rw [eq_comm, Sym2.eq_iff] at hp_sym
    exact ⟨p, hpA, by tauto⟩
  · rintro ⟨p, hpA, h | h⟩
    · refine ⟨⟨p, hpA, ?_⟩, ?_⟩
      · rw [h.1, h.2]
      · rw [h.1, h.2]; exact ne_of_lt p.2
    · refine ⟨⟨p, hpA, ?_⟩, ?_⟩
      · rw [h.1, h.2, Sym2.eq_swap]
      · rw [h.1, h.2]; exact ne_of_gt p.2

private lemma constant_on_reachable {n q : ℕ} {A : Finset (Edge n)} {label : Fin n → Fin q}
    (h : ∀ e ∈ A, label e.val.1 = label e.val.2) {u w : Fin n}
    (hr : (spanningGraph A).Reachable u w) : label u = label w := by
  obtain ⟨walk⟩ := hr
  induction walk with
  | nil => rfl
  | @cons u v w hadj _ ih =>
    obtain ⟨p, hpA, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (spanningGraph_adj_iff A u v).mp hadj
    · exact (h p hpA).trans ih
    · exact (h p hpA).symm.trans ih

private lemma card_constant_labelings {n q : ℕ} (A : Finset (Edge n)) :
    (Finset.univ.filter (fun label : Fin n → Fin q => ∀ e ∈ A, label e.val.1 = label e.val.2)).card =
      q ^ (Nat.card (spanningGraph A).ConnectedComponent) := by
  classical
  let e : ((spanningGraph A).ConnectedComponent → Fin q) ≃
      {label : Fin n → Fin q // ∀ e ∈ A, label e.val.1 = label e.val.2} :=
    { toFun := fun c =>
        ⟨fun u => c ((spanningGraph A).connectedComponentMk u), fun p hp => by
          apply congrArg c
          exact SimpleGraph.ConnectedComponent.sound
            (SimpleGraph.Adj.reachable ((spanningGraph_adj_iff A _ _).mpr ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩))⟩
      invFun := fun l =>
        SimpleGraph.ConnectedComponent.lift l.1 (fun _ _ hr _ => constant_on_reachable l.2 ⟨hr⟩)
      left_inv := fun c => by
        funext x
        refine SimpleGraph.ConnectedComponent.ind (fun u => rfl) x
      right_inv := fun l => by
        ext u
        rfl }
  rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    Nat.card_eq_fintype_card]

private lemma part2 (n q : ℕ) (v : ℝ) (G : SimpleGraph (Fin n)) :
    randomCluster (q : ℝ) v n G =
      spinValue (fun i j : Fin q => 1 + (if i = j then v else 0)) G := by
  unfold spinValue
  have h_prod : ∀ label : Fin n → Fin q,
      (∏ e ∈ edges G, (1 + (if label e.val.1 = label e.val.2 then v else 0))) =
        ∑ A ∈ (edges G).powerset,
          ∏ e ∈ A, (if label e.val.1 = label e.val.2 then v else 0) :=
    fun label => Finset.prod_one_add (s := edges G) (f := fun e => if label e.val.1 = label e.val.2 then v else 0)
  simp_rw [h_prod]
  rw [Finset.sum_comm]
  unfold randomCluster
  refine Finset.sum_congr rfl fun A _ => ?_
  have h_inner : ∀ label : Fin n → Fin q,
      (∏ e ∈ A, (if label e.val.1 = label e.val.2 then v else 0)) =
        if ∀ e ∈ A, label e.val.1 = label e.val.2 then v ^ A.card else 0 := by
    intro label
    by_cases h : ∀ e ∈ A, label e.val.1 = label e.val.2
    · rw [if_pos h]
      calc
        ∏ e ∈ A, (if label e.val.1 = label e.val.2 then v else 0)
            = ∏ _e ∈ A, v := Finset.prod_congr rfl fun e he => if_pos (h e he)
        _ = v ^ A.card := Finset.prod_const v
    · rw [if_neg h]
      push Not at h
      obtain ⟨e, heA, hne⟩ := h
      exact Finset.prod_eq_zero heA (if_neg hne)
  simp_rw [h_inner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, card_constant_labelings A, Nat.cast_pow]

private lemma randomCluster_bot_one (q v : ℝ) :
    randomCluster q v 1 (⊥ : SimpleGraph (Fin 1)) = q := by
  unfold randomCluster
  rw [edges_bot, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, mul_one]
  let e : (spanningGraph (∅ : Finset (Edge 1))).ConnectedComponent ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => (spanningGraph ∅).connectedComponentMk 0
      left_inv := fun c => by
        refine SimpleGraph.ConnectedComponent.ind (fun u => ?_) c
        fin_cases u
        rfl
      right_inv := fun x => by
        fin_cases x
        rfl }
  rw [Nat.card_congr e, Nat.card_fin, pow_one]

private lemma part3 (q v : ℝ) :
    HasUniformEdgeModel (randomCluster q v) ↔ ∃ m : ℕ, q = (m : ℝ) := by
  constructor
  · rintro ⟨m, W, _, hspin⟩
    have h1 := hspin 1 ⊥
    rw [spinValue_bot_one, randomCluster_bot_one] at h1
    exact ⟨m, h1.symm⟩
  · rintro ⟨m, rfl⟩
    refine ⟨m, fun i j : Fin m => 1 + (if i = j then v else 0), fun i j => by simp [eq_comm], ?_⟩
    intro n G
    exact (part2 n m v G).symm

private def SymLabel {n : ℕ} {G : SimpleGraph (Fin n)} (label : LocalLabels G) : Prop :=
  ∀ (u : Fin n) (x : G.neighborSet u), label u = some x → PointsTo label x.val u

private lemma pointsTo_unique {n : ℕ} {G : SimpleGraph (Fin n)} {label : LocalLabels G}
    {u v₁ v₂ : Fin n} (h₁ : PointsTo label u v₁) (h₂ : PointsTo label u v₂) : v₁ = v₂ := by
  rcases h₁ with ⟨x₁, hx₁, rfl⟩
  rcases h₂ with ⟨x₂, hx₂, rfl⟩
  rw [hx₁] at hx₂
  exact congrArg Subtype.val (Option.some.inj hx₂)

private lemma pointsTo_symm_of_symLabel {n : ℕ} {G : SimpleGraph (Fin n)}
    {label : LocalLabels G} (h : SymLabel label) {u v : Fin n}
    (hp : PointsTo label u v) : PointsTo label v u := by
  rcases hp with ⟨x, hx, rfl⟩
  exact h u x hx

open Classical in
private lemma prod_eq_zero_of_not_symLabel {n : ℕ} {G : SimpleGraph (Fin n)}
    (w : Edge n → ℝ) {label : LocalLabels G} (h : ¬ SymLabel label) :
    (∏ e ∈ edges G,
      if PointsTo label e.val.1 e.val.2 then
        (if PointsTo label e.val.2 e.val.1 then w e else 0)
      else
        (if PointsTo label e.val.2 e.val.1 then 0 else 1)) = 0 := by
  unfold SymLabel at h
  push Not at h
  obtain ⟨u, x, hux, hnot⟩ := h
  have hadj : G.Adj u x.val := x.2
  have hne : u ≠ x.val := G.ne_of_adj hadj
  have hp : PointsTo label u x.val := ⟨x, hux, rfl⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let e : Edge n := ⟨(u, x.val), hlt⟩
    have he : e ∈ edges G := by
      simp [edges, e, hadj]
    refine Finset.prod_eq_zero he ?_
    dsimp only [e]
    rw [if_pos hp, if_neg hnot]
  · let e : Edge n := ⟨(x.val, u), hgt⟩
    have he : e ∈ edges G := by
      simp [edges, e, hadj.symm]
    refine Finset.prod_eq_zero he ?_
    dsimp only [e]
    rw [if_neg hnot, if_pos hp]

private noncomputable def toMatching {n : ℕ} {G : SimpleGraph (Fin n)}
    (label : LocalLabels G) : Finset (Edge n) := by
  classical
  exact (edges G).filter (fun e => PointsTo label e.val.1 e.val.2)

open Classical in
private lemma toMatching_mem {n : ℕ} {G : SimpleGraph (Fin n)}
    {label : LocalLabels G} (h : SymLabel label) :
    toMatching label ∈ (edges G).powerset.filter DisjointEdges := by
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro e he f hf hef
  simp only [toMatching, Finset.mem_filter] at he hf
  have he12 : PointsTo label e.val.1 e.val.2 := he.2
  have he21 : PointsTo label e.val.2 e.val.1 := pointsTo_symm_of_symLabel h he12
  have hf12 : PointsTo label f.val.1 f.val.2 := hf.2
  have hf21 : PointsTo label f.val.2 f.val.1 := pointsTo_symm_of_symLabel h hf12
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h11
    have h22 : e.val.2 = f.val.2 := pointsTo_unique (h11 ▸ he12) hf12
    exact hef (Subtype.ext (Prod.ext h11 h22))
  · intro h12
    have h21 : e.val.2 = f.val.1 := pointsTo_unique (h12 ▸ he12) hf21
    exact absurd (lt_trans (h21 ▸ e.2) (h12 ▸ f.2)) (lt_irrefl _)
  · intro h21
    have h12 : e.val.1 = f.val.2 := pointsTo_unique (h21 ▸ he21) hf12
    exact absurd (lt_trans (h12 ▸ e.2) (h21 ▸ f.2)) (lt_irrefl _)
  · intro h22
    have h11 : e.val.1 = f.val.1 := pointsTo_unique (h22 ▸ he21) hf21
    exact hef (Subtype.ext (Prod.ext h11 h22))

open Classical in
private lemma prod_of_symLabel {n : ℕ} {G : SimpleGraph (Fin n)}
    (w : Edge n → ℝ) {label : LocalLabels G} (h : SymLabel label) :
    (∏ e ∈ edges G,
      if PointsTo label e.val.1 e.val.2 then
        (if PointsTo label e.val.2 e.val.1 then w e else 0)
      else
        (if PointsTo label e.val.2 e.val.1 then 0 else 1)) =
      ∏ e ∈ toMatching label, w e := by
  have h_factor : ∀ e ∈ edges G,
      (if PointsTo label e.val.1 e.val.2 then
        (if PointsTo label e.val.2 e.val.1 then w e else 0)
      else
        (if PointsTo label e.val.2 e.val.1 then 0 else 1)) =
        if PointsTo label e.val.1 e.val.2 then w e else 1 := by
    intro e _
    by_cases hp : PointsTo label e.val.1 e.val.2
    · rw [if_pos hp, if_pos hp, if_pos (pointsTo_symm_of_symLabel h hp)]
    · have hp' : ¬ PointsTo label e.val.2 e.val.1 :=
        fun h21 => hp (pointsTo_symm_of_symLabel h h21)
      rw [if_neg hp, if_neg hp, if_neg hp']
  rw [Finset.prod_congr rfl h_factor, Finset.prod_ite, Finset.prod_const_one, mul_one]
  congr 1

private noncomputable def ofMatching {n : ℕ} {G : SimpleGraph (Fin n)}
    (A : Finset (Edge n)) (hA : A ⊆ edges G) : LocalLabels G := by
  classical
  exact fun u =>
    if h1 : ∃ e ∈ A, e.val.1 = u then
      have hadj : G.Adj u h1.choose.val.2 := by
        have he := hA h1.choose_spec.1
        simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact @Eq.subst _ (fun t => G.Adj t h1.choose.val.2) _ _ h1.choose_spec.2 he
      some ⟨h1.choose.val.2, hadj⟩
    else if h2 : ∃ e ∈ A, e.val.2 = u then
      have hadj : G.Adj u h2.choose.val.1 := by
        have he := hA h2.choose_spec.1
        simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact @Eq.subst _ (fun t => G.Adj t h2.choose.val.1) _ _ h2.choose_spec.2 he.symm
      some ⟨h2.choose.val.1, hadj⟩
    else none

private lemma pointsTo_ofMatching_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {A : Finset (Edge n)} (hA : A ⊆ edges G) (hD : DisjointEdges A) (u v : Fin n) :
    PointsTo (ofMatching A hA) u v ↔
      ∃ e ∈ A, (e.val.1 = u ∧ e.val.2 = v) ∨ (e.val.2 = u ∧ e.val.1 = v) := by
  classical
  constructor
  · rintro ⟨x, hx, rfl⟩
    dsimp [ofMatching] at hx
    split_ifs at hx with h1 h2
    · obtain rfl := Option.some.inj hx
      exact ⟨h1.choose, h1.choose_spec.1, Or.inl ⟨h1.choose_spec.2, rfl⟩⟩
    · obtain rfl := Option.some.inj hx
      exact ⟨h2.choose, h2.choose_spec.1, Or.inr ⟨h2.choose_spec.2, rfl⟩⟩
  · rintro ⟨e, heA, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have h1 : ∃ e' ∈ A, e'.val.1 = e.val.1 := ⟨e, heA, rfl⟩
      have he_eq : h1.choose = e := by
        by_contra hne
        exact (hD h1.choose h1.choose_spec.1 e heA hne).1 h1.choose_spec.2
      have hadj : G.Adj e.val.1 h1.choose.val.2 := by
        have he' := hA h1.choose_spec.1
        simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at he'
        exact @Eq.subst _ (fun t => G.Adj t h1.choose.val.2) _ _ h1.choose_spec.2 he'
      refine ⟨⟨h1.choose.val.2, hadj⟩, ?_, by simp [he_eq]⟩
      simp [ofMatching, h1]
    · have h1 : ¬ ∃ e' ∈ A, e'.val.1 = e.val.2 := by
        rintro ⟨e', he', h1'⟩
        by_cases heq : e' = e
        · rw [heq] at h1'; exact ne_of_lt e.2 h1'
        · exact (hD e' he' e heA heq).2.1 h1'
      have h2 : ∃ e' ∈ A, e'.val.2 = e.val.2 := ⟨e, heA, rfl⟩
      have he_eq : h2.choose = e := by
        by_contra hne
        exact (hD h2.choose h2.choose_spec.1 e heA hne).2.2.2 h2.choose_spec.2
      have hadj : G.Adj e.val.2 h2.choose.val.1 := by
        have he' := hA h2.choose_spec.1
        simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at he'
        exact @Eq.subst _ (fun t => G.Adj t h2.choose.val.1) _ _ h2.choose_spec.2 he'.symm
      refine ⟨⟨h2.choose.val.1, hadj⟩, ?_, by simp [he_eq]⟩
      simp [ofMatching, h1, h2]

private lemma symLabel_ofMatching {n : ℕ} {G : SimpleGraph (Fin n)}
    {A : Finset (Edge n)} (hA : A ⊆ edges G) (hD : DisjointEdges A) :
    SymLabel (ofMatching A hA) := by
  intro u x hx
  have hp := (pointsTo_ofMatching_iff hA hD u x.val).mp ⟨x, hx, rfl⟩
  rw [pointsTo_ofMatching_iff hA hD]
  rcases hp with ⟨e, he, h1 | h2⟩
  · exact ⟨e, he, Or.inr ⟨h1.2, h1.1⟩⟩
  · exact ⟨e, he, Or.inl ⟨h2.2, h2.1⟩⟩

private lemma toMatching_ofMatching {n : ℕ} {G : SimpleGraph (Fin n)}
    {A : Finset (Edge n)} (hA : A ⊆ edges G) (hD : DisjointEdges A) :
    toMatching (ofMatching A hA) = A := by
  classical
  ext e
  simp only [toMatching, Finset.mem_filter, pointsTo_ofMatching_iff hA hD]
  constructor
  · rintro ⟨_, e', he', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have : e' = e := Subtype.ext (Prod.ext h1 h2)
      rwa [← this]
    · exact absurd (lt_trans (h1 ▸ e.2) (h2 ▸ e'.2)) (lt_irrefl _)
  · intro heA
    exact ⟨hA heA, e, heA, Or.inl ⟨rfl, rfl⟩⟩

private lemma ofMatching_toMatching {n : ℕ} {G : SimpleGraph (Fin n)}
    {label : LocalLabels G} (h : SymLabel label) :
    ofMatching (toMatching label) (by classical exact Finset.filter_subset _ _) = label := by
  classical
  have hA : toMatching label ⊆ edges G := Finset.filter_subset _ _
  have hD : DisjointEdges (toMatching label) := by
    have hm := toMatching_mem h
    rw [Finset.mem_filter] at hm
    exact hm.2
  funext u
  cases hu : label u with
  | none =>
    by_contra hne
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
    have hp := (pointsTo_ofMatching_iff hA hD u x.val).mp ⟨x, hx, rfl⟩
    rcases hp with ⟨e, he, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · simp only [toMatching, Finset.mem_filter] at he
      rcases he.2 with ⟨y, hy, _⟩
      rw [hu] at hy
      cases hy
    · simp only [toMatching, Finset.mem_filter] at he
      rcases pointsTo_symm_of_symLabel h he.2 with ⟨y, hy, _⟩
      rw [hu] at hy
      cases hy
  | some x =>
    have hp : PointsTo label u x.val := ⟨x, hu, rfl⟩
    have hp' : PointsTo (ofMatching (toMatching label) hA) u x.val := by
      rw [pointsTo_ofMatching_iff hA hD]
      have hadj : G.Adj u x.val := x.2
      rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with hlt | hgt
      · refine ⟨⟨(u, x.val), hlt⟩, ?_, Or.inl ⟨rfl, rfl⟩⟩
        simp [toMatching, edges, hadj, hp]
      · refine ⟨⟨(x.val, u), hgt⟩, ?_, Or.inr ⟨rfl, rfl⟩⟩
        simp [toMatching, edges, hadj.symm, pointsTo_symm_of_symLabel h hp]
    rcases hp' with ⟨y, hy, hyval⟩
    rw [hy]
    congr 1
    exact Subtype.ext hyval

private lemma part4 (n : ℕ) (G : SimpleGraph (Fin n)) (w : Edge n → ℝ) :
    matchingSpinValue G w = matchingValue G w := by
  classical
  unfold matchingSpinValue matchingValue
  have h_sub : (Finset.univ.filter (SymLabel (G := G))) ⊆ Finset.univ := Finset.subset_univ _
  have h_zero : ∀ label ∈ (Finset.univ : Finset (LocalLabels G)),
      label ∉ Finset.univ.filter (SymLabel (G := G)) →
      (∏ e ∈ edges G,
        if PointsTo label e.val.1 e.val.2 then
          (if PointsTo label e.val.2 e.val.1 then w e else 0)
        else
          (if PointsTo label e.val.2 e.val.1 then 0 else 1)) = 0 := by
    intro label _ hnot
    rw [Finset.mem_filter] at hnot
    exact prod_eq_zero_of_not_symLabel w (fun hs => hnot ⟨Finset.mem_univ _, hs⟩)
  rw [← Finset.sum_subset h_sub h_zero]
  refine Finset.sum_bij (fun label _ => toMatching label) ?_ ?_ ?_ ?_
  · intro label hl
    rw [Finset.mem_filter] at hl
    convert toMatching_mem hl.2
  · intro l₁ hl₁ l₂ hl₂ heq
    rw [Finset.mem_filter] at hl₁ hl₂
    have h1 := ofMatching_toMatching hl₁.2
    have h2 := ofMatching_toMatching hl₂.2
    rw [← h1, ← h2]
    congr 1
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA
    refine ⟨ofMatching A hA.1, ?_, toMatching_ofMatching hA.1 hA.2⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, symLabel_ofMatching hA.1 hA.2⟩
  · intro label hl
    rw [Finset.mem_filter] at hl
    exact prod_of_symLabel w hl.2

theorem OMA.solution : type_of% @OMA.S_mo_46708.main :=
  ⟨part1, part2, part3, part4⟩
