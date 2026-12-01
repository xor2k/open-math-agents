import OMAStatements.S_mo_176735

namespace OMA.Mo176735

open Finset Matrix OMA.S_mo_176735

/-!
The dual Cheeger constant in Bauer–Hua–Jost (arXiv:1207.3410) uses disjoint
vertex sets whose union may be a proper subset. Here two stars support an
eigenvector concentrated away from a clique that supplies most of the volume.
-/

private abbrev Clique (m : ℕ) := Fin (20 * (m + 1))
private abbrev Vertex (m : ℕ) := Clique m ⊕ (Bool × Option (Fin m))

private def root (m : ℕ) : Vertex m := .inl 0
private def hub {m : ℕ} (b : Bool) : Vertex m := .inr (b, none)

private def leaves {m : ℕ} (b : Bool) : Fin m ↪ Vertex m where
  toFun j := .inr (b, some j)
  inj' := by intro i j h; simpa using h

@[simp] private theorem leaves_apply {m : ℕ} (b : Bool) (j : Fin m) :
    leaves b j = .inr (b, some j) := rfl

private def adjacent {m : ℕ} : Vertex m → Vertex m → Prop
  | .inl i, .inl j => i ≠ j
  | .inl i, .inr y => i = 0 ∧ y.2 = none
  | .inr x, .inl j => j = 0 ∧ x.2 = none
  | .inr x, .inr y => x.1 = y.1 ∧ x.2.isNone ≠ y.2.isNone

private def graph (m : ℕ) : SimpleGraph (Vertex m) where
  Adj := adjacent
  symm := by
    constructor
    intro x y h
    cases x <;> cases y <;> simpa [adjacent, eq_comm] using h
  loopless := by
    constructor
    intro x
    cases x <;> simp [adjacent]

private instance (m : ℕ) : DecidableRel (graph m).Adj := fun x y => by
  change Decidable (adjacent x y)
  cases x <;> cases y <;> unfold adjacent <;> infer_instance

private theorem graph_connected (m : ℕ) : (graph m).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨root m, ?_⟩
  rintro (a | ⟨b, _ | j⟩)
  · by_cases h : a = 0
    · subst a
      exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (show 0 ≠ a from Ne.symm h)
  · exact SimpleGraph.Adj.reachable (show 0 = (0 : Clique m) ∧ (none : Option (Fin m)) = none
      from ⟨rfl, rfl⟩)
  · have h₁ : (graph m).Adj (root m) (hub b) := ⟨rfl, rfl⟩
    have h₂ : (graph m).Adj (hub b) (.inr (b, some j)) := by
      change b = b ∧ true ≠ false
      simp
    exact h₁.reachable.trans h₂.reachable

-- As in mo-461669, the explicit neighbor finsets reduce the adjacency action to finite sums.
private theorem hub_neighbors {m : ℕ} (b : Bool) :
    (graph m).neighborFinset (hub b) = insert (root m) (univ.map (leaves b)) := by
  ext i
  simp only [SimpleGraph.mem_neighborFinset]
  rcases i with a | ⟨c, _ | j⟩
  · simp [graph, adjacent, hub, root, eq_comm]
  · simp [graph, adjacent, hub, root]
  · simp [graph, adjacent, hub, root, eq_comm]

private theorem leaf_neighbors {m : ℕ} (b : Bool) (j : Fin m) :
    (graph m).neighborFinset (.inr (b, some j)) = {hub b} := by
  ext i
  simp only [SimpleGraph.mem_neighborFinset]
  rcases i with a | ⟨c, _ | l⟩ <;> simp [graph, adjacent, hub, eq_comm]

private theorem clique_neighbors {m : ℕ} (a : Clique m) :
    (graph m).neighborFinset (.inl a) =
      ((univ.erase a).map Function.Embedding.inl) ∪
        (if a = 0 then {hub false, hub true} else ∅) := by
  ext i
  simp only [SimpleGraph.mem_neighborFinset]
  rcases i with c | ⟨b, _ | j⟩
  · by_cases h : a = 0 <;> simp [graph, adjacent, hub, h, ne_comm]
  · cases b <;> by_cases h : a = 0 <;> simp [graph, adjacent, hub, h]
  · by_cases h : a = 0 <;> simp [graph, adjacent, hub, h]

private theorem hub_degree {m : ℕ} (b : Bool) :
    (graph m).degree (hub b) = m + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hub_neighbors, card_insert_of_notMem]
  · simp
  · simp [root]

private theorem leaf_degree {m : ℕ} (b : Bool) (j : Fin m) :
    (graph m).degree (.inr (b, some j)) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, leaf_neighbors, card_singleton]

private theorem clique_degree {m : ℕ} (a : Clique m) :
    20 * (m + 1) - 1 ≤ (graph m).degree (.inl a) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, clique_neighbors]
  have h : ((univ.erase a).map (Function.Embedding.inl :
      Clique m ↪ Vertex m)).card = 20 * (m + 1) - 1 := by
    simp [card_erase_of_mem]
  rw [← h]
  exact card_le_card subset_union_left

private def mode {m : ℕ} (t : ℝ) : Vertex m → ℝ
  | .inl _ => 0
  | .inr (false, none) => -t
  | .inr (true, none) => t
  | .inr (false, some _) => 1
  | .inr (true, some _) => -1

private theorem mode_equation {m : ℕ} {t : ℝ} (ht : t ^ 2 * (m + 1 : ℝ) = m)
    (v : Vertex m) :
    ∑ j ∈ (graph m).neighborFinset v, mode t j =
      -t * (graph m).degree v * mode t v := by
  rcases v with a | ⟨b, _ | j⟩
  · rw [clique_neighbors]
    have hdis : Disjoint ((univ.erase a).map (Function.Embedding.inl :
        Clique m ↪ Vertex m)) (if a = 0 then {hub false, hub true} else ∅) := by
      by_cases h : a = 0 <;> simp [h, disjoint_left, hub]
    rw [sum_union hdis, sum_map]
    simp only [Function.Embedding.inl_apply, mode, sum_const_zero, zero_add, mul_zero]
    by_cases h : a = 0
    · rw [if_pos h, sum_insert]
      · simp [hub]
      · simp [hub]
    · simp [h]
  · change ∑ j ∈ (graph m).neighborFinset (hub b), mode t j =
      -t * (graph m).degree (hub b) * mode t (hub b)
    rw [hub_neighbors, hub_degree, sum_insert, sum_map]
    · cases b <;> simp [root, hub, mode] <;> nlinarith only [ht]
    · simp [root]
  · rw [leaf_neighbors, leaf_degree]
    cases b <;> simp [hub, mode]

private theorem weighted_spectrum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ i, 0 < G.degree i) (f : Fin n → ℝ) (hf : f ≠ 0) (t : ℝ)
    (heq : ∀ i, ∑ j ∈ G.neighborFinset i, f j = -t * G.degree i * f i) :
    1 + t ∈ spectrum ℝ (normLap G) := by
  let d : Fin n → ℝ := fun i => Real.sqrt (G.degree i)
  let x : Fin n → ℝ := fun i => d i * f i
  have hdpos (i) : 0 < d i := Real.sqrt_pos.2 (by exact_mod_cast hd i)
  have hd2 (i) : d i ^ 2 = G.degree i := Real.sq_sqrt (by positivity)
  have hx : x ≠ 0 := by
    intro h
    apply hf
    funext i
    exact (mul_eq_zero.mp (congrFun h i)).resolve_left (hdpos i).ne'
  have hdiag : diagonal (fun i => (d i)⁻¹) *ᵥ x = f := by
    funext i
    rw [mulVec_diagonal]
    exact inv_mul_cancel_left₀ (hdpos i).ne' (f i)
  -- The conversion from a nonzero matrix eigenvector to spectrum membership is as in mo-363983.
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  apply Module.End.hasEigenvalue_of_hasEigenvector
      (show Module.End.HasEigenvector (normLap G).toLin' (1 + t) x from
        ⟨Module.End.mem_eigenspace_iff.mpr ?_, hx⟩)
  change normLap G *ᵥ x = (1 + t) • x
  unfold normLap
  change (1 - diagonal (fun i => (d i)⁻¹) * G.adjMatrix ℝ *
    diagonal (fun i => (d i)⁻¹)) *ᵥ x = (1 + t) • x
  rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, hdiag, ← mulVec_mulVec]
  funext i
  simp only [Pi.sub_apply, mulVec_diagonal, SimpleGraph.adjMatrix_mulVec_apply,
    Pi.smul_apply, smul_eq_mul, heq, x, ← hd2]
  field_simp [(hdpos i).ne']
  ring

private theorem model_volume {m : ℕ} :
    20 * (m + 1) * (20 * (m + 1) - 1) ≤ ∑ v, (graph m).degree v := by
  rw [Fintype.sum_sum_type]
  calc
    _ = ∑ _ : Clique m, (20 * (m + 1) - 1) := by simp [Nat.mul_comm]
    _ ≤ ∑ a : Clique m, (graph m).degree (.inl a) :=
      sum_le_sum fun a _ => clique_degree a
    _ ≤ _ := Nat.le_add_right _ _

private theorem boundary_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : 4 * (boundary G S : ℝ) ≤ (n : ℝ) ^ 2 := by
  have hc : boundary G S ≤ S.card * Sᶜ.card := by
    unfold boundary
    exact (card_filter_le _ _).trans_eq (card_product _ _)
  have hc' : (boundary G S : ℝ) ≤ (S.card : ℝ) * (Sᶜ.card : ℝ) := by exact_mod_cast hc
  -- The cardinality decomposition into a set and its complement is as in mo-309804.
  have hcard : S.card + Sᶜ.card = n := by simp
  have hcard' : (S.card : ℝ) + (Sᶜ.card : ℝ) = n := by exact_mod_cast hcard
  rw [← hcard']
  nlinarith only [hc', sq_nonneg ((S.card : ℝ) - (Sᶜ.card : ℝ))]

private theorem choose_parameter (δ : ℝ) (hδ : 0 < δ) :
    ∃ (m : ℕ) (t : ℝ), 0 < m ∧ t ^ 2 * (m + 1 : ℝ) = m ∧ 2 - δ ≤ 1 + t := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (1 / δ) 0)
  have hmpos : 0 < m := by
    exact_mod_cast lt_of_le_of_lt (le_max_right (1 / δ) 0) hm
  let t := Real.sqrt ((m : ℝ) / (m + 1))
  have hs : t ^ 2 * (m + 1 : ℝ) = m := by
    have hc : (m + 1 : ℝ) ≠ 0 := by positivity
    rw [Real.sq_sqrt (by positivity : 0 ≤ (m : ℝ) / (m + 1))]
    exact div_mul_cancel₀ _ hc
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht1 : t ≤ 1 := Real.sqrt_le_one.mpr <|
    (div_le_one (by positivity)).mpr (by linarith)
  have htgap : 1 - t ≤ 1 / (m + 1 : ℝ) := by
    apply (le_div_iff₀ (by positivity)).2
    have h := mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1))
      (show 0 ≤ (m + 1 : ℝ) by positivity)
    nlinarith only [h, hs]
  have hδgap : 1 / (m + 1 : ℝ) < δ := by
    have h := (div_lt_iff₀ hδ).1 (lt_of_le_of_lt (le_max_left (1 / δ) 0) hm)
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith only [h, hδ]
  exact ⟨m, t, hmpos, hs, by linarith⟩

end OMA.Mo176735

open Finset OMA.Mo176735 OMA.S_mo_176735

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_176735.main) := by
  classical
  intro h
  obtain ⟨δ, hδ, hpromise⟩ := h (1 / 4) (by norm_num)
  obtain ⟨m, t, hm, ht, hnear⟩ := choose_parameter δ hδ
  let n := Fintype.card (Vertex m)
  let e : Vertex m ≃ Fin n := Fintype.equivFin _
  let G := (graph m).comap e.symm
  have hconn : G.Connected := (SimpleGraph.Iso.comap e.symm (graph m)).connected_iff.mpr
    (graph_connected m)
  let : Nontrivial (Vertex m) := ⟨root m, hub false, by simp [root, hub]⟩
  let : Nontrivial (Fin n) := e.symm.nontrivial
  have hd (i : Fin n) : 0 < G.degree i := hconn.preconnected.degree_pos_of_nontrivial i
  have hneighbors (v : Vertex m) :
      G.neighborFinset (e v) = ((graph m).neighborFinset v).map e.toEmbedding := by
    ext i
    obtain ⟨w, rfl⟩ := e.surjective i
    simp [G]
  have hdegree (v : Vertex m) : G.degree (e v) = (graph m).degree v := by
    simp only [← SimpleGraph.card_neighborFinset_eq_degree, hneighbors, card_map]
  let f : Fin n → ℝ := fun i => mode t (e.symm i)
  have hf : f ≠ 0 := by
    intro hz
    have hz' := congrFun hz (e (.inr (false, some ⟨0, hm⟩)))
    norm_num [f, mode] at hz'
  have heq (i : Fin n) : ∑ k ∈ G.neighborFinset i, f k = -t * G.degree i * f i := by
    obtain ⟨v, rfl⟩ := e.surjective i
    rw [hneighbors, sum_map, hdegree]
    simpa [f] using mode_equation ht v
  obtain ⟨S, hcut⟩ :=
    hpromise n G hconn hd ⟨1 + t, weighted_spectrum G hd f hf t heq, hnear⟩
  have hvol : 20 * (m + 1) * (20 * (m + 1) - 1) ≤ vol G := by
    unfold vol
    rw [← e.sum_comp (fun i => G.degree i)]
    simp_rw [hdegree]
    exact model_volume
  let k : ℝ := 20 * (m + 1)
  have hk : 20 ≤ k := by dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hvol' : k * (k - 1) ≤ (vol G : ℝ) := by
    have hcast := (Nat.cast_le (α := ℝ)).2 hvol
    push_cast [Nat.cast_sub (show 1 ≤ 20 * (m + 1) by omega)] at hcast
    exact hcast
  have hn : n = 20 * (m + 1) + 2 * (m + 1) := by simp [n, Clique]
  have hn' : (n : ℝ) = (11 / 10) * k := by
    rw [hn]
    push_cast
    dsimp [k]
    ring
  have hvolpos : 0 < (vol G : ℝ) := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) hvol'
  have hcut' := (le_div_iff₀ hvolpos).1 hcut
  have hb := boundary_bound G S
  rw [hn'] at hb
  have hk' : 0 ≤ k * (k - 20) := mul_nonneg (by linarith) (sub_nonneg.mpr hk)
  nlinarith only [hcut', hvol', hb, hk', hk]
