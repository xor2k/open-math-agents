import OMAStatements.S_mo_131310

open OMA.S_mo_131310
open Filter Finset SimpleGraph
open scoped BigOperators Topology Classical

open TerminalCut TerminalModel Real
open scoped Sym2

noncomputable section

namespace CutProof

open BondTransfer

variable {α : Type*} [Fintype α]

private lemma weight_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (D : Finset α) :
    0 ≤ weight p D := by
  unfold weight
  exact prod_nonneg fun e _ => by split <;> linarith

private lemma prob_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (A : Finset α → Prop) :
    0 ≤ prob p A := by
  unfold prob
  exact sum_nonneg fun D _ => by split; exacts [weight_nonneg hp hp' D, le_rfl]

private lemma prob_mono {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {A B : Finset α → Prop} (h : ∀ D, A D → B D) :
    prob p A ≤ prob p B := by
  unfold prob
  refine sum_le_sum fun D _ => ?_
  by_cases hA : A D
  · simp [hA, h D hA]
  · by_cases hB : B D <;> simp [hA, hB, weight_nonneg hp hp']

private lemma prob_union {ι : Type*} (I : Finset ι) (A : ι → Finset α → Prop)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    prob p (fun D => ∃ i ∈ I, A i D) ≤ ∑ i ∈ I, prob p (A i) := by
  unfold prob
  rw [sum_comm]
  refine sum_le_sum fun D _ => ?_
  split
  · rename_i h
    obtain ⟨i, hi, hA⟩ := h
    simpa [hA] using (single_le_sum
      (f := fun j => if A j D then weight p D else 0)
      (fun j _ => by split; exacts [weight_nonneg hp hp' D, le_rfl]) hi)
  · exact sum_nonneg fun i _ => by split; exacts [weight_nonneg hp hp' D, le_rfl]

private lemma prob_or {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (A B : Finset α → Prop) :
    prob p (fun D => A D ∨ B D) ≤ prob p A + prob p B := by
  unfold prob
  rw [← sum_add_distrib]
  refine sum_le_sum fun D _ => ?_
  by_cases hA : A D <;> by_cases hB : B D <;> simp [hA, hB, weight_nonneg hp hp']

-- adapted from `sum_bernoulliWeight` in Erdos676.erdos_676.lean
private lemma sum_subsets_product [DecidableEq α] (f g : α → ℝ) :
    (∑ D : Finset α, ∏ e : α, if e ∈ D then f e else g e) = ∏ e, (f e + g e) := by
  rw [prod_add]
  simp only [powerset_univ]
  apply sum_congr rfl
  intro D _
  rw [prod_ite]
  simp only [filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff]

private lemma sum_weight (p : ℝ) : (∑ D : Finset α, weight p D) = 1 := by
  unfold weight
  rw [sum_subsets_product]
  simp

private lemma prob_compl (p : ℝ) (A : Finset α → Prop) :
    prob p A + prob p (fun D => ¬ A D) = 1 := by
  unfold prob
  rw [← sum_add_distrib, ← sum_weight (α := α) p]
  apply sum_congr rfl
  intro D _
  by_cases h : A D <;> simp [h]

private def countIn [DecidableEq α] (C D : Finset α) : ℝ := ((C ∩ D).card : ℝ)

/-- The exponential moment factors over the edges. -/
private lemma moment [DecidableEq α] (T C : Finset α) (hTC : Disjoint T C) (p u : ℝ) :
    (∑ D : Finset α, if T ⊆ D then weight p D * exp (u * countIn C D) else 0) =
    p ^ T.card * (p * exp u + (1 - p)) ^ C.card := by
  let f : α → ℝ := fun e => p * (if e ∈ C then exp u else 1)
  let g : α → ℝ := fun e => if e ∈ T then 0 else 1 - p
  calc
    _ = ∑ D : Finset α, ∏ e : α, if e ∈ D then f e else g e := by
      apply sum_congr rfl
      intro D _
      by_cases h : T ⊆ D
      · rw [if_pos h]
        unfold weight countIn
        have hExp : exp (u * ((C ∩ D).card : ℝ)) =
            ∏ e : α, if e ∈ C ∩ D then exp u else 1 := by
          rw [prod_ite_mem_eq, prod_const, ← exp_nat_mul, mul_comm]
        rw [hExp, ← prod_mul_distrib]
        apply prod_congr rfl
        intro e _
        by_cases he : e ∈ D
        · simp [f, he]
        · have hn : e ∉ T := fun ht => he (h ht)
          simp [g, hn, he]
      · rw [if_neg h]
        obtain ⟨e, he, hne⟩ : ∃ e ∈ T, e ∉ D := by
          simpa [Finset.subset_iff] using h
        symm
        exact prod_eq_zero (mem_univ e) (by simp [g, hne, he])
    _ = ∏ e, (f e + g e) := sum_subsets_product f g
    _ = _ := by
      rw [← prod_const (s := T), ← prod_const (s := C),
        ← prod_ite_mem_eq T, ← prod_ite_mem_eq C, ← prod_mul_distrib]
      apply prod_congr rfl
      intro e _
      by_cases ht : e ∈ T
      · have hc : e ∉ C := fun hc => (Finset.disjoint_left.mp hTC ht hc)
        simp [f, g, ht, hc]
      · by_cases hc : e ∈ C <;> simp [f, g, ht, hc]

private lemma tail [DecidableEq α] {p u b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (T C : Finset α) (hTC : Disjoint T C) :
    prob p (fun D => T ⊆ D ∧ b ≤ u * countIn C D) ≤
      p ^ T.card * exp ((C.card : ℝ) * p * (exp u - 1) - b) := by
  calc
    _ ≤ exp (-b) * (∑ D : Finset α,
        if T ⊆ D then weight p D * exp (u * countIn C D) else 0) := by
      unfold prob
      rw [mul_sum]
      refine sum_le_sum fun D _ => ?_
      by_cases hT : T ⊆ D
      · rw [if_pos hT]
        by_cases hb : b ≤ u * countIn C D
        · rw [if_pos ⟨hT, hb⟩]
          calc
            weight p D = exp 0 * weight p D := by simp
            _ ≤ exp (-b + u * countIn C D) * weight p D :=
              mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (weight_nonneg hp hp' D)
            _ = _ := by rw [exp_add]; ring
        · rw [if_neg (fun h => hb h.2)]
          exact mul_nonneg (exp_pos _).le (mul_nonneg (weight_nonneg hp hp' D) (exp_pos _).le)
      · rw [if_neg hT, if_neg (fun h => hT h.1), mul_zero]
    _ ≤ _ := by
      rw [moment T C hTC, Real.exp_sub]
      have hnn : 0 ≤ p * exp u + (1 - p) :=
        add_nonneg (mul_nonneg hp (exp_pos _).le) (sub_nonneg.mpr hp')
      have hbase : p * exp u + (1 - p) ≤ exp (p * (exp u - 1)) := by
        convert Real.add_one_le_exp (p * (exp u - 1)) using 1; ring
      have hpow := pow_le_pow_left₀ hnn hbase C.card
      rw [← exp_nat_mul] at hpow
      have hm := mul_le_mul_of_nonneg_left hpow
        (show 0 ≤ exp (-b) * p ^ T.card by positivity)
      simpa only [mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv, exp_neg] using hm

private def boundary {n : ℕ} (S : Finset (V n)) : Finset (E n) :=
  (S ×ˢ Sᶜ).image fun z => s(z.1, z.2)

private lemma mem_boundary {n : ℕ} {S : Finset (V n)} {x y : V n} :
    s(x,y) ∈ boundary S ↔ (x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S) := by
  simp only [boundary, mem_image, Prod.exists, mem_product, mem_compl, Sym2.eq_iff]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, h | h⟩
    · exact Or.inl ⟨h.1 ▸ ha, h.2 ▸ hb⟩
    · exact Or.inr ⟨h.1 ▸ ha, h.2 ▸ hb⟩
  · rintro (h | h)
    · exact ⟨x, y, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨y, x, h, Or.inr ⟨rfl, rfl⟩⟩

private lemma card_boundary {n : ℕ} (S : Finset (V n)) :
    (boundary S).card = S.card * (n - S.card) := by
  unfold boundary
  rw [card_image_of_injOn, card_product, card_compl, Fintype.card_fin]
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
  have hab' := mem_product.mp (show (a,b) ∈ S ×ˢ Sᶜ from hab)
  have hcd' := mem_product.mp (show (c,d) ∈ S ×ˢ Sᶜ from hcd)
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (mem_compl.mp hcd'.2 hab'.1).elim

private lemma count_singleton {n : ℕ} (D : Finset (E n)) (v : V n) :
    (boundary {v} ∩ D).card = (graph D).degree v := by
  rw [← card_incidenceFinset_eq_degree]
  congr 1
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [mem_incidenceFinset, mk'_mem_incidenceSet_iff, graph, fromEdgeSet_adj]
    simp only [mem_inter, mem_boundary, mem_singleton, Finset.mem_coe]
    aesop

private lemma terminal_cut {n : ℕ} (G : SimpleGraph (V n)) {s t : V n} (hst : s ≠ t) :
    ∃ F : Finset (E n), F ⊆ G.edgeFinset ∧ F.card = min (G.degree s) (G.degree t) ∧
      ¬ (G.deleteEdges (↑F)).Reachable s t := by
  have isolate (a b : V n) (hab : a ≠ b) :
      ¬ (G.deleteEdges (↑(G.incidenceFinset a))).Reachable a b := by
    rw [coe_incidenceFinset]
    apply not_reachable_of_neighborSet_left_eq_empty hab
    ext x
    simp
  by_cases h : G.degree s ≤ G.degree t
  · exact ⟨G.incidenceFinset s, G.incidenceFinset_subset s,
      by rw [card_incidenceFinset_eq_degree, min_eq_left h], isolate s t hst⟩
  · exact ⟨G.incidenceFinset t, G.incidenceFinset_subset t,
      by rw [card_incidenceFinset_eq_degree, min_eq_right (le_of_not_ge h)],
      fun hr => isolate t s hst.symm hr.symm⟩

private def component {n : ℕ} (H : SimpleGraph (V n)) (r : V n) : Finset (V n) :=
  univ.filter (H.Reachable r)

private lemma mem_component {n : ℕ} {H : SimpleGraph (V n)} {r v : V n} :
    v ∈ component H r ↔ H.Reachable r v := by simp [component]

private abbrev Parent {n : ℕ} (r : V n) (S : Finset (V n)) :=
  {v // v ∈ S.erase r} → {v // v ∈ S}

private def treeEdges {n : ℕ} {r : V n} {S : Finset (V n)}
    (f : Parent r S) : Finset (E n) :=
  univ.image fun v => s(v.1, (f v).1)

private lemma tree_disjoint {n : ℕ} {r : V n} {S : Finset (V n)} (f : Parent r S) :
    Disjoint (treeEdges f) (boundary S) := by
  rw [Finset.disjoint_left]
  intro e he hC
  obtain ⟨v, _, rfl⟩ := mem_image.mp he
  have hv := mem_of_mem_erase v.prop
  have hw := (f v).prop
  rcases mem_boundary.mp hC with h | h
  · exact h.2 hw
  · exact h.2 hv

private lemma parent_exists {n : ℕ} (D K : Finset (E n)) (r : V n) :
    let S := component ((graph D).deleteEdges (↑K)) r
    ∃ f : Parent r S, (treeEdges f).card = S.card - 1 ∧ treeEdges f ⊆ D := by
  let H := (graph D).deleteEdges (↑K)
  let S := component H r
  change ∃ f : Parent r S, _
  have predecessor (v : {v // v ∈ S.erase r}) :
      ∃ w : {w // w ∈ S}, H.Adj w.val v.val ∧ H.dist r w.val < H.dist r v.val := by
    have hv := mem_erase.mp v.prop
    have hr := mem_component.mp hv.2
    have hr' := hr.symm
    obtain ⟨w, hw⟩ := hr'.exists_walk_length_eq_dist
    have hnil : ¬ w.Nil := Walk.not_nil_of_ne hv.1
    have hwalk := H.dist_le w.tail
    have hlen := w.length_tail_add_one hnil
    have hq : w.snd ∈ S := mem_component.mpr w.tail.reachable.symm
    refine ⟨⟨w.snd, hq⟩, (w.adj_snd hnil).symm, ?_⟩
    rw [SimpleGraph.dist_comm (G := H) (u := r) (v := w.snd),
      SimpleGraph.dist_comm (G := H) (u := r) (v := v.val)]
    omega
  choose f hf using predecessor
  refine ⟨f, ?_, ?_⟩
  · unfold treeEdges
    rw [card_image_of_injOn, card_univ, Fintype.card_coe, card_erase_of_mem]
    · exact mem_component.mpr Reachable.rfl
    · intro v _ w _ h
      rcases Sym2.eq_iff.mp h with h | h
      · exact Subtype.ext h.1
      · have a := (hf v).2
        have b := (hf w).2
        rw [← h.2, ← h.1] at b
        omega
  · intro e he
    obtain ⟨v, _, rfl⟩ := mem_image.mp he
    exact (fromEdgeSet_adj _ |>.mp (deleteEdges_adj.mp (hf v).1.symm).1).1

private lemma boundary_subset_deleted {n : ℕ} (D K : Finset (E n)) (r : V n) :
    boundary (component ((graph D).deleteEdges (↑K)) r) ∩ D ⊆ K := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨hC, hD⟩ := mem_inter.mp he
    rcases mem_boundary.mp hC with h | h
    · by_contra hn
      have hxy : x ≠ y := fun heq => h.2 (heq ▸ h.1)
      have ha : ((graph D).deleteEdges (↑K)).Adj x y :=
        deleteEdges_adj.mpr ⟨(fromEdgeSet_adj _).mpr ⟨hD, hxy⟩, hn⟩
      exact h.2 (mem_component.mpr ((mem_component.mp h.1).trans ha.reachable))
    · by_contra hn
      have hyx : y ≠ x := fun heq => h.2 (heq ▸ h.1)
      have ha : ((graph D).deleteEdges (↑K)).Adj y x :=
        deleteEdges_adj.mpr ⟨(fromEdgeSet_adj _).mpr ⟨by simpa [Sym2.eq_swap] using hD, hyx⟩,
          by simpa [Sym2.eq_swap] using hn⟩
      exact h.2 (mem_component.mpr ((mem_component.mp h.1).trans ha.reachable))

private def badSet {n : ℕ} (r : V n) (S : Finset (V n)) (x : ℝ) (D : Finset (E n)) : Prop :=
  ∃ f : Parent r S, (treeEdges f).card = S.card - 1 ∧ treeEdges f ⊆ D ∧
    countIn (boundary S) D ≤ 9 / 8 * x

private lemma small_component {n : ℕ} (D : Finset (E n)) (s t : V n)
    (x : ℝ) (hdeg : (min ((graph D).degree s) ((graph D).degree t) : ℝ) ≤ 9 / 8 * x)
    (hbad : ¬ TerminalModel.exact (graph D) s t) :
    ∃ r ∈ ({s, t} : Finset (V n)), ∃ S : Finset (V n),
      r ∈ S ∧ 2 ≤ S.card ∧ 2 * S.card ≤ n ∧ badSet r S x D := by
  unfold TerminalModel.exact at hbad
  push Not at hbad
  obtain ⟨K, hK, hcard⟩ := hbad
  let H := (graph D).deleteEdges (↑K)
  have disj : Disjoint (component H s) (component H t) := by
    rw [Finset.disjoint_left]
    intro v hs ht
    exact hK ((mem_component.mp hs).trans (mem_component.mp ht).symm)
  have hsum : (component H s).card + (component H t).card ≤ n := by
    rw [← card_union_of_disjoint disj]
    simpa using card_le_univ (component H s ∪ component H t)
  have chooseRoot : ∃ r ∈ ({s,t} : Finset (V n)), 2 * (component H r).card ≤ n := by
    by_cases hs : 2 * (component H s).card ≤ n
    · exact ⟨s, by simp, hs⟩
    · exact ⟨t, by simp, by omega⟩
  obtain ⟨r, hr, hsmall⟩ := chooseRoot
  let S := component H r
  have hmem : r ∈ S := mem_component.mpr Reachable.rfl
  have hle : (boundary S ∩ D).card ≤ K.card :=
    card_le_card (boundary_subset_deleted D K r)
  have hlarge : 2 ≤ S.card := by
    by_contra! h
    have hs : S = {r} :=
      eq_of_subset_of_card_le (singleton_subset_iff.mpr hmem) (by simpa using h)
      |>.symm
    rw [hs, count_singleton] at hle
    have hh : min ((graph D).degree s) ((graph D).degree t) ≤ (graph D).degree r := by
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
    omega
  obtain ⟨f, hf, hf'⟩ := parent_exists D K r
  refine ⟨r, hr, S, hmem, hlarge, hsmall, f, hf, hf', ?_⟩
  unfold countIn
  exact (by exact_mod_cast hle : ((boundary S ∩ D).card : ℝ) ≤ K.card).trans
    ((by exact_mod_cast hcard.le : (K.card : ℝ) ≤ (min ((graph D).degree s) ((graph D).degree t) : ℕ)).trans (by exact_mod_cast hdeg))

private lemma exp_linear_quadratic {u : ℝ} (hu : |u| ≤ 1) :
    exp u - 1 ≤ u + u ^ 2 := by
  linarith [(le_abs_self (exp u - 1 - u)).trans (abs_exp_sub_one_sub_id_le hu)]

/-- A connected side of a small cut supplies a tree and has few crossing edges. -/
private lemma badSet_bound {n : ℕ} (hn : 8 ≤ n) (r : V n) (S : Finset (V n))
    (hr : r ∈ S) (hk : 2 ≤ S.card) (hkn : 2 * S.card ≤ n) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    prob p (badSet r S ((n : ℝ) * p)) ≤
      (S.card : ℝ) ^ (S.card - 1) * p ^ (S.card - 1) *
        exp (-(S.card : ℝ) * ((n : ℝ) * p) / 200) := by
  let x : ℝ := (n : ℝ) * p
  let k := S.card
  let μ : ℝ := ((boundary S).card : ℝ) * p
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hμ : μ = (k : ℝ) * ((n : ℝ) - (k : ℝ)) * p := by
    simp [μ, k, card_boundary, Nat.cast_sub (show S.card ≤ n by omega)]
  have hhalf : (n : ℝ) / 2 ≤ (n : ℝ) - (k : ℝ) := by
    have hn' : (2 : ℝ) * k ≤ n := by exact_mod_cast hkn
    linarith
  have hμhalf : (k : ℝ) * x / 2 ≤ μ := by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α := ℝ) k)) hp
    rw [hμ]
    dsimp [x]
    linarith
  have hμmin : 3 / 2 * x ≤ μ := by
    by_cases h : k = 2
    · have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
      have hh : 3 / 2 * (n : ℝ) ≤ 2 * ((n : ℝ) - 2) := by linarith
      have hh' := mul_le_mul_of_nonneg_right hh hp
      rw [hμ, h]
      norm_num
      dsimp [x]
      linarith
    · have hh : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
      have hh' := mul_le_mul_of_nonneg_right hh hx
      linarith
  have hnexp : exp (-1/5 : ℝ) - 1 ≤ -4/25 := by
    have := exp_linear_quadratic (u := -1/5) (by norm_num)
    linarith
  let A (f : Parent r S) (D : Finset (E n)) : Prop :=
    (treeEdges f).card = k - 1 ∧ treeEdges f ⊆ D ∧ countIn (boundary S) D ≤ 9 / 8 * x
  let b := (-1 / 5 : ℝ) * (9 / 8 * x)
  let B := p ^ (k - 1) * exp (-(k : ℝ) * x / 200)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hterm (f : Parent r S) : prob p (A f) ≤ B := by
    by_cases hf : (treeEdges f).card = k - 1
    · calc
        _ ≤ prob p (fun D => treeEdges f ⊆ D ∧ b ≤ (-1/5 : ℝ) * countIn (boundary S) D) :=
          prob_mono hp hp' (fun D h => ⟨h.2.1,
            mul_le_mul_of_nonpos_left h.2.2 (show (-1/5 : ℝ) ≤ 0 by norm_num)⟩)
        _ ≤ _ := tail hp hp' _ _ (tree_disjoint f)
        _ ≤ B := by
          rw [hf]
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp _)
          apply exp_le_exp.mpr
          have hmul := mul_le_mul_of_nonneg_left hnexp (show 0 ≤ μ by dsimp [μ]; positivity)
          change μ * (exp (-1 / 5) - 1) - b ≤ _
          dsimp [b]
          linarith
    · have hzero : prob p (A f) = 0 := by simp [prob, A, hf]
      rwa [hzero]
  calc
    _ ≤ ∑ f : Parent r S, prob p (A f) := by
      change prob p (fun D => ∃ f, A f D) ≤ _
      simpa only [mem_univ, true_and] using prob_union (univ : Finset (Parent r S)) A hp hp'
    _ ≤ ∑ _f : Parent r S, B := sum_le_sum fun f _ => hterm f
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_coe,
        Fintype.card_coe, Nat.cast_pow]
      rw [card_erase_of_mem hr]
      dsimp [B, k, x]
      rw [mul_assoc]

private lemma geom_small {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/2) (N : ℕ) :
    (∑ j ∈ range N, q ^ (j + 1)) ≤ 2 * q := by
  induction N with
  | zero => simp; linarith
  | succ N ih =>
    rw [sum_range_succ']
    simp only [zero_add, pow_one]
    have he : (∑ j ∈ range N, q ^ (j + 1 + 1)) =
        q * (∑ j ∈ range N, q ^ (j + 1)) := by
      simp only [mul_sum, pow_succ']
    rw [he]
    have h := mul_le_mul_of_nonneg_left ih hq
    nlinarith [mul_nonneg hq (sub_nonneg.mpr hq')]

private def rootBad {n : ℕ} (r : V n) (x : ℝ) (D : Finset (E n)) : Prop :=
  ∃ S : Finset (V n), r ∈ S ∧ 2 ≤ S.card ∧ 2 * S.card ≤ n ∧ badSet r S x D

private lemma root_bound {n : ℕ} (hn : 8 ≤ n) (r : V n) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 320000 ≤ (n : ℝ) * p)
    (hq : exp (-((n : ℝ) * p) / 800) ≤ 1/2) :
    prob p (rootBad r ((n : ℝ) * p)) ≤ 2 * exp (-((n : ℝ) * p) / 800) := by
  let x := (n : ℝ) * p
  let q := exp (-x / 800)
  let I (j : ℕ) := ((univ : Finset (V n)).erase r).powersetCard j
  let A (j : ℕ) (U : Finset (V n)) (D : Finset (E n)) : Prop :=
    2 ≤ j + 1 ∧ 2 * (j + 1) ≤ n ∧ badSet r (insert r U) x D
  let B (j : ℕ) (D : Finset (E n)) : Prop := ∃ U ∈ I j, A j U D
  have most (j : ℕ) : prob p (B j) ≤ q ^ (j + 1) := by
    by_cases hj : 2 ≤ j + 1 ∧ 2 * (j + 1) ≤ n
    · let K := ((j + 1 : ℕ) : ℝ) ^ j * p ^ j * exp (-((j + 1 : ℕ) : ℝ) * x / 200)
      calc
        _ ≤ ∑ U ∈ I j, prob p (A j U) := prob_union (I j) (A j) hp hp'
        _ ≤ ∑ _U ∈ I j, K := by
          refine sum_le_sum fun U hU => ?_
          have hz := mem_powersetCard.mp hU
          have hr : r ∉ U := fun hr => (notMem_erase r univ) (hz.1 hr)
          have hc : (insert r U).card = j + 1 := by rw [card_insert_of_notMem hr, hz.2]
          have hb := badSet_bound hn r (insert r U) (mem_insert_self _ _) (by rw [hc]; exact hj.1)
            (by rw [hc]; exact hj.2) hp hp'
          have he : A j U = badSet r (insert r U) x := by
            funext D
            exact propext ⟨fun h => h.2.2, fun h => ⟨hj.1, hj.2, h⟩⟩
          rw [he]
          simpa [K, x, hc] using hb
        _ ≤ (((n - 1).choose j : ℕ) : ℝ) * K := by
          simp [I, card_powersetCard]
        _ ≤ ((n : ℝ) ^ j / (j.factorial : ℝ)) * K := by
          apply mul_le_mul_of_nonneg_right _ (by dsimp [K]; positivity)
          exact (Nat.choose_le_pow_div j (n - 1)).trans
            (div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) (by exact_mod_cast Nat.sub_le n 1) _)
              (Nat.cast_nonneg (α := ℝ) _))
        _ = (((j + 1 : ℕ) : ℝ) ^ j / j.factorial) * x ^ j *
              exp (-((j + 1 : ℕ) : ℝ) * x / 200) := by
          dsimp [K, x]
          rw [mul_pow]
          ring
        _ ≤ exp ((j + 1 : ℕ) : ℝ) * x ^ j * exp (-((j + 1 : ℕ) : ℝ) * x / 200) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp _ (by positivity) j)
              (by dsimp [x]; positivity)) (exp_pos _).le
        _ ≤ q ^ (j + 1) := by
          have he : x ≤ exp (x / 400) := by
            have hquad := quadratic_le_exp_of_nonneg (x := x / 400) (by dsimp [x]; positivity)
            have hm := mul_nonneg (show 0 ≤ x by dsimp [x]; positivity)
              (show 0 ≤ x - 320000 by linarith)
            linarith
          have hpow := pow_le_pow_left₀ (show 0 ≤ x by dsimp [x]; positivity) he j
          rw [← exp_nat_mul] at hpow
          calc
            _ ≤ exp ((j + 1 : ℕ) : ℝ) * exp ((j : ℝ) * (x / 400)) *
                exp (-((j + 1 : ℕ) : ℝ) * x / 200) := by gcongr
            _ ≤ _ := by
              dsimp [q]
              rw [← exp_add, ← exp_add, ← exp_nat_mul, exp_le_exp]
              push_cast
              have h1 : 0 ≤ (j : ℝ) := by positivity
              have h2 : 800 ≤ x := by linarith
              nlinarith [mul_nonneg h1 (show 0 ≤ x - 800 by linarith)]
    · have hzero : prob p (B j) = 0 := by
        have hh (U : Finset (V n)) (D : Finset (E n)) : ¬ A j U D :=
          fun h => hj ⟨h.1, h.2.1⟩
        simp [prob, B, hh]
      rw [hzero]
      dsimp [q]
      positivity
  calc
    _ ≤ prob p (fun D => ∃ j ∈ range n, B j D) := by
      apply prob_mono hp hp'
      rintro D ⟨S, hr, hS, hnS, hbad⟩
      have hcard := card_erase_of_mem hr
      refine ⟨(S.erase r).card, mem_range.mpr (by omega), S.erase r, ?_, ?_⟩
      · exact mem_powersetCard.mpr ⟨erase_subset_erase _ (subset_univ _), rfl⟩
      · have hrec := insert_erase hr
        have hcount : (S.erase r).card + 1 = S.card := by omega
        change 2 ≤ (S.erase r).card + 1 ∧ 2 * ((S.erase r).card + 1) ≤ n ∧
          badSet r (insert r (S.erase r)) x D
        rw [hcount, hrec]
        exact ⟨hS, hnS, hbad⟩
    _ ≤ ∑ j ∈ range n, prob p (B j) := prob_union (range n) B hp hp'
    _ ≤ ∑ j ∈ range n, q ^ (j + 1) := sum_le_sum fun j _ => most j
    _ ≤ _ := geom_small (exp_pos _).le hq n

private def degreeBad {n : ℕ} (v : V n) (x δ : ℝ) (D : Finset (E n)) : Prop :=
  δ * x ≤ |((graph D).degree v : ℝ) - x|

private lemma degree_bound {n : ℕ} (hn : 1 ≤ n) (v : V n)
    {p δ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hnδ : (2 : ℝ) ≤ δ * (n : ℝ)) :
    prob p (degreeBad v ((n : ℝ) * p) δ) ≤
      2 * exp (-(δ ^ 2 * ((n : ℝ) * p)) / 16) := by
  let x := (n : ℝ) * p
  let C := boundary {v}
  let μ := (C.card : ℝ) * p
  have hμ : μ = x - p := by
    simp [μ, C, card_boundary, Nat.cast_sub hn, x]
    ring
  have hμ0 : 0 ≤ μ := by dsimp [μ]; positivity
  have hμx : μ ≤ x := by linarith
  have hx : 0 ≤ x := hμ0.trans hμx
  have hpδ : p ≤ δ * x / 2 := by
    have hh := mul_le_mul_of_nonneg_right hnδ hp
    dsimp [x]
    linarith
  have hsq := mul_le_mul_of_nonneg_right hμx (sq_nonneg (δ / 4))
  let H (D : Finset (E n)) : Prop := x + δ * x ≤ countIn C D
  let L (D : Finset (E n)) : Prop := countIn C D ≤ x - δ * x
  have hb : prob p (degreeBad v x δ) ≤ prob p (fun D => H D ∨ L D) := by
    apply prob_mono hp hp'
    intro D hd
    change δ * x ≤ |((graph D).degree v : ℝ) - x| at hd
    change x + δ * x ≤ ((C ∩ D).card : ℝ) ∨ ((C ∩ D).card : ℝ) ≤ x - δ * x
    rw [count_singleton]
    by_contra! hh
    exact (not_lt_of_ge hd) (abs_lt.mpr ⟨by linarith [hh.2], by linarith [hh.1]⟩)
  have hH : prob p H ≤ exp (-(δ ^ 2 * x) / 16) := by
    let u := δ / 4
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have huu : |u| ≤ 1 := by rw [abs_of_nonneg hu]; dsimp [u]; linarith
    calc
      _ ≤ prob p (fun D => (∅ : Finset (E n)) ⊆ D ∧ u * (x + δ * x) ≤ u * countIn C D) :=
        prob_mono hp hp' (fun D h => ⟨empty_subset _, mul_le_mul_of_nonneg_left h hu⟩)
      _ ≤ _ := tail hp hp' ∅ C (by simp)
      _ ≤ _ := by
        simp only [card_empty, pow_zero, one_mul]
        apply exp_le_exp.mpr
        change μ * (exp u - 1) - u * (x + δ * x) ≤ _
        have h1 := mul_le_mul_of_nonneg_left (exp_linear_quadratic huu) hμ0
        have h2 := mul_le_mul_of_nonneg_right hμx hu
        have h3 := mul_nonneg (sq_nonneg δ) hx
        dsimp [u] at *
        nlinarith only [h1, h2, h3, hsq]
  have hL : prob p L ≤ exp (-(δ ^ 2 * x) / 16) := by
    let u := -(δ / 4)
    have hu : u ≤ 0 := by dsimp [u]; linarith
    have huu : |u| ≤ 1 := by rw [abs_of_nonpos hu]; dsimp [u]; linarith
    calc
      _ ≤ prob p (fun D => (∅ : Finset (E n)) ⊆ D ∧ u * (x - δ * x) ≤ u * countIn C D) :=
        prob_mono hp hp' (fun D h => ⟨empty_subset _, mul_le_mul_of_nonpos_left h hu⟩)
      _ ≤ _ := tail hp hp' ∅ C (by simp)
      _ ≤ _ := by
        simp only [card_empty, pow_zero, one_mul]
        apply exp_le_exp.mpr
        change μ * (exp u - 1) - u * (x - δ * x) ≤ _
        have h1 := mul_le_mul_of_nonneg_left (exp_linear_quadratic huu) hμ0
        have h2 := mul_le_mul_of_nonpos_right (show x - δ * x / 2 ≤ μ by linarith) hu
        dsimp [u] at *
        nlinarith only [h1, h2, hsq]
  calc
    _ ≤ prob p (fun D => H D ∨ L D) := hb
    _ ≤ prob p H + prob p L := prob_or hp hp' H L
    _ ≤ _ := by linarith

private lemma failure_bound {n : ℕ} (hn : 8 ≤ n) {s t : V n} (hst : s ≠ t)
    {p ε δ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hδ : 0 < δ) (hδε : δ ≤ ε)
    (hδ' : δ ≤ 1/8) (hnδ : (2 : ℝ) ≤ δ * (n : ℝ))
    (hx : 320000 ≤ (n : ℝ) * p) (hq : exp (-((n : ℝ) * p) / 800) ≤ 1/2) :
    prob p (fun D => ¬ CutFinite.success s t ε ((n : ℝ) * p) D) ≤
      4 * exp (-(δ ^ 2 * ((n : ℝ) * p)) / 16) + 4 * exp (-((n : ℝ) * p) / 800) := by
  let x := (n : ℝ) * p
  let A (D : Finset (E n)) := degreeBad s x δ D ∨ degreeBad t x δ D
  let B (D : Finset (E n)) := rootBad s x D ∨ rootBad t x D
  have hb : prob p (fun D => ¬ CutFinite.success s t ε x D) ≤ prob p (fun D => A D ∨ B D) := by
    apply prob_mono hp hp'
    intro D hf
    by_contra! h
    have hs : |((graph D).degree s : ℝ) - x| < δ*x := lt_of_not_ge (not_or.mp h.1).1
    have ht : |((graph D).degree t : ℝ) - x| < δ*x := lt_of_not_ge (not_or.mp h.1).2
    have hmin : |((min ((graph D).degree s) ((graph D).degree t) : ℕ) : ℝ) - x| < δ*x := by
      rcases le_total ((graph D).degree s) ((graph D).degree t) with hst' | hts'
      · simpa only [min_eq_left hst'] using hs
      · simpa only [min_eq_right hts'] using ht
    have hx0 : 0 ≤ x := by linarith
    have hle : (min ((graph D).degree s) ((graph D).degree t) : ℝ) ≤ 9 / 8 * x := by
      have hhi := (abs_lt.mp hmin).2
      have hδx := mul_le_mul_of_nonneg_right hδ' hx0
      have hcast : (↑(min ((graph D).degree s) ((graph D).degree t)) : ℝ) ≤ 9 / 8 * x := by
        linarith only [hhi, hδx]
      exact_mod_cast hcast
    have hex : TerminalModel.exact (graph D) s t := by
      by_contra hbad
      obtain ⟨r, hr, he⟩ := small_component D s t x hle hbad
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact (not_or.mp h.2).1 he
      · exact (not_or.mp h.2).2 he
    exact hf ⟨hex, terminal_cut _ hst, hmin.trans_le (mul_le_mul_of_nonneg_right hδε hx0)⟩
  have hs := degree_bound (show 1 ≤ n by omega) s hp hp' hδ (by linarith) hnδ
  have ht := degree_bound (show 1 ≤ n by omega) t hp hp' hδ (by linarith) hnδ
  have hrs := root_bound hn s hp hp' hx hq
  have hrt := root_bound hn t hp hp' hx hq
  calc
    _ ≤ prob p (fun D => A D ∨ B D) := hb
    _ ≤ prob p A + prob p B := prob_or hp hp' A B
    _ ≤ _ := by
      have hA := prob_or hp hp' (degreeBad s x δ) (degreeBad t x δ)
      have hB := prob_or hp hp' (rootBad s x) (rootBad t x)
      change prob p A ≤ _ at hA
      change prob p B ≤ _ at hB
      linarith

private lemma exp_decay {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun m => exp (-(a * f m))) atTop (𝓝 0) := by
  simpa only [Function.comp_def, neg_mul] using
    tendsto_exp_atBot.comp (hf.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))

private lemma general_limit (p : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1)
    (hl : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop atTop)
    (ε : ℝ) (hε : 0 < ε) : Tendsto (cutProbability p ε) atTop (𝓝 1) := by
  let δ := min ε (1 / 8 : ℝ)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ' : δ ≤ 1 / 8 := min_le_right _ _
  let x (m : ℕ) := ((m + 2 : ℕ) : ℝ) * p (m + 2)
  let P (m : ℕ) : ℝ :=
    prob (p (m + 2)) (fun D => ¬ CutFinite.success (0 : Fin (m + 2)) 1 ε (x m) D)
  have hshift := tendsto_add_atTop_nat 2
  have hx : Tendsto x atTop atTop := hl.comp hshift
  have hnδ : ∀ᶠ m in atTop, (2 : ℝ) ≤ δ * ((m + 2 : ℕ) : ℝ) :=
    ((tendsto_natCast_atTop_atTop.comp hshift).const_mul_atTop hδ).eventually_ge_atTop 2
  have hq : Tendsto (fun m => exp (-x m / 800)) atTop (𝓝 0) := by
    convert exp_decay hx (a := 1 / 800) (by norm_num) using 1
    ext m
    congr 1
    ring
  have hv : Tendsto (fun m => exp (-(δ ^ 2 * x m) / 16)) atTop (𝓝 0) := by
    convert exp_decay hx (a := δ ^ 2 / 16) (by positivity) using 1
    ext m
    congr 1
    ring
  have hsum : Tendsto (fun m => 4 * exp (-(δ ^ 2 * x m) / 16) + 4 * exp (-x m / 800))
      atTop (𝓝 0) := by
    simpa using (hv.const_mul 4).add (hq.const_mul 4)
  have hP : Tendsto P atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    · filter_upwards [hshift.eventually hp] with m hm
      exact prob_nonneg hm.1 hm.2 _
    · filter_upwards [hshift.eventually hp, hshift.eventually_ge_atTop 8, hnδ,
        hx.eventually_ge_atTop 320000, hq.eventually_le_const (by norm_num : (0 : ℝ) < 1/2)]
        with m hm hn hmδ hmx hmq
      have h01 : (0 : Fin (m + 2)) ≠ 1 := by
        intro he
        have h := congrArg Fin.val he
        simp at h
      exact failure_bound hn h01 hm.1 hm.2 hδ hδε hδ' hmδ hmx hmq
  have heq (m : ℕ) : cutProbability p ε m = 1 - P m := by
    unfold cutProbability P x
    linarith [prob_compl (p (m+2))
      (CutFinite.success (0 : Fin (m+2)) 1 ε (((m+2 : ℕ) : ℝ) * p (m+2)))]
  simpa only [sub_zero] using (hP.const_sub 1).congr (fun m => (heq m).symm)

private lemma log_limit (r : ℕ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (cutProbability (CutLimit.log_prob r) ε) atTop (𝓝 1) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp0 : Tendsto (CutLimit.log_prob r) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => log (n : ℝ) ^ r / (n : ℝ)) atTop (𝓝 0)
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 r one_ne_zero).comp hcast
  have hp : ∀ᶠ n in atTop, 0 ≤ CutLimit.log_prob r n ∧ CutLimit.log_prob r n ≤ 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      hp0.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with n hn hp
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨?_, hp⟩
    unfold CutLimit.log_prob
    exact div_nonneg (pow_nonneg (log_nonneg hn') _) (Nat.cast_nonneg _)
  have hpow : Tendsto (fun n : ℕ => (log (n : ℝ)) ^ r) atTop atTop :=
    (tendsto_pow_atTop hr.ne').comp (tendsto_log_atTop.comp hcast)
  have hx : Tendsto (fun n : ℕ => (n : ℝ) * CutLimit.log_prob r n) atTop atTop := by
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    simp [CutLimit.log_prob, mul_div_cancel₀, hn0]
  exact general_limit _ hp hx ε hε

end CutProof

theorem OMA.solution : type_of% @OMA.S_mo_131310.main :=
  ⟨CutProof.general_limit, CutProof.log_limit⟩
