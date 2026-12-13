import OMAStatements.S_mo_378950

namespace Helpers

open Classical Filter Topology OMA.S_mo_378950

def edgeFinsetTop (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeFinset

def graphEquiv (n : ℕ) : SimpleGraph (Fin n) ≃ (↥(edgeFinsetTop n) → Bool) where
  toFun G e := decide (e.1 ∈ G.edgeFinset)
  invFun f := SimpleGraph.fromEdgeSet {e | ∃ h : e ∈ edgeFinsetTop n, f ⟨e, h⟩ = true}
  left_inv G := by
    ext u v
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_setOf_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hmem, hadj⟩, hne⟩
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hadj
      exact hadj
    · intro hadj
      refine ⟨⟨?_, ?_⟩, G.ne_of_adj hadj⟩
      · simp [edgeFinsetTop, SimpleGraph.mem_edgeFinset, G.ne_of_adj hadj]
      · simpa [SimpleGraph.mem_edgeFinset] using hadj
  right_inv f := by
    ext ⟨e, he⟩
    simp only [decide_eq_true_eq, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    induction e with | _ u v =>
    have huv : u ≠ v := by
      simpa [edgeFinsetTop, SimpleGraph.mem_edgeFinset] using he
    simp [SimpleGraph.fromEdgeSet_adj, huv, he]

lemma card_simpleGraph (n : ℕ) :
    Fintype.card (SimpleGraph (Fin n)) = 2 ^ (edgeFinsetTop n).card := by
  rw [Fintype.card_congr (graphEquiv n), Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

lemma card_no_edge {n : ℕ} (F : Finset (Sym2 (Fin n))) (hF : F ⊆ edgeFinsetTop n) :
    Fintype.card {G : SimpleGraph (Fin n) // ∀ e ∈ F, e ∉ G.edgeFinset} =
      2 ^ ((edgeFinsetTop n).card - F.card) := by
  have h1 : {G : SimpleGraph (Fin n) // ∀ e ∈ F, e ∉ G.edgeFinset} ≃
      (↥(edgeFinsetTop n \ F) → Bool) :=
    { toFun G e := graphEquiv n G.1 ⟨e.1, Finset.sdiff_subset e.2⟩
      invFun g :=
        let f : ↥(edgeFinsetTop n) → Bool := fun e =>
          if h : e.1 ∈ F then false else g ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩
        ⟨(graphEquiv n).symm f, by
          intro e he hmem
          have he' : e ∈ edgeFinsetTop n := hF he
          have hd : (graphEquiv n ((graphEquiv n).symm f)) ⟨e, he'⟩ = true := by
            simpa [graphEquiv] using hmem
          rw [(graphEquiv n).apply_symm_apply] at hd
          simp [f, he] at hd⟩
      left_inv G := by
        ext1
        apply (graphEquiv n).injective
        ext ⟨e, he⟩
        simp only [Equiv.apply_symm_apply]
        split_ifs with h
        · simp only [graphEquiv, decide_eq_false_iff_not]
          exact G.2 e h
        · rfl
      right_inv g := by
        ext ⟨e, he⟩
        have he' := Finset.mem_sdiff.mp he
        simp [he'.2] }
  rw [Fintype.card_congr h1, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    Finset.card_sdiff_of_subset hF]

lemma card_all_have_edge {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → Finset (Sym2 (Fin n))) (hF : ∀ r, F r ⊆ edgeFinsetTop n)
    (hdisj : Pairwise (Disjoint on F)) :
    Fintype.card {G : SimpleGraph (Fin n) // ∀ r, ∃ e ∈ F r, e ∈ G.edgeFinset} =
      2 ^ ((edgeFinsetTop n).card - ∑ r, (F r).card) * ∏ r, (2 ^ (F r).card - 1) := by
  let U : Finset (Sym2 (Fin n)) := Finset.univ.biUnion F
  have hU : U ⊆ edgeFinsetTop n := Finset.biUnion_subset.mpr fun r _ => hF r
  have hUcard : U.card = ∑ r, (F r).card :=
    Finset.card_biUnion (fun r _ s _ hrs => hdisj hrs)
  let equiv : {G : SimpleGraph (Fin n) // ∀ r, ∃ e ∈ F r, e ∈ G.edgeFinset} ≃
      (↥(edgeFinsetTop n \ U) → Bool) × (∀ r : ι, {g : ↥(F r) → Bool // g ≠ fun _ => false}) :=
    { toFun G :=
        (fun e => graphEquiv n G.1 ⟨e.1, Finset.sdiff_subset e.2⟩,
         fun r => ⟨fun e => graphEquiv n G.1 ⟨e.1, hF r e.2⟩, by
           obtain ⟨e, heF, heG⟩ := G.2 r
           intro hzero
           have := congr_fun hzero ⟨e, heF⟩
           simp [graphEquiv, heG] at this⟩)
      invFun p :=
        ⟨(graphEquiv n).symm (fun e =>
          if h : e.1 ∈ U then
            let hr := Finset.mem_biUnion.mp h
            (p.2 hr.choose).1 ⟨e.1, hr.choose_spec.2⟩
          else
            p.1 ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩), by
          intro r
          have hne := (p.2 r).2
          have hex : ∃ e : ↥(F r), (p.2 r).1 e ≠ false := by
            by_contra hall
            push_neg at hall
            exact hne (funext hall)
          obtain ⟨⟨e, heF⟩, hetrue⟩ := hex
          have hetrue' : (p.2 r).1 ⟨e, heF⟩ = true := by
            cases hval : (p.2 r).1 ⟨e, heF⟩ <;> simp_all
          refine ⟨e, heF, ?_⟩
          have heU : e ∈ U := Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, heF⟩
          have hrr : (Finset.mem_biUnion.mp heU).choose = r := by
            by_contra hne'
            exact Finset.disjoint_left.mp (hdisj hne')
              (Finset.mem_biUnion.mp heU).choose_spec.2 heF
          have hmem : (graphEquiv n ((graphEquiv n).symm _)) ⟨e, hF r heF⟩ = true := by
            rw [Equiv.apply_symm_apply]
            simp only [heU, ↓reduceDIte]
            cases hrr
            exact hetrue'
          simpa [graphEquiv] using hmem⟩
      left_inv G := by
        ext1
        apply (graphEquiv n).injective
        ext ⟨e, he⟩
        simp only [Equiv.apply_symm_apply]
        split_ifs <;> rfl
      right_inv p := by
        ext
        · simp [Finset.mem_sdiff]
        · next r e =>
          have heU : e.1 ∈ U := Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, e.2⟩
          have hrr : (Finset.mem_biUnion.mp heU).choose = r := by
            by_contra hne'
            exact Finset.disjoint_left.mp (hdisj hne')
              (Finset.mem_biUnion.mp heU).choose_spec.2 e.2
          simp only [Equiv.apply_symm_apply, heU, ↓reduceDIte]
          cases hrr
          rfl }
  rw [Fintype.card_congr equiv, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, Finset.card_sdiff_of_subset hU, hUcard, Fintype.card_pi]
  congr 1
  apply Finset.prod_congr rfl
  intro r _
  have hsub : Fintype.card {g : ↥(F r) → Bool // g ≠ fun _ => false} + 1 =
      Fintype.card (↥(F r) → Bool) := by
    rw [Fintype.card_ne (fun _ : ↥(F r) => false)]
    have hpos : 0 < Fintype.card (↥(F r) → Bool) := Fintype.card_pos
    omega
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hsub
  omega

lemma hasCompleteMinor_zero {n : ℕ} (G : SimpleGraph (Fin n)) : HasCompleteMinor G 0 :=
  ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

lemma hasCompleteMinor_le {n : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ}
    (h : HasCompleteMinor G k) : k ≤ n := by
  obtain ⟨bags, hconn, hdisj⟩ := h
  have hne : ∀ i : Fin k, (bags i).Nonempty := fun i => (hconn i).nonempty
  let f : Fin k → Fin n := fun i => (hne i).choose
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne_ij
    have hd := (hdisj i j hne_ij).1
    exact Finset.disjoint_left.mp hd (hne i).choose_spec (hij ▸ (hne j).choose_spec)
  simpa using Fintype.card_le_of_injective f hinj

lemma hadwiger_le {n : ℕ} (G : SimpleGraph (Fin n)) : hadwiger G ≤ n := by
  apply csSup_le
  · exact ⟨0, hasCompleteMinor_zero G⟩
  · intro k hk
    exact hasCompleteMinor_le hk

lemma hasCompleteMinor_of_le_hadwiger {n : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ}
    (hk : k ≤ hadwiger G) : HasCompleteMinor G k := by
  have hbdd : BddAbove {m | HasCompleteMinor G m} := ⟨n, fun _ hm => hasCompleteMinor_le hm⟩
  have hmem : HasCompleteMinor G (hadwiger G) :=
    Nat.sSup_mem ⟨0, hasCompleteMinor_zero G⟩ hbdd
  obtain ⟨bags, hconn, hdisj⟩ := hmem
  exact ⟨fun i => bags (Fin.castLE hk i), fun i => hconn _, fun i j hij =>
    hdisj _ _ (fun h => hij (Fin.castLE_injective hk h))⟩

lemma card_pair_lt (k : ℕ) :
    2 * Fintype.card {p : Fin k × Fin k // p.1 < p.2} = k * (k - 1) := by
  have hswap : Fintype.card {p : Fin k × Fin k // p.1 < p.2} =
      Fintype.card {p : Fin k × Fin k // p.2 < p.1} := by
    refine Fintype.card_congr ⟨fun p => ⟨(p.1.2, p.1.1), p.2⟩,
      fun p => ⟨(p.1.2, p.1.1), p.2⟩, fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
  have hpart : Fintype.card {p : Fin k × Fin k // p.1 < p.2} +
      Fintype.card {p : Fin k × Fin k // p.1 = p.2} +
      Fintype.card {p : Fin k × Fin k // p.2 < p.1} = k * k := by
    rw [← Fintype.card_sum, ← Fintype.card_sum]
    have heq : (({p : Fin k × Fin k // p.1 < p.2} ⊕ {p : Fin k × Fin k // p.1 = p.2}) ⊕
        {p : Fin k × Fin k // p.2 < p.1}) ≃ Fin k × Fin k :=
      { toFun := Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val
        invFun p := match lt_trichotomy p.1 p.2 with
          | Or.inl h => Sum.inl (Sum.inl ⟨p, h⟩)
          | Or.inr (Or.inl h) => Sum.inl (Sum.inr ⟨p, h⟩)
          | Or.inr (Or.inr h) => Sum.inr ⟨p, h⟩
        left_inv := by
          rintro ((⟨⟨a, b⟩, h⟩ | ⟨⟨a, b⟩, h⟩) | ⟨⟨a, b⟩, h⟩) <;> simp [h, lt_irrefl]
        right_inv p := by
          rcases lt_trichotomy p.1 p.2 with h | h | h <;> simp [h] }
    rw [Fintype.card_congr heq, Fintype.card_prod, Fintype.card_fin]
  have heq : Fintype.card {p : Fin k × Fin k // p.1 = p.2} = k := by
    have : {p : Fin k × Fin k // p.1 = p.2} ≃ Fin k :=
      ⟨fun p => p.1.1, fun i => ⟨(i, i), rfl⟩, fun ⟨⟨a, b⟩, h⟩ => by cases h; rfl, fun _ => rfl⟩
    rw [Fintype.card_congr this, Fintype.card_fin]
  rw [hswap, heq] at hpart
  cases k with
  | zero => simp at hpart ⊢
  | succ k => omega

lemma expected_le_of_k {n k : ℕ} (hk : 2 ≤ k) :
    expected n ≤ (k : ℝ) + (n : ℝ) * ((k + 1 : ℝ) ^ n *
      Real.exp (-((k * (k - 1) : ℝ) / 2) * Real.exp (-(((n : ℝ) / k) ^ 2 * Real.log 2)))) := by
  let N : ℝ := (Fintype.card (SimpleGraph (Fin n)) : ℝ)
  have hN_pos : 0 < N := by positivity
  have hN_eq : N = (2 : ℝ) ^ (edgeFinsetTop n).card := by
    dsimp [N]
    rw [card_simpleGraph]
    push_cast
    rfl
  have hexp_le : expected n ≤ (k : ℝ) + (n : ℝ) *
      ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => HasCompleteMinor G k)).card : ℝ) / N := by
    rw [expected]
    have hsum : ∑ G : SimpleGraph (Fin n), (hadwiger G : ℝ) ≤
        ∑ G : SimpleGraph (Fin n), ((k : ℝ) + if HasCompleteMinor G k then (n : ℝ) else 0) := by
      refine Finset.sum_le_sum fun G _ => ?_
      split_ifs with h
      · have := hadwiger_le G
        linarith [show (hadwiger G : ℝ) ≤ n by exact_mod_cast this,
          show (0 : ℝ) ≤ k by positivity]
      · have hlt : hadwiger G < k := by
          by_contra hge
          push_neg at hge
          exact h (hasCompleteMinor_of_le_hadwiger hge)
        have hle : (hadwiger G : ℝ) ≤ k := by exact_mod_cast hlt.le
        linarith
    have hsum2 : (∑ G : SimpleGraph (Fin n), ((k : ℝ) + if HasCompleteMinor G k then (n : ℝ) else 0)) / N =
        (k : ℝ) + (n : ℝ) *
          ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => HasCompleteMinor G k)).card : ℝ) / N := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.sum_filter (p := fun G => HasCompleteMinor G k)]
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [add_div, mul_div_cancel_left₀ _ hN_pos.ne']
      ring
    exact (div_le_div_of_nonneg_right hsum hN_pos.le).trans_eq hsum2
  refine hexp_le.trans ?_
  gcongr
  rw [div_le_iff₀ hN_pos]
  let ValidBags := {bags : Fin k → Finset (Fin n) //
    (∀ i, (bags i).Nonempty) ∧ Pairwise (Disjoint on bags)}
  let ι := {p : Fin k × Fin k // p.1 < p.2}
  let F (bags : ValidBags) (p : ι) : Finset (Sym2 (Fin n)) :=
    (bags.1 p.1.1 ×ˢ bags.1 p.1.2).image (fun uv : Fin n × Fin n => s(uv.1, uv.2))
  have hF_sub : ∀ (bags : ValidBags) (p : ι), F bags p ⊆ edgeFinsetTop n := by
    intro bags p e he
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.mem_product] at huv
    have hne : u ≠ v := Finset.disjoint_left.mp (bags.2.2 p.2.ne) huv.1 huv.2
    simpa [edgeFinsetTop, SimpleGraph.mem_edgeFinset] using hne
  have hF_disj : ∀ (bags : ValidBags), Pairwise (Disjoint on F bags) := by
    intro bags p q hpq
    rw [Finset.disjoint_left]
    intro e hep heq
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hep
    obtain ⟨⟨u', v'⟩, huv', heq'⟩ := Finset.mem_image.mp heq
    rw [Finset.mem_product] at huv huv'
    rw [Sym2.eq_iff] at heq'
    rcases heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 : p.1.1 = q.1.1 := by
        by_contra hne
        exact Finset.disjoint_left.mp (bags.2.2 hne) huv.1 huv'.1
      have h2 : p.1.2 = q.1.2 := by
        by_contra hne
        exact Finset.disjoint_left.mp (bags.2.2 hne) huv.2 huv'.2
      exact hpq (Subtype.ext (Prod.ext h1 h2))
    · have h1 : p.1.1 = q.1.2 := by
        by_contra hne
        exact Finset.disjoint_left.mp (bags.2.2 hne) huv.1 huv'.2
      have h2 : p.1.2 = q.1.1 := by
        by_contra hne
        exact Finset.disjoint_left.mp (bags.2.2 hne) huv.2 huv'.1
      have hlt1 : p.1.1 < p.1.2 := p.2
      have hlt2 : q.1.1 < q.1.2 := q.2
      rw [h1, h2] at hlt1
      exact (lt_asymm hlt1 hlt2)
  have hF_card : ∀ (bags : ValidBags) (p : ι),
      (F bags p).card = (bags.1 p.1.1).card * (bags.1 p.1.2).card := by
    intro bags p
    rw [F, Finset.card_image_of_injOn, Finset.card_product]
    rintro ⟨u, v⟩ huv ⟨u', v'⟩ huv' heq
    rw [Finset.mem_coe, Finset.mem_product] at huv huv'
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exfalso
      exact Finset.disjoint_left.mp (bags.2.2 p.2.ne) huv.1 huv'.2
  have hcover : Finset.univ.filter (fun G : SimpleGraph (Fin n) => HasCompleteMinor G k) ⊆
      Finset.univ.biUnion (fun bags : ValidBags =>
        Finset.univ.filter (fun G : SimpleGraph (Fin n) => ∀ p : ι, ∃ e ∈ F bags p, e ∈ G.edgeFinset)) := by
    intro G hG
    obtain ⟨bags, hconn, hdisj⟩ := (Finset.mem_filter.mp hG).2
    let vb : ValidBags := ⟨bags, fun i => (hconn i).nonempty, fun i j hij => (hdisj i j hij).1⟩
    refine Finset.mem_biUnion.mpr ⟨vb, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro p
    obtain ⟨u, hu, v, hv, hadj⟩ := (hdisj p.1.1 p.1.2 p.2.ne).2
    refine ⟨s(u, v), Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩, ?_⟩
    simpa [SimpleGraph.mem_edgeFinset] using hadj
  have hcard_le : ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => HasCompleteMinor G k)).card : ℝ) ≤
      ∑ bags : ValidBags,
        ((Fintype.card {G : SimpleGraph (Fin n) // ∀ p : ι, ∃ e ∈ F bags p, e ∈ G.edgeFinset}) : ℝ) := by
    calc ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => HasCompleteMinor G k)).card : ℝ)
        ≤ ((Finset.univ.biUnion (fun bags : ValidBags =>
            Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
              ∀ p : ι, ∃ e ∈ F bags p, e ∈ G.edgeFinset))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hcover
      _ ≤ ∑ bags : ValidBags, ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
            ∀ p : ι, ∃ e ∈ F bags p, e ∈ G.edgeFinset)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ bags : ValidBags,
            ((Fintype.card {G : SimpleGraph (Fin n) // ∀ p : ι, ∃ e ∈ F bags p, e ∈ G.edgeFinset}) : ℝ) := by
          refine Finset.sum_congr rfl fun bags _ => ?_
          rw [Fintype.card_subtype]
  have hsingle : ∀ bags : ValidBags,
      ((Fintype.card {G : SimpleGraph (Fin n) // ∀ p : ι, ∃ e ∈ F bags p, e ∈ G.edgeFinset}) : ℝ) ≤
        Real.exp (-((k * (k - 1) : ℝ) / 2) * Real.exp (-(((n : ℝ) / k) ^ 2 * Real.log 2))) * N := by
    intro bags
    rw [card_all_have_edge (F bags) (hF_sub bags) (hF_disj bags)]
    let U := Finset.univ.biUnion (F bags)
    have hU : U ⊆ edgeFinsetTop n := Finset.biUnion_subset.mpr fun p _ => hF_sub bags p
    have hUcard : U.card = ∑ p : ι, (F bags p).card :=
      Finset.card_biUnion (fun p _ q _ hpq => hF_disj bags hpq)
    have hsum_le_top : ∑ p : ι, (F bags p).card ≤ (edgeFinsetTop n).card :=
      hUcard ▸ Finset.card_le_card hU
    have hfrac : ((2 ^ ((edgeFinsetTop n).card - ∑ p : ι, (F bags p).card) *
        ∏ p : ι, (2 ^ (F bags p).card - 1) : ℕ) : ℝ) / N =
        ∏ p : ι, (1 - Real.exp (-(((F bags p).card : ℝ) * Real.log 2))) := by
      rw [hN_eq]
      rw [div_eq_iff hN_pos.ne']
      push_cast
      have hsub1 : ∀ p : ι, ((2 ^ (F bags p).card - 1 : ℕ) : ℝ) =
          (2 : ℝ) ^ (F bags p).card * (1 - Real.exp (-(((F bags p).card : ℝ) * Real.log 2))) := by
        intro p
        have hpos : 1 ≤ 2 ^ (F bags p).card := Nat.one_le_pow _ _ (by norm_num)
        rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        have hexp : Real.exp (-(((F bags p).card : ℝ) * Real.log 2)) = ((2 : ℝ) ^ (F bags p).card)⁻¹ := by
          rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
        rw [hexp, mul_sub, mul_one, mul_inv_cancel₀ (by positivity)]
      simp_rw [hsub1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hpow : (2 : ℝ) ^ ((edgeFinsetTop n).card - ∑ p : ι, (F bags p).card) *
          (2 : ℝ) ^ (∑ p : ι, (F bags p).card) = (2 : ℝ) ^ (edgeFinsetTop n).card := by
        rw [← pow_add, Nat.sub_add_cancel hsum_le_top]
      calc (2 : ℝ) ^ ((edgeFinsetTop n).card - ∑ p : ι, (F bags p).card) *
            ((2 : ℝ) ^ (∑ p : ι, (F bags p).card) *
              ∏ p : ι, (1 - Real.exp (-(((F bags p).card : ℝ) * Real.log 2))))
          = ((2 : ℝ) ^ ((edgeFinsetTop n).card - ∑ p : ι, (F bags p).card) *
              (2 : ℝ) ^ (∑ p : ι, (F bags p).card)) *
              ∏ p : ι, (1 - Real.exp (-(((F bags p).card : ℝ) * Real.log 2))) := by ring
        _ = (2 : ℝ) ^ (edgeFinsetTop n).card *
              ∏ p : ι, (1 - Real.exp (-(((F bags p).card : ℝ) * Real.log 2))) := by rw [hpow]
        _ = (∏ p : ι, (1 - Real.exp (-(((F bags p).card : ℝ) * Real.log 2)))) *
              (2 : ℝ) ^ (edgeFinsetTop n).card := by ring
    rw [← div_le_iff₀ hN_pos, hfrac]
    have hprod_le : ∏ p : ι, (1 - Real.exp (-(((F bags p).card : ℝ) * Real.log 2))) ≤
        Real.exp (- ∑ p : ι, Real.exp (-(((F bags p).card : ℝ) * Real.log 2))) := by
      have h1 : ∏ p : ι, (1 - Real.exp (-(((F bags p).card : ℝ) * Real.log 2))) ≤
          ∏ p : ι, Real.exp (- Real.exp (-(((F bags p).card : ℝ) * Real.log 2))) := by
        refine Finset.prod_le_prod ?_ ?_
        · intro p _
          have : Real.exp (-(((F bags p).card : ℝ) * Real.log 2)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have : 0 ≤ ((F bags p).card : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
            linarith
          linarith
        · intro p _
          linarith [Real.add_one_le_exp (- Real.exp (-(((F bags p).card : ℝ) * Real.log 2)))]
      rw [Real.exp_sum]
      simpa [Finset.sum_neg_distrib] using h1
    refine hprod_le.trans ?_
    rw [Real.exp_le_exp]
    have hM : (Fintype.card ι : ℝ) = (k * (k - 1) : ℝ) / 2 := by
      have hc := card_pair_lt k
      have hc' : 2 * (Fintype.card ι : ℝ) = (k : ℝ) * (k - 1) := by
        have hk1 : 1 ≤ k := by omega
        have hnat : (2 * Fintype.card ι : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by exact_mod_cast hc
        rw [Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_one] at hnat
        linarith
      linarith
    have hM_pos : 0 < (Fintype.card ι : ℝ) := by
      rw [hM]
      have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
      nlinarith
    let c : ι → ℝ := fun p => ((F bags p).card : ℝ) * Real.log 2
    let cbar : ℝ := (∑ p : ι, c p) / (Fintype.card ι : ℝ)
    have hsum_exp : ∑ p : ι, Real.exp (-c p) ≥ (Fintype.card ι : ℝ) * Real.exp (-cbar) := by
      have hterm : ∀ p : ι, Real.exp (-c p) ≥ Real.exp (-cbar) * (1 + cbar - c p) := by
        intro p
        have he := Real.add_one_le_exp (cbar - c p)
        have hmul := mul_le_mul_of_nonneg_left he (Real.exp_pos (-cbar)).le
        rw [← Real.exp_add] at hmul
        have heq : -cbar + (cbar - c p) = -c p := by ring
        rw [heq] at hmul
        linarith
      calc ∑ p : ι, Real.exp (-c p)
          ≥ ∑ p : ι, Real.exp (-cbar) * (1 + cbar - c p) := Finset.sum_le_sum fun p _ => hterm p
        _ = Real.exp (-cbar) * ∑ p : ι, (1 + cbar - c p) := by rw [Finset.mul_sum]
        _ = (Fintype.card ι : ℝ) * Real.exp (-cbar) := by
          have hs : ∑ p : ι, (1 + cbar - c p) = (Fintype.card ι : ℝ) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul]
            have hcb : (Fintype.card ι : ℝ) * cbar = ∑ p : ι, c p :=
              mul_div_cancel₀ _ hM_pos.ne'
            linarith
          rw [hs, mul_comm]
    have hcbar : cbar ≤ ((n : ℝ) / k) ^ 2 * Real.log 2 := by
      let s : Fin k → ℝ := fun i => ((bags.1 i).card : ℝ)
      have hs_sum : ∑ i : Fin k, s i ≤ (n : ℝ) := by
        have hsub : Finset.univ.biUnion bags.1 ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_biUnion (fun i _ j _ hij => bags.2.2 hij), Finset.card_univ, Fintype.card_fin] at hcard
        exact_mod_cast hcard
      have h2sum : 2 * ∑ p : ι, s p.1.1 * s p.1.2 + ∑ i : Fin k, (s i) ^ 2 = (∑ i : Fin k, s i) ^ 2 := by
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        have hsplit : ∑ i : Fin k, ∑ j : Fin k, s i * s j =
            ∑ p : ι, s p.1.1 * s p.1.2 + ∑ i : Fin k, s i * s i +
              ∑ p : ι, s p.1.2 * s p.1.1 := by
          let f : Fin k × Fin k → ℝ := fun p => s p.1 * s p.2
          have hf : ∑ i : Fin k, ∑ j : Fin k, s i * s j = ∑ p : Fin k × Fin k, f p := by
            rw [Fintype.sum_prod_type]
          rw [hf]
          have hpart := (Finset.univ : Finset (Fin k × Fin k)).sum_filter_add_sum_filter_not (fun p => p.1 < p.2) f
          rw [← hpart]
          congr 1
          · exact (Finset.sum_subtype _ (by simp) _).symm
          · have hpart2 := (Finset.univ.filter (fun p : Fin k × Fin k => ¬ p.1 < p.2)).sum_filter_add_sum_filter_not
              (fun p => p.1 = p.2) f
            rw [← hpart2]
            congr 1
            · rw [Finset.filter_filter]
              refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
              · intro p _; exact Finset.mem_univ _
              · intro p hp q hq heq
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
                exact Prod.ext heq (hp.2.symm.trans (heq.trans hq.2))
              · intro i _; exact ⟨(i, i), by simp, rfl⟩
              · intro p hp
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
                simp [f, hp.2]
            · rw [Finset.filter_filter]
              refine Finset.sum_bij (fun p _ => ⟨(p.2, p.1), ?_⟩) ?_ ?_ ?_ ?_
              · intro p hp
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
                exact lt_of_le_of_ne hp.1 (Ne.symm hp.2)
              · intro p _; exact Finset.mem_univ _
              · intro p _ q _ heq
                have := congrArg Subtype.val heq
                exact Prod.ext (congrArg Prod.snd this) (congrArg Prod.fst this)
              · intro p _; exact ⟨(p.1.2, p.1.1), by simp [not_lt.mpr p.2.le, p.2.ne.symm], rfl⟩
              · intro p _; rfl
        have hmul : ∀ p : ι, s p.1.2 * s p.1.1 = s p.1.1 * s p.1.2 := fun p => mul_comm _ _
        simp_rw [hmul, sq] at hsplit ⊢
        linarith
      have hcs : (∑ i : Fin k, s i) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, (s i) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := s)
      have hFsum : ∑ p : ι, ((F bags p).card : ℝ) = ∑ p : ι, s p.1.1 * s p.1.2 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hF_card]
        push_cast
        rfl
      have hk_pos : (0 : ℝ) < k := by positivity
      have hsum_F_le : ∑ p : ι, ((F bags p).card : ℝ) ≤ (Fintype.card ι : ℝ) * ((n : ℝ) / k) ^ 2 := by
        rw [hFsum, hM]
        have h1 : 2 * (k : ℝ) * ∑ p : ι, s p.1.1 * s p.1.2 ≤ (k - 1 : ℝ) * (∑ i : Fin k, s i) ^ 2 := by
          nlinarith [h2sum, hcs]
        have h2 : (∑ i : Fin k, s i) ^ 2 ≤ (n : ℝ) ^ 2 := by
          have : 0 ≤ ∑ i : Fin k, s i := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
          nlinarith
        have hk1 : (0 : ℝ) ≤ k - 1 := by
          have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
          linarith
        have h3 : 2 * (k : ℝ) * ∑ p : ι, s p.1.1 * s p.1.2 ≤ (k - 1 : ℝ) * (n : ℝ) ^ 2 :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hk1)
        rw [div_pow]
        have hdiv := div_le_div_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 2 * k)
        calc ∑ p : ι, s p.1.1 * s p.1.2
            = (2 * (k : ℝ) * ∑ p : ι, s p.1.1 * s p.1.2) / (2 * k) := by field_simp
          _ ≤ (k - 1 : ℝ) * (n : ℝ) ^ 2 / (2 * k) := hdiv
          _ = (k : ℝ) * (k - 1) / 2 * ((n : ℝ) ^ 2 / (k : ℝ) ^ 2) := by field_simp
      dsimp [cbar, c]
      rw [← Finset.sum_mul, div_le_iff₀ hM_pos]
      calc (∑ p : ι, ((F bags p).card : ℝ)) * Real.log 2
          ≤ ((Fintype.card ι : ℝ) * ((n : ℝ) / k) ^ 2) * Real.log 2 :=
            mul_le_mul_of_nonneg_right hsum_F_le (Real.log_nonneg (by norm_num))
        _ = ((n : ℝ) / k) ^ 2 * Real.log 2 * (Fintype.card ι : ℝ) := by ring
    have hexp_ge : Real.exp (-cbar) ≥ Real.exp (-(((n : ℝ) / k) ^ 2 * Real.log 2)) :=
      Real.exp_le_exp.mpr (neg_le_neg hcbar)
    have hfin : ∑ p : ι, Real.exp (-(((F bags p).card : ℝ) * Real.log 2)) ≥
        ((k * (k - 1) : ℝ) / 2) * Real.exp (-(((n : ℝ) / k) ^ 2 * Real.log 2)) := by
      calc ∑ p : ι, Real.exp (-(((F bags p).card : ℝ) * Real.log 2))
          ≥ (Fintype.card ι : ℝ) * Real.exp (-cbar) := hsum_exp
        _ ≥ (Fintype.card ι : ℝ) * Real.exp (-(((n : ℝ) / k) ^ 2 * Real.log 2)) :=
            mul_le_mul_of_nonneg_left hexp_ge hM_pos.le
        _ = ((k * (k - 1) : ℝ) / 2) * Real.exp (-(((n : ℝ) / k) ^ 2 * Real.log 2)) := by rw [hM]
    linarith
  have hcard_bags : (Fintype.card ValidBags : ℝ) ≤ (k + 1 : ℝ) ^ n := by
    let encode : ValidBags → (Fin n → Option (Fin k)) := fun bags v =>
      if h : ∃ i : Fin k, v ∈ bags.1 i then some h.choose else none
    have hinj : Function.Injective encode := by
      intro b₁ b₂ heq
      ext i v
      have h1 : v ∈ b₁.1 i ↔ encode b₁ v = some i := by
        constructor
        · intro hv
          have hex : ∃ j, v ∈ b₁.1 j := ⟨i, hv⟩
          simp only [encode, hex, ↓reduceDIte, Option.some.injEq]
          by_contra hne
          exact Finset.disjoint_left.mp (b₁.2.2 hne) hex.choose_spec hv
        · intro hv
          by_cases hex : ∃ j, v ∈ b₁.1 j
          · simp only [encode, hex, ↓reduceDIte, Option.some.injEq] at hv
            exact hv ▸ hex.choose_spec
          · simp [encode, hex] at hv
      have h2 : v ∈ b₂.1 i ↔ encode b₂ v = some i := by
        constructor
        · intro hv
          have hex : ∃ j, v ∈ b₂.1 j := ⟨i, hv⟩
          simp only [encode, hex, ↓reduceDIte, Option.some.injEq]
          by_contra hne
          exact Finset.disjoint_left.mp (b₂.2.2 hne) hex.choose_spec hv
        · intro hv
          by_cases hex : ∃ j, v ∈ b₂.1 j
          · simp only [encode, hex, ↓reduceDIte, Option.some.injEq] at hv
            exact hv ▸ hex.choose_spec
          · simp [encode, hex] at hv
      rw [h1, h2, heq]
    have hle := Fintype.card_le_of_injective encode hinj
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin] at hle
    exact_mod_cast hle
  calc ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => HasCompleteMinor G k)).card : ℝ)
      ≤ ∑ _ : ValidBags, (Real.exp (-((k * (k - 1) : ℝ) / 2) *
          Real.exp (-(((n : ℝ) / k) ^ 2 * Real.log 2))) * N) :=
        hcard_le.trans (Finset.sum_le_sum fun bags _ => hsingle bags)
    _ = (Fintype.card ValidBags : ℝ) * (Real.exp (-((k * (k - 1) : ℝ) / 2) *
          Real.exp (-(((n : ℝ) / k) ^ 2 * Real.log 2))) * N) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k + 1 : ℝ) ^ n * (Real.exp (-((k * (k - 1) : ℝ) / 2) *
          Real.exp (-(((n : ℝ) / k) ^ 2 * Real.log 2))) * N) := by
        refine mul_le_mul_of_nonneg_right hcard_bags (mul_nonneg (Real.exp_pos _).le hN_pos.le)
    _ = (k + 1 : ℝ) ^ n * Real.exp (-((k * (k - 1) : ℝ) / 2) *
          Real.exp (-(((n : ℝ) / k) ^ 2 * Real.log 2))) * N := by ring

lemma not_connected_exists_cut {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hS : S.Nonempty) (hdisc : ¬ (G.induce (S : Set (Fin n))).Connected) :
    ∃ T ⊆ S, 1 ≤ T.card ∧ T.card ≤ S.card / 2 ∧ ∀ u ∈ T, ∀ v ∈ S \ T, ¬ G.Adj u v := by
  obtain ⟨v₀, hv₀⟩ := hS
  let H := G.induce (S : Set (Fin n))
  let C : Finset (Fin n) := S.filter fun v => ∃ hv : v ∈ S, H.Reachable ⟨v₀, hv₀⟩ ⟨v, hv⟩
  have hCS : C ⊆ S := Finset.filter_subset _ _
  have hv₀C : v₀ ∈ C := Finset.mem_filter.mpr ⟨hv₀, hv₀, SimpleGraph.Reachable.refl _⟩
  have hCne : C ≠ S := by
    intro hEq
    apply hdisc
    refine ⟨⟨⟨v₀, hv₀⟩⟩, fun x y => ?_⟩
    have hx : x.1 ∈ C := hEq.symm ▸ x.2
    have hy : y.1 ∈ C := hEq.symm ▸ y.2
    obtain ⟨_, _, hrx⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, _, hry⟩ := Finset.mem_filter.mp hy
    exact hrx.symm.trans hry
  have hno : ∀ u ∈ C, ∀ v ∈ S \ C, ¬ G.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨huS, _, hru⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvS, hvC⟩ := Finset.mem_sdiff.mp hv
    apply hvC
    refine Finset.mem_filter.mpr ⟨hvS, hvS, hru.trans ?_⟩
    exact SimpleGraph.Adj.reachable hadj
  have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr ⟨v₀, hv₀C⟩
  have hSC_pos : 1 ≤ (S \ C).card := by
    rw [Finset.card_sdiff_of_subset hCS]
    have hlt : C.card < S.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hCS, hCne⟩)
    omega
  by_cases hhalf : C.card ≤ S.card / 2
  · exact ⟨C, hCS, hC_pos, hhalf, hno⟩
  · refine ⟨S \ C, Finset.sdiff_subset, hSC_pos, ?_, ?_⟩
    · have := Finset.card_sdiff_of_subset hCS
      omega
    · intro u hu v hv hadj
      rw [Finset.sdiff_sdiff_eq_self hCS] at hv
      exact hno v hv u hu hadj.symm

lemma le_expected_of_t {n t : ℕ} (ht : 2 ≤ t) :
    ((n / t : ℕ) : ℝ) * (1 - (2 * (t : ℝ) + 16) * ((2 : ℝ) ^ t)⁻¹ -
      ((n / t : ℕ) : ℝ) * ((2 : ℝ) ^ (t * t))⁻¹) ≤ expected n := by
  let m := n / t
  let N : ℝ := (Fintype.card (SimpleGraph (Fin n)) : ℝ)
  have hN_pos : 0 < N := by positivity
  have hN_eq : N = (2 : ℝ) ^ (edgeFinsetTop n).card := by
    dsimp [N]; rw [card_simpleGraph]; push_cast; rfl
  let B : Fin m → Finset (Fin n) := fun i =>
    Finset.univ.map ⟨fun j : Fin t => ⟨i.1 * t + j.1, by
      have hi : i.1 + 1 ≤ m := i.isLt
      have hj : j.1 < t := j.isLt
      have hmul : (i.1 + 1) * t ≤ m * t := Nat.mul_le_mul_right t hi
      have hmt : m * t ≤ n := Nat.div_mul_le_self n t
      omega⟩, fun j₁ j₂ h => Fin.ext (by
        have := congrArg Fin.val h
        omega)⟩
  have hB_card : ∀ i : Fin m, (B i).card = t := fun i => by
    simp [B, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hB_disj : Pairwise (Disjoint on B) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨j₂, _, h2⟩ := Finset.mem_map.mp hx₂
    have hval : i₁.1 * t + j₁.1 = i₂.1 * t + j₂.1 := congrArg Fin.val h2
    have hdiv : (i₁.1 * t + j₁.1) / t = (i₂.1 * t + j₂.1) / t := congrArg (· / t) hval
    have ht_pos : 0 < t := by omega
    rw [Nat.mul_add_div ht_pos, Nat.mul_add_div ht_pos, Nat.div_eq_of_lt j₁.isLt,
      Nat.div_eq_of_lt j₂.isLt, add_zero, add_zero] at hdiv
    exact hne (Fin.ext hdiv)
  have hno_prob : ∀ (S₁ S₂ : Finset (Fin n)), Disjoint S₁ S₂ →
      ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
        ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v)).card : ℝ) / N =
        ((2 : ℝ) ^ (S₁.card * S₂.card))⁻¹ := by
    intro S₁ S₂ hdisj
    let F : Finset (Sym2 (Fin n)) :=
      (S₁ ×ˢ S₂).image (fun uv : Fin n × Fin n => s(uv.1, uv.2))
    have hF_sub : F ⊆ edgeFinsetTop n := by
      intro e he
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp he
      rw [Finset.mem_product] at huv
      have hne : u ≠ v := Finset.disjoint_left.mp hdisj huv.1 huv.2
      simpa [edgeFinsetTop, SimpleGraph.mem_edgeFinset] using hne
    have hF_card : F.card = S₁.card * S₂.card := by
      rw [F, Finset.card_image_of_injOn, Finset.card_product]
      rintro ⟨u, v⟩ huv ⟨u', v'⟩ huv' heq
      rw [Finset.mem_coe, Finset.mem_product] at huv huv'
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exfalso; exact Finset.disjoint_left.mp hdisj huv.1 huv'.2
    have hfilt : Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
        ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v) =
        Finset.univ.filter (fun G : SimpleGraph (Fin n) => ∀ e ∈ F, e ∉ G.edgeFinset) := by
      ext G
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, F]
      constructor
      · intro h e he heG
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp he
        rw [Finset.mem_product] at huv
        rw [SimpleGraph.mem_edgeFinset] at heG
        exact h u huv.1 v huv.2 heG
      · intro h u hu v hv hadj
        exact h s(u, v) (Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩)
          (by simpa [SimpleGraph.mem_edgeFinset] using hadj)
    rw [hfilt, ← Fintype.card_subtype, card_no_edge F hF_sub, hF_card, hN_eq]
    have hle : S₁.card * S₂.card ≤ (edgeFinsetTop n).card := hF_card ▸ Finset.card_le_card hF_sub
    rw [div_eq_iff hN_pos.ne']
    push_cast
    rw [← mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ (S₁.card * S₂.card) ≠ 0)]
    have hpow : (2 : ℝ) ^ ((edgeFinsetTop n).card - S₁.card * S₂.card) *
        (2 : ℝ) ^ (S₁.card * S₂.card) = (2 : ℝ) ^ (edgeFinsetTop n).card := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    calc (2 : ℝ) ^ ((edgeFinsetTop n).card - S₁.card * S₂.card)
        = (2 : ℝ) ^ ((edgeFinsetTop n).card - S₁.card * S₂.card) *
            ((2 : ℝ) ^ (S₁.card * S₂.card) * ((2 : ℝ) ^ (S₁.card * S₂.card))⁻¹) := by
          rw [mul_inv_cancel₀ (by positivity), mul_one]
      _ = ((2 : ℝ) ^ (S₁.card * S₂.card))⁻¹ * (2 : ℝ) ^ (edgeFinsetTop n).card := by
          rw [← mul_assoc, hpow, mul_comm]
  have hhad_ge : ∀ G : SimpleGraph (Fin n),
      (m : ℝ) - ((Finset.univ.filter (fun i : Fin m =>
          ¬ (G.induce (B i : Set (Fin n))).Connected)).card : ℝ) -
        ((Finset.univ.filter (fun p : Fin m × Fin m =>
          p.1 < p.2 ∧ ¬ ∃ u ∈ B p.1, ∃ v ∈ B p.2, G.Adj u v)).card : ℝ) ≤ (hadwiger G : ℝ) := by
    intro G
    let good := Finset.univ.filter (fun i : Fin m =>
      (G.induce (B i : Set (Fin n))).Connected ∧
        ∀ j : Fin m, i < j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v)
    have hminor : HasCompleteMinor G good.card := by
      let e := good.equivFin.symm
      refine ⟨fun k => B (e k).1, fun k => ((Finset.mem_filter.mp (e k).2).2).1, ?_⟩
      intro k₁ k₂ hk
      have hne : (e k₁).1 ≠ (e k₂).1 := fun h => hk (e.injective (Subtype.ext h))
      refine ⟨hB_disj hne, ?_⟩
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact ((Finset.mem_filter.mp (e k₁).2).2).2 _ hlt
      · obtain ⟨u, hu, v, hv, hadj⟩ := ((Finset.mem_filter.mp (e k₂).2).2).2 _ hlt
        exact ⟨v, hv, u, hu, hadj.symm⟩
    have hle_had : good.card ≤ hadwiger G :=
      le_csSup ⟨n, fun _ hm => hasCompleteMinor_le hm⟩ hminor
    have hcomp_sub : Finset.univ \ good ⊆
        Finset.univ.filter (fun i : Fin m => ¬ (G.induce (B i : Set (Fin n))).Connected) ∪
          (Finset.univ.filter (fun p : Fin m × Fin m =>
            p.1 < p.2 ∧ ¬ ∃ u ∈ B p.1, ∃ v ∈ B p.2, G.Adj u v)).image Prod.fst := by
      intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
        not_and, not_forall, not_exists, Finset.mem_union, Finset.mem_image,
        Prod.exists, exists_and_right] at hi ⊢
      by_cases hc : (G.induce (B i : Set (Fin n))).Connected
      · right
        obtain ⟨j, hlt, hno⟩ := hi hc
        exact ⟨j, i, ⟨hlt, by simpa using hno⟩, rfl⟩
      · left; exact hc
    have hcard_sdiff : m - good.card ≤
        (Finset.univ.filter (fun i : Fin m => ¬ (G.induce (B i : Set (Fin n))).Connected)).card +
        (Finset.univ.filter (fun p : Fin m × Fin m =>
          p.1 < p.2 ∧ ¬ ∃ u ∈ B p.1, ∃ v ∈ B p.2, G.Adj u v)).card := by
      have h1 : (Finset.univ \ good).card = m - good.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      rw [← h1]
      exact (Finset.card_le_card hcomp_sub).trans
        (Finset.card_union_le _ _ |>.trans (Nat.add_le_add_left Finset.card_image_le _))
    have hle_had_r : (good.card : ℝ) ≤ (hadwiger G : ℝ) := by exact_mod_cast hle_had
    have hgood_le_m : good.card ≤ m := by
      simpa using (Finset.card_filter_le (Finset.univ : Finset (Fin m)) _)
    have hcard_r : (m : ℝ) - good.card ≤
        ((Finset.univ.filter (fun i : Fin m => ¬ (G.induce (B i : Set (Fin n))).Connected)).card : ℝ) +
        ((Finset.univ.filter (fun p : Fin m × Fin m =>
          p.1 < p.2 ∧ ¬ ∃ u ∈ B p.1, ∃ v ∈ B p.2, G.Adj u v)).card : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hcard_sdiff
      rwa [Nat.cast_sub hgood_le_m, Nat.cast_add] at this
    linarith
  have havg : (m : ℝ) -
      (∑ G : SimpleGraph (Fin n), ((Finset.univ.filter (fun i : Fin m =>
          ¬ (G.induce (B i : Set (Fin n))).Connected)).card : ℝ)) / N -
      (∑ G : SimpleGraph (Fin n), ((Finset.univ.filter (fun p : Fin m × Fin m =>
          p.1 < p.2 ∧ ¬ ∃ u ∈ B p.1, ∃ v ∈ B p.2, G.Adj u v)).card : ℝ)) / N ≤ expected n := by
    rw [expected]
    have hsum := Finset.sum_le_sum (fun G _ => hhad_ge G)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hN_pos.le
    rw [sub_div, sub_div, mul_div_cancel_left₀ _ hN_pos.ne'] at hdiv
    exact hdiv
  have hdisconn : (∑ G : SimpleGraph (Fin n), ((Finset.univ.filter (fun i : Fin m =>
      ¬ (G.induce (B i : Set (Fin n))).Connected)).card : ℝ)) / N ≤
      (m : ℝ) * ((2 * (t : ℝ) + 16) * ((2 : ℝ) ^ t)⁻¹) := by
    have hswap : ∑ G : SimpleGraph (Fin n), ((Finset.univ.filter (fun i : Fin m =>
        ¬ (G.induce (B i : Set (Fin n))).Connected)).card : ℝ) =
        ∑ i : Fin m, ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
          ¬ (G.induce (B i : Set (Fin n))).Connected)).card : ℝ) := by
      simp_rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_comm
    rw [hswap, Finset.sum_div]
    have hterm : ∀ i : Fin m, ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
        ¬ (G.induce (B i : Set (Fin n))).Connected)).card : ℝ) / N ≤
        (2 * (t : ℝ) + 16) * ((2 : ℝ) ^ t)⁻¹ := by
      intro i
      let cuts := (B i).powerset.filter (fun T => 1 ≤ T.card ∧ T.card ≤ t / 2)
      have hcov : Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
          ¬ (G.induce (B i : Set (Fin n))).Connected) ⊆
          cuts.biUnion (fun T => Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
            ∀ u ∈ T, ∀ v ∈ B i \ T, ¬ G.Adj u v)) := by
        intro G hG
        have hBi_ne : (B i).Nonempty := Finset.card_pos.mp (by rw [hB_card]; omega)
        obtain ⟨T, hTS, hT1, hT2, hno⟩ :=
          not_connected_exists_cut G (B i) hBi_ne (Finset.mem_filter.mp hG).2
        rw [hB_card] at hT2
        refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr hTS, hT1, hT2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno⟩⟩
      have hcard_le : ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
          ¬ (G.induce (B i : Set (Fin n))).Connected)).card : ℝ) / N ≤
          ∑ T ∈ cuts, ((2 : ℝ) ^ (T.card * (t - T.card)))⁻¹ := by
        have h1 : ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
            ¬ (G.induce (B i : Set (Fin n))).Connected)).card : ℝ) ≤
            ∑ T ∈ cuts, ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
              ∀ u ∈ T, ∀ v ∈ B i \ T, ¬ G.Adj u v)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        calc ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
              ¬ (G.induce (B i : Set (Fin n))).Connected)).card : ℝ) / N
            ≤ (∑ T ∈ cuts, ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
                ∀ u ∈ T, ∀ v ∈ B i \ T, ¬ G.Adj u v)).card : ℝ)) / N :=
              div_le_div_of_nonneg_right h1 hN_pos.le
          _ = ∑ T ∈ cuts, ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
                ∀ u ∈ T, ∀ v ∈ B i \ T, ¬ G.Adj u v)).card : ℝ) / N := Finset.sum_div _ _ _
          _ = ∑ T ∈ cuts, ((2 : ℝ) ^ (T.card * (t - T.card)))⁻¹ := by
              refine Finset.sum_congr rfl fun T hT => ?_
              have hTS : T ⊆ B i := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
              rw [hno_prob T (B i \ T) disjoint_sdiff_self_right, Finset.card_sdiff_of_subset hTS, hB_card]
      refine hcard_le.trans ?_
      have hsplit := (cuts.sum_filter_add_sum_filter_not (fun T => T.card = 1)
        (fun T => ((2 : ℝ) ^ (T.card * (t - T.card)))⁻¹)).symm
      rw [hsplit]
      have h1 : ∑ T ∈ cuts.filter (fun T => T.card = 1),
          ((2 : ℝ) ^ (T.card * (t - T.card)))⁻¹ ≤ 2 * (t : ℝ) * ((2 : ℝ) ^ t)⁻¹ := by
        have hsub : cuts.filter (fun T => T.card = 1) ⊆ (B i).powersetCard 1 := by
          intro T hT
          rw [Finset.mem_filter] at hT
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hT.1).1, hT.2⟩
        have hsum_eq : ∑ T ∈ cuts.filter (fun T => T.card = 1),
            ((2 : ℝ) ^ (T.card * (t - T.card)))⁻¹ =
            ∑ _ ∈ cuts.filter (fun T => T.card = 1), (2 * ((2 : ℝ) ^ t)⁻¹) := by
          refine Finset.sum_congr rfl fun T hT => ?_
          have hTc : T.card = 1 := (Finset.mem_filter.mp hT).2
          rw [hTc, one_mul]
          have ht1 : (2 : ℝ) ^ t = 2 * (2 : ℝ) ^ (t - 1) := by
            cases t with
            | zero => omega
            | succ t' => simp [pow_succ']
          rw [ht1, mul_inv, mul_comm ((2 : ℝ)⁻¹), ← mul_assoc]
          norm_num
        rw [hsum_eq, Finset.sum_const, nsmul_eq_mul]
        have hcard1 : (cuts.filter (fun T => T.card = 1)).card ≤ t := by
          have := Finset.card_le_card hsub
          rwa [Finset.card_powersetCard, hB_card, Nat.choose_one_right] at this
        have hcard1r : ((cuts.filter (fun T => T.card = 1)).card : ℝ) ≤ t := by exact_mod_cast hcard1
        exact mul_le_mul_of_nonneg_right hcard1r (by positivity)
      have h2 : ∑ T ∈ cuts.filter (fun T => ¬ T.card = 1),
          ((2 : ℝ) ^ (T.card * (t - T.card)))⁻¹ ≤ 16 * ((2 : ℝ) ^ t)⁻¹ := by
        have hterm2 : ∀ T ∈ cuts.filter (fun T => ¬ T.card = 1),
            ((2 : ℝ) ^ (T.card * (t - T.card)))⁻¹ ≤ 16 * ((2 : ℝ) ^ (2 * t))⁻¹ := by
          intro T hT
          rw [Finset.mem_filter] at hT
          have hT1 := (Finset.mem_filter.mp hT.1).2.1
          have hT2 := (Finset.mem_filter.mp hT.1).2.2
          have hTge2 : 2 ≤ T.card := by omega
          have hprod : 2 * (t - 2) ≤ T.card * (t - T.card) := by nlinarith
          have hpow1 : (2 : ℝ) ^ (2 * (t - 2)) ≤ (2 : ℝ) ^ (T.card * (t - T.card)) :=
            pow_le_pow_right₀ (by norm_num) hprod
          have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * (t - 2))) hpow1
          have ht2 : (2 : ℝ) ^ (2 * t) = 16 * (2 : ℝ) ^ (2 * (t - 2)) := by
            have h2t : 2 * t = 2 * (t - 2) + 4 := by omega
            rw [h2t, pow_add]; ring
          rw [ht2, mul_inv, mul_comm (16 : ℝ)⁻¹, ← mul_assoc]
          norm_num
          exact hinv
        calc ∑ T ∈ cuts.filter (fun T => ¬ T.card = 1),
              ((2 : ℝ) ^ (T.card * (t - T.card)))⁻¹
            ≤ ∑ _ ∈ cuts.filter (fun T => ¬ T.card = 1), (16 * ((2 : ℝ) ^ (2 * t))⁻¹) :=
              Finset.sum_le_sum hterm2
          _ = ((cuts.filter (fun T => ¬ T.card = 1)).card : ℝ) * (16 * ((2 : ℝ) ^ (2 * t))⁻¹) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ t * (16 * ((2 : ℝ) ^ (2 * t))⁻¹) := by
              have hcard2 : (cuts.filter (fun T => ¬ T.card = 1)).card ≤ 2 ^ t := by
                calc (cuts.filter (fun T => ¬ T.card = 1)).card
                    ≤ cuts.card := Finset.card_filter_le _ _
                  _ ≤ (B i).powerset.card := Finset.card_filter_le _ _
                  _ = 2 ^ t := by rw [Finset.card_powerset, hB_card]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard2) (by positivity)
          _ = 16 * ((2 : ℝ) ^ t)⁻¹ := by
              rw [two_mul, pow_add, mul_inv, mul_comm (((2 : ℝ) ^ t)⁻¹)]
              have hne : (2 : ℝ) ^ t ≠ 0 := by positivity
              field_simp
      linarith
    calc (∑ i : Fin m, ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
            ¬ (G.induce (B i : Set (Fin n))).Connected)).card : ℝ) / N)
        ≤ ∑ _ : Fin m, ((2 * (t : ℝ) + 16) * ((2 : ℝ) ^ t)⁻¹) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (m : ℝ) * ((2 * (t : ℝ) + 16) * ((2 : ℝ) ^ t)⁻¹) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hmissing : (∑ G : SimpleGraph (Fin n), ((Finset.univ.filter (fun p : Fin m × Fin m =>
      p.1 < p.2 ∧ ¬ ∃ u ∈ B p.1, ∃ v ∈ B p.2, G.Adj u v)).card : ℝ)) / N ≤
      (m : ℝ) * ((m : ℝ) * ((2 : ℝ) ^ (t * t))⁻¹) := by
    have hswap : ∑ G : SimpleGraph (Fin n), ((Finset.univ.filter (fun p : Fin m × Fin m =>
        p.1 < p.2 ∧ ¬ ∃ u ∈ B p.1, ∃ v ∈ B p.2, G.Adj u v)).card : ℝ) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
          ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
            ∀ u ∈ B p.1, ∀ v ∈ B p.2, ¬ G.Adj u v)).card : ℝ) := by
      simp_rw [Finset.card_filter, Nat.cast_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter (p := fun _ => p.1 < p.2)]
      simp only [Finset.sum_boole]
      by_cases hp : p.1 < p.2
      · simp [hp]
      · simp [hp]
    rw [hswap, Finset.sum_div]
    have hterm : ∀ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
        ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
          ∀ u ∈ B p.1, ∀ v ∈ B p.2, ¬ G.Adj u v)).card : ℝ) / N =
          ((2 : ℝ) ^ (t * t))⁻¹ := by
      intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.ne
      rw [hno_prob (B p.1) (B p.2) (hB_disj hne), hB_card, hB_card]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card ≤ m * m := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin m × Fin m)) (fun p => p.1 < p.2)
      simpa [Fintype.card_prod, Fintype.card_fin] using this
    have hcard_r : ((Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card : ℝ) ≤ (m : ℝ) * m := by
      exact_mod_cast hcard_le
    nlinarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ (t * t))⁻¹ by positivity]
  nlinarith

lemma monotone_scale : Monotone scale := by
  refine monotone_nat_of_le_succ fun n => ?_
  dsimp [scale]
  refine max_le_max le_rfl (Nat.floor_mono ?_)
  by_cases hn : n < 3
  · have h1 : max (3 : ℝ) n = 3 := max_eq_left (by exact_mod_cast (show n ≤ 3 by omega))
    have h2 : max (3 : ℝ) (n + 1 : ℕ) = 3 := max_eq_left (by exact_mod_cast (show n + 1 ≤ 3 by omega))
    rw [h1, h2]
    refine div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n) (Real.sqrt_nonneg _)
  · have hn3 : 3 ≤ n := by omega
    have h1 : max (3 : ℝ) n = n := max_eq_right (by exact_mod_cast hn3)
    have h2 : max (3 : ℝ) (n + 1 : ℕ) = ((n + 1 : ℕ) : ℝ) :=
      max_eq_right (by exact_mod_cast (show 3 ≤ n + 1 by omega))
    rw [h1, h2]
    have hlog_pos1 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlog_pos2 : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega))
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlb1 : 0 < Real.logb 2 (n : ℝ) := by rw [Real.logb]; positivity
    have hlb2 : 0 < Real.logb 2 ((n + 1 : ℕ) : ℝ) := by rw [Real.logb]; positivity
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hlb1) (Real.sqrt_pos.mpr hlb2)]
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ n * Real.sqrt (Real.logb 2 (n + 1 : ℕ))),
      ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n + 1 : ℕ) * Real.sqrt (Real.logb 2 n))]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hlb2.le, Real.sq_sqrt hlb1.le]
    simp only [Real.logb]
    rw [mul_div_assoc', mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_diff : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) + 1 / (n : ℝ) := by
      have hdiv : ((n + 1 : ℕ) : ℝ) = (n : ℝ) * (1 + 1 / (n : ℝ)) := by
        push_cast; field_simp
      rw [hdiv, Real.log_mul hn_pos.ne' (by positivity)]
      linarith [Real.log_le_sub_one_of_pos (1 + 1 / (n : ℝ)) (by positivity)]
    have hlog3 : 1 < Real.log (n : ℝ) := by
      have hexp : Real.exp 1 < (n : ℝ) := lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num))
        (by exact_mod_cast hn3)
      simpa using Real.log_lt_log (Real.exp_pos 1) hexp
    have h1 : (n : ℝ) ^ 2 * Real.log ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 * (Real.log (n : ℝ) + 1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_diff (by positivity)
    have h2 : (n : ℝ) ^ 2 * (Real.log (n : ℝ) + 1 / (n : ℝ)) = (n : ℝ) ^ 2 * Real.log (n : ℝ) + n := by
      field_simp
    have h3 : ((n + 1 : ℕ) : ℝ) ^ 2 * Real.log (n : ℝ) =
        (n : ℝ) ^ 2 * Real.log (n : ℝ) + (2 * (n : ℝ) + 1) * Real.log (n : ℝ) := by
      push_cast; ring
    have h4 : (n : ℝ) ≤ (2 * (n : ℝ) + 1) * Real.log (n : ℝ) := by nlinarith
    linarith

noncomputable def fscale (n : ℕ) : ℝ :=
  (n : ℝ) / Real.sqrt (Real.logb 2 (max 3 (n : ℝ)))

lemma fscale_pos {n : ℕ} (hn : 1 ≤ n) : 0 < fscale n := by
  dsimp [fscale]
  have hmax : (1 : ℝ) < max 3 (n : ℝ) := by norm_num
  have hlog : 0 < Real.logb 2 (max 3 (n : ℝ)) := by
    rw [Real.logb]
    exact div_pos (Real.log_pos hmax) (Real.log_pos (by norm_num))
  positivity

lemma tendsto_log_div_rpow {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ a) atTop (𝓝 0) := by
  have h := (Real.isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
  exact h.comp tendsto_natCast_atTop_atTop

lemma tendsto_sqrt_logb :
    Tendsto (fun n : ℕ => Real.sqrt (Real.logb 2 (max 3 (n : ℝ)))) atTop atTop := by
  refine Real.tendsto_sqrt_atTop.comp ?_
  have h : Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.log 2) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (Real.log_pos (by norm_num))
  refine tendsto_atTop_mono' atTop ?_ h
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [Real.logb, max_eq_right (by exact_mod_cast hn)]

lemma tendsto_fscale : Tendsto fscale atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    tendsto_log_div_rpow (by norm_num)
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (3 / 4 : ℝ) ≤ fscale n := by
    have h1 : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) ≤ Real.log 2 :=
      hlog.eventually (ge_mem_nhds (Real.log_pos (by norm_num)))
    filter_upwards [h1, eventually_ge_atTop 3] with n hn_log hn3
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlb : Real.logb 2 (max 3 (n : ℝ)) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.logb, max_eq_right (by exact_mod_cast hn3), div_le_iff₀ hlog2]
      calc Real.log (n : ℝ) = (Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) := by
            field_simp
        _ ≤ Real.log 2 * (n : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hn_log (by positivity)
        _ = (n : ℝ) ^ (1 / 2 : ℝ) * Real.log 2 := mul_comm _ _
    have hsqrt : Real.sqrt (Real.logb 2 (max 3 (n : ℝ))) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ))]
      refine Real.sqrt_le_sqrt ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      norm_num
      exact hlb
    have hsqrt_pos : 0 < Real.sqrt (Real.logb 2 (max 3 (n : ℝ))) := by
      rw [Real.logb, max_eq_right (by exact_mod_cast hn3)]
      exact Real.sqrt_pos.mpr (div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) hlog2)
    dsimp [fscale]
    calc (n : ℝ) ^ (3 / 4 : ℝ)
        = (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) := by
          rw [eq_div_iff (by positivity), ← Real.rpow_add hn_pos]
          norm_num
      _ ≤ (n : ℝ) / Real.sqrt (Real.logb 2 (max 3 (n : ℝ))) :=
          div_le_div_of_nonneg_left hn_pos.le hsqrt_pos hsqrt
  exact tendsto_atTop_mono' atTop hev ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)

lemma tendsto_scale_div_fscale :
    Tendsto (fun n : ℕ => (scale n : ℝ) / fscale n) atTop (𝓝 1) := by
  have h1 : ∀ᶠ n : ℕ in atTop, 1 - 1 / fscale n ≤ (scale n : ℝ) / fscale n := by
    filter_upwards [tendsto_fscale.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hfn hn
    have hfpos : 0 < fscale n := fscale_pos hn
    have hsc : fscale n - 1 ≤ (scale n : ℝ) := by
      have hfloor : fscale n - 1 < (⌊fscale n⌋₊ : ℝ) := Nat.sub_one_lt_floor (fscale n)
      have hle : (⌊fscale n⌋₊ : ℝ) ≤ (scale n : ℝ) := by
        exact_mod_cast le_max_right 1 ⌊fscale n⌋₊
      linarith
    calc 1 - 1 / fscale n = (fscale n - 1) / fscale n := by field_simp
      _ ≤ (scale n : ℝ) / fscale n := div_le_div_of_nonneg_right hsc hfpos.le
  have h2 : ∀ᶠ n : ℕ in atTop, (scale n : ℝ) / fscale n ≤ 1 := by
    filter_upwards [tendsto_fscale.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hfn hn
    have hfpos : 0 < fscale n := fscale_pos hn
    have hsc : (scale n : ℝ) ≤ fscale n := by
      dsimp [scale]
      push_cast
      exact max_le hfn (Nat.floor_le hfpos.le)
    exact (div_le_one hfpos).mpr hsc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds h1 h2
  simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_fscale)

lemma tendsto_scale_div_n :
    Tendsto (fun n : ℕ => (scale n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have heq : ∀ᶠ n : ℕ in atTop,
      (scale n : ℝ) / (n : ℝ) = ((scale n : ℝ) / fscale n) * (Real.sqrt (Real.logb 2 (max 3 (n : ℝ))))⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    dsimp [fscale]
    field_simp
  rw [tendsto_congr' heq]
  simpa using tendsto_scale_div_fscale.mul (tendsto_inv_atTop_zero.comp tendsto_sqrt_logb)

lemma eventually_expected_div_fscale_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, expected n / fscale n ≤ 1 + ε := by
  let ε' := min ε (1 / 2)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  let c := 1 + ε' / 2
  have hc : 1 < c := by linarith
  let α := 1 / c ^ 2
  have hα_pos : 0 < α := by positivity
  have hα_lt : α < 1 := by
    dsimp [α]
    rw [div_lt_one (by positivity)]
    nlinarith
  let β := (1 - α) / 2
  have hβ_pos : 0 < β := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlim1 : Tendsto (fun n : ℕ =>
      (4 / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ) ^ β) *
        ((Real.log (n : ℝ) + 1) / (n : ℝ) ^ β)) atTop (𝓝 0) := by
    have hA : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ β) atTop (𝓝 0) :=
      tendsto_log_div_rpow hβ_pos
    have hB : Tendsto (fun n : ℕ => (Real.log (n : ℝ) + 1) / (n : ℝ) ^ β) atTop (𝓝 0) := by
      have heq : (fun n : ℕ => (Real.log (n : ℝ) + 1) / (n : ℝ) ^ β) =
          (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ β + ((n : ℝ) ^ β)⁻¹) := by
        ext n; rw [add_div, one_div]
      rw [heq]
      simpa using hA.add ((tendsto_rpow_atTop hβ_pos).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa using (tendsto_const_nhds.mul hA).mul hB
  have hev_rat : ∀ᶠ n : ℕ in atTop,
      (4 / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ) ^ β) *
        ((Real.log (n : ℝ) + 1) / (n : ℝ) ^ β) ≤ 1 :=
    hlim1.eventually (ge_mem_nhds (by norm_num))
  have hev_finv : ∀ᶠ n : ℕ in atTop, 2 / fscale n ≤ ε' / 2 :=
    (tendsto_const_nhds.div_atTop tendsto_fscale).eventually (ge_mem_nhds (by linarith))
  have hev_sqrt : ∀ᶠ n : ℕ in atTop, 4 ≤ Real.sqrt (Real.logb 2 (max 3 (n : ℝ))) :=
    tendsto_sqrt_logb.eventually_ge_atTop 4
  have hev_f2 : ∀ᶠ n : ℕ in atTop, 2 ≤ fscale n :=
    tendsto_fscale.eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop 3, hev_rat, hev_finv, hev_sqrt, hev_f2] with
    n hn3 hrat hf_inv hsqrt hf2
  have hn_pos : (0 : ℝ) < n := by positivity
  have hfpos : 0 < fscale n := fscale_pos (by omega)
  let k : ℕ := ⌈c * fscale n⌉₊
  have hk_ge_f : fscale n ≤ (k : ℝ) := by
    have hle : c * fscale n ≤ (k : ℝ) := Nat.le_ceil _
    nlinarith
  have hk2 : 2 ≤ k := by
    have : (2 : ℝ) ≤ (k : ℝ) := hf2.trans hk_ge_f
    exact_mod_cast this
  have hk_le : (k : ℝ) ≤ c * fscale n + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hk_le_n : (k : ℝ) + 1 ≤ n := by
    have hc_le : c ≤ 2 := by
      have : ε' ≤ 1 / 2 := min_le_right _ _
      linarith
    have hfs : fscale n ≤ (n : ℝ) / 4 := by
      dsimp [fscale]
      exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hsqrt
    have : (n : ℝ) ≥ 3 := by exact_mod_cast hn3
    have h2 : c * fscale n + 2 ≤ 2 * ((n : ℝ) / 4) + 2 := by nlinarith
    linarith
  have hmax : max (3 : ℝ) n = n := max_eq_right (by exact_mod_cast hn3)
  have hlb_pos : 0 < Real.logb 2 (n : ℝ) := by
    rw [Real.logb]; exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) hlog2_pos
  have hexp_bound : expected n ≤ (k : ℝ) + 1 := by
    refine (expected_le_of_k hk2).trans ?_
    have h1 : (k + 1 : ℝ) ^ n ≤ Real.exp ((n : ℝ) * Real.log (n : ℝ)) := by
      calc (k + 1 : ℝ) ^ n ≤ (n : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hk_le_n n
        _ = Real.exp ((n : ℝ) * Real.log (n : ℝ)) := by
            rw [Real.exp_nat_mul, Real.exp_log hn_pos]
    have h2 : Real.exp (-(((n : ℝ) / k) ^ 2 * Real.log 2)) ≥ (n : ℝ) ^ (-α) := by
      have hnk : (n : ℝ) / k ≤ Real.sqrt (Real.logb 2 (n : ℝ)) / c := by
        have hce : c * fscale n ≤ k := Nat.le_ceil _
        dsimp [fscale] at hce
        rw [hmax] at hce
        have hsqrt_pos : 0 < Real.sqrt (Real.logb 2 (n : ℝ)) := Real.sqrt_pos.mpr hlb_pos
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc (n : ℝ) * c = c * ((n : ℝ) / Real.sqrt (Real.logb 2 (n : ℝ))) * Real.sqrt (Real.logb 2 (n : ℝ)) := by
              field_simp
          _ ≤ (k : ℝ) * Real.sqrt (Real.logb 2 (n : ℝ)) := mul_le_mul_of_nonneg_right hce hsqrt_pos.le
      have hsq : ((n : ℝ) / k) ^ 2 ≤ Real.logb 2 (n : ℝ) / c ^ 2 := by
        calc ((n : ℝ) / k) ^ 2 ≤ (Real.sqrt (Real.logb 2 (n : ℝ)) / c) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hnk 2
          _ = Real.logb 2 (n : ℝ) / c ^ 2 := by rw [div_pow, Real.sq_sqrt hlb_pos.le]
      have hmul : ((n : ℝ) / k) ^ 2 * Real.log 2 ≤ α * Real.log (n : ℝ) := by
        calc ((n : ℝ) / k) ^ 2 * Real.log 2 ≤ (Real.logb 2 (n : ℝ) / c ^ 2) * Real.log 2 :=
              mul_le_mul_of_nonneg_right hsq hlog2_pos.le
          _ = α * Real.log (n : ℝ) := by
              dsimp [α]; rw [Real.logb]; field_simp
      rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) (-α)]
      exact Real.exp_le_exp.mpr (by linarith)
    have hkk : (fscale n) ^ 2 / 4 ≤ (k * (k - 1) : ℝ) / 2 := by
      have hk1 : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      nlinarith
    have hfs_sq : (fscale n) ^ 2 = (n : ℝ) ^ 2 / Real.logb 2 (n : ℝ) := by
      dsimp [fscale]
      rw [hmax, div_pow, Real.sq_sqrt hlb_pos.le]
    have hpow_ge : (n : ℝ) * Real.log (n : ℝ) + n ≤
        ((k * (k - 1) : ℝ) / 2) * Real.exp (-(((n : ℝ) / k) ^ 2 * Real.log 2)) := by
      have h3 : (n : ℝ) ^ (2 - α) / (4 * Real.logb 2 (n : ℝ)) ≤
          ((k * (k - 1) : ℝ) / 2) * Real.exp (-(((n : ℝ) / k) ^ 2 * Real.log 2)) := by
        have hmul := mul_le_mul (hfs_sq ▸ hkk) h2 (by positivity) (by positivity)
        refine le_trans ?_ hmul
        have hpow2 : (n : ℝ) ^ 2 * (n : ℝ) ^ (-α) = (n : ℝ) ^ (2 - α) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]
          congr 1; ring
        rw [div_mul_div_comm, hpow2, mul_comm (4 : ℝ) (Real.logb 2 (n : ℝ))]
      refine le_trans ?_ h3
      rw [le_div_iff₀ (by positivity)]
      have h1a : (n : ℝ) ^ (1 - α) = (n : ℝ) ^ β * (n : ℝ) ^ β := by
        rw [← Real.rpow_add hn_pos]
        congr 1; dsimp [β]; ring
      have h1b : (n : ℝ) ^ (2 - α) = (n : ℝ) * (n : ℝ) ^ (1 - α) := by
        calc (n : ℝ) ^ (2 - α) = (n : ℝ) ^ (1 + (1 - α)) := by congr 1; ring
          _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 - α) := Real.rpow_add hn_pos _ _
          _ = (n : ℝ) * (n : ℝ) ^ (1 - α) := by rw [Real.rpow_one]
      have hrat2 : (4 / Real.log 2) * Real.log (n : ℝ) * (Real.log (n : ℝ) + 1) ≤ (n : ℝ) ^ (1 - α) := by
        have hb_pos : 0 < (n : ℝ) ^ β := by positivity
        rw [h1a]
        have hcalc : (4 / Real.log 2) * Real.log (n : ℝ) * (Real.log (n : ℝ) + 1) =
            ((4 / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ) ^ β) *
              ((Real.log (n : ℝ) + 1) / (n : ℝ) ^ β)) * ((n : ℝ) ^ β * (n : ℝ) ^ β) := by
          field_simp
        rw [hcalc]
        exact mul_le_of_le_one_left (by positivity) hrat
      rw [h1b]
      calc ((n : ℝ) * Real.log (n : ℝ) + n) * (4 * Real.logb 2 (n : ℝ))
          = (n : ℝ) * ((4 / Real.log 2) * Real.log (n : ℝ) * (Real.log (n : ℝ) + 1)) := by
              rw [Real.logb]; ring
        _ ≤ (n : ℝ) * (n : ℝ) ^ (1 - α) := mul_le_mul_of_nonneg_left hrat2 hn_pos.le
    have hprod_le1 : (n : ℝ) * ((k + 1 : ℝ) ^ n *
        Real.exp (-((k * (k - 1) : ℝ) / 2) * Real.exp (-(((n : ℝ) / k) ^ 2 * Real.log 2)))) ≤ 1 := by
      have hexp_le_neg : Real.exp (-((k * (k - 1) : ℝ) / 2) * Real.exp (-(((n : ℝ) / k) ^ 2 * Real.log 2))) ≤
          Real.exp (-((n : ℝ) * Real.log (n : ℝ) + n)) := by
        rw [Real.exp_le_exp]
        linarith
      calc (n : ℝ) * ((k + 1 : ℝ) ^ n *
            Real.exp (-((k * (k - 1) : ℝ) / 2) * Real.exp (-(((n : ℝ) / k) ^ 2 * Real.log 2))))
          ≤ (n : ℝ) * (Real.exp ((n : ℝ) * Real.log (n : ℝ)) * Real.exp (-((n : ℝ) * Real.log (n : ℝ) + n))) := by
              refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
              exact mul_le_mul h1 hexp_le_neg (Real.exp_pos _).le (by positivity)
        _ = (n : ℝ) * Real.exp (-n) := by
              rw [mul_assoc, ← Real.exp_add]
              congr 2; ring_nf
        _ ≤ Real.exp n * Real.exp (-n) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              linarith [Real.add_one_le_exp (n : ℝ)]
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  calc expected n / fscale n ≤ ((k : ℝ) + 1) / fscale n :=
        div_le_div_of_nonneg_right hexp_bound hfpos.le
    _ ≤ (c * fscale n + 2) / fscale n := by
        refine div_le_div_of_nonneg_right (by linarith) hfpos.le
    _ = c + 2 / fscale n := by field_simp
    _ ≤ 1 + ε' := by linarith
    _ ≤ 1 + ε := by linarith

lemma tendsto_poly_div_two_pow :
    Tendsto (fun t : ℕ => (2 * (t : ℝ) + 16) * ((2 : ℝ) ^ t)⁻¹) atTop (𝓝 0) := by
  have hsq : ∀ t : ℕ, 6 ≤ t → t * t ≤ 2 ^ t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have : (k + 1) * (k + 1) ≤ 2 * (k * k) := by nlinarith
      calc (k + 1) * (k + 1) ≤ 2 * (k * k) := this
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by ring
  have hle : ∀ᶠ t : ℕ in atTop, 0 ≤ (2 * (t : ℝ) + 16) * ((2 : ℝ) ^ t)⁻¹ ∧
      (2 * (t : ℝ) + 16) * ((2 : ℝ) ^ t)⁻¹ ≤ 2 / (t : ℝ) + 16 / (t : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop 6] with t ht
    have ht_pos : (0 : ℝ) < t := by positivity
    refine ⟨by positivity, ?_⟩
    have hpow : (t : ℝ) ^ 2 ≤ (2 : ℝ) ^ t := by
      have := hsq t ht
      exact_mod_cast (by simpa [sq] using this)
    have hinv : ((2 : ℝ) ^ t)⁻¹ ≤ ((t : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) hpow
    calc (2 * (t : ℝ) + 16) * ((2 : ℝ) ^ t)⁻¹
        ≤ (2 * (t : ℝ) + 16) * ((t : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 2 / (t : ℝ) + 16 / (t : ℝ) ^ 2 := by field_simp
  have hlim : Tendsto (fun t : ℕ => 2 / (t : ℝ) + 16 / (t : ℝ) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℕ => 2 / (t : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun t : ℕ => 16 / (t : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
    simpa using h1.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hev := hle.mono fun _ h => h.1) (hev' := hle.mono fun _ h => h.2)

lemma eventually_le_expected_div_fscale {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1 - ε ≤ expected n / fscale n := by
  let ε' := min ε (1 / 2)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  let δ := ε' / 4
  have hδ : 0 < δ := by linarith
  let t (n : ℕ) : ℕ := ⌈(1 + δ) * Real.sqrt (Real.logb 2 (max 3 (n : ℝ)))⌉₊
  have ht_atTop : Tendsto t atTop atTop := by
    refine tendsto_nat_ceil_atTop.comp ?_
    exact Tendsto.const_mul_atTop (by linarith) tendsto_sqrt_logb
  have hterm1 : Tendsto (fun n : ℕ => (2 * (t n : ℝ) + 16) * ((2 : ℝ) ^ (t n))⁻¹) atTop (𝓝 0) :=
    tendsto_poly_div_two_pow.comp ht_atTop
  have hterm2 : Tendsto (fun n : ℕ => ((n / t n : ℕ) : ℝ) * ((2 : ℝ) ^ (t n * t n))⁻¹) atTop (𝓝 0) := by
    have hpow_lim : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - (1 + δ) ^ 2)) atTop (𝓝 0) := by
      have hneg : 1 - (1 + δ) ^ 2 < 0 := by nlinarith
      exact (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop |>.congr
        fun n => by congr 1; ring
    have hev : ∀ᶠ n : ℕ in atTop, 0 ≤ ((n / t n : ℕ) : ℝ) * ((2 : ℝ) ^ (t n * t n))⁻¹ ∧
        ((n / t n : ℕ) : ℝ) * ((2 : ℝ) ^ (t n * t n))⁻¹ ≤ (n : ℝ) ^ (1 - (1 + δ) ^ 2) := by
      filter_upwards [eventually_ge_atTop 3, ht_atTop.eventually_ge_atTop 1] with n hn3 ht1
      refine ⟨by positivity, ?_⟩
      have hn_pos : (0 : ℝ) < n := by positivity
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hmax : max (3 : ℝ) n = n := max_eq_right (by exact_mod_cast hn3)
      have hlb_nn : 0 ≤ Real.logb 2 (n : ℝ) := by
        rw [Real.logb]; exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) hlog2_pos.le
      have ht_ge : (1 + δ) * Real.sqrt (Real.logb 2 (n : ℝ)) ≤ (t n : ℝ) := by
        simpa [t, hmax] using Nat.le_ceil ((1 + δ) * Real.sqrt (Real.logb 2 (max 3 (n : ℝ))))
      have htsq : (1 + δ) ^ 2 * Real.logb 2 (n : ℝ) ≤ (t n * t n : ℝ) := by
        have hsq := pow_le_pow_left₀ (by positivity) ht_ge 2
        rw [mul_pow, Real.sq_sqrt hlb_nn] at hsq
        linarith
      have h2pow : (n : ℝ) ^ ((1 + δ) ^ 2) ≤ (2 : ℝ) ^ (t n * t n) := by
        rw [Real.rpow_def_of_pos hn_pos]
        have h2 : (2 : ℝ) ^ (t n * t n) = Real.exp ((t n * t n : ℝ) * Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
          norm_cast
        rw [h2, Real.exp_le_exp]
        calc Real.log (n : ℝ) * (1 + δ) ^ 2 = ((1 + δ) ^ 2 * Real.logb 2 (n : ℝ)) * Real.log 2 := by
              rw [Real.logb]; field_simp
          _ ≤ (t n * t n : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right htsq hlog2_pos.le
      have hinv : ((2 : ℝ) ^ (t n * t n))⁻¹ ≤ ((n : ℝ) ^ ((1 + δ) ^ 2))⁻¹ :=
        inv_anti₀ (by positivity) h2pow
      have hdiv_le : ((n / t n : ℕ) : ℝ) ≤ n := by
        exact_mod_cast Nat.div_le_self n (t n)
      calc ((n / t n : ℕ) : ℝ) * ((2 : ℝ) ^ (t n * t n))⁻¹
          ≤ (n : ℝ) * ((n : ℝ) ^ ((1 + δ) ^ 2))⁻¹ := mul_le_mul hdiv_le hinv (by positivity) hn_pos.le
        _ = (n : ℝ) ^ (1 - (1 + δ) ^ 2) := by
            rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_one (n : ℝ) |>.symm]
            calc (n : ℝ) * (n : ℝ) ^ (-((1 + δ) ^ 2))
                = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-((1 + δ) ^ 2)) := by rw [Real.rpow_one]
              _ = (n : ℝ) ^ (1 + -((1 + δ) ^ 2)) := (Real.rpow_add hn_pos _ _).symm
              _ = (n : ℝ) ^ (1 - (1 + δ) ^ 2) := by congr 1; ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_lim
      (hev := hev.mono fun _ h => h.1) (hev' := hev.mono fun _ h => h.2)
  have hfactor : Tendsto (fun n : ℕ =>
      1 - (2 * (t n : ℝ) + 16) * ((2 : ℝ) ^ (t n))⁻¹ -
        ((n / t n : ℕ) : ℝ) * ((2 : ℝ) ^ (t n * t n))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub hterm1).sub hterm2
  have hev_fac : ∀ᶠ n : ℕ in atTop,
      1 - ε' / 2 ≤ 1 - (2 * (t n : ℝ) + 16) * ((2 : ℝ) ^ (t n))⁻¹ -
        ((n / t n : ℕ) : ℝ) * ((2 : ℝ) ^ (t n * t n))⁻¹ :=
    hfactor.eventually (le_mem_nhds (by linarith))
  have hm_lim : Tendsto (fun n : ℕ =>
      Real.sqrt (Real.logb 2 (max 3 (n : ℝ))) / (t n : ℝ) - 1 / fscale n)
      atTop (𝓝 (1 / (1 + δ))) := by
    have hinv_t : Tendsto (fun n : ℕ => (t n : ℝ) / Real.sqrt (Real.logb 2 (max 3 (n : ℝ))))
        atTop (𝓝 (1 + δ)) := by
      have h1 : ∀ᶠ n : ℕ in atTop,
          1 + δ ≤ (t n : ℝ) / Real.sqrt (Real.logb 2 (max 3 (n : ℝ))) := by
        filter_upwards [tendsto_sqrt_logb.eventually_ge_atTop 1] with n hsq
        rw [le_div_iff₀ (by linarith)]
        exact Nat.le_ceil _
      have h2 : ∀ᶠ n : ℕ in atTop,
          (t n : ℝ) / Real.sqrt (Real.logb 2 (max 3 (n : ℝ))) ≤
            1 + δ + 1 / Real.sqrt (Real.logb 2 (max 3 (n : ℝ))) := by
        filter_upwards [tendsto_sqrt_logb.eventually_ge_atTop 1] with n hsq
        have hlt : (t n : ℝ) ≤ (1 + δ) * Real.sqrt (Real.logb 2 (max 3 (n : ℝ))) + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        calc (t n : ℝ) / Real.sqrt (Real.logb 2 (max 3 (n : ℝ)))
            ≤ ((1 + δ) * Real.sqrt (Real.logb 2 (max 3 (n : ℝ))) + 1) /
                Real.sqrt (Real.logb 2 (max 3 (n : ℝ))) :=
              div_le_div_of_nonneg_right hlt (by linarith)
          _ = 1 + δ + 1 / Real.sqrt (Real.logb 2 (max 3 (n : ℝ))) := by
              have hne : Real.sqrt (Real.logb 2 (max 3 (n : ℝ))) ≠ 0 := by linarith
              field_simp
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ h1 h2
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_sqrt_logb)
    have hrecip : Tendsto (fun n : ℕ => Real.sqrt (Real.logb 2 (max 3 (n : ℝ))) / (t n : ℝ))
        atTop (𝓝 (1 / (1 + δ))) := by
      simpa using (hinv_t.inv₀ (by positivity)).congr fun n => inv_div _ _
    simpa using hrecip.sub (tendsto_const_nhds.div_atTop tendsto_fscale)
  have h1_lt : 1 - ε' / 2 < 1 / (1 + δ) := by
    rw [lt_div_iff₀ (by linarith)]
    have : ε' ≤ 1 / 2 := min_le_right _ _
    dsimp [δ]
    nlinarith
  have hev_m : ∀ᶠ n : ℕ in atTop,
      1 - ε' / 2 ≤ Real.sqrt (Real.logb 2 (max 3 (n : ℝ))) / (t n : ℝ) - 1 / fscale n :=
    hm_lim.eventually (le_mem_nhds h1_lt)
  filter_upwards [eventually_ge_atTop 1, ht_atTop.eventually_ge_atTop 2, hev_fac, hev_m] with
    n hn1 ht2 hfac hm
  have hfpos : 0 < fscale n := fscale_pos hn1
  have ht_pos : (0 : ℝ) < t n := by positivity
  have hm_ge : 1 - ε' / 2 ≤ ((n / t n : ℕ) : ℝ) / fscale n := by
    have hdiv : (n : ℝ) / (t n : ℝ) - 1 ≤ ((n / t n : ℕ) : ℝ) := by
      have hlt : n < (n / t n + 1) * t n := Nat.lt_div_mul_add (by omega)
      have hltr : (n : ℝ) < ((n / t n : ℕ) : ℝ) * (t n : ℝ) + (t n : ℝ) := by
        have : ((n : ℝ)) < (((n / t n + 1) * t n : ℕ) : ℝ) := by exact_mod_cast hlt
        push_cast at this
        linarith
      rw [sub_le_iff_le_add, div_le_iff₀ ht_pos]
      linarith
    have hdiv2 : ((n : ℝ) / (t n : ℝ) - 1) / fscale n =
        Real.sqrt (Real.logb 2 (max 3 (n : ℝ))) / (t n : ℝ) - 1 / fscale n := by
      dsimp [fscale]
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hsq_ne : Real.sqrt (Real.logb 2 (max 3 (n : ℝ))) ≠ 0 := by
        have := fscale_pos hn1
        dsimp [fscale] at this
        intro h0; rw [h0, div_zero] at this; exact lt_irrefl 0 this
      field_simp
    calc 1 - ε' / 2
        ≤ Real.sqrt (Real.logb 2 (max 3 (n : ℝ))) / (t n : ℝ) - 1 / fscale n := hm
      _ = ((n : ℝ) / (t n : ℝ) - 1) / fscale n := hdiv2.symm
      _ ≤ ((n / t n : ℕ) : ℝ) / fscale n := div_le_div_of_nonneg_right hdiv hfpos.le
  have hlexp := div_le_div_of_nonneg_right (le_expected_of_t (n := n) ht2) hfpos.le
  rw [mul_div_right_comm] at hlexp
  have hnonneg1 : 0 ≤ 1 - ε' / 2 := by
    have : ε' ≤ 1 / 2 := min_le_right _ _
    linarith
  have hprod : (1 - ε' / 2) * (1 - ε' / 2) ≤
      (((n / t n : ℕ) : ℝ) / fscale n) * (1 - (2 * (t n : ℝ) + 16) * ((2 : ℝ) ^ (t n))⁻¹ -
        ((n / t n : ℕ) : ℝ) * ((2 : ℝ) ^ (t n * t n))⁻¹) :=
    mul_le_mul hm_ge hfac hnonneg1 (by positivity)
  have hsq : 1 - ε' ≤ (1 - ε' / 2) * (1 - ε' / 2) := by nlinarith
  linarith

lemma tendsto_expected_div_fscale :
    Tendsto (fun n : ℕ => expected n / fscale n) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (eventually_expected_div_fscale_le (by linarith : 0 < ε / 2))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (eventually_le_expected_div_fscale (by linarith : 0 < ε / 2))
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_378950.main := by
  have h3 : Filter.Tendsto (fun n : ℕ => OMA.S_mo_378950.expected n / (OMA.S_mo_378950.scale n : ℝ))
      Filter.atTop (nhds 1) := by
    have heq : ∀ᶠ n : ℕ in Filter.atTop,
        OMA.S_mo_378950.expected n / (OMA.S_mo_378950.scale n : ℝ) =
          (OMA.S_mo_378950.expected n / Helpers.fscale n) /
            ((OMA.S_mo_378950.scale n : ℝ) / Helpers.fscale n) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hfne : Helpers.fscale n ≠ 0 := (Helpers.fscale_pos hn).ne'
      field_simp
    rw [Filter.tendsto_congr' heq]
    simpa using Helpers.tendsto_expected_div_fscale.div
      Helpers.tendsto_scale_div_fscale one_ne_zero
  have h1 : Filter.Tendsto (fun n : ℕ => OMA.S_mo_378950.expected n / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have heq : ∀ᶠ n : ℕ in Filter.atTop,
        OMA.S_mo_378950.expected n / (n : ℝ) =
          (OMA.S_mo_378950.expected n / (OMA.S_mo_378950.scale n : ℝ)) *
            ((OMA.S_mo_378950.scale n : ℝ) / (n : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hspos : (0 : ℝ) < OMA.S_mo_378950.scale n := by
        dsimp [OMA.S_mo_378950.scale]
        exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
      field_simp
    rw [Filter.tendsto_congr' heq]
    simpa using h3.mul Helpers.tendsto_scale_div_n
  exact ⟨h1, Helpers.monotone_scale, h3⟩
