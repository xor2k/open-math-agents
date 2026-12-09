import OMAStatements.S_mo_19486
import Mathlib

open scoped Polynomial
open OMA.S_mo_19486 Polynomial

namespace OMA_Helpers

section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

abbrev Indep := {s : Setoid V // ∀ a b, s a b → ¬ G.Adj a b}

instance : Finite (Setoid V) :=
  Finite.of_injective (fun s : Setoid V => (s : V → V → Prop))
    (fun a b h => Setoid.ext (fun x y => by
      have h' : (a : V → V → Prop) = b := h
      rw [h']))

noncomputable instance : Fintype (Indep G) := Fintype.ofFinite _

noncomputable def c (s : Setoid V) : ℕ := Nat.card (Quotient s)

noncomputable def P : ℤ[X] := ∑ s : Indep G, descPochhammer ℤ (c s.1)

lemma count (k : ℕ) : numColorings G k = ∑ s : Indep G, k.descFactorial (c s.1) := by
  classical
  let f : (Σ s : Indep G, (Quotient s.1 ↪ Fin k)) → G.Coloring (Fin k) := fun x =>
    SimpleGraph.Coloring.mk (fun v => x.2 (Quotient.mk x.1.1 v))
      (fun {a b} hadj h => x.1.2 a b (Quotient.exact (x.2.injective h)) hadj)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨s, hs⟩, e⟩ ⟨⟨t, ht⟩, e'⟩ h
      have h' : ∀ v, e (Quotient.mk s v) = e' (Quotient.mk t v) := fun v =>
        DFunLike.congr_fun h v
      have hst : s = t := by
        apply Setoid.ext
        intro a b
        constructor
        · intro hab
          apply Quotient.exact
          apply e'.injective
          rw [← h', ← h', Quotient.sound hab]
        · intro hab
          apply Quotient.exact
          apply e.injective
          rw [h', h', Quotient.sound hab]
      subst hst
      have : e = e' := by
        ext q
        induction q using Quotient.ind
        rw [h']
      subst this
      rfl
    · intro col
      refine ⟨⟨⟨Setoid.ker col, fun a b h hadj => col.valid hadj h⟩,
        ⟨Setoid.kerLift col, Setoid.kerLift_injective col⟩⟩, ?_⟩
      ext v
      rfl
  unfold numColorings
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  haveI : Fintype (Quotient s.1) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin, c,
    Nat.card_eq_fintype_card]

lemma P_eval (k : ℕ) : (P G).eval (k : ℤ) = (numColorings G k : ℤ) := by
  rw [count, P, eval_finset_sum]
  push_cast
  exact Finset.sum_congr rfl (fun s _ => descPochhammer_eval_eq_descFactorial ℤ k _)

lemma c_le (s : Setoid V) : c s ≤ Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective (Quotient.mk s) Quotient.mk_surjective

lemma inj_of_c (s : Setoid V) (h : c s = Fintype.card V) :
    Function.Injective (Quotient.mk s) := by
  have := (Nat.bijective_iff_surjective_and_card (Quotient.mk s)).2
    ⟨Quotient.mk_surjective, by rw [← c, h, Nat.card_eq_fintype_card]⟩
  exact this.1

lemma c_bot : c (⊥ : Setoid V) = Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]
  symm
  refine Nat.card_congr (Equiv.ofBijective (Quotient.mk (⊥ : Setoid V)) ⟨?_, Quotient.mk_surjective⟩)
  intro a b h
  exact Quotient.exact h

lemma eq_bot_iff_c (s : Setoid V) : c s = Fintype.card V ↔ s = ⊥ := by
  constructor
  · intro h
    refine le_antisymm ?_ bot_le
    intro a b hab
    exact inj_of_c s h (Quotient.sound hab)
  · rintro rfl
    exact c_bot

def bot : Indep G := ⟨⊥, fun a b h hadj => by
  have h' : a = b := h
  exact G.ne_of_adj hadj h'⟩

lemma P_monic_deg : (P G).Monic ∧ (P G).natDegree = Fintype.card V := by
  classical
  have hsplit : P G = descPochhammer ℤ (Fintype.card V)
      + ∑ s ∈ Finset.univ.erase (bot G), descPochhammer ℤ (c s.1) := by
    rw [P, ← Finset.add_sum_erase _ _ (Finset.mem_univ (bot G))]
    simp only [bot, c_bot]
  have hdeg : (∑ s ∈ Finset.univ.erase (bot G), descPochhammer ℤ (c s.1)).degree
      < (descPochhammer ℤ (Fintype.card V)).degree := by
    rw [degree_eq_natDegree (monic_descPochhammer ℤ _).ne_zero, descPochhammer_natDegree]
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro s hs
    rw [degree_eq_natDegree (monic_descPochhammer ℤ _).ne_zero, descPochhammer_natDegree]
    have hne : c s.1 ≠ Fintype.card V := by
      intro h
      rw [eq_bot_iff_c] at h
      exact (Finset.mem_erase.1 hs).1 (Subtype.ext h)
    exact_mod_cast lt_of_le_of_ne (c_le s.1) hne
  rw [hsplit]
  refine ⟨(monic_descPochhammer ℤ _).add_of_left hdeg, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt hdeg, descPochhammer_natDegree]

lemma desc_next (n : ℕ) : (descPochhammer ℤ n).nextCoeff = -(∑ i ∈ Finset.range n, (i:ℤ)) := by
  induction n with
  | zero => simp [nextCoeff]
  | succ n ih =>
    have hX : (X - (n : ℤ[X])) = X - C (n:ℤ) := by simp
    rw [descPochhammer_succ_right, hX,
      (monic_descPochhammer ℤ n).nextCoeff_mul (monic_X_sub_C _), ih, nextCoeff_X_sub_C,
      Finset.sum_range_succ]
    ring

def f1 (a b : V) : Setoid V := Setoid.ker (Function.update id b a)

lemma f1_rel (a b : V) (hab : a ≠ b) : f1 a b a b := by
  change Function.update id b a a = Function.update id b a b
  simp [Function.update_of_ne hab]

lemma f1_cases (a b x y : V) (h : f1 a b x y) :
    x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  change Function.update id b a x = Function.update id b a y at h
  by_cases hx : x = b <;> by_cases hy : y = b
  · exact Or.inl (hx.trans hy.symm)
  · subst hx
    rw [Function.update_self, Function.update_of_ne hy] at h
    exact Or.inr (Or.inr ⟨rfl, h.symm⟩)
  · subst hy
    rw [Function.update_self, Function.update_of_ne hx] at h
    exact Or.inr (Or.inl ⟨h, rfl⟩)
  · rw [Function.update_of_ne hx, Function.update_of_ne hy] at h
    exact Or.inl h

lemma c_f1 (a b : V) (hab : a ≠ b) : c (f1 a b) = Fintype.card V - 1 := by
  have hr : Set.range (Function.update id b a) = {x | x ≠ b} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      by_cases hy : y = b
      · subst hy
        simpa using hab
      · simpa [Function.update_of_ne hy] using hy
    · intro hx
      exact ⟨x, by rw [Function.update_of_ne hx]; rfl⟩
  unfold c f1
  rw [Nat.card_congr (Setoid.quotientKerEquivRange _), hr]
  rw [Nat.card_eq_fintype_card]
  exact Set.card_ne_eq b

lemma count_pred [DecidableRel G.Adj] (hN : 1 ≤ Fintype.card V) :
    (Finset.univ.filter (fun s : Indep G => c s.1 = Fintype.card V - 1)).card
      = Gᶜ.edgeFinset.card := by
  classical
  symm
  have key : ∀ e ∈ Gᶜ.edgeFinset, ∃ s : Indep G, ∃ a b, a ≠ b ∧ e = s(a, b) ∧ s.1 = f1 a b := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj] at he
      refine ⟨⟨f1 a b, ?_⟩, a, b, he.1, rfl, rfl⟩
      intro x y h hadj
      rcases f1_cases a b x y h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact G.ne_of_adj hadj h
      · exact he.2 hadj
      · exact he.2 hadj.symm
  choose g a b hab he hg using key
  refine Finset.card_bij g ?_ ?_ ?_
  · intro e h
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hg e h, c_f1 _ _ (hab e h)]
  · intro e1 h1 e2 h2 h
    have hr : f1 (a e2 h2) (b e2 h2) (a e1 h1) (b e1 h1) := by
      rw [← hg e2 h2, ← h, hg e1 h1]
      exact f1_rel _ _ (hab e1 h1)
    refine (he e1 h1).trans (Eq.trans ?_ (he e2 h2).symm)
    rcases f1_cases _ _ _ _ hr with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact absurd h (hab e1 h1)
    · rw [h, h']
    · rw [h, h', Sym2.eq_swap]
  · intro s hs
    rw [Finset.mem_filter] at hs
    have hni : ¬ Function.Injective (Quotient.mk s.1) := by
      intro hi
      have : c s.1 = Fintype.card V := by
        rw [← Nat.card_eq_fintype_card]
        exact (Nat.card_congr (Equiv.ofBijective _ ⟨hi, Quotient.mk_surjective⟩)).symm
      omega
    rw [Function.not_injective_iff] at hni
    obtain ⟨x, y, hxy, hne⟩ := hni
    have hsxy : s.1 x y := Quotient.exact hxy
    have hle : ∀ u v, f1 x y u v → s.1 u v := by
      intro u v h
      rcases f1_cases x y u v h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · subst h; exact s.1.refl' _
      · exact hsxy
      · exact s.1.symm' hsxy
    let q : Quotient (f1 x y) → Quotient s.1 := Quotient.map' id hle
    have hq : Function.Surjective q := by
      intro z
      induction z using Quotient.ind with
      | _ v => exact ⟨Quotient.mk _ v, rfl⟩
    have hqb := (Nat.bijective_iff_surjective_and_card q).2 ⟨hq, by
      change c (f1 x y) = c s.1
      rw [c_f1 x y hne, hs.2]⟩
    have hs1 : s.1 = f1 x y := by
      apply Setoid.ext
      intro u v
      constructor
      · intro h
        have : q (Quotient.mk _ u) = q (Quotient.mk _ v) := Quotient.sound h
        exact Quotient.exact (hqb.1 this)
      · exact hle u v
    have hmem : s(x, y) ∈ Gᶜ.edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj]
      exact ⟨hne, s.2 x y hsxy⟩
    refine ⟨s(x, y), hmem, Subtype.ext ?_⟩
    rw [hg _ hmem, hs1]
    have hr : f1 x y (a _ hmem) (b _ hmem) := by
      have h := he _ hmem
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact f1_rel _ _ hne
      · rw [← h1, ← h2]; exact (f1 x y).symm' (f1_rel _ _ hne)
    have h := he _ hmem
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
    · rw [← h1, ← h2]
      apply Setoid.ext
      intro u v
      unfold f1
      have key : ∀ p r : V, p ≠ r → ∀ u v, f1 p r u v → f1 r p u v := by
        intro p r hpr u v h
        rcases f1_cases p r u v h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · subst h; exact (f1 _ _).refl' _
        · exact (f1 _ _).symm' (f1_rel _ _ hpr.symm)
        · exact f1_rel _ _ hpr.symm
      exact ⟨key y x hne.symm u v, key x y hne u v⟩

lemma P_coeff [DecidableRel G.Adj] (hN : 1 ≤ Fintype.card V) :
    (P G).coeff (Fintype.card V - 1) = -(G.edgeFinset.card : ℤ) := by
  classical
  have hterm : ∀ s : Indep G, (descPochhammer ℤ (c s.1)).coeff (Fintype.card V - 1)
      = (if s = bot G then -((Fintype.card V).choose 2 : ℤ) else 0)
        + (if c s.1 = Fintype.card V - 1 then 1 else 0) := by
    intro s
    by_cases h : s = bot G
    · have hc : c s.1 = Fintype.card V := by rw [h]; exact c_bot
      rw [if_pos h, if_neg (by omega), add_zero, hc]
      have := desc_next (Fintype.card V)
      rw [nextCoeff, descPochhammer_natDegree, if_neg (by omega)] at this
      rw [this, Nat.choose_two_right, ← Finset.sum_range_id]
      push_cast
      rfl
    · have hne : c s.1 ≠ Fintype.card V := by
        intro h'
        rw [eq_bot_iff_c] at h'
        exact h (Subtype.ext h')
      have hle := c_le s.1
      rw [if_neg h, zero_add]
      split_ifs with h2
      · rw [← h2]
        have := (monic_descPochhammer ℤ (c s.1)).coeff_natDegree
        rwa [descPochhammer_natDegree] at this
      · apply coeff_eq_zero_of_natDegree_lt
        rw [descPochhammer_natDegree]
        omega
  rw [P, finset_sum_coeff, Finset.sum_congr rfl (fun s _ => hterm s), Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ (bot G), if_pos (Finset.mem_univ _), Finset.sum_boole,
    count_pred G hN]
  have h : G.edgeFinset.card + Gᶜ.edgeFinset.card = (Fintype.card V).choose 2 := by
    rw [← Finset.card_union_of_disjoint (SimpleGraph.disjoint_edgeFinset.2 disjoint_compl_right),
      ← SimpleGraph.edgeFinset_sup, ← SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    congr 1
    ext e
    simp only [SimpleGraph.mem_edgeFinset, sup_compl_eq_top]
  rw [← h]
  push_cast
  ring

end

lemma rook_adj (n m : ℕ) (a b : Fin n × Fin m) :
    (rookGraph n m).Adj a b ↔ (a.1 ≠ b.1 ∧ a.2 = b.2) ∨ (a.2 ≠ b.2 ∧ a.1 = b.1) := by
  simp [rookGraph, SimpleGraph.boxProd_adj]

lemma rook_edges (n m : ℕ) [DecidableRel (rookGraph n m).Adj] :
    (rookGraph n m).edgeFinset.card = n * m * (n + m - 2) / 2 := by
  classical
  have h := (rookGraph n m).sum_degrees_eq_twice_card_edges
  have hd : ∀ v, (rookGraph n m).degree v = n + m - 2 := by
    intro v
    have := SimpleGraph.degree_boxProd (G := (⊤ : SimpleGraph (Fin n)))
      (H := (⊤ : SimpleGraph (Fin m))) v
    simp only [SimpleGraph.complete_graph_degree, Fintype.card_fin] at this
    have h1 := v.1.isLt
    have h2 := v.2.isLt
    have e : n + m - 2 = (n - 1) + (m - 1) := by omega
    rw [e, ← this]
    unfold rookGraph
    convert rfl
  simp only [hd, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul] at h
  omega

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_19486.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n m
    let f : Fin n × Fin m → (completeBipartiteGraph (Fin n) (Fin m)).edgeSet := fun p =>
      ⟨s(Sum.inl p.1, Sum.inr p.2), by simp⟩
    have hf : Function.Bijective f := by
      constructor
      · intro p q h
        have h' := congrArg Subtype.val h
        simp only [f, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_self,
          or_false] at h'
        exact Prod.ext h'.1 h'.2
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y =>
          rcases x with i | j <;> rcases y with i' | j'
          · simp at he
          · exact ⟨(i, j'), rfl⟩
          · exact ⟨(i', j), Subtype.ext Sym2.eq_swap⟩
          · simp at he
    let e := Equiv.ofBijective f hf
    refine ⟨SimpleGraph.Iso.symm ⟨e, ?_⟩⟩
    intro p q
    rw [rook_adj, SimpleGraph.lineGraph_adj_iff_exists]
    have hne : e p ≠ e q ↔ p ≠ q := e.injective.ne_iff
    rw [hne]
    change (p ≠ q ∧ ∃ v, v ∈ s(Sum.inl p.1, Sum.inr p.2) ∧ v ∈ s(Sum.inl q.1, Sum.inr q.2)) ↔ _
    obtain ⟨i, j⟩ := p
    obtain ⟨k, l⟩ := q
    simp only [Sym2.mem_iff, ne_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨hne, v, h1 | h1, h2 | h2⟩
      · rw [h1] at h2
        have := Sum.inl.inj h2
        exact Or.inr ⟨fun h => hne ⟨this, h⟩, this⟩
      · rw [h1] at h2; simp at h2
      · rw [h1] at h2; simp at h2
      · rw [h1] at h2
        have := Sum.inr.inj h2
        exact Or.inl ⟨fun h => hne ⟨h, this⟩, this⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨fun h => h1 h.1, Sum.inr j, Or.inr rfl, Or.inr (by rw [h2])⟩
      · exact ⟨fun h => h1 h.2, Sum.inl i, Or.inl rfl, Or.inl (by rw [h2])⟩
  · intro n
    unfold numColorings
    apply Nat.card_congr
    refine
      { toFun := fun col => ⟨fun i j => col (i, j), ?_, ?_⟩
        invFun := fun L => SimpleGraph.Coloring.mk (fun p => L.1 p.1 p.2) ?_
        left_inv := fun col => by ext; rfl
        right_inv := fun L => rfl }
    · intro i a b h
      by_contra hab
      exact col.valid ((rook_adj n n (i, a) (i, b)).2 (Or.inr ⟨hab, rfl⟩)) h
    · intro j a b h
      by_contra hab
      exact col.valid ((rook_adj n n (a, j) (b, j)).2 (Or.inl ⟨hab, rfl⟩)) h
    · rintro ⟨i, j⟩ ⟨k, l⟩ hadj h
      rw [rook_adj] at hadj
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only at h1 h2 h
        subst h2
        exact h1 (L.2.2 j h)
      · simp only at h1 h2 h
        subst h2
        exact h1 (L.2.1 i h)
  · intro n m hn hm
    classical
    have hcard : Fintype.card (Fin n × Fin m) = n * m := by simp
    have hN : 1 ≤ n * m := Nat.mul_pos hn hm
    have hmd := P_monic_deg (rookGraph n m)
    rw [hcard] at hmd
    have hco := P_coeff (rookGraph n m) (by rw [hcard]; exact hN)
    rw [hcard, rook_edges] at hco
    have hzero : ∀ k : ℕ, k < max n m → numColorings (rookGraph n m) k = 0 := by
      intro k hk
      have : IsEmpty ((rookGraph n m).Coloring (Fin k)) := by
        constructor
        intro col
        rcases lt_max_iff.1 hk with h | h
        · have hi : Function.Injective (fun i : Fin n => col (i, ⟨0, hm⟩)) := by
            intro a b hab
            by_contra hne
            exact col.valid ((rook_adj n m (a, ⟨0, hm⟩) (b, ⟨0, hm⟩)).2 (Or.inl ⟨hne, rfl⟩)) hab
          have := Fintype.card_le_of_injective _ hi
          simp at this
          omega
        · have hi : Function.Injective (fun j : Fin m => col (⟨0, hn⟩, j)) := by
            intro a b hab
            by_contra hne
            exact col.valid ((rook_adj n m (⟨0, hn⟩, a) (⟨0, hn⟩, b)).2 (Or.inr ⟨hne, rfl⟩)) hab
          have := Fintype.card_le_of_injective _ hi
          simp at this
          omega
      unfold numColorings
      exact Nat.card_of_isEmpty
    have hpos : 0 < numColorings (rookGraph n m) (max n m) := by
      have hM : 0 < max n m := lt_of_lt_of_le hn (le_max_left _ _)
      have cancel : ∀ a x y : ℕ, x < max n m → y < max n m →
          (a + x) % max n m = (a + y) % max n m → x = y := by
        intro a x y hx hy h
        have h' : x ≡ y [MOD max n m] := Nat.ModEq.add_left_cancel' a h
        exact Nat.ModEq.eq_of_lt_of_lt h' hx hy
      have col : (rookGraph n m).Coloring (Fin (max n m)) := by
        refine SimpleGraph.Coloring.mk
          (fun p => ⟨(p.1.val + p.2.val) % max n m, Nat.mod_lt _ hM⟩) ?_
        rintro ⟨i, j⟩ ⟨k, l⟩ hadj h
        rw [rook_adj] at hadj
        have h' := congrArg Fin.val h
        simp only at h' hadj
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · subst h2
          rw [Nat.add_comm i.val, Nat.add_comm k.val] at h'
          exact h1 (Fin.ext (cancel _ _ _ (lt_of_lt_of_le i.isLt (le_max_left _ _))
            (lt_of_lt_of_le k.isLt (le_max_left _ _)) h'))
        · subst h2
          exact h1 (Fin.ext (cancel _ _ _ (lt_of_lt_of_le j.isLt (le_max_right _ _))
            (lt_of_lt_of_le l.isLt (le_max_right _ _)) h'))
      unfold numColorings
      haveI : Nonempty ((rookGraph n m).Coloring (Fin (max n m))) := ⟨col⟩
      haveI : Finite ((rookGraph n m).Coloring (Fin (max n m))) :=
        Finite.of_injective _ DFunLike.coe_injective
      exact Nat.card_pos
    have hev := P_eval (rookGraph n m)
    refine ⟨P (rookGraph n m), ⟨hev, hmd.1, hmd.2, hco, ?_, ?_, ?_⟩, ?_⟩
    · intro k hk
      rw [hev, hzero k hk, Nat.cast_zero]
    · rw [← Nat.cast_max, hev]
      exact_mod_cast hpos
    · intro Q hQm hQd hQc hQz hQv
      by_contra hne
      set R := (P (rookGraph n m)).map (Int.castRingHom ℚ) with hR
      have hRm : R.Monic := hmd.1.map _
      have hRd : R.natDegree = n * m := by rw [hR, hmd.1.natDegree_map, hmd.2]
      have hRc : R.coeff (n * m - 1) = -((n * m * (n + m - 2) / 2 : ℕ) : ℚ) := by
        rw [hR, coeff_map, hco, map_neg, map_natCast]
      have hD : Q - R ≠ 0 := sub_ne_zero.2 hne
      have hdeg : (Q - R).natDegree < n * m - 1 := by
        by_contra hcon
        have hz : ∀ i, n * m - 1 ≤ i → (Q - R).coeff i = 0 := by
          intro i hi
          rw [coeff_sub]
          rcases eq_or_lt_of_le hi with h | h
          · rw [← h, hQc, hRc, sub_self]
          · rcases eq_or_lt_of_le (show n * m ≤ i by omega) with h2 | h2
            · have a1 := hQm.coeff_natDegree
              have a2 := hRm.coeff_natDegree
              rw [hQd] at a1
              rw [hRd] at a2
              rw [← h2, a1, a2, sub_self]
            · rw [coeff_eq_zero_of_natDegree_lt (by omega),
                coeff_eq_zero_of_natDegree_lt (by omega), sub_self]
        exact leadingCoeff_ne_zero.2 hD (hz _ (by omega))
      apply hD
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (Q - R)
        ((Finset.range (n * m - 1)).image (fun k : ℕ => (k : ℚ))) ?_ ?_
      · intro x hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
        rw [Finset.mem_range] at hk
        have hRe : R.eval (k : ℚ) = (numColorings (rookGraph n m) k : ℚ) := by
          have : R.eval (k : ℚ) = (Int.castRingHom ℚ) ((P (rookGraph n m)).eval (k : ℤ)) := by
            rw [hR, ← eval_map_apply, map_natCast]
          rw [this, hev, map_natCast]
        rw [eval_sub, hRe]
        by_cases h : k < max n m
        · rw [hQz k h, hzero k h, Nat.cast_zero, sub_self]
        · rw [hQv k (by omega) (by omega), sub_self]
      · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
        exact hdeg
    · rintro P' ⟨hP', -⟩
      apply eq_of_infinite_eval_eq
      refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ)))
      rintro x ⟨k, rfl⟩
      change P'.eval (k : ℤ) = (P (rookGraph n m)).eval (k : ℤ)
      rw [hP', hev]
