import OMAStatements.S_mo_419707
import Mathlib

namespace OMA_Helpers
open FirstOrder FirstOrder.Language OMA.S_mo_419707

def G {M : Type} (U : Ultrafilter M) (P : List M → Prop) : ℕ → List M → Prop
  | 0, l => P l
  | r + 1, l => ∀ᶠ x in (U : Filter M), G U P r (l ++ [x])

theorem G_not {M : Type} (U : Ultrafilter M) (P : List M → Prop) (r : ℕ) :
    ∀ l, G U (fun l => ¬ P l) r l ↔ ¬ G U P r l := by
  induction r with
  | zero => intro l; rfl
  | succ r ih =>
    intro l
    simp only [G, ih]
    exact Ultrafilter.eventually_not

theorem key {M I κ : Type} [Nonempty M] [LinearOrder I] [Finite κ] (U : Ultrafilter M)
    (L : κ → List I) (P : κ → List M → Prop) (hL : ∀ k, (L k).Pairwise (· < ·))
    (h : ∀ k, G U (P k) (L k).length []) (F : Finset I) :
    ∃ v : I → M, ∀ k l1 l2, L k = l1 ++ l2 → (∀ i ∈ l1, i ∈ F) →
      G U (P k) l2.length (l1.map v) := by
  induction F using Finset.induction_on_max with
  | empty =>
    refine ⟨fun _ => Classical.arbitrary M, fun k l1 l2 e hm => ?_⟩
    have : l1 = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi => by simpa using hm i hi
    subst this
    have := h k
    rw [e] at this
    simpa using this
  | insert a F ha ih =>
    obtain ⟨v, hv⟩ := ih
    have hx : ∀ᶠ x in (U : Filter M), ∀ k, ∀ m : Fin ((L k).length),
        L k = (L k).take m ++ a :: (L k).drop (m + 1) → (∀ i ∈ (L k).take m, i ∈ F) →
        G U (P k) ((L k).drop (m + 1)).length (((L k).take m).map v ++ [x]) := by
      rw [Filter.eventually_all]
      intro k
      rw [Filter.eventually_all]
      intro m
      by_cases h1 : L k = (L k).take m ++ a :: (L k).drop (m + 1)
      · by_cases h2 : ∀ i ∈ (L k).take m, i ∈ F
        · have h3 := hv k _ _ h1 h2
          rw [List.length_cons] at h3
          exact Filter.Eventually.mono h3 fun x hx _ _ => hx
        · exact Filter.Eventually.of_forall fun x _ h => absurd h h2
      · exact Filter.Eventually.of_forall fun x h => absurd h h1
    obtain ⟨x, hx⟩ := hx.exists
    refine ⟨Function.update v a x, fun k l1 l2 e hm => ?_⟩
    by_cases hal : a ∈ l1
    · obtain ⟨l, t, rfl⟩ := List.append_of_mem hal
      have hp := hL k
      rw [e, List.append_assoc, List.pairwise_append] at hp
      obtain ⟨-, hp2, hp3⟩ := hp
      have ht : t = [] := by
        refine List.eq_nil_iff_forall_not_mem.2 fun i hi => ?_
        have h1 : a < i := by
          rw [List.cons_append, List.pairwise_cons] at hp2
          exact hp2.1 i (by simp [hi])
        have h2 := hm i (by simp [hi])
        rcases Finset.mem_insert.1 h2 with h2 | h2
        · exact absurd h2 h1.ne'
        · exact absurd (ha i h2) h1.not_gt
      subst ht
      have hlt : ∀ i ∈ l, i < a := fun i hi => hp3 i hi a (by simp)
      have hlF : ∀ i ∈ l, i ∈ F := fun i hi =>
        (Finset.mem_insert.1 (hm i (by simp [hi]))).resolve_left (hlt i hi).ne
      have e' : L k = l ++ a :: l2 := by simpa using e
      have h1 := hx k ⟨l.length, by simp [e']⟩
      have e1 : (L k).take l.length = l := by simp [e']
      have e2 : (L k).drop (l.length + 1) = l2 := by simp [e']
      simp only [e1, e2] at h1
      have h2 := h1 e' hlF
      have e3 : (l ++ [a]).map (Function.update v a x) = l.map v ++ [x] := by
        rw [List.map_append]
        congr 1
        · exact List.map_congr_left fun i hi => Function.update_of_ne (hlt i hi).ne _ _
        · simp
      rw [e3]
      exact h2
    · have hne : ∀ i ∈ l1, i ≠ a := by
        rintro i hi rfl
        exact hal hi
      have e3 : l1.map (Function.update v a x) = l1.map v :=
        List.map_congr_left fun i hi => Function.update_of_ne (hne i hi) _ _
      rw [e3]
      exact hv k l1 l2 e fun i hi =>
        (Finset.mem_insert.1 (hm i hi)).resolve_left (hne i hi)

theorem key' {M I κ : Type} [Nonempty M] [LinearOrder I] [Finite κ] (U : Ultrafilter M)
    (L : κ → List I) (P : κ → List M → Prop) (hL : ∀ k, (L k).Pairwise (· < ·))
    (h : ∀ k, G U (P k) (L k).length []) : ∃ v : I → M, ∀ k, P k ((L k).map v) := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨v, hv⟩ := key U L P hL h (Finset.univ.biUnion fun k => (L k).toFinset)
  refine ⟨v, fun k => hv k (L k) [] (by simp) fun i hi => ?_⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
  exact ⟨k, hi⟩

theorem exists_seq {M : Type} [memLang.Structure M] (hB : Basic M) :
    ∃ a : ℕ → M, (∀ n, OMA.S_mo_419707.Ord (a n)) ∧
      ∀ m n, m < n → Mem (a m) (a n) ∧ a m ≠ a n := by
  obtain ⟨⟨z, hz⟩, hs⟩ := hB
  choose S hS using hs
  let a : ℕ → M := fun n => Nat.rec z (fun _ x => S x) n
  have a1 : ∀ n x, Mem x (a (n + 1)) ↔ Mem x (a n) ∨ x = a n := fun n x => hS _ x
  have ho : ∀ n, OMA.S_mo_419707.Ord (a n) := by
    intro n
    induction n with
    | zero => exact ⟨fun b c hb => absurd hb (hz b), fun b hb => absurd hb (hz b)⟩
    | succ n ih =>
      refine ⟨fun b c hb hc => ?_, fun b hb => ?_⟩
      · rw [a1] at hb ⊢
        rcases hb with hb | rfl
        · exact Or.inl (ih.1 b c hb hc)
        · exact Or.inl hc
      · rw [a1] at hb
        rcases hb with hb | rfl
        · exact ih.2 b hb
        · exact ih.1
  have hself : ∀ n, Mem (a n) (a (n + 1)) := fun n => (a1 n _).2 (Or.inr rfl)
  have hirr : ∀ n, ¬ Mem (a n) (a n) := by
    intro n
    induction n with
    | zero => exact hz _
    | succ n ih =>
      intro h
      rcases (a1 n _).1 h with h | h
      · exact ih ((ho n).1 _ _ h (hself n))
      · have := hself n
        rw [h] at this
        exact ih this
  have hm : ∀ m n, m < n → Mem (a m) (a n) := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => exact hself m
    | succ n _ ih => exact (a1 n _).2 (Or.inl ih)
  refine ⟨a, ho, fun m n h => ⟨hm m n h, fun e => ?_⟩⟩
  have := hm m n h
  rw [e] at this
  exact hirr n this

def memB {n k : ℕ} (s t : memLang.Term (Fin n ⊕ Fin k)) : memLang.BoundedFormula (Fin n) k :=
  Relations.boundedFormula₂ (L := memLang) (MemRel.mem) s t

theorem realize_memB {M : Type} [memLang.Structure M] {n k : ℕ}
    (s t : memLang.Term (Fin n ⊕ Fin k)) (v : Fin n → M) (w : Fin k → M) :
    (memB s t).Realize v w ↔ Mem (s.realize (Sum.elim v w)) (t.realize (Sum.elim v w)) := by
  unfold memB Mem
  exact BoundedFormula.realize_rel₂

def fv {n : ℕ} (k : ℕ) (i : Fin n) : memLang.Term (Fin n ⊕ Fin k) := Term.var (Sum.inl i)
def bv {n k : ℕ} (i : Fin k) : memLang.Term (Fin n ⊕ Fin k) := Term.var (Sum.inr i)

def ordF : memLang.Formula (Fin 1) :=
  (((memB (bv 0) (fv 2 0)).imp ((memB (bv 1) (bv 0)).imp (memB (bv 1) (fv 2 0)))).all.all) ⊓
  (((memB (bv 0) (fv 3 0)).imp ((memB (bv 1) (bv 0)).imp
    ((memB (bv 2) (bv 1)).imp (memB (bv 2) (bv 0))))).all.all.all)

theorem realize_ordF {M : Type} [memLang.Structure M] (v : Fin 1 → M) :
    ordF.Realize v ↔ OMA.S_mo_419707.Ord (v 0) := by
  unfold ordF Formula.Realize
  rw [BoundedFormula.realize_inf]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_memB, fv, bv,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  unfold OMA.S_mo_419707.Ord OMA.S_mo_419707.Trans
  refine and_congr Iff.rfl ?_
  exact ⟨fun h b hb c d hc hd => h b c d hb hc hd, fun h b c d hb hc hd => h b hb c d hc hd⟩

def ltF : memLang.Formula (Fin 2) :=
  (memB (fv 0 0) (fv 0 1)) ⊓ (Term.bdEqual (fv 0 0) (fv 0 1)).not

theorem realize_ltF {M : Type} [memLang.Structure M] (v : Fin 2 → M) :
    ltF.Realize v ↔ Mem (v 0) (v 1) ∧ v 0 ≠ v 1 := by
  unfold ltF Formula.Realize
  rw [BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    realize_memB]
  rfl

theorem part1 (M : Type) [memLang.Structure M] (hB : Basic M) (I : Type) [LinearOrder I] :
    ∃ (N : Type) (_ : memLang.Structure N), memLang.ElementarilyEquivalent M N ∧
        ∃ c : I → N, Indiscernibles c := by
  obtain ⟨a, ha, hlt⟩ := exists_seq hB
  have : Nonempty M := ⟨a 0⟩
  let U : Ultrafilter M := (Filter.hyperfilter ℕ).map a
  let P : ∀ n, memLang.Formula (Fin n) → List M → Prop :=
    fun n φ l => φ.Realize fun i => l.getD i (a 0)
  let Q : ∀ n, memLang.Formula (Fin n) → Prop := fun n φ => G U (P n φ) n []
  let Γ : (memLang[[I]]).Theory := {ψ | ∃ (n : ℕ) (φ : memLang.Formula (Fin n)) (s : Fin n → I),
    StrictMono s ∧ Q n φ ∧ ψ = Formula.equivSentence (φ.relabel s)}
  have hsat : Γ.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro T0 hT0
    have hc : ∀ ψ : T0, ∃ (n : ℕ) (φ : memLang.Formula (Fin n)) (s : Fin n → I),
      StrictMono s ∧ Q n φ ∧ ψ.1 = Formula.equivSentence (φ.relabel s) := fun ψ => hT0 ψ.2
    choose n φ s hs hQ hψ using hc
    obtain ⟨v, hv⟩ := key' U (fun k => List.ofFn (s k)) (fun k => P (n k) (φ k))
      (fun k => List.pairwise_ofFn.2 fun i j h => hs k h)
      (fun k => by simpa using hQ k)
    let : (constantsOn I).Structure M := constantsOn.structure v
    refine @Theory.Model.isSatisfiable _ _ M _ _ ⟨fun ψ hψ' => ?_⟩
    have hh : ψ = _ := hψ ⟨ψ, hψ'⟩
    rw [hh, Formula.realize_equivSentence, Formula.realize_relabel]
    have h1 := hv ⟨ψ, hψ'⟩
    simp only [P] at h1
    convert h1 using 1
    funext i
    simp
    rfl
  obtain ⟨N⟩ := hsat
  letI : memLang.Structure N := (memLang.lhomWithConstants I).reduct N
  haveI : (memLang.lhomWithConstants I).IsExpansionOn N := LHom.isExpansionOn_reduct _ _
  let c : I → N := fun i => (memLang.con i : N)
  have hN : ∀ n (φ : memLang.Formula (Fin n)) (s : Fin n → I), StrictMono s → Q n φ →
      φ.Realize (c ∘ s) := by
    intro n φ s hs hQ
    have := N.is_model.realize_of_mem _ (show Formula.equivSentence (φ.relabel s) ∈ Γ from
      ⟨n, φ, s, hs, hQ, rfl⟩)
    rw [Formula.realize_equivSentence, Formula.realize_relabel] at this
    exact this
  have hiff : ∀ n (φ : memLang.Formula (Fin n)) (s : Fin n → I), StrictMono s →
      (φ.Realize (c ∘ s) ↔ Q n φ) := by
    intro n φ s hs
    refine ⟨fun h => ?_, hN n φ s hs⟩
    by_contra hQ
    have : Q n φ.not := (G_not U (P n φ) n []).2 hQ
    exact hN n _ s hs this h
  refine ⟨N, inferInstance, ?_, c, fun i => ?_, fun i j hij => ?_, fun n φ s t hs ht => ?_⟩
  · rw [elementarilyEquivalent_iff]
    intro φ
    have h := hiff 0 (φ.relabel Empty.elim) Fin.elim0 (fun i => i.elim0)
    rw [Formula.realize_relabel] at h
    have h2 : Q 0 (φ.relabel Empty.elim) ↔ φ.Realize M := by
      change Formula.Realize _ _ ↔ _
      rw [Formula.realize_relabel]
      exact iff_of_eq (congrArg (Formula.Realize φ) (Subsingleton.elim _ _))
    rw [← h2, ← h]
    exact iff_of_eq (congrArg (Formula.Realize φ) (Subsingleton.elim _ _))
  · have h := (hiff 1 ordF (fun _ => i) (Subsingleton.strictMono _)).2 (by
      change ∀ᶠ x in Filter.map a _, Formula.Realize _ _
      rw [Filter.eventually_map]
      exact Filter.Eventually.of_forall fun n => (realize_ordF _).2 (ha n))
    exact (realize_ordF _).1 h
  · have h := (hiff 2 ltF ![i, j] (by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all)).2 (by
      change ∀ᶠ x in Filter.map a _, ∀ᶠ y in Filter.map a _, Formula.Realize _ _
      rw [Filter.eventually_map]
      refine Filter.Eventually.of_forall fun n => ?_
      rw [Filter.eventually_map]
      have h1 : ∀ᶠ m in (Filter.cofinite : Filter ℕ), n < m := by
        rw [Nat.cofinite_eq_atTop]
        exact Filter.eventually_gt_atTop n
      exact (h1.filter_mono Filter.hyperfilter_le_cofinite).mono fun m hm =>
        (realize_ltF _).2 (hlt n m hm))
    exact (realize_ltF _).1 h
  · rw [hiff n φ s hs, hiff n φ t ht]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_419707.main := by
  refine ⟨fun M _ hB I _ => OMA_Helpers.part1 M hB I, fun T hT I _ => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨M⟩
    obtain ⟨N, iN, hMN, c, hc⟩ := OMA_Helpers.part1 M (hT M M.is_model) I
    refine ⟨N, iN, ?_, ?_, c, hc⟩
    · exact hMN.nonempty_iff.1 inferInstance
    · exact (hMN.theory_model_iff (T := T)).1 M.is_model
  · rintro ⟨N, iN, hne, hm, -⟩
    exact FirstOrder.Language.Theory.Model.isSatisfiable (T := T) N
  · intro N _ I _ _ c hc i ⟨φ, hφ⟩
    obtain ⟨j, hj⟩ := exists_ne i
    have h := hc.2.2 1 φ (fun _ => i) (fun _ => j) (Subsingleton.strictMono _)
      (Subsingleton.strictMono _)
    have e : ∀ k, (c ∘ fun _ : Fin 1 => k) = ![c k] := fun k => by
      funext x; fin_cases x; rfl
    rw [e, e, hφ, hφ] at h
    have h' := h.1 rfl
    rcases lt_or_gt_of_ne hj with h1 | h1
    · exact (hc.2.1 _ _ h1).2 h'
    · exact (hc.2.1 _ _ h1).2 h'.symm
