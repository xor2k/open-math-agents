import OMAStatements.S_mo_479446
import Mathlib.Data.Fintype.Pigeonhole

namespace OMA.S_mo_479446.Helper

open FirstOrder FirstOrder.Language

variable {L : Language} {M : Type} [L.Structure M] [Nonempty M] {n : ℕ}

private abbrev Types (L : Language) (M : Type) [L.Structure M] (n : ℕ) :=
  (L.completeTheory M).CompleteType (Fin n)

private def locus (M : Type) [L.Structure M] (φ : L.Formula (Fin n)) : Set (Types L M n) :=
  {p | Formula.equivSentence φ ∈ p}

private lemma mem_locus {φ : L.Formula (Fin n)} {v : Fin n → M} :
    (L.completeTheory M).typeOf v ∈ locus M φ ↔ φ.Realize v :=
  Theory.CompleteType.formula_mem_typeOf (T := L.completeTheory M)

private lemma sat {φ : L.Formula (Fin n)} (h : (locus M φ).Nonempty) :
    ∃ v : Fin n → M, φ.Realize v := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨N, v, hv⟩ := Theory.exists_modelType_is_realized_in (T := L.completeTheory M) p
  rw [← hv] at hp
  have hvφ : φ.Realize v := (Theory.CompleteType.formula_mem_typeOf (T := L.completeTheory M)).mp hp
  let σ : L.Sentence := (φ.relabel Sum.inr).iExs (Fin n)
  have hN : N ⊨ σ := by
    simp only [Sentence.Realize, σ, Formula.realize_iExs, Formula.realize_relabel]
    exact ⟨v, by simpa using hvφ⟩
  have hM : M ⊨ σ := by
    by_contra hn
    have hm : σ.not ∈ L.completeTheory M :=
      L.mem_completeTheory.mpr (by rw [Sentence.realize_not]; exact hn)
    have hneg : N ⊨ σ.not := Theory.realize_sentence_of_mem (L.completeTheory M) hm
    rw [Sentence.realize_not] at hneg
    exact hneg hN
  simp only [Sentence.Realize, σ, Formula.realize_iExs, Formula.realize_relabel] at hM
  obtain ⟨w, hw⟩ := hM
  exact ⟨w, by simpa using hw⟩

private lemma inter_locus (M : Type) [L.Structure M] (φ ψ : L.Formula (Fin n)) :
    locus M (φ ⊓ ψ) = locus M φ ∩ locus M ψ := by
  ext p
  obtain ⟨N, v, hv⟩ := Theory.exists_modelType_is_realized_in (T := L.completeTheory M) p
  rw [← hv]
  simp only [locus, Set.mem_setOf_eq, Set.mem_inter_iff, Theory.CompleteType.formula_mem_typeOf,
    Formula.Realize, BoundedFormula.realize_inf]

private lemma neg_locus (M : Type) [L.Structure M] (φ : L.Formula (Fin n)) :
    locus M φ.not = (locus M φ)ᶜ := by
  ext p
  obtain ⟨N, v, hv⟩ := Theory.exists_modelType_is_realized_in (T := L.completeTheory M) p
  rw [← hv]
  simp only [locus, Set.mem_setOf_eq, Set.mem_compl_iff, Theory.CompleteType.formula_mem_typeOf,
    Formula.Realize, BoundedFormula.realize_not]

private lemma split (φ : L.Formula (Fin n)) (h : (locus M φ).Infinite) :
    ∃ ψ : L.Formula (Fin n), (locus M ψ).Infinite ∧ locus M ψ ⊂ locus M φ := by
  obtain ⟨p, hp, q, hq, hpq⟩ := h.nontrivial
  have hd : ∃ θ : L[[Fin n]].Sentence, ¬ (θ ∈ p ↔ θ ∈ q) := by
    by_contra! hall
    apply hpq
    cases p
    cases q
    congr 1
    ext θ
    exact hall θ
  obtain ⟨θ, hθ⟩ := hd
  let χ : L.Formula (Fin n) := Formula.equivSentence.symm θ
  have diff : ¬ (p ∈ locus M χ ↔ q ∈ locus M χ) := by
    simpa [locus, χ] using hθ
  have hu : (locus M (φ ⊓ χ) ∪ locus M (φ ⊓ χ.not)).Infinite := by
    rw [inter_locus, inter_locus, neg_locus, ← Set.inter_union_distrib_left,
      Set.union_compl_self, Set.inter_univ]
    exact h
  rcases Set.infinite_union.mp hu with hl | hr
  · refine ⟨_, hl, ?_⟩
    rw [inter_locus]
    exact ⟨Set.inter_subset_left, fun e => diff (iff_of_true (e hp).2 (e hq).2)⟩
  · refine ⟨_, hr, ?_⟩
    rw [inter_locus, neg_locus]
    exact ⟨Set.inter_subset_left, fun e => diff (iff_of_false (e hp).2 (e hq).2)⟩

private lemma criterion (L : Language) (M : Type) [L.Structure M] [Nonempty M] :
    (∀ n, Finite (Types L M n)) ↔ Recurrent L M := by
  constructor
  · intro hf n φ hs
    have := hf n
    choose v hv using hs
    let f : ℕ → Types L M n := fun i => (L.completeTheory M).typeOf (v i)
    obtain ⟨p, hp⟩ := Finite.exists_infinite_fiber f
    have hi : (f ⁻¹' {p}).Infinite := Set.infinite_coe_iff.mp hp
    obtain ⟨j, hj⟩ := hi.nonempty
    refine ⟨v j, hi.mono ?_⟩
    intro i he
    have eq : f j = f i := (show f j = p from hj).trans (show f i = p from he).symm
    apply mem_locus.mp
    change f j ∈ locus M (φ i)
    rw [eq]
    exact mem_locus.mpr (hv i)
  · intro hr n
    by_contra hn
    have : Infinite (Types L M n) := not_finite_iff_infinite.mp hn
    let Good := {φ : L.Formula (Fin n) // (locus M φ).Infinite}
    have step : ∀ g : Good, ∃ d : Good, locus M d.val ⊂ locus M g.val := by
      intro g
      obtain ⟨ψ, hψ, hsub⟩ := split g.val g.property
      exact ⟨⟨ψ, hψ⟩, hsub⟩
    choose next hnext using step
    have ht : (locus M (⊤ : L.Formula (Fin n))).Infinite := by
      apply Set.infinite_univ.mono
      intro p _
      obtain ⟨N, v, hv⟩ := Theory.exists_modelType_is_realized_in (T := L.completeTheory M) p
      rw [← hv]
      simp only [locus, Set.mem_setOf_eq, Theory.CompleteType.formula_mem_typeOf,
        Formula.Realize, BoundedFormula.realize_top]
    let g : ℕ → Good := Nat.rec ⟨⊤, ht⟩ (fun _ x => next x)
    let s := fun i => locus M (g i).val
    have dec : StrictAnti s := strictAnti_nat_of_succ_lt fun i => hnext (g i)
    let φ := fun i => (g i).val ⊓ (g (i+1)).val.not
    have eq : ∀ i, locus M (φ i) = s i \ s (i+1) := by
      intro i
      unfold φ
      rw [inter_locus, neg_locus]
      rfl
    have hs : ∀ i, ∃ v : Fin n → M, (φ i).Realize v := by
      intro i
      apply sat
      rw [eq]
      exact Set.diff_nonempty.mpr (dec (Nat.lt_succ_self i)).not_ge
    obtain ⟨v, hv⟩ := hr n φ hs
    obtain ⟨i, hi, j, hj, hij⟩ := hv.nontrivial
    have hm : ∀ k, (φ k).Realize v → (L.completeTheory M).typeOf v ∈ s k \ s (k+1) := by
      intro k hk
      rw [← eq]
      exact mem_locus.mpr hk
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hm i hi).2 (dec.antitone (Nat.succ_le_of_lt h) (hm j hj).1)
    · exact (hm j hj).2 (dec.antitone (Nat.succ_le_of_lt h) (hm i hi).1)

end OMA.S_mo_479446.Helper

theorem OMA.solution : type_of% @OMA.S_mo_479446.main := by
  intro L M _ _
  refine exists_congr fun a => exists_congr fun b => exists_congr fun R =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  let inst := OMA.S_mo_479446.interpret R
  exact OMA.S_mo_479446.Helper.criterion (OMA.S_mo_479446.oneRel (a + b)) M
