import OMAStatements.S_mo_429837
import Mathlib

open FirstOrder Cardinal OMA.S_mo_429837

namespace OMA_Helpers

variable {L : FirstOrder.Language.{0, 0}}

lemma real_iff {T T' : L.Theory} (A : CModel T) (B : CModel T')
    (h : Nonempty (@FirstOrder.Language.Equiv L A.dom B.dom A.str B.str)) (φ : L.Sentence) :
    @FirstOrder.Language.Sentence.Realize L A.dom A.str φ ↔
      @FirstOrder.Language.Sentence.Realize L B.dom B.str φ := by
  letI := A.str
  letI := B.str
  obtain ⟨f⟩ := h
  exact FirstOrder.Language.StrongHomClass.realize_sentence f φ

lemma mem_Th {T : L.Theory} (A : CModel T) (φ : L.Sentence) :
    φ ∈ Th (Quotient.mk (isoSetoid T) A : Iso T) ↔
      @FirstOrder.Language.Sentence.Realize L A.dom A.str φ := by
  constructor
  · rintro ⟨B, hB, h⟩
    exact (real_iff B A (Quotient.exact hB) φ).1 h
  · intro h
    exact ⟨A, rfl, h⟩

lemma Th_comp {T : L.Theory} (m : Iso T) : Th m ∈ Comp T := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep m
  letI := A.str
  haveI := A.ne
  haveI := A.mod
  refine ⟨fun φ hφ => (mem_Th A φ).2 (T.realize_sentence_of_mem hφ), ?_, fun φ => ?_⟩
  · haveI : A.dom ⊨ Th (Quotient.mk (isoSetoid T) A : Iso T) :=
      (FirstOrder.Language.Theory.model_iff _).2 fun φ hφ => (mem_Th A φ).1 hφ
    exact FirstOrder.Language.Theory.Model.isSatisfiable A.dom
  · by_cases h : A.dom ⊨ φ
    · exact Or.inl ((mem_Th A φ).2 h)
    · exact Or.inr ((mem_Th A _).2 ((FirstOrder.Language.Sentence.realize_not A.dom).2 h))

lemma max_eq {S S' : L.Theory} (h : S.IsMaximal) (h' : S'.IsMaximal) (hs : S ⊆ S') : S' = S := by
  refine Set.Subset.antisymm (fun φ hφ => ?_) hs
  refine (h.2 φ).resolve_right fun hn => ?_
  obtain ⟨M⟩ := h'.1
  exact (FirstOrder.Language.Sentence.realize_not M).1 (S'.realize_sentence_of_mem (hs hn))
    (S'.realize_sentence_of_mem hφ)

lemma ctble_model (hL : L.card ≤ ℵ₀) (S : L.Theory) (h : S.IsSatisfiable) :
    Nonempty (CModel S) := by
  have key : ∃ (N : Type) (_ : L.Structure N), Nonempty N ∧ Countable N ∧ N ⊨ S := by
    obtain ⟨M⟩ := h
    by_cases hM : Countable M
    · exact ⟨M, inferInstance, inferInstance, hM, inferInstance⟩
    · have h4 : ℵ₀ ≤ #M := by
        rw [← Cardinal.mk_le_aleph0_iff, not_le] at hM
        exact hM.le
      obtain ⟨N, -, hN⟩ := FirstOrder.Language.exists_elementarySubstructure_card_eq L
        (∅ : Set M) (ℵ₀ : Cardinal.{0}) le_rfl (by simp) (by simpa using hL) (by simpa using h4)
      have hN' : #N = ℵ₀ := by simpa using hN
      refine ⟨N, inferInstance, ?_, Cardinal.mk_le_aleph0_iff.1 hN'.le, inferInstance⟩
      exact Cardinal.mk_ne_zero_iff.1 (by rw [hN']; exact Cardinal.aleph0_ne_zero)
  obtain ⟨N, sN, hne, hc, hm⟩ := key
  obtain ⟨f, hf⟩ := hc.exists_injective_nat
  let e : N ≃ Set.range f := Equiv.ofInjective f hf
  letI : L.Structure (Set.range f) := e.inducedStructure
  exact ⟨⟨Set.range f, e.inducedStructure, ⟨e hne.some⟩,
    FirstOrder.Language.StrongHomClass.theory_model (T := S) (Equiv.inducedStructureEquiv (L := L) e)⟩⟩

lemma range_Th (hL : L.card ≤ ℵ₀) (T : L.Theory) : Set.range (Th (T := T)) = Comp T := by
  apply Set.Subset.antisymm
  · rintro _ ⟨m, rfl⟩
    exact Th_comp m
  · rintro S ⟨hT, hS⟩
    obtain ⟨A⟩ := ctble_model hL S hS.1
    letI := A.str
    haveI := A.mod
    let B : CModel T := ⟨A.dom, A.str, A.ne, A.mod.mono hT⟩
    refine ⟨Quotient.mk (isoSetoid T) B, ?_⟩
    refine max_eq hS (Th_comp _).2 fun φ hφ => (mem_Th B φ).2 ?_
    exact S.realize_sentence_of_mem hφ

lemma fib {T T' : L.Theory} (h : T' ∈ Comp T) (m : Iso T) :
    Th m = T' ↔ ∃ m' : Iso T', Same m m' := by
  constructor
  · rintro hm
    obtain ⟨A, rfl⟩ := Quotient.exists_rep m
    letI := A.str
    refine ⟨Quotient.mk (isoSetoid T') ⟨A.dom, A.str, A.ne,
      (FirstOrder.Language.Theory.model_iff _).2 fun φ hφ => (mem_Th A φ).1 (hm ▸ hφ)⟩,
      A, _, rfl, rfl, ⟨FirstOrder.Language.Equiv.refl L A.dom⟩⟩
  · rintro ⟨_, A, B, rfl, rfl, hi⟩
    refine max_eq h.2 (Th_comp _).2 fun φ hφ => (mem_Th A φ).2 ((real_iff A B hi φ).2 ?_)
    letI := B.str
    haveI := B.mod
    exact T'.realize_sentence_of_mem hφ

lemma fib_equiv {T T' : L.Theory} (h : T' ∈ Comp T) :
    Nonempty (Iso T' ≃ {m : Iso T // Th m = T'}) := by
  let c : CModel T' → CModel T := fun A =>
    ⟨A.dom, A.str, A.ne, letI := A.str; haveI := A.mod; A.mod.mono h.1⟩
  let F : Iso T' → Iso T :=
    Quotient.lift (fun A => (Quotient.mk (isoSetoid T) (c A) : Iso T))
      (fun A B hAB => Quotient.sound (s := isoSetoid T) hAB)
  have hF : ∀ m', Same (F m') m' := by
    intro m'
    obtain ⟨A, rfl⟩ := Quotient.exists_rep m'
    letI := A.str
    exact ⟨c A, A, rfl, rfl, ⟨FirstOrder.Language.Equiv.refl L A.dom⟩⟩
  refine ⟨Equiv.ofBijective (fun m' => ⟨F m', (fib h _).2 ⟨m', hF m'⟩⟩) ⟨?_, ?_⟩⟩
  · intro a b hab
    obtain ⟨A, rfl⟩ := Quotient.exists_rep a
    obtain ⟨B, rfl⟩ := Quotient.exists_rep b
    have h1 := congrArg Subtype.val hab
    have h2 := Quotient.exact (s := isoSetoid T) h1
    exact Quotient.sound (s := isoSetoid T') h2
  · rintro ⟨m, hm⟩
    obtain ⟨m', A, B, rfl, rfl, hi⟩ := (fib h m).1 hm
    refine ⟨Quotient.mk (isoSetoid T') B, Subtype.ext ?_⟩
    exact (Quotient.sound (s := isoSetoid T) (a := A) (b := c B) hi).symm

lemma ctble_sentence (hL : L.card ≤ ℵ₀) : Countable L.Sentence := by
  rw [← Cardinal.mk_le_aleph0_iff]
  have h := FirstOrder.Language.BoundedFormula.card_le (L := L) (α := Empty)
  have h2 : #(L.Sentence) ≤ #(Σ n, L.BoundedFormula Empty n) :=
    Cardinal.mk_le_of_injective (f := fun φ : L.Sentence => (⟨0, φ⟩ : Σ n, L.BoundedFormula Empty n))
      (fun a b hab => by simpa using hab)
  refine h2.trans (h.trans ?_)
  simpa using hL

lemma polish (X Y : Type) [Countable X] [TopologicalSpace Y] [PolishSpace Y] :
    PolishSpace (X → Y) := inferInstance

lemma polish_bool : PolishSpace Bool := inferInstance

lemma cantor (hL : L.card ≤ ℵ₀) (T : L.Theory) :
    (Comp T).Countable ∨ ∃ f : (ℕ → Bool) → L.Theory, Function.Injective f ∧
        (∀ x, f x ∈ Comp T) ∧ ∀ φ, IsClopen {x | φ ∈ f x} := by
  classical
  haveI := ctble_sentence hL
  haveI := polish_bool
  haveI : PolishSpace (L.Sentence → Bool) := polish L.Sentence Bool
  let S : (L.Sentence → Bool) → L.Theory := fun x => {φ | x φ = true}
  have hSi : Function.Injective S := by
    intro x y hxy
    funext φ
    have : φ ∈ S x ↔ φ ∈ S y := by rw [hxy]
    exact Bool.eq_iff_iff.2 this
  have cl : ∀ (φ : L.Sentence) (b : Bool), IsClosed {x : L.Sentence → Bool | x φ = b} :=
    fun φ b => isClosed_eq (continuous_apply φ) continuous_const
  let C : Set (L.Sentence → Bool) := {x | S x ∈ Comp T}
  have hC : IsClosed C := by
    have e : C = {x | ∀ φ ∈ T, x φ = true} ∩
        ({x | ∀ F : Finset L.Sentence,
            ¬ FirstOrder.Language.Theory.IsSatisfiable (F : L.Theory) → ∃ φ ∈ F, x φ = false} ∩
          {x | ∀ φ : L.Sentence, x φ = true ∨ x φ.not = true}) := by
      ext x
      refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
      rw [FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable]
      refine forall_congr' fun F => ?_
      constructor
      · intro h hn
        by_contra hc
        push Not at hc
        refine hn (h fun φ hφ => ?_)
        have := hc φ hφ
        change x φ = true
        simpa using this
      · intro h hs
        by_contra hn
        obtain ⟨φ, hφ, hx⟩ := h hn
        have : x φ = true := hs hφ
        simp [hx] at this
    rw [e]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun φ => isClosed_iInter fun _ => cl φ true
    · simp only [Set.setOf_forall]
      refine isClosed_iInter fun F => isClosed_iInter fun _ => ?_
      have : {x : L.Sentence → Bool | ∃ φ ∈ F, x φ = false} =
          ⋃ φ ∈ (F : Set L.Sentence), {x | x φ = false} := by
        ext x; simp
      rw [this]
      exact F.finite_toSet.isClosed_biUnion fun φ _ => cl φ false
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun φ => (cl φ true).union (cl φ.not true)
  by_cases hc : C.Countable
  · left
    have hsub : Comp T ⊆ S '' C := by
      intro U hU
      have : S (fun φ => decide (φ ∈ U)) = U := Set.ext fun φ => decide_eq_true_iff
      refine ⟨fun φ => decide (φ ∈ U), ?_, this⟩
      change S _ ∈ Comp T
      rwa [this]
    exact (hc.image S).mono hsub
  · right
    obtain ⟨f, hf, hfc, hfi⟩ := hC.exists_nat_bool_injection_of_not_countable hc
    refine ⟨fun x => S (f x), hSi.comp hfi, fun x => hf ⟨x, rfl⟩, fun φ => ?_⟩
    exact (isClopen_discrete ({true} : Set Bool)).preimage ((continuous_apply φ).comp hfc)

lemma mk_Om : #Om = ℵ₁ := by
  rw [Cardinal.mk_toType, Ordinal.card_omega]

lemma enum_sub (S : Set Om) (hS : ¬ S.Countable) :
    ∃ j : Om → Om, StrictMono j ∧ Set.range j = S := by
  have hc : ℵ₁ ≤ #S := by
    rw [Cardinal.countable_iff_lt_aleph_one, not_lt] at hS
    exact hS
  have h1 : Ordinal.type (fun a b : S => a < b) = Ordinal.type (fun a b : Om => a < b) := by
    apply le_antisymm
    · exact Ordinal.type_le_iff'.2 ⟨(OrderEmbedding.subtype (· ∈ S)).ltEmbedding⟩
    · refine le_of_eq_of_le (Ordinal.type_toType _) ?_
      refine le_of_eq_of_le (Cardinal.ord_aleph 1).symm ?_
      rw [Cardinal.ord_le, Ordinal.card_type]
      exact hc
  obtain ⟨f⟩ := Ordinal.type_eq.1 h1.symm
  refine ⟨fun a => (f a).1, fun a b h => f.map_rel_iff.2 h, ?_⟩
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact (f a).2
  · intro hx
    exact ⟨f.symm ⟨x, hx⟩, by simp⟩

lemma part3 {T : L.Theory} (h2 : (Comp T).Countable ∨ ∃ f : (ℕ → Bool) → L.Theory,
      Function.Injective f ∧ (∀ x, f x ∈ Comp T) ∧ ∀ φ, IsClopen {x | φ ∈ f x})
    (h1 : Set.range (Th (T := T)) = Comp T)
    (hI : #(Iso T) = ℵ₁) (hc : (ℵ₁ : Cardinal.{0}) < 𝔠) : ∃ T' ∈ Comp T, #(Iso T') = ℵ₁ := by
  have hct : (Comp T).Countable := by
    refine h2.resolve_right ?_
    rintro ⟨f, hf, hfC, -⟩
    have a : #(ℕ → Bool) ≤ #(Comp T) :=
      Cardinal.mk_le_of_injective (f := fun x => (⟨f x, hfC x⟩ : Comp T))
        fun x y hxy => hf (congrArg Subtype.val hxy)
    have b : #(Comp T) ≤ #(Iso T) := by
      rw [← h1]; exact Cardinal.mk_range_le
    have c : #(ℕ → Bool) = 𝔠 := by simp
    rw [c] at a
    exact absurd (a.trans (b.trans hI.le)) (not_le.2 hc)
  by_contra hn
  push Not at hn
  have hu : (Set.univ : Set (Iso T)).Countable := by
    refine (hct.biUnion (t := fun S _ => {m : Iso T | Th m = S}) fun S hS => ?_).mono
      fun m _ => Set.mem_biUnion (Th_comp m) rfl
    rw [Cardinal.countable_iff_lt_aleph_one]
    obtain ⟨g⟩ := fib_equiv hS
    refine lt_of_le_of_ne ((Cardinal.mk_set_le _).trans hI.le) ?_
    exact fun h => hn S hS ((Cardinal.mk_congr g).trans h)
  rw [Cardinal.countable_iff_lt_aleph_one, Cardinal.mk_univ, hI] at hu
  exact lt_irrefl _ hu

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_429837.main := by
  intro L hL T
  have h1 := range_Th hL T
  have h2 := cantor hL T
  refine ⟨⟨h1, fun T' h m => fib h m⟩, h2, part3 h2 h1, ?_⟩
  intro e hct hps
  obtain ⟨T', hT', hS⟩ : ∃ T' ∈ Comp T, ¬ {α : Om | Th (e.symm (Sum.inl α)) = T'}.Countable := by
    by_contra hn
    push Not at hn
    have hu : (Set.univ : Set Om).Countable := by
      have hb := hct.biUnion (t := fun S _ => {α : Om | Th (e.symm (Sum.inl α)) = S}) (by
        rintro _ ⟨α, rfl⟩
        exact hn _ (Th_comp _))
      refine hb.mono fun α _ => ?_
      exact Set.mem_iUnion₂.2 ⟨Th (e.symm (Sum.inl α)), Set.mem_range_self α, rfl⟩
    rw [Cardinal.countable_iff_lt_aleph_one, Cardinal.mk_univ, mk_Om] at hu
    exact lt_irrefl _ hu
  obtain ⟨j, hj, hr⟩ := enum_sub _ hS
  refine ⟨T', hT', j, hj, fun α => by rw [hr]; rfl, ?_⟩
  rcases hps T' hT' with hc | hg
  · refine Or.inl ⟨hc, ?_⟩
    obtain ⟨g⟩ := fib_equiv hT'
    have g2 : {m : Iso T // Th m = T'} ≃ {x : Om ⊕ (ℕ → Bool) // Th (e.symm x) = T'} :=
      e.subtypeEquiv fun m => by simp
    have g3 := (g.trans g2).trans Equiv.subtypeSum
    have hA : #{α : Om // Th (e.symm (Sum.inl α)) = T'} = ℵ₁ := by
      have := Cardinal.mk_range_eq j hj.injective
      rw [hr, mk_Om] at this
      exact this
    have hB : #{c : ℕ → Bool // Th (e.symm (Sum.inr c)) = T'} ≤ ℵ₀ :=
      Cardinal.le_aleph0_iff_set_countable.2 hc
    refine Cardinal.eq.1 ?_
    rw [Cardinal.mk_congr g3, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, hA, mk_Om]
    exact Cardinal.add_eq_left (Cardinal.aleph0_le_aleph 1) (hB.trans (Cardinal.aleph0_le_aleph 1))
  · exact Or.inr hg
