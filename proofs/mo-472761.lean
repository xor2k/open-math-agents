import OMAStatements.S_mo_472761
import Mathlib.Logic.Denumerable
import Mathlib.Data.Set.Countable
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Embedding

namespace OMA.P_mo_472761

open OMA.S_mo_472761

private def equivToBij {α β : Type} (e : α ≃ β) : Bijection α β :=
  ⟨e, e.symm, e.left_inv, e.right_inv⟩

private def bijToEquiv {α β : Type} (e : Bijection α β) : α ≃ β :=
  ⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩

private lemma countable_iff (α : Type) : IsCountable α ↔ Countable α :=
  ⟨fun h => ⟨h⟩, fun h => @Countable.exists_injective_nat α h⟩

private lemma finite_iff (α : Type) : IsFinite α ↔ Finite α := by
  constructor
  · rintro ⟨n, f, hf⟩
    exact Finite.of_injective f hf
  · intro h
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
    exact ⟨n, e, e.injective⟩

private lemma infinite_iff (α : Type) : ¬IsFinite α ↔ Infinite α :=
  (finite_iff α).not.trans not_finite_iff_infinite

private lemma countableInfiniteBij {α : Type}
    (hc : IsCountable α) (hi : ¬IsFinite α) : Nonempty (Bijection α Nat) := by
  have : Countable α := (countable_iff α).mp hc
  have : Infinite α := (infinite_iff α).mp hi
  let : Encodable α := Encodable.ofCountable α
  let : Denumerable α := Denumerable.ofEncodableOfInfinite α
  exact ⟨equivToBij (Denumerable.eqv α)⟩

private lemma uncountableSets : ¬IsCountable (Set Nat) := by
  rintro ⟨f, hf⟩
  let g := Function.invFun f
  let D : Set Nat := {n | n ∉ g n}
  have he : g (f D) = D := Function.leftInverse_invFun hf D
  have h : f D ∈ D ↔ f D ∉ D := by
    change f D ∉ g (f D) ↔ f D ∉ D
    rw [he]
  tauto

private def atom (n : Nat) (α : Type) : Prop :=
  ¬IsCountable α ∨ (Finite α ∧ Nonempty (Fin n ↪ α))

private lemma atom_equiv {α β : Type} (e : α ≃ β) (n : Nat) :
    atom n α ↔ atom n β := by
  have h : Nonempty (Fin n ↪ α) ↔ Nonempty (Fin n ↪ β) :=
    ⟨fun ⟨f⟩ => ⟨f.trans e.toEmbedding⟩, fun ⟨f⟩ => ⟨f.trans e.symm.toEmbedding⟩⟩
  simp only [atom, countable_iff, e.countable_iff, e.finite_iff, h]

private lemma atom_fin {n k : Nat} (h : n ≤ k) : atom n (Fin k) :=
  Or.inr ⟨inferInstance, ⟨Fin.castLEEmb h⟩⟩

private def sepLogic : AbstractLogic where
  Sentence := fun _ => Σ n : Nat, (Fin n → Prop) → Prop
  models := fun M φ => φ.2 (fun i => atom i.val M.Dom)
  iso_invariant := by
    rintro τ M N ⟨iso⟩ φ
    have h : (fun i : Fin φ.1 => atom i.val M.Dom) =
        (fun i : Fin φ.1 => atom i.val N.Dom) :=
      funext (fun i => propext (atom_equiv (bijToEquiv iso.toBij) i.val))
    change φ.2 (fun i => atom i.val M.Dom) ↔ φ.2 (fun i => atom i.val N.Dom)
    rw [h]

private lemma sepBoolean : HasBooleanOps sepLogic := by
  intro τ
  constructor
  · intro φ
    exact ⟨⟨φ.1, fun p => ¬φ.2 p⟩, fun _ => Iff.rfl⟩
  · intro φ ψ
    exact ⟨⟨max φ.1 ψ.1, fun p =>
      φ.2 (fun i => p (Fin.castLE (le_max_left _ _) i)) ∧
      ψ.2 (fun i => p (Fin.castLE (le_max_right _ _) i))⟩, fun _ => Iff.rfl⟩

private lemma sepLS1 : HasLS1 sepLogic := by
  intro τ φ ⟨M, hM⟩
  by_cases hc : IsCountable M.Dom
  · exact ⟨M, hc, hM⟩
  · let N : RelStruct τ := ⟨Fin φ.1, fun _ _ => True⟩
    refine ⟨N, ⟨Fin.val, Fin.val_injective⟩, ?_⟩
    have he : (fun i : Fin φ.1 => atom i.val M.Dom) =
        (fun i : Fin φ.1 => atom i.val N.Dom) :=
      funext (fun i => propext ⟨fun _ => atom_fin i.isLt.le, fun _ => Or.inl hc⟩)
    change φ.2 (fun i => atom i.val M.Dom) at hM
    change φ.2 (fun i => atom i.val N.Dom)
    rwa [← he]

private lemma separation :
    ∃ (L : AbstractLogic),
      HasBooleanOps L ∧ HasLS1 L ∧ ¬HasLSCountable L ∧
      ∃ (τ : RelVocab) (T : Nat → L.Sentence τ),
        (∃ M : RelStruct τ, ∀ n : Nat, L.models M (T n)) ∧
        HasCountableFiniteSubmodels L T ∧
        ¬∃ M : RelStruct τ, IsCountable M.Dom ∧ ∀ n : Nat, L.models M (T n) := by
  let τ : RelVocab := ⟨Empty, Empty.elim⟩
  let T : Nat → sepLogic.Sentence τ := fun n => ⟨n + 1, fun p => p (Fin.last n)⟩
  have hsat : ∃ M : RelStruct τ, ∀ n, sepLogic.models M (T n) :=
    ⟨⟨Set Nat, fun r => Empty.elim r⟩, fun _ => Or.inl uncountableSets⟩
  have hfin : HasCountableFiniteSubmodels sepLogic T := by
    intro k
    exact ⟨⟨Fin k, fun r => Empty.elim r⟩, ⟨Fin.val, Fin.val_injective⟩,
      fun n hn => atom_fin hn.le⟩
  have hno : ¬∃ M : RelStruct τ, IsCountable M.Dom ∧ ∀ n, sepLogic.models M (T n) := by
    rintro ⟨M, hc, hM⟩
    change ∀ n, atom n M.Dom at hM
    have : Finite M.Dom := ((hM 0).resolve_left (not_not_intro hc)).1
    obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin M.Dom
    obtain ⟨g⟩ := ((hM (k + 1)).resolve_left (not_not_intro hc)).2
    have hle := Fintype.card_le_of_embedding (g.trans e.toEmbedding)
    exact Nat.not_succ_le_self k (by simpa using hle)
  exact ⟨sepLogic, sepBoolean, sepLS1, fun h => hno (h τ T hsat), τ, T, hsat, hfin, hno⟩

private abbrev ordVocab : RelVocab := ⟨Unit, fun _ => 2⟩

private def foqForall {τ : RelVocab} {I : Type} {n : Nat}
    (φ : FOQFormula τ I (n + 1)) : FOQFormula τ I n :=
  .neg (.ex (.neg φ))

private def foqImpl {τ : RelVocab} {I : Type} {n : Nat}
    (φ ψ : FOQFormula τ I n) : FOQFormula τ I n :=
  .neg (.conj φ (.neg ψ))

private def ltAtom {I : Type} {n : Nat} (i j : Fin n) : FOQFormula ordVocab I n :=
  .rel () (fun k => if k.val = 0 then i else j)

private def ordRel (M : RelStruct ordVocab) (a b : M.Dom) : Prop :=
  M.interp () (fun k => if k.val = 0 then a else b)

private def phiInf {I : Type} : FOQSentence ordVocab I :=
  .conj (.ex (.eq 0 0))
    (.conj
      (foqForall (.neg (ltAtom 0 0)))
      (.conj
        (foqForall (foqForall (foqForall
          (foqImpl (.conj (ltAtom 2 1) (ltAtom 1 0)) (ltAtom 2 0)))))
        (foqForall (.ex (ltAtom 1 0)))))

private lemma foqSat_forall {τ : RelVocab} {I : Type} {Q : I → CardQuantifier}
    {M : RelStruct τ} {n : Nat} {env : Fin n → M.Dom} {φ : FOQFormula τ I (n + 1)} :
    foqSat Q M env (foqForall φ) ↔ ∀ a : M.Dom, foqSat Q M (extendEnv a env) φ := by
  simp [foqForall, foqSat]

private lemma foqSat_impl {τ : RelVocab} {I : Type} {Q : I → CardQuantifier}
    {M : RelStruct τ} {n : Nat} {env : Fin n → M.Dom} {φ ψ : FOQFormula τ I n} :
    foqSat Q M env (foqImpl φ ψ) ↔ (foqSat Q M env φ → foqSat Q M env ψ) := by
  simp [foqImpl, foqSat]

private lemma foqSat_ltAtom {I : Type} {Q : I → CardQuantifier} {M : RelStruct ordVocab}
    {n : Nat} (env : Fin n → M.Dom) (i j : Fin n) :
    foqSat Q M env (ltAtom i j) ↔ ordRel M (env i) (env j) := by
  have h : (fun k : Fin 2 => env (if k.val = 0 then i else j)) =
      (fun k : Fin 2 => if k.val = 0 then env i else env j) := by
    funext k
    split <;> rfl
  change M.interp () _ ↔ M.interp () _
  rw [h]

private lemma phiInf_spec {I : Type} {Q : I → CardQuantifier} (M : RelStruct ordVocab) :
    foqModels Q M phiInf ↔
      (∃ a : M.Dom, a = a) ∧
      (∀ a, ¬ordRel M a a) ∧
      (∀ a b c, ordRel M a b ∧ ordRel M b c → ordRel M a c) ∧
      (∀ a, ∃ b, ordRel M a b) := by
  simp only [foqModels, phiInf, foqSat_forall, foqSat_impl, foqSat_ltAtom, foqSat]
  rfl

private lemma phiInf_infinite {I : Type} {Q : I → CardQuantifier}
    {M : RelStruct ordVocab} (h : foqModels Q M phiInf) : ¬IsFinite M.Dom := by
  obtain ⟨⟨a, _⟩, hirr, htrans, hser⟩ := (phiInf_spec M).mp h
  let seq : Nat → M.Dom := Nat.rec a (fun _ x => Classical.choose (hser x))
  have hs (k : Nat) : ordRel M (seq k) (seq (k + 1)) :=
    Classical.choose_spec (hser (seq k))
  have hlt : ∀ d m : Nat, ordRel M (seq m) (seq (m + d + 1)) := by
    intro d
    induction d with
    | zero => exact hs
    | succ d ih =>
      intro m
      exact htrans _ _ _ ⟨ih m, hs (m + d + 1)⟩
  have hne (m n : Nat) (hmn : m < n) : seq m ≠ seq n := by
    intro he
    have hn : n = m + (n - m - 1) + 1 := by omega
    have hr : ordRel M (seq m) (seq n) := hn.symm ▸ hlt (n - m - 1) m
    exact hirr (seq n) (he ▸ hr)
  apply (infinite_iff M.Dom).mpr
  apply Infinite.of_injective seq
  intro m n he
  exact le_antisymm (le_of_not_gt (fun hm => hne n m hm he.symm))
    (le_of_not_gt (fun hn => hne m n hn he))

private lemma modelInf {I : Type} (Q : I → CardQuantifier) (α : Type)
    (hi : ¬IsFinite α) : ∃ M : RelStruct ordVocab, M.Dom = α ∧ foqModels Q M phiInf := by
  have : Infinite α := (infinite_iff α).mp hi
  let e : Nat ↪ α := Infinite.natEmbedding α
  let rank := Function.invFun e
  have hr : ∀ n, rank (e n) = n := Function.leftInverse_invFun e.injective
  let M : RelStruct ordVocab := ⟨α, fun _ v => rank (v (0 : Fin 2)) < rank (v (1 : Fin 2))⟩
  have hrel (a b : α) : ordRel M a b ↔ rank a < rank b := Iff.rfl
  refine ⟨M, rfl, (phiInf_spec M).mpr ?_⟩
  refine ⟨⟨e 0, rfl⟩, ?_, ?_, ?_⟩
  · intro a ha
    exact (lt_irrefl _) ((hrel a a).mp ha)
  · rintro a b c ⟨hab, hbc⟩
    exact (hrel a c).mpr (lt_trans ((hrel a b).mp hab) ((hrel b c).mp hbc))
  · intro a
    refine ⟨e (rank a + 1), (hrel _ _).mpr ?_⟩
    rw [hr]
    exact Nat.lt_succ_self _

private lemma quantSelf {I : Type} (Q : I → CardQuantifier) (i : I)
    (M : RelStruct ordVocab) : foqModels Q M (.quant i (.eq 0 0)) ↔ (Q i).holds M.Dom := by
  change (Q i).holds {a : M.Dom // a = a} ↔ (Q i).holds M.Dom
  exact (Q i).bij_inv ⟨⟨Subtype.val, fun a => ⟨a, rfl⟩, fun _ => rfl, fun _ => rfl⟩⟩

private lemma ls1_const {I : Type} (Q : I → CardQuantifier)
    (hls : FOQHasLS1 Q) : ∀ i : I, (Q i).ConstOnInfinite := by
  intro i α hi
  obtain ⟨M, hDom, hM⟩ := modelInf Q α hi
  constructor
  · intro hQa
    let φ : FOQSentence ordVocab I := .conj phiInf (.quant i (.eq 0 0))
    have hMφ : foqModels Q M φ := ⟨hM, (quantSelf Q i M).mpr (hDom.symm ▸ hQa)⟩
    obtain ⟨N, hc, hN⟩ := hls ordVocab φ ⟨M, hMφ⟩
    have hNinf := phiInf_infinite (show foqModels Q N phiInf from hN.1)
    exact ((Q i).bij_inv (countableInfiniteBij hc hNinf)).mp ((quantSelf Q i N).mp hN.2)
  · intro hQN
    by_contra hQa
    let φ : FOQSentence ordVocab I := .conj phiInf (.neg (.quant i (.eq 0 0)))
    have hMφ : foqModels Q M φ :=
      ⟨hM, fun h => hQa (hDom ▸ (quantSelf Q i M).mp h)⟩
    obtain ⟨N, hc, hN⟩ := hls ordVocab φ ⟨M, hMφ⟩
    have hNinf := phiInf_infinite (show foqModels Q N phiInf from hN.1)
    exact hN.2 ((quantSelf Q i N).mpr (((Q i).bij_inv (countableInfiniteBij hc hNinf)).mpr hQN))

private def subforms {τ : RelVocab} {I : Type} :
    ∀ {n : Nat}, FOQFormula τ I n → List (Σ m, FOQFormula τ I m)
  | n, φ@(.eq _ _) => [⟨n, φ⟩]
  | n, φ@(.rel _ _) => [⟨n, φ⟩]
  | n, φ@(.neg ψ) => ⟨n, φ⟩ :: subforms ψ
  | n, φ@(.conj ψ χ) => ⟨n, φ⟩ :: (subforms ψ ++ subforms χ)
  | n, φ@(.ex ψ) => ⟨n, φ⟩ :: subforms ψ
  | n, φ@(.quant _ ψ) => ⟨n, φ⟩ :: subforms ψ

private lemma mem_subforms_self {τ : RelVocab} {I : Type} {n : Nat}
    (φ : FOQFormula τ I n) : (⟨n, φ⟩ : Σ m, FOQFormula τ I m) ∈ subforms φ := by
  cases φ <;> simp [subforms]

private lemma subforms_trans {τ : RelVocab} {I : Type} {m : Nat} {φ : FOQFormula τ I m}
    {p : Σ k, FOQFormula τ I k} (hp : p ∈ subforms φ) :
    ∀ {n : Nat} {χ : FOQFormula τ I n}, (⟨m, φ⟩ : Σ k, FOQFormula τ I k) ∈ subforms χ →
    p ∈ subforms χ := by
  intro n χ hφ
  induction χ with
  | eq _ _ | rel _ _ =>
    simp only [subforms, List.mem_singleton] at hφ
    cases hφ
    exact hp
  | neg ψ ih | ex ψ ih | quant _ ψ ih =>
    simp only [subforms, List.mem_cons] at hφ
    rcases hφ with h | h
    · cases h
      exact hp
    · exact List.mem_cons_of_mem _ (ih h)
  | conj ψ χ ihψ ihχ =>
    simp only [subforms, List.mem_cons, List.mem_append] at hφ
    rcases hφ with h | h | h
    · cases h
      exact hp
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ihψ h))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihχ h))

private lemma extendEnv_comp {α β : Type} (f : α → β) {n : Nat} (a : α) (env : Fin n → α) :
    (fun k => f (extendEnv a env k)) = extendEnv (f a) (fun k => f (env k)) := by
  funext k
  rcases k with ⟨_ | m, h⟩ <;> rfl

private lemma existsSample {α : Type} (A : Set α) :
    ∃ B : Set α, B.Countable ∧ B ⊆ A ∧ (A.Finite → A ⊆ B) ∧ (A.Infinite → B.Infinite) := by
  rcases A.finite_or_infinite with h | h
  · exact ⟨A, h.countable, fun _ hx => hx, fun _ _ hx => hx, id⟩
  · obtain ⟨B, hBA, hc, hi⟩ := h.exists_subset_countable_infinite
    exact ⟨B, hc, hBA, fun hf => (h hf).elim, fun _ => hi⟩

private noncomputable def sample {α : Type} (A : Set α) : Set α :=
  Classical.choose (existsSample A)

private lemma sample_spec {α : Type} (A : Set α) :
    (sample A).Countable ∧ sample A ⊆ A ∧
      (A.Finite → A ⊆ sample A) ∧ (A.Infinite → (sample A).Infinite) :=
  Classical.choose_spec (existsSample A)

private lemma sample_nonempty {α : Type} {A : Set α} (hA : A.Nonempty) : (sample A).Nonempty := by
  rcases A.finite_or_infinite with h | h
  · obtain ⟨a, ha⟩ := hA
    exact ⟨a, (sample_spec A).2.2.1 h ha⟩
  · exact ((sample_spec A).2.2.2 h).nonempty

private lemma quant_sample {α : Type} (Q : CardQuantifier) (hQ : Q.ConstOnInfinite)
    (S A : Set α) (hclosed : sample A ⊆ S) :
    Q.holds {x : S // x.val ∈ A} ↔ Q.holds A := by
  rcases A.finite_or_infinite with hA | hA
  · have hin : A ⊆ S := fun _ ha => hclosed ((sample_spec A).2.2.1 hA ha)
    exact Q.bij_inv ⟨⟨fun a => ⟨a.val.val, a.prop⟩,
      fun a => ⟨⟨a.val, hin a.prop⟩, a.prop⟩, fun _ => rfl, fun _ => rfl⟩⟩
  · have hB : Infinite (sample A) := ((sample_spec A).2.2.2 hA).to_subtype
    let f (x : sample A) : {x : S // x.val ∈ A} :=
      ⟨⟨x.val, hclosed x.prop⟩, (sample_spec A).2.1 x.prop⟩
    have hi : Infinite {x : S // x.val ∈ A} :=
      Infinite.of_injective f (fun x y h => Subtype.ext (congrArg (fun z => z.val.val) h))
    exact (hQ _ ((infinite_iff _).mpr hi)).trans (hQ _ ((infinite_iff _).mpr hA.to_subtype)).symm

private def realizations {τ : RelVocab} {I : Type} (Q : I → CardQuantifier)
    (M : RelStruct τ) {n : Nat} (φ : FOQFormula τ I (n + 1)) (env : Fin n → M.Dom) :
    Set M.Dom :=
  {a | foqSat Q M (extendEnv a env) φ}

private def candidates {τ : RelVocab} {I : Type} (Q : I → CardQuantifier) (M : RelStruct τ) :
    (p : Σ m, FOQFormula τ I m) → (Fin (p.1 - 1) → M.Dom) → Set M.Dom
  | ⟨0, _⟩, _ => ∅
  | ⟨_n + 1, φ⟩, env => realizations Q M φ env

private lemma const_lsCountable {I : Type} (Q : I → CardQuantifier)
    (hQ : ∀ i : I, (Q i).ConstOnInfinite) : FOQHasLSCountable Q := by
  intro τ T ⟨M, hM⟩
  let F : Set (Σ m, FOQFormula τ I m) := ⋃ n : Nat, {p | p ∈ subforms (T n)}
  have hF : Countable F :=
    (Set.countable_iUnion (fun n => (List.finite_toSet (subforms (T n))).countable)).to_subtype
  have hsub {m : Nat} {φ : FOQFormula τ I m} {p : Σ k, FOQFormula τ I k}
      (hφ : (⟨m, φ⟩ : Σ k, FOQFormula τ I k) ∈ F) (hp : p ∈ subforms φ) : p ∈ F := by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hφ
    exact Set.mem_iUnion.mpr ⟨n, subforms_trans hp hn⟩
  let step (U : Set M.Dom) : Set M.Dom :=
    U ∪ ⋃ (p : F) (env : Fin (p.1.1 - 1) → U),
      sample (candidates Q M p.1 (fun k => (env k).1))
  have hstep (U : Set M.Dom) (hU : U.Countable) : (step U).Countable := by
    have : Countable U := hU.to_subtype
    exact hU.union (Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => (sample_spec _).1)
  let seq : Nat → Set M.Dom := Nat.rec ∅ (fun _ U => step U)
  have hc : ∀ k, (seq k).Countable := by
    intro k
    induction k with
    | zero => exact Set.countable_empty
    | succ k ih => exact hstep (seq k) ih
  have hmono : Monotone seq :=
    monotone_nat_of_le_succ (fun _ _ ha => Or.inl ha)
  let S : Set M.Dom := ⋃ k : Nat, seq k
  let N : RelStruct τ := ⟨S, fun r v => M.interp r (fun i => (v i).1)⟩
  have htuple {m : Nat} (env : Fin m → N.Dom) : ∃ k : Nat, ∀ i, (env i).1 ∈ seq k := by
    induction m with
    | zero => exact ⟨0, fun i => Fin.elim0 i⟩
    | succ m ih =>
      obtain ⟨j, hj⟩ := ih (fun i => env i.succ)
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (env 0).2
      refine ⟨max j k, fun i => ?_⟩
      rcases i with ⟨_ | i, hi⟩
      · exact hmono (le_max_right j k) hk
      · exact hmono (le_max_left j k) (hj ⟨i, Nat.lt_of_succ_lt_succ hi⟩)
  have hclosed {m : Nat} {φ : FOQFormula τ I (m + 1)}
      (hφ : (⟨m + 1, φ⟩ : Σ k, FOQFormula τ I k) ∈ F) (env : Fin m → N.Dom) :
      sample (realizations Q M φ (fun i => (env i).1)) ⊆ S := by
    intro a ha
    obtain ⟨k, hk⟩ := htuple env
    exact Set.mem_iUnion.mpr ⟨k + 1, Or.inr
      (Set.mem_iUnion.mpr ⟨⟨_, hφ⟩, Set.mem_iUnion.mpr ⟨fun i => ⟨(env i).1, hk i⟩, ha⟩⟩)⟩
  have helem : ∀ {m : Nat} (φ : FOQFormula τ I m),
      (⟨m, φ⟩ : Σ k, FOQFormula τ I k) ∈ F →
      ∀ env : Fin m → N.Dom, foqSat Q N env φ ↔ foqSat Q M (fun k => (env k).1) φ := by
    intro m φ
    induction φ with
    | eq i j =>
      intro _ env
      exact ⟨fun h => congrArg Subtype.val h, Subtype.ext⟩
    | rel r args =>
      intro _ env
      rfl
    | neg ψ ih =>
      intro hφ env
      exact not_congr (ih (hsub hφ (List.mem_cons_of_mem _ (mem_subforms_self ψ))) env)
    | conj ψ χ ihψ ihχ =>
      intro hφ env
      exact and_congr
        (ihψ (hsub hφ (List.mem_cons_of_mem _ (List.mem_append_left _ (mem_subforms_self ψ)))) env)
        (ihχ (hsub hφ (List.mem_cons_of_mem _ (List.mem_append_right _ (mem_subforms_self χ)))) env)
    | ex ψ ih =>
      intro hφ env
      have hψ := hsub hφ (List.mem_cons_of_mem _ (mem_subforms_self ψ))
      let A := realizations Q M ψ (fun k => (env k).1)
      have hs (a : N.Dom) : foqSat Q N (extendEnv a env) ψ ↔ a.val ∈ A := by
        change foqSat Q N (extendEnv a env) ψ ↔
          foqSat Q M (extendEnv a.val (fun k => (env k).1)) ψ
        simpa only [extendEnv_comp] using ih hψ (extendEnv a env)
      change (∃ a : N.Dom, foqSat Q N (extendEnv a env) ψ) ↔ A.Nonempty
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨a.val, (hs a).mp ha⟩
      · intro hA
        obtain ⟨a, ha⟩ := sample_nonempty hA
        let b : N.Dom := ⟨a, hclosed hψ env ha⟩
        exact ⟨b, (hs b).mpr ((sample_spec A).2.1 ha)⟩
    | quant i ψ ih =>
      intro hφ env
      have hψ := hsub hφ (List.mem_cons_of_mem _ (mem_subforms_self ψ))
      let A := realizations Q M ψ (fun k => (env k).1)
      have hs (a : N.Dom) : foqSat Q N (extendEnv a env) ψ ↔ a.val ∈ A := by
        change foqSat Q N (extendEnv a env) ψ ↔
          foqSat Q M (extendEnv a.val (fun k => (env k).1)) ψ
        simpa only [extendEnv_comp] using ih hψ (extendEnv a env)
      change (Q i).holds {a : N.Dom // foqSat Q N (extendEnv a env) ψ} ↔ (Q i).holds A
      let e : Bijection {a : N.Dom // foqSat Q N (extendEnv a env) ψ} {a : S // a.val ∈ A} :=
        ⟨fun a => ⟨a.val, (hs a.val).mp a.prop⟩, fun a => ⟨a.val, (hs a.val).mpr a.prop⟩,
          fun _ => rfl, fun _ => rfl⟩
      exact ((Q i).bij_inv ⟨e⟩).trans (quant_sample (Q i) (hQ i) S A (hclosed hψ env))
  refine ⟨N, (countable_iff _).mpr (Set.countable_iUnion hc).to_subtype, fun n => ?_⟩
  have hn : (⟨0, T n⟩ : Σ k, FOQFormula τ I k) ∈ F :=
    Set.mem_iUnion.mpr ⟨n, mem_subforms_self (T n)⟩
  apply (helem (T n) hn (fun i => Fin.elim0 i)).mpr
  have he : (fun i : Fin 0 => (Fin.elim0 i : N.Dom).val) =
      (fun i : Fin 0 => (Fin.elim0 i : M.Dom)) := funext (fun i => Fin.elim0 i)
  rw [he]
  exact hM n

private lemma lsCountable_ls1 {I : Type} (Q : I → CardQuantifier)
    (hls : FOQHasLSCountable Q) : FOQHasLS1 Q := by
  intro τ φ ⟨M, hM⟩
  obtain ⟨N, hc, hN⟩ := hls τ (fun _ => φ) ⟨M, fun _ => hM⟩
  exact ⟨N, hc, hN 0⟩

private lemma quantifierEquivalences :
    ∀ (I : Type) (Q : I → CardQuantifier),
      (FOQHasLS1 Q ↔ (∀ i : I, (Q i).ConstOnInfinite)) ∧
      (FOQHasLS1 Q ↔ FOQHasLSCountable Q) := by
  intro I Q
  exact ⟨⟨ls1_const Q, fun h => lsCountable_ls1 Q (const_lsCountable Q h)⟩,
    ⟨fun h => const_lsCountable Q (ls1_const Q h), lsCountable_ls1 Q⟩⟩

private lemma countableConjunction (L : AbstractLogic)
    (hcc : HasCountableConj L) (hls : HasLS1 L) : HasLSCountable L := by
  intro τ T ⟨M, hM⟩
  obtain ⟨ψ, hψ⟩ := hcc τ T
  obtain ⟨N, hc, hN⟩ := hls τ ψ ⟨M, (hψ M).mpr hM⟩
  exact ⟨N, hc, (hψ N).mp hN⟩

end OMA.P_mo_472761

theorem OMA.solution : type_of% @OMA.S_mo_472761.main :=
  ⟨OMA.P_mo_472761.separation, OMA.P_mo_472761.quantifierEquivalences,
    OMA.P_mo_472761.countableConjunction⟩
