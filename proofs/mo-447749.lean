import OMAStatements.S_mo_447749

open OMA.S_mo_447749 FirstOrder Cardinal

namespace OMA.P447749

open FirstOrder.Language

/-! ### Numerals -/

section num
variable {M : Type*} [LSet.Structure M]

/-- `c` is the sequence of numerals. -/
def IsNum (c : ℕ → M) : Prop := (∀ z, ¬ Mem z (c 0)) ∧ ∀ n z, Mem z (c (n + 1)) ↔ Mem z (c n) ∨ z = c n

theorem IsNum.mem {c : ℕ → M} (h : IsNum c) (n : ℕ) (z : M) : Mem z (c n) ↔ ∃ k < n, z = c k := by
  induction n with
  | zero => simp [h.1 z]
  | succ n ih =>
    rw [h.2, ih]
    constructor
    · rintro (⟨k, hk, e⟩ | e)
      · exact ⟨k, by omega, e⟩
      · exact ⟨n, by omega, e⟩
    · rintro ⟨k, hk, e⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h1 | h1
      · exact Or.inl ⟨k, h1, e⟩
      · subst h1; exact Or.inr e

theorem IsNum.ne {c : ℕ → M} (h : IsNum c) : ∀ n k, k < n → c k ≠ c n := by
  intro n k
  induction k using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    intro hk e
    have h1 : Mem (c k) (c n) := (h.mem n _).2 ⟨k, hk, rfl⟩
    rw [← e] at h1
    obtain ⟨j, hj, e'⟩ := (h.mem k _).1 h1
    exact ih j hj k hj e'.symm

theorem IsNum.inj {c : ℕ → M} (h : IsNum c) : Function.Injective c := by
  intro k n e
  rcases lt_trichotomy k n with h1 | h1 | h1
  · exact absurd e (h.ne n k h1)
  · exact h1
  · exact absurd e.symm (h.ne k n h1)

theorem IsNum.uniq (hB : Basic M) {c c' : ℕ → M} (h : IsNum c) (h' : IsNum c') (n : ℕ) : c n = c' n := by
  induction n with
  | zero => exact hB.1 _ _ fun z => ⟨fun hz => (h.1 z hz).elim, fun hz => (h'.1 z hz).elim⟩
  | succ n ih => exact hB.1 _ _ fun z => by rw [h.2, h'.2, ih]

theorem exists_num (hB : Basic M) : ∃ c : ℕ → M, IsNum c := by
  obtain ⟨-, ⟨e, he⟩, h⟩ := hB
  choose s hs using h
  exact ⟨fun n => Nat.rec e (fun _ x => s x x) n, he, fun n z => hs _ _ z⟩

theorem exists_set (hB : Basic M) (c : ℕ → M) (A : Set ℕ) (K : ℕ) :
    ∃ a : M, ∀ z, Mem z a ↔ ∃ n < K, n ∈ A ∧ z = c n := by
  classical
  obtain ⟨-, ⟨e, he⟩, h⟩ := hB
  induction K with
  | zero => exact ⟨e, fun z => by simp [he z]⟩
  | succ K ih =>
    obtain ⟨a, ha⟩ := ih
    by_cases hK : K ∈ A
    · obtain ⟨b, hb⟩ := h a (c K)
      refine ⟨b, fun z => ?_⟩
      rw [hb, ha]
      constructor
      · rintro (⟨n, hn, h1, h2⟩ | h1)
        · exact ⟨n, by omega, h1, h2⟩
        · exact ⟨K, by omega, hK, h1⟩
      · rintro ⟨n, hn, h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h3 | h3
        · exact Or.inl ⟨n, h3, h1, h2⟩
        · subst h3; exact Or.inr h2
    · refine ⟨a, fun z => ?_⟩
      rw [ha]
      constructor
      · rintro ⟨n, hn, h1, h2⟩; exact ⟨n, by omega, h1, h2⟩
      · rintro ⟨n, hn, h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h3 | h3
        · exact ⟨n, h3, h1, h2⟩
        · subst h3; exact absurd h1 hK

/-- The set of numbers `A` is coded by an element of `M`. -/
def Codes (M : Type*) [LSet.Structure M] (A : Set ℕ) : Prop :=
  ∃ (c : ℕ → M) (a : M), IsNum c ∧ ∀ n, Mem (c n) a ↔ n ∈ A

theorem codes_countable (hB : Basic M) [Countable M] : {A | Codes M A}.Countable := by
  have h : ∀ A : {A | Codes M A}, ∃ a : M, ∃ c : ℕ → M, IsNum c ∧ ∀ n, Mem (c n) a ↔ n ∈ A.1 := by
    rintro ⟨A, c, a, h1, h2⟩; exact ⟨a, c, h1, h2⟩
  choose f c hc hf using h
  have : Function.Injective f := by
    intro A B hAB
    ext n
    rw [← hf A n, ← hf B n, hAB, (hc A).uniq hB (hc B) n]
  exact this.countable

theorem mem_equiv {N : Type*} [LSet.Structure N] (e : M ≃[LSet] N) (x y : M) : Mem (e x) (e y) ↔ Mem x y := by
  have h := e.map_rel (MemRel.mem : LSet.Relations 2) ![x, y]
  have h1 : (e : M → N) ∘ ![x, y] = ![e x, e y] := by
    funext i; refine Fin.cases rfl (fun i => ?_) i; refine Fin.cases rfl (fun i => i.elim0) i
  rw [h1] at h
  exact h

theorem Codes.equiv {N : Type*} [LSet.Structure N] (e : M ≃[LSet] N) {A : Set ℕ} (h : Codes M A) : Codes N A := by
  obtain ⟨c, a, h1, h2⟩ := h
  refine ⟨fun n => e (c n), e a, ⟨fun z hz => ?_, fun n z => ?_⟩, fun n => ?_⟩
  · obtain ⟨w, rfl⟩ := e.surjective z
    exact h1.1 w ((mem_equiv e _ _).1 hz)
  · obtain ⟨w, rfl⟩ := e.surjective z
    simp only [mem_equiv, h1.2, e.injective.eq_iff]
  · rw [mem_equiv, h2]

end num

/-! ### The expanded language -/

/-- Function symbols: constants `c n`, `d n` and `a`. -/
def Fn : ℕ → Type
  | 0 => ℕ ⊕ ℕ ⊕ Unit
  | _ + 1 => Empty

/-- The language of set theory with constants `c n`, `d n` and `a`. -/
def L' : FirstOrder.Language.{0, 0} := ⟨Fn, MemRel⟩

/-- The inclusion of languages. -/
def incl : LSet →ᴸ L' := ⟨fun _ f => Empty.elim f, fun _ r => r⟩

/-- Membership formula. -/
def memF {α : Type} {n : ℕ} (t s : L'.Term (α ⊕ Fin n)) : L'.BoundedFormula α n :=
  Relations.boundedFormula₂ (MemRel.mem : L'.Relations 2) t s

/-- Bound variable. -/
def bv {L : FirstOrder.Language.{0, 0}} {n : ℕ} (i : Fin n) : L.Term (Empty ⊕ Fin n) := Term.var (Sum.inr i)

/-- Constant symbols as terms. -/
def ct {n : ℕ} (s : ℕ ⊕ ℕ ⊕ Unit) : L'.Term (Empty ⊕ Fin n) := Constants.term (L := L') (show L'.Constants from s)

/-- The expansion of a structure by values of the constants. -/
abbrev expand (M : Type*) [LSet.Structure M] (v : ℕ ⊕ ℕ ⊕ Unit → M) : L'.Structure M where
  funMap := fun {n} => match n with
    | 0 => fun f _ => v f
    | _ + 1 => fun f _ => Empty.elim f
  RelMap := fun {_} r x => FirstOrder.Language.Structure.RelMap (L := LSet) (show LSet.Relations _ from r) x

/-- Value of a constant. -/
def val (M : Type*) [L'.Structure M] (s : ℕ ⊕ ℕ ⊕ Unit) : M :=
  FirstOrder.Language.Structure.funMap (L := L') (show L'.Functions 0 from s) (fun i => i.elim0)

theorem val_ct {M : Type*} [L'.Structure M] {n : ℕ} (s : ℕ ⊕ ℕ ⊕ Unit) (v : Empty ⊕ Fin n → M) :
    (ct s).realize v = val M s := by
  rw [ct, val, Constants.term, Term.realize]
  congr 1
  funext i; exact i.elim0

/-- Membership in the expanded language. -/
def Mem' {M : Type*} [L'.Structure M] (x y : M) : Prop :=
  FirstOrder.Language.Structure.RelMap (L := L') (MemRel.mem : L'.Relations 2) ![x, y]

theorem realize_memF {M : Type*} [L'.Structure M] {n : ℕ} (t s : L'.Term (Empty ⊕ Fin n)) (v : Empty → M)
    (xs : Fin n → M) :
    (memF t s).Realize v xs ↔ Mem' (t.realize (Sum.elim v xs)) (s.realize (Sum.elim v xs)) :=
  BoundedFormula.realize_rel₂

/-- `c 0` is empty. -/
def sZero : L'.Sentence := BoundedFormula.all (BoundedFormula.not (memF (bv 0) (ct (Sum.inl 0))))
/-- `c (n+1) = c n ∪ {c n}`. -/
def sSucc (n : ℕ) : L'.Sentence := BoundedFormula.all (BoundedFormula.iff (memF (bv 0) (ct (Sum.inl (n + 1))))
  (memF (bv 0) (ct (Sum.inl n)) ⊔ Term.bdEqual (bv 0) (ct (Sum.inl n))))
/-- `c n ∈ a`. -/
def sIn (n : ℕ) : L'.Sentence := memF (ct (Sum.inl n)) (ct (Sum.inr (Sum.inr ())))
/-- `d (n+1) ∈ d n`. -/
def sDesc (n : ℕ) : L'.Sentence := memF (ct (Sum.inr (Sum.inl (n + 1)))) (ct (Sum.inr (Sum.inl n)))

section realize
variable {M : Type*} [L'.Structure M]

theorem r_zero : M ⊨ sZero ↔ ∀ z : M, ¬ Mem' z (val M (Sum.inl 0)) := by
  simp only [Sentence.Realize, Formula.Realize, sZero, BoundedFormula.realize_all, BoundedFormula.realize_not,
    realize_memF, val_ct]
  rfl

theorem r_succ (n : ℕ) : M ⊨ sSucc n ↔
    ∀ z : M, Mem' z (val M (Sum.inl (n + 1))) ↔ Mem' z (val M (Sum.inl n)) ∨ z = val M (Sum.inl n) := by
  simp only [Sentence.Realize, Formula.Realize, sSucc, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_memF, val_ct]
  rfl

theorem r_in (n : ℕ) : M ⊨ sIn n ↔ Mem' (val M (Sum.inl n)) (val M (Sum.inr (Sum.inr ()))) := by
  simp only [Sentence.Realize, Formula.Realize, sIn, realize_memF, val_ct]

theorem r_desc (n : ℕ) :
    M ⊨ sDesc n ↔ Mem' (val M (Sum.inr (Sum.inl (n + 1)))) (val M (Sum.inr (Sum.inl n))) := by
  simp only [Sentence.Realize, Formula.Realize, sDesc, realize_memF, val_ct]

end realize

/-- The theory of a model of `T` with a code for `A` and a descending chain, up to stage `K`. -/
def TK (T : LSet.Theory) (A : Set ℕ) (K : ℕ) : L'.Theory :=
  incl.onTheory T ∪ {σ | σ = sZero ∨ (∃ n, σ = sSucc n) ∨ (∃ n < K, n ∈ A ∧ σ = sIn n) ∨
    (∃ n < K, n ∉ A ∧ σ = (sIn n).not) ∨ ∃ n < K, σ = sDesc n}

theorem TK_mono (T : LSet.Theory) (A : Set ℕ) : Monotone (TK T A) := by
  intro K K' h σ hσ
  rcases hσ with hσ | hσ | hσ | ⟨n, hn, h1⟩ | ⟨n, hn, h1⟩ | ⟨n, hn, h1⟩
  · exact Or.inl hσ
  · exact Or.inr (Or.inl hσ)
  · exact Or.inr (Or.inr (Or.inl hσ))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hn.trans_le h, h1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hn.trans_le h, h1⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨n, hn.trans_le h, h1⟩))))

theorem TK_sat (T : LSet.Theory) (M : Type) [LSet.Structure M] [Nonempty M] (hM : M ⊨ T) (hB : Basic M)
    (A : Set ℕ) (K : ℕ) : (TK T A K).IsSatisfiable := by
  obtain ⟨c, hc⟩ := exists_num hB
  obtain ⟨a, ha⟩ := exists_set hB c A K
  letI : L'.Structure M := expand M (Sum.elim c (Sum.elim (fun n => c (K - n)) fun _ => a))
  haveI : incl.IsExpansionOn M := ⟨fun f _ => Empty.elim f, fun _ _ => rfl⟩
  have hm : ∀ n, Mem (c n) a ↔ n < K ∧ n ∈ A := by
    intro n
    rw [ha]
    constructor
    · rintro ⟨k, h1, h2, h3⟩
      rw [hc.inj h3]; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨n, h1, h2, rfl⟩
  have : M ⊨ TK T A K := by
    refine ((LHom.onTheory_model incl T).2 hM).union (Theory.model_iff _ |>.2 ?_)
    rintro σ (rfl | ⟨n, rfl⟩ | ⟨n, hn, h1, rfl⟩ | ⟨n, hn, h1, rfl⟩ | ⟨n, hn, rfl⟩)
    · exact r_zero.2 hc.1
    · exact (r_succ n).2 (hc.2 n)
    · exact (r_in n).2 ((hm n).2 ⟨hn, h1⟩)
    · exact (Sentence.realize_not M).2 fun h => h1 ((hm n).1 ((r_in n).1 h)).2
    · refine (r_desc n).2 ?_
      show Mem (c (K - (n + 1))) (c (K - n))
      exact (hc.mem _ _).2 ⟨K - (n + 1), by omega, rfl⟩
  exact Theory.Model.isSatisfiable M

theorem card_L' : L'.card ≤ ℵ₀ := by
  have h1 : ∀ n, Countable (L'.Functions n) := by
    intro n
    cases n with
    | zero => exact inferInstanceAs (Countable (ℕ ⊕ ℕ ⊕ Unit))
    | succ n => exact inferInstanceAs (Countable Empty)
  have h2 : ∀ n, Countable (L'.Relations n) := by
    intro n
    have : Subsingleton (MemRel n) := ⟨fun a b => by cases a; cases b; rfl⟩
    exact inferInstanceAs (Countable (MemRel n))
  have : Countable L'.Symbols := inferInstanceAs (Countable ((Σ l, L'.Functions l) ⊕ Σ l, L'.Relations l))
  exact mk_le_aleph0

/-- A countable model of `T` coding `A`, with a descending chain; and models of each infinite cardinality. -/
theorem exists_model (T : LSet.Theory) (hT : ∃ (M : Type) (_ : LSet.Structure M) (_ : Nonempty M), M ⊨ T ∧ Basic M)
    (A : Set ℕ) (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) :
    ∃ N : Theory.ModelType.{0, 0, 0} T, #N = κ ∧ IllFounded N ∧ Codes N A := by
  obtain ⟨M, _, _, hM, hB⟩ := hT
  have hsat : Theory.IsSatisfiable (⋃ K, TK T A K) :=
    (Theory.isSatisfiable_directed_union_iff (TK_mono T A).directed_le).2 fun K => TK_sat T M hM hB A K
  have key : ∀ N : Theory.ModelType.{0, 0, 0} (⋃ K, TK T A K),
      (∀ z : N, ¬ Mem' z (val N (Sum.inl 0))) ∧
      (∀ n, ∀ z : N, Mem' z (val N (Sum.inl (n + 1))) ↔ Mem' z (val N (Sum.inl n)) ∨ z = val N (Sum.inl n)) ∧
      (∀ n, Mem' (val N (Sum.inl n)) (val N (Sum.inr (Sum.inr ()))) ↔ n ∈ A) ∧
      ∀ n, Mem' (val N (Sum.inr (Sum.inl (n + 1)))) (val N (Sum.inr (Sum.inl n))) := by
    intro N
    have h : ∀ (K : ℕ) (σ : L'.Sentence), σ ∈ TK T A K → N ⊨ σ := fun K σ hσ =>
      Theory.realize_sentence_of_mem (⋃ K, TK T A K) (Set.mem_iUnion.2 ⟨K, hσ⟩)
    refine ⟨r_zero.1 (h 0 _ (Or.inr (Or.inl rfl))), fun n => (r_succ n).1 (h 0 _ (Or.inr (Or.inr (Or.inl ⟨n, rfl⟩)))),
      fun n => ⟨fun h1 => ?_, fun h1 => ?_⟩, fun n => ?_⟩
    · by_contra h2
      have h3 := h (n + 1) _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, n.lt_succ_self, h2, rfl⟩)))))
      exact (Sentence.realize_not N).1 h3 ((r_in n).2 h1)
    · exact (r_in n).1 (h (n + 1) _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, n.lt_succ_self, h1, rfl⟩)))))
    · exact (r_desc n).1 (h (n + 1) _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨n, n.lt_succ_self, rfl⟩))))))
  have hnum : ∀ N : Theory.ModelType.{0, 0, 0} (⋃ K, TK T A K),
      @IsNum N (incl.reduct N) fun n => val N (Sum.inl n) := fun N => ⟨(key N).1, (key N).2.1⟩
  obtain ⟨N₀⟩ := hsat
  have hinf : Infinite N₀ := by
    letI : LSet.Structure N₀ := incl.reduct N₀
    exact Infinite.of_injective _ (hnum N₀).inj
  obtain ⟨N, hN⟩ := Theory.exists_model_card_eq (T := ⋃ K, TK T A K) ⟨N₀, hinf⟩ κ hκ (by
    simpa using card_L'.trans hκ)
  letI : LSet.Structure N := incl.reduct N
  haveI : incl.IsExpansionOn N := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hNT : N ⊨ T := by
    rw [← LHom.onTheory_model incl T]
    exact (Theory.model_iff _).2 fun σ hσ =>
      Theory.realize_sentence_of_mem (⋃ K, TK T A K) (Set.mem_iUnion.2 ⟨0, Or.inl hσ⟩)
  exact ⟨@Theory.ModelType.mk LSet T N (incl.reduct N) hNT N.nonempty', hN,
    ⟨fun n => val N (Sum.inr (Sum.inl n)), (key N).2.2.2⟩,
    ⟨fun n => val N (Sum.inl n), val N (Sum.inr (Sum.inr ())), hnum N, (key N).2.2.1⟩⟩

theorem family (T : LSet.Theory) (hT : ∃ (M : Type) (_ : LSet.Structure M) (_ : Nonempty M), M ⊨ T ∧ Basic M)
    (hB : ∀ N : Theory.ModelType.{0, 0, 0} T, Basic N) :
    ∃ U : Set ℕ → Theory.ModelType.{0, 0, 0} T,
        (∀ A, Countable (U A) ∧ IllFounded (U A)) ∧ ∀ A B, A ≠ B → IsEmpty (U A ≃[LSet] U B) := by
  choose N h1 h2 h3 using fun A => exists_model T hT A ℵ₀ le_rfl
  have hc : ∀ A, Countable (N A) := fun A => mk_le_aleph0_iff.1 (h1 A).le
  let S : Setoid (Set ℕ) := ⟨fun A B => Nonempty (N A ≃[LSet] N B),
    ⟨fun A => ⟨FirstOrder.Language.Equiv.refl LSet (N A)⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨f.comp e⟩⟩⟩
  have hfib : ∀ q : Quotient S, #((Quotient.mk S) ⁻¹' {q}) ≤ ℵ₀ := by
    intro q
    obtain ⟨A, rfl⟩ := Quotient.exists_rep q
    haveI := hc A
    refine Set.Countable.le_aleph0 ((codes_countable (hB (N A))).mono ?_)
    intro B hBA
    obtain ⟨e⟩ : Nonempty (N B ≃[LSet] N A) := Quotient.exact hBA
    exact (h3 B).equiv e
  have hle := mk_le_mk_mul_of_mk_preimage_le (Quotient.mk S) hfib
  have hlt : ℵ₀ < #(Set ℕ) := by rw [mk_set, mk_nat]; exact cantor _
  have hcard : #(Set ℕ) ≤ #(Quotient S) := by
    by_contra h
    push Not at h
    exact absurd hle (not_le.2 (mul_lt_of_lt hlt.le h hlt))
  obtain ⟨g⟩ := (le_def _ _).1 hcard
  refine ⟨fun A => N (g A).out, fun A => ⟨hc _, h2 _⟩, fun A B hAB => ⟨fun e => hAB ?_⟩⟩
  apply g.injective
  rw [← Quotient.out_eq (g A), ← Quotient.out_eq (g B)]
  exact Quotient.sound ⟨e⟩

/-! ### The basic axioms as sentences -/

/-- Membership formula in the language of set theory. -/
def memS {n : ℕ} (t s : LSet.Term (Empty ⊕ Fin n)) : LSet.BoundedFormula Empty n :=
  Relations.boundedFormula₂ (MemRel.mem : LSet.Relations 2) t s

theorem realize_memS {M : Type*} [LSet.Structure M] {n : ℕ} (t s : LSet.Term (Empty ⊕ Fin n)) (v : Empty → M)
    (xs : Fin n → M) :
    (memS t s).Realize v xs ↔ Mem (t.realize (Sum.elim v xs)) (s.realize (Sum.elim v xs)) :=
  BoundedFormula.realize_rel₂

/-- Extensionality. -/
def extS : LSet.Sentence := BoundedFormula.all (BoundedFormula.all (BoundedFormula.imp
  (BoundedFormula.all (BoundedFormula.iff (memS (n := 3) (bv 2) (bv 0)) (memS (n := 3) (bv 2) (bv 1))))
  (Term.bdEqual (bv (n := 2) 0) (bv (n := 2) 1))))
/-- Empty set. -/
def empS : LSet.Sentence := BoundedFormula.ex (BoundedFormula.all (BoundedFormula.not (memS (n := 2) (bv 1) (bv 0))))
/-- Adjunction. -/
def adjS : LSet.Sentence := BoundedFormula.all (BoundedFormula.all (BoundedFormula.ex (BoundedFormula.all
  (BoundedFormula.iff (memS (n := 4) (bv 3) (bv 2))
    (memS (n := 4) (bv 3) (bv 0) ⊔ Term.bdEqual (bv (n := 4) 3) (bv (n := 4) 1))))))

theorem basic_iff (M : Type*) [LSet.Structure M] : Basic M ↔ M ⊨ extS ∧ M ⊨ empS ∧ M ⊨ adjS := by
  simp only [Sentence.Realize, Formula.Realize, extS, empS, adjS, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_iff, BoundedFormula.realize_not,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_memS]
  rfl

end OMA.P447749

open OMA.P447749

theorem OMA.solution : type_of% @OMA.S_mo_447749.main := by
  constructor
  · intro T hT hB
    have hB' : ∀ N : FirstOrder.Language.Theory.ModelType.{0, 0, 0} T, Basic N := fun N => hB N N.is_model
    obtain ⟨M⟩ := hT
    have hT' : ∃ (M : Type) (_ : LSet.Structure M) (_ : Nonempty M), M ⊨ T ∧ Basic M :=
      ⟨M, inferInstance, inferInstance, M.is_model, hB' M⟩
    refine ⟨fun κ hκ => ?_, family T hT' hB'⟩
    obtain ⟨N, hN, -⟩ := exists_model T hT' ∅ κ hκ
    exact ⟨N, hN⟩
  · intro V _ _ hV
    have hB : ∀ N : FirstOrder.Language.Theory.ModelType.{0, 0, 0} (LSet.completeTheory V), Basic N := by
      intro N
      rw [basic_iff] at hV ⊢
      exact ⟨(FirstOrder.Language.realize_iff_of_model_completeTheory V N _).2 hV.1,
        (FirstOrder.Language.realize_iff_of_model_completeTheory V N _).2 hV.2.1,
        (FirstOrder.Language.realize_iff_of_model_completeTheory V N _).2 hV.2.2⟩
    obtain ⟨M⟩ : (LSet.completeTheory V).IsSatisfiable := FirstOrder.Language.Theory.Model.isSatisfiable V
    obtain ⟨U, h1, h2⟩ := family (LSet.completeTheory V) ⟨M, inferInstance, inferInstance, M.is_model, hB M⟩ hB
    refine ⟨fun A => FirstOrder.Language.Theory.ModelType.of ∅ (U A), fun A => ⟨(h1 A).1, (h1 A).2, fun σ => ?_⟩, h2⟩
    exact FirstOrder.Language.realize_iff_of_model_completeTheory V (U A) σ
