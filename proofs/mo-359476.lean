import OMAStatements.S_mo_359476

namespace OMA
namespace BinaryWordClosure

private abbrev Word := List Bool

private def up (A : Set Word) : Set Word := {w | ∃ v ∈ A, v <:+ w}

private theorem up_empty : up ∅ = ∅ := by
  ext w
  simp [up]

private theorem subset_up (A : Set Word) : A ⊆ up A :=
  fun w hw => ⟨w, hw, List.suffix_rfl⟩

private theorem up_up (A : Set Word) : up (up A) = up A := by
  apply Set.Subset.antisymm _ (subset_up (up A))
  rintro w ⟨v, ⟨u, huA, huv⟩, hvw⟩
  exact ⟨u, huA, huv.trans hvw⟩

private theorem up_union (A B : Set Word) : up (A ∪ B) = up A ∪ up B := by
  ext w
  constructor
  · rintro ⟨v, hv | hv, hvw⟩
    · exact Or.inl ⟨v, hv, hvw⟩
    · exact Or.inr ⟨v, hv, hvw⟩
  · rintro (⟨v, hv, hvw⟩ | ⟨v, hv, hvw⟩)
    · exact ⟨v, Or.inl hv, hvw⟩
    · exact ⟨v, Or.inr hv, hvw⟩

private def evenWords : Set Word := {w | w.length % 2 = 0}

private def falseHead : Set Word := {w | w.head? = some false}

private inductive Generated : Set Word → Prop
  | even : Generated evenWords
  | head : Generated falseHead
  | compl {A} : Generated A → Generated Aᶜ
  | union {A B} : Generated A → Generated B → Generated (A ∪ B)
  | up {A} : Generated A → Generated (up A)

private theorem Generated.inter {A B : Set Word} (hA : Generated A) (hB : Generated B) :
    Generated (A ∩ B) := by
  simpa only [Set.compl_union, compl_compl] using (hA.compl.union hB.compl).compl

private theorem Generated.univ : Generated Set.univ := by
  simpa using Generated.even.union Generated.even.compl

private theorem Generated.empty : Generated ∅ := by
  simpa using Generated.univ.compl

private def algebra : BooleanSubalgebra (Set Word) where
  carrier := {A | Generated A}
  supClosed' := by
    intro A hA C hC
    exact Generated.union hA hC
  infClosed' := by
    intro A hA C hC
    exact Generated.inter hA hC
  compl_mem' := Generated.compl
  bot_mem' := Generated.empty

private abbrev B := ↥algebra

private def close (A : B) : B := ⟨up A.val, Generated.up A.property⟩

private theorem close_axioms :
    close ⊥ = ⊥ ∧ (∀ x, x ≤ close x) ∧ (∀ x, close (close x) = close x) ∧
      ∀ x y, close (x ⊔ y) = close x ⊔ close y := by
  refine ⟨Subtype.ext up_empty, fun x => subset_up x.val, ?_, ?_⟩
  · intro x
    exact Subtype.ext (up_up x.val)
  · intro x y
    exact Subtype.ext (up_union x.val y.val)

private theorem finite_generation :
    ∃ G : Finset B, ∀ T : Set B, (∀ g ∈ G, g ∈ T) → (∀ x ∈ T, xᶜ ∈ T) →
      (∀ x ∈ T, ∀ y ∈ T, x ⊔ y ∈ T) → (∀ x ∈ T, close x ∈ T) → ∀ x, x ∈ T := by
  classical
  refine ⟨{⟨evenWords, Generated.even⟩, ⟨falseHead, Generated.head⟩},
    ?_⟩
  rintro T hG hCompl hSup hClose ⟨A, hA⟩
  induction hA with
  | even => exact hG _ (Finset.mem_insert_self _ _)
  | head => exact hG _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  | compl _ ih => exact hCompl _ ih
  | union _ _ ihA ihB => exact hSup _ ihA _ ihB
  | up _ ih => exact hClose _ ih

private def parity (n : ℕ) : Set Word := {w | w.length % 2 = n % 2}

private theorem generated_parity (n : ℕ) : Generated (parity n) := by
  by_cases hn : n % 2 = 0
  · simpa [parity, evenWords, hn] using Generated.even
  · have h : parity n = evenWordsᶜ := by
      ext w
      change (w.length % 2 = n % 2) ↔ ¬ (w.length % 2 = 0)
      omega
    rw [h]
    exact Generated.even.compl

private def tail (n : ℕ) : Set Word := {w | n ≤ w.length}

-- Alternating parity and taking up-closure produces successive length tails.
private theorem tail_succ (n : ℕ) : tail (n + 1) = up (tail n ∩ parity (n + 1)) := by
  ext w
  constructor
  · intro hw
    change n + 1 ≤ w.length at hw
    let v := w.drop (w.length - (n + 1))
    have hlen : v.length = n + 1 := by
      dsimp [v]
      rw [List.length_drop]
      omega
    exact ⟨v, ⟨by change n ≤ v.length; omega, by simp [parity, hlen]⟩,
      List.drop_suffix _ _⟩
  · rintro ⟨v, ⟨hv, hp⟩, hvw⟩
    change n ≤ v.length at hv
    change v.length % 2 = (n + 1) % 2 at hp
    change n + 1 ≤ w.length
    have hlen := hvw.length_le
    omega

private theorem generated_tail (n : ℕ) : Generated (tail n) := by
  induction n with
  | zero =>
    have h : tail 0 = Set.univ := by ext w; simp [tail]
    exact h ▸ Generated.univ
  | succ n ih =>
    rw [tail_succ]
    exact (ih.inter (generated_parity _)).up

private def level (n : ℕ) : Set Word := {w | w.length = n}

private theorem generated_level (n : ℕ) : Generated (level n) := by
  have h : level n = tail n ∩ (tail (n + 1))ᶜ := by
    ext w
    change (w.length = n) ↔ n ≤ w.length ∧ ¬ (n + 1 ≤ w.length)
    omega
  rw [h]
  exact (generated_tail n).inter (generated_tail (n + 1)).compl

private def cone (w : Word) : Set Word := {v | w <:+ v}

private theorem up_singleton (w : Word) : up {w} = cone w := by
  ext v
  simp [up, cone]

private def headColor (b : Bool) : Set Word :=
  if b then falseHeadᶜ else falseHead

private theorem generated_headColor (b : Bool) : Generated (headColor b) := by
  cases b
  · exact Generated.head
  · exact Generated.head.compl

private theorem cons_mem_headColor (a b : Bool) (w : Word) :
    a :: w ∈ headColor b ↔ a = b := by
  cases a <;> cases b <;> simp [headColor, falseHead]

private theorem singleton_cons (b : Bool) (w : Word) :
    {b :: w} = (cone w ∩ level (w.length + 1)) ∩ headColor b := by
  ext v
  constructor
  · intro hv
    rw [Set.mem_singleton_iff] at hv
    subst v
    exact ⟨⟨List.suffix_cons _ _, rfl⟩, (cons_mem_headColor _ _ _).2 rfl⟩
  · rintro ⟨⟨hSuffix, hLevel⟩, hHead⟩
    change w <:+ v at hSuffix
    obtain ⟨u, rfl⟩ := hSuffix
    change (u ++ w).length = w.length + 1 at hLevel
    rw [List.length_append] at hLevel
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (show u.length = 1 by omega)
    have hab := (cons_mem_headColor a b w).1 hHead
    simp [hab]

private theorem generated_singleton (w : Word) : Generated {w} := by
  induction w with
  | nil =>
    have h : level 0 = {([] : Word)} := by ext v; simp [level]
    exact h ▸ generated_level 0
  | cons b w ih =>
    rw [singleton_cons]
    have hc : Generated (cone w) := up_singleton w ▸ ih.up
    exact (hc.inter (generated_level _)).inter (generated_headColor b)

private def coneElement (w : Word) : B :=
  ⟨cone w, up_singleton w ▸ (generated_singleton w).up⟩

private theorem coneElement_le {v w : Word} : coneElement v ≤ coneElement w ↔ w <:+ v := by
  change cone v ⊆ cone w ↔ w <:+ v
  exact ⟨fun h => h (List.suffix_rfl : v ∈ cone v), fun h _ hv => h.trans hv⟩

private def branchWord (s : ℕ → Bool) : ℕ → Word
  | 0 => []
  | n + 1 => s n :: branchWord s n

@[simp] private theorem branchWord_length (s : ℕ → Bool) (n : ℕ) :
    (branchWord s n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [branchWord, ih]

private theorem branchWord_suffix (s : ℕ → Bool) {n m : ℕ} (h : n ≤ m) :
    branchWord s n <:+ branchWord s m := by
  induction h with
  | refl => exact List.suffix_rfl
  | step _ ih => exact ih.trans (List.suffix_cons _ _)

private def branch (s : ℕ → Bool) (n : ℕ) : B := coneElement (branchWord s n)

private theorem branch_strictAnti (s : ℕ → Bool) : StrictAnti (branch s) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  refine lt_of_le_not_ge (coneElement_le.2 (List.suffix_cons _ _)) ?_
  intro h
  have hlen := (coneElement_le.1 h).length_le
  simp at hlen

private theorem branch_lower_bound (s : ℕ → Bool) (b : B)
    (hb : ∀ n, b ≤ branch s n) : b = ⊥ := by
  apply Subtype.ext
  change b.val = ∅
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro w hw
  have hs : branchWord s (w.length + 1) <:+ w := hb (w.length + 1) hw
  have hlen := hs.length_le
  simp at hlen

private theorem branch_eq_of_cofinal {s t : ℕ → Bool}
    (h : ∀ n, ∃ m, branch t m ≤ branch s n) : s = t := by
  funext n
  obtain ⟨m, hm⟩ := h (n + 1)
  have hs := coneElement_le.1 hm
  have hnm : n + 1 ≤ m := by simpa using hs.length_le
  have ht := branchWord_suffix t hnm
  have hst := List.suffix_of_suffix_length_le hs ht (by simp)
  have heq := hst.eq_of_length_le (by simp)
  exact (List.cons.inj heq).1

private theorem branch_injective : Function.Injective branch := by
  intro s t h
  exact branch_eq_of_cofinal fun n => ⟨n, (congrFun h n).ge⟩

-- adapted from `not_separable_dual_B` in mo-156621.lean
private theorem binary_streams_uncountable : ¬ Countable (ℕ → Bool) := by
  intro hCount
  obtain ⟨surj, hsurj⟩ := exists_surjective_nat (ℕ → Bool)
  let diag : ℕ → Bool := fun n => !(surj n n)
  obtain ⟨k, hk⟩ := hsurj diag
  have hkk := congrFun hk k
  dsimp [diag] at hkk
  cases h : surj k k <;> simp [h] at hkk

private theorem many_branches :
    ∃ S : Set (ℕ → B), ¬ S.Countable ∧
      (∀ f ∈ S, StrictAnti f ∧ ∀ b, (∀ n, b ≤ f n) → b = ⊥) ∧
      ∀ f ∈ S, ∀ g ∈ S, f ≠ g →
        ¬ ((∀ n, ∃ m, g m ≤ f n) ∧ (∀ n, ∃ m, f m ≤ g n)) := by
  refine ⟨Set.range branch, ?_, ?_, ?_⟩
  · intro hCount
    have : Countable (Set.range branch) := hCount.to_subtype
    apply binary_streams_uncountable
    exact Function.Injective.countable
      (f := fun s => (⟨branch s, Set.mem_range_self s⟩ : Set.range branch))
      (fun _ _ h => branch_injective (congrArg Subtype.val h))
  · rintro _ ⟨s, rfl⟩
    exact ⟨branch_strictAnti s, branch_lower_bound s⟩
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hne ⟨h, _⟩
    exact hne (congrArg branch (branch_eq_of_cofinal h))

end BinaryWordClosure
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_359476.main := by
  exact ⟨OMA.BinaryWordClosure.B, inferInstance, OMA.BinaryWordClosure.close,
    OMA.BinaryWordClosure.close_axioms, OMA.BinaryWordClosure.finite_generation,
    OMA.BinaryWordClosure.many_branches⟩

