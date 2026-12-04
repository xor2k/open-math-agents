import OMAStatements.S_mo_468146

open OMA.S_mo_468146
open scoped BigOperators

namespace OMA.S_mo_468146

lemma sum_indicators_eq_card_filter {β : Type*} (C : Finset β)
    (p : β → Prop) [DecidablePred p] :
    (∑ T ∈ C, if p T then (1 : ℕ) else 0) = (C.filter p).card := by
  calc
    (∑ T ∈ C, if p T then (1 : ℕ) else 0) =
        ∑ _T ∈ C.filter p, (1 : ℕ) :=
      (Finset.sum_filter p (fun _ => (1 : ℕ))).symm
    _ = (C.filter p).card := by
      simp only [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one]

variable {α : Type*} [DecidableEq α]

def selectedBlocks (S : Finset α) (x : Finset α → Bool) : Finset (Finset α) :=
  (columns S).filter (fun T => x T = true)

def blockIndicator (P : Finset (Finset α)) (T : Finset α) : Bool :=
  if T ∈ P then true else false

lemma mem_columns_iff (S T : Finset α) :
    T ∈ columns S ↔ T.Nonempty ∧ T ⊆ S := by
  rw [columns, Finset.mem_erase, Finset.mem_powerset]
  exact ⟨fun h => ⟨Finset.nonempty_of_ne_empty h.1, h.2⟩,
    fun h => ⟨h.1.ne_empty, h.2⟩⟩

lemma mem_selectedBlocks (S : Finset α) (x : Finset α → Bool) (T : Finset α) :
    T ∈ selectedBlocks S x ↔ T ∈ columns S ∧ x T = true := by
  simp only [selectedBlocks, Finset.mem_filter]

lemma blockIndicator_eq_true (P : Finset (Finset α)) (T : Finset α) :
    blockIndicator P T = true ↔ T ∈ P := by
  by_cases h : T ∈ P <;> simp [blockIndicator, h]

lemma selectedBlocks_indicator (S : Finset α) (P : Finset (Finset α))
    (hP : P ⊆ columns S) : selectedBlocks S (blockIndicator P) = P := by
  apply Finset.ext
  intro T
  rw [mem_selectedBlocks, blockIndicator_eq_true]
  exact ⟨fun h => h.2, fun h => ⟨hP h, h⟩⟩

lemma selectedBlocks_card (S : Finset α) (x : Finset α → Bool) :
    (∑ T ∈ columns S, if x T = true then (1 : ℕ) else 0) =
      (selectedBlocks S x).card :=
  sum_indicators_eq_card_filter (columns S) (fun T => x T = true)

lemma selectedBlocks_sum (S : Finset α) (x : Finset α → Bool)
    (w : Finset α → ℝ) :
    (∑ T ∈ columns S, if x T = true then w T else 0) =
      ∑ T ∈ selectedBlocks S x, w T :=
  (Finset.sum_filter (fun T => x T = true) w).symm

lemma selectedBlocks_cover (S : Finset α) (x : Finset α → Bool) (a : α) :
    (∑ T ∈ columns S, if x T = true ∧ a ∈ T then (1 : ℕ) else 0) = 1 ↔
      ∃! T : Finset α, T ∈ selectedBlocks S x ∧ a ∈ T := by
  have hfilter :
      (selectedBlocks S x).filter (fun T => a ∈ T) =
        (columns S).filter (fun T => x T = true ∧ a ∈ T) :=
    Finset.filter_filter (fun T => x T = true) (fun T => a ∈ T) (columns S)
  rw [sum_indicators_eq_card_filter (columns S) (fun T => x T = true ∧ a ∈ T),
    ← hfilter, Finset.card_eq_one, Finset.singleton_iff_unique_mem]
  simp only [ExistsUnique, Finset.mem_filter]

lemma partition_subset_columns {S : Finset α} {g : ℕ} {z : Finset α → ℝ}
    {D : ℝ} {P : Finset (Finset α)} (hP : PartitionOK S g z D P) :
    P ⊆ columns S := by
  intro T hT
  exact (mem_columns_iff S T).mpr (hP.1 T hT)

lemma binaryOK_iff_selectedBlocks (S : Finset α) (g : ℕ) (z : Finset α → ℝ)
    (D : ℝ) (x : Finset α → Bool) (hx : ∀ T, x T = true → T ∈ columns S) :
    BinaryOK S g z D x ↔ PartitionOK S g z D (selectedBlocks S x) := by
  have hblocks : ∀ T ∈ selectedBlocks S x, T.Nonempty ∧ T ⊆ S := by
    intro T hT
    exact (mem_columns_iff S T).mp ((mem_selectedBlocks S x T).mp hT).1
  unfold BinaryOK PartitionOK
  simp only [selectedBlocks_cover, selectedBlocks_card, selectedBlocks_sum]
  exact ⟨fun h => ⟨hblocks, h.2⟩, fun h => ⟨hx, h.2⟩⟩

def partitionToBinary {S : Finset α} {g : ℕ} {z : Finset α → ℝ} {D : ℝ}
    (P : {P // PartitionOK S g z D P}) : {x // BinaryOK S g z D x} := by
  have hP := partition_subset_columns P.property
  have hx : ∀ T, blockIndicator P.val T = true → T ∈ columns S :=
    fun T hT => hP ((blockIndicator_eq_true P.val T).mp hT)
  refine ⟨blockIndicator P.val,
    (binaryOK_iff_selectedBlocks S g z D (blockIndicator P.val) hx).mpr ?_⟩
  rw [selectedBlocks_indicator S P.val hP]
  exact P.property

def binaryToPartition {S : Finset α} {g : ℕ} {z : Finset α → ℝ} {D : ℝ}
    (x : {x // BinaryOK S g z D x}) : {P // PartitionOK S g z D P} :=
  ⟨selectedBlocks S x.val,
    (binaryOK_iff_selectedBlocks S g z D x.val x.property.1).mp x.property⟩

end OMA.S_mo_468146

theorem OMA.solution : type_of% @OMA.S_mo_468146.main := by
  intro α inst S g z u D
  let e : {P // PartitionOK S g z D P} ≃ {x // BinaryOK S g z D x} :=
    { toFun := partitionToBinary
      invFun := binaryToPartition
      left_inv := by
        intro P
        apply Subtype.ext
        change selectedBlocks S (blockIndicator P.val) = P.val
        exact selectedBlocks_indicator S P.val (partition_subset_columns P.property)
      right_inv := by
        intro x
        apply Subtype.ext
        funext T
        change blockIndicator (selectedBlocks S x.val) T = x.val T
        apply Bool.eq_iff_iff.mpr
        change blockIndicator (selectedBlocks S x.val) T = true ↔ x.val T = true
        rw [blockIndicator_eq_true, mem_selectedBlocks]
        exact ⟨fun h => h.2, fun h => ⟨x.property.1 T h, h⟩⟩ }
  refine ⟨e, ?_⟩
  intro P
  have hselected :=
    selectedBlocks_indicator S P.val (partition_subset_columns P.property)
  have hsum (w : Finset α → ℝ) :
      (∑ T ∈ columns S, if blockIndicator P.val T = true then w T else 0) =
        ∑ T ∈ P.val, w T := by
    rw [selectedBlocks_sum S (blockIndicator P.val) w, hselected]
  exact ⟨blockIndicator_eq_true P.val, hsum z, hsum u⟩
