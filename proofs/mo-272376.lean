import OMAStatements.S_mo_272376

open OMA.S_mo_272376

namespace Mo272376

def topWord {r s : ℕ} (hs : 3 ≤ s) (x : Fin (s - 1) → Fin r) : Word r s :=
  ⟨⟨s - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩, x⟩

lemma topWord_injective {r s : ℕ} (hs : 3 ≤ s) :
    Function.Injective (topWord (r := r) hs) := by
  intro x y h
  let read : Word r s → (Fin (s - 1) → Fin r) := fun w =>
    if hw : w.1.val = s - 1 then fun i => w.2 (Fin.cast hw.symm i) else x
  have he := congrArg read h
  simpa [read, topWord] using he

def coordinateSubmodule (K : Type) [Field K] {r s : ℕ} (hs : 3 ≤ s)
    (A : Set (Fin (s - 1) → Fin r)) : Submodule K (Word r s → K) where
  carrier := {f | ∀ w, w ∉ topWord hs '' A → f w = 0}
  zero_mem' := by
    intro w hw
    rfl
  add_mem' := by
    intro f g hf hg w hw
    change f w + g w = 0
    rw [hf w hw, hg w hw, add_zero]
  smul_mem' := by
    intro c f hf w hw
    change c * f w = 0
    rw [hf w hw, mul_zero]

lemma coordinate_vanishes {K : Type} [Field K] {r s : ℕ} {hs : 3 ≤ s}
    {A : Set (Fin (s - 1) → Fin r)} {f : Word r s → K}
    (hf : f ∈ coordinateSubmodule K hs A) (w : Word r s)
    (hw : w.1.val < s - 1) : f w = 0 := by
  apply hf w
  rintro ⟨x, hx, he⟩
  have he' := congrArg (fun v : Word r s => v.1.val) he
  change s - 1 = w.1.val at he'
  omega

def coordinateIdeal (K : Type) [Field K] {r s : ℕ} (hs : 3 ≤ s)
    (A : Set (Fin (s - 1) → Fin r)) : Ideals K r s := by
  refine ⟨coordinateSubmodule K hs A, ?_⟩
  intro a f hf
  constructor <;> intro w hw
  · have hlt := (Finset.mem_Ico.mp w.1.property).2
    unfold leftShift
    split
    · split
      · apply coordinate_vanishes hf
        change w.1.val - 1 < s - 1
        omega
      · rfl
    · rfl
  · have hlt := (Finset.mem_Ico.mp w.1.property).2
    unfold rightShift
    split
    · split
      · apply coordinate_vanishes hf
        change w.1.val - 1 < s - 1
        omega
      · rfl
    · rfl

lemma coordinateIdeal_injective (K : Type) [Field K] {r s : ℕ} (hs : 3 ≤ s) :
    Function.Injective (coordinateIdeal K (r := r) hs) := by
  classical
  intro A B h
  have he : coordinateSubmodule K hs A = coordinateSubmodule K hs B :=
    congrArg (fun I : Ideals K r s => I.1) h
  have incl (C D : Set (Fin (s - 1) → Fin r))
      (hle : coordinateSubmodule K hs C ≤ coordinateSubmodule K hs D) : C ⊆ D := by
    intro x hx
    let u : Word r s → K := fun w => if w = topWord hs x then 1 else 0
    have hu : u ∈ coordinateSubmodule K hs C := by
      intro w hw
      have hn : w ≠ topWord hs x := by
        intro e
        subst w
        exact hw ⟨x, hx, rfl⟩
      simp [u, hn]
    by_contra hn
    have hw : topWord hs x ∉ topWord hs '' D := by
      rintro ⟨y, hy, e⟩
      obtain rfl := topWord_injective hs e
      exact hn hy
    have hz : u (topWord hs x) = 0 := (hle hu) _ hw
    simp [u] at hz
  exact Set.Subset.antisymm (incl A B he.le) (incl B A he.ge)

lemma word_card (r s : ℕ) [DecidableEq (Word r s)] :
    Fintype.card (Word r s) = ∑ d ∈ Finset.Ico 2 s, r ^ d := by
  classical
  rw [Fintype.card_sigma]
  simp [Finset.sum_attach]

lemma span_surjective (K ι : Type) [Field K] [Fintype ι] :
    Function.Surjective (fun v : Fin (Fintype.card ι) → (ι → K) =>
      Submodule.span K (Set.range v)) := by
  classical
  intro U
  let k := Module.finrank K U
  let b : Module.Basis (Fin k) K U := Module.finBasis K U
  have hk : k ≤ Fintype.card ι := by
    simpa using (Submodule.finrank_le U)
  let v : Fin (Fintype.card ι) → (ι → K) :=
    fun i => if h : i.val < k then (b ⟨i.val, h⟩ : ι → K) else 0
  refine ⟨v, le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases h : i.val < k
    · simpa [v, h] using (b ⟨i.val, h⟩).property
    · simp [v, h]
  · intro x hx
    have he := congrArg U.subtype (b.sum_repr ⟨x, hx⟩)
    simp only [map_sum, map_smul] at he
    change U.subtype ⟨x, hx⟩ ∈ Submodule.span K (Set.range v)
    rw [← he]
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hk⟩, ?_⟩
    simp [v, i.isLt]

end Mo272376

theorem OMA.solution : type_of% @OMA.S_mo_272376.main := by
  classical
  intro K _ _ r s hs
  letI : Fintype K := Fintype.ofFinite K
  letI : Finite (Ideals K r s) := Finite.of_injective
    (fun I : Ideals K r s => (I.1 : Set (Word r s → K))) (by
      intro I J h
      apply Subtype.ext
      exact SetLike.coe_injective h)
  constructor
  · have h := Nat.card_le_card_of_injective _ (Mo272376.coordinateIdeal_injective K (r := r) hs)
    simpa [Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fun] using h
  · have h₁ : Nat.card (Ideals K r s) ≤ Nat.card (Submodule K (Word r s → K)) :=
      Nat.card_le_card_of_injective (fun I : Ideals K r s => I.1) Subtype.val_injective
    have h₂ := Nat.card_le_card_of_surjective _ (Mo272376.span_surjective K (Word r s))
    calc
      Nat.card (Ideals K r s) ≤ Nat.card (Submodule K (Word r s → K)) := h₁
      _ ≤ Nat.card (Fin (Fintype.card (Word r s)) → (Word r s → K)) := h₂
      _ = (Nat.card K) ^ ((∑ d ∈ Finset.Ico 2 s, r ^ d) ^ 2) := by
        simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
        rw [← pow_mul, Mo272376.word_card, pow_two]
