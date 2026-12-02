import OMAStatements.S_mo_456293
import Mathlib

/-!
For the degenerate triangle suggested by Noam D. Elkies in the discussion of
MathOverflow 456293, the vertices can be taken to be `0`, `e1`, and `e2 = 2 • e1`.
In dimension three the distance is the reciprocal of the Green function.
Counting walks and bounding the tail of the even-time return series gives
`2 * G 3 e2 < G 3 e1`, which reverses the required triangle inequality.
-/

open Finset

namespace OMA.P_mo_456293

open OMA.S_mo_456293

noncomputable section
open Classical

variable {α β γ : Type} [Fintype α] [DecidableEq α]

def marked (f : α → β ⊕ γ) : Finset α :=
  univ.filter (fun i => (f i).isLeft = true)

def joinColors (s : Finset α) (p : s → β) (q : {i : α // i ∉ s} → γ)
    (i : α) : β ⊕ γ :=
  if hi : i ∈ s then .inl (p ⟨i, hi⟩) else .inr (q ⟨i, hi⟩)

lemma marked_join (s : Finset α) (p : s → β) (q : {i : α // i ∉ s} → γ) :
    marked (joinColors s p q) = s := by
  ext i
  change i ∈ marked (joinColors s p q) ↔ _
  unfold marked
  rw [Finset.mem_filter]
  by_cases h : i ∈ s <;> simp [joinColors, h]

def colorFiber [Inhabited β] [Inhabited γ] (s : Finset α) :
    {f : α → β ⊕ γ // marked f = s} ≃
      (s → β) × ({i : α // i ∉ s} → γ) where
  toFun f := (fun i => (f.val i).elim id (fun _ => default),
    fun i => (f.val i).elim (fun _ => default) id)
  invFun v := ⟨joinColors s v.1 v.2, marked_join s v.1 v.2⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    have h : i ∈ s ↔ (f.val i).isLeft = true := by
      have hh := f.property
      have hx : i ∈ marked f.val ↔ (f.val i).isLeft = true :=
         ⟨fun hi => (Finset.mem_filter.mp hi).2,
        fun hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      exact (Iff.of_eq (congrArg (fun t => i ∈ t) hh).symm).trans hx
    change joinColors s _ _ i = f.val i
    cases he : f.val i with
    | inl a => simp [joinColors, h.mpr (by simp [he]), he]
    | inr b => simp [joinColors, show i ∉ s by simp [h, he], he]
  right_inv v := by
    rcases v with ⟨p,q⟩
    apply Prod.ext <;> funext i
    · simp [joinColors, i.property]
    · simp [joinColors, i.property]

def freq {δ : Type} [DecidableEq δ] (f : α → δ) (a : δ) : ℕ :=
  (univ.filter (fun i => f i = a)).card

lemma freq_join_inl (s : Finset α) [DecidableEq β] [DecidableEq γ]
    (p : s → β) (q : {i : α // i ∉ s} → γ) (a : β) :
    freq (joinColors s p q) (.inl a) = freq p a := by
  unfold freq
  refine card_bij (fun i hi => (⟨i, ?_⟩ : s)) ?_ ?_ ?_
  · have hh := (mem_filter.mp hi).2
    by_contra h
    simp [joinColors, h] at hh
  · intro i hi
    have he := (mem_filter.mp hi).2
    have hm : i ∈ s := by by_contra h; simp [joinColors, h] at he
    simpa [joinColors, hm] using he
  · intro i₁ _ i₂ _ he
    exact congrArg Subtype.val he
  · intro i hi
    refine ⟨i.val, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [joinColors, i.property] using (mem_filter.mp hi).2⟩

lemma freq_join_inr (s : Finset α) [DecidableEq β] [DecidableEq γ]
    (p : s → β) (q : {i : α // i ∉ s} → γ) (a : γ) :
    freq (joinColors s p q) (.inr a) = freq q a := by
  unfold freq
  refine card_bij (fun i hi => (⟨i, ?_⟩ : {i : α // i ∉ s})) ?_ ?_ ?_
  · have hh := (mem_filter.mp hi).2
    intro h
    simp [joinColors, h] at hh
  · intro i hi
    have he := (mem_filter.mp hi).2
    have hm : i ∉ s := by intro h; simp [joinColors, h] at he
    simpa [joinColors, hm] using he
  · intro i₁ _ i₂ _ he
    exact congrArg Subtype.val he
  · intro i hi
    refine ⟨i.val, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [joinColors, i.property] using (mem_filter.mp hi).2⟩

lemma freq_reindex {δ α' : Type} [DecidableEq δ] [Fintype α']
    (e : α ≃ α') (f : α' → δ) (a : δ) : freq (f ∘ e) a = freq f a := by
  unfold freq
  refine card_bij (fun i _ => e i) (by simp) (fun _ _ _ _ h => e.injective h) ?_
  intro j hj
  exact ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩

lemma freq_relabel {δ δ' : Type} [DecidableEq δ] [DecidableEq δ']
    (e : δ ≃ δ') (f : α → δ) (a : δ) : freq (e ∘ f) (e a) = freq f a := by
  simp [freq]

lemma card_partition {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] (g : X → ι) :
    Fintype.card X = ∑ i : ι, Fintype.card {x : X // g x = i} := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv g).symm

lemma card_sets (k : ℕ) :
    Fintype.card {s : Finset α // s.card = k} = (Fintype.card α).choose k := by
  rw [Fintype.card_of_subtype (univ.powersetCard k)]
  · exact card_powersetCard _ _
  · intro s
    simp

lemma freq_unit (f : α → Unit) : freq f () = Fintype.card α := by simp [freq]

lemma card_binary (k : ℕ) :
    Fintype.card {f : α → Bool // freq f true = k} = (Fintype.card α).choose k := by
  rw [← card_sets (α := α) k]
  apply Fintype.card_congr
  refine
    { toFun := fun f => ⟨univ.filter (fun i => f.val i = true), f.property⟩
      invFun := fun s => ⟨fun i => decide (i ∈ s.val), by simpa [freq] using s.property⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro f
    apply Subtype.ext
    funext i
    change decide (i ∈ univ.filter (fun j => f.val j = true)) = f.val i
    cases h : f.val i <;> simp [h]
  · intro s
    apply Subtype.ext
    ext i
    simp

lemma color_count [Fintype β] [Fintype γ] [Inhabited β] [Inhabited γ]
    (P : (α → β ⊕ γ) → Prop)
    (Q : (s : Finset α) → ((s → β) × ({i : α // i ∉ s} → γ)) → Prop)
    [DecidablePred P] [∀ s, DecidablePred (Q s)]
    (h : ∀ s v, P (joinColors s v.1 v.2) ↔ Q s v) :
    Fintype.card {u // P u} = ∑ s : Finset α, Fintype.card {v // Q s v} := by
  rw [card_partition (fun u : {u // P u} => marked u.val)]
  apply sum_congr rfl
  intro s _
  exact @Fintype.card_congr _ _ _ _ (((Equiv.subtypeSubtypeEquivSubtypeInter P (fun u => marked u = s)).trans
    (Equiv.subtypeEquivRight (fun u => and_comm))).trans
    (((Equiv.subtypeSubtypeEquivSubtypeInter (fun u => marked u = s) P).symm).trans
      ((colorFiber s).symm.subtypeEquiv (fun v => (h s v).symm)).symm))

lemma card_if_pred {X : Type} [Fintype X] (p : Prop) (q : X → Prop) [Decidable p] [DecidablePred q] :
    Fintype.card {x // p ∧ q x} = if p then Fintype.card {x // q x} else 0 := by
  by_cases hp : p
  · rw [if_pos hp]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (by simp [hp]))
  · rw [if_neg hp]
    exact Fintype.card_eq_zero_iff.mpr ⟨fun x => hp x.property.1⟩

lemma sum_by_size (f : ℕ → ℕ) :
    (∑ s : Finset α, f s.card) =
      ∑ j ∈ range (Fintype.card α + 1), (Fintype.card α).choose j * f j := by
  rw [← sum_fiberwise_of_maps_to (g := Finset.card)
      (fun s : Finset α => fun _ => mem_range.mpr (Nat.lt_succ_of_le
        (by simpa using card_le_univ s))) (fun s => f s.card)]
  apply sum_congr rfl
  intro j hj
  rw [Finset.sum_const_nat (fun s hs => congrArg f (mem_filter.mp hs).2)]
  congr 1
  have he := Fintype.card_of_subtype (Finset.univ.filter (fun t : Finset α => t.card = j))
    (p := fun s : Finset α => s.card = j) (by simp)
  rw [← he, card_sets]

lemma freq_total {δ : Type} [Fintype δ] [DecidableEq δ] (f : α → δ) :
    (∑ a : δ, freq f a) = Fintype.card α := by
  simp only [freq, card_filter]
  rw [Finset.sum_comm]
  simp

lemma freq_le {δ : Type} [DecidableEq δ] (f : α → δ) (a : δ) :
    freq f a ≤ Fintype.card α := card_le_univ _

variable {α' : Type} [Fintype α'] [DecidableEq α']

lemma card_balanced_bool (he : Fintype.card α = Fintype.card α') :
    Fintype.card {v : (α → Bool) × (α' → Bool) // freq v.1 true = freq v.2 true} =
      (2 * Fintype.card α).choose (Fintype.card α) := by
  let c := Fintype.card α
  let X := {v : (α → Bool) × (α' → Bool) // freq v.1 true = freq v.2 true}
  let idx : X → Fin (c+1) := fun v => ⟨freq v.val.1 true, Nat.lt_succ_of_le (freq_le _ _)⟩
  change Fintype.card X = _
  rw [card_partition idx]
  conv_rhs => rw [← Nat.sum_range_choose_sq, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  have e : {v : X // idx v = j} ≃
      {v : (α → Bool) × (α' → Bool) // freq v.1 true = (j:ℕ) ∧ freq v.2 true = (j:ℕ)} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun v : (α → Bool) × (α' → Bool) => freq v.1 true = freq v.2 true)
      (fun v : (α → Bool) × (α' → Bool) =>
        (⟨freq v.1 true, Nat.lt_succ_of_le (freq_le _ _)⟩ : Fin (c+1)) = j)).trans (Equiv.subtypeEquivRight (by
      intro v
      change (_ ∧ ((⟨freq v.1 true, Nat.lt_succ_of_le (freq_le _ _)⟩ : Fin (c+1)) = j)) ↔ _
      rw [← Fin.val_inj]
      simp only
      omega))
  have ep : {v : (α → Bool) × (α' → Bool) // freq v.1 true = (j:ℕ) ∧ freq v.2 true = (j:ℕ)} ≃
      {f : α → Bool // freq f true = (j:ℕ)} × {f : α' → Bool // freq f true = (j:ℕ)} :=
    ⟨fun v => (⟨v.val.1, v.property.1⟩, ⟨v.val.2, v.property.2⟩),
      fun v => ⟨(v.1.val, v.2.val), v.1.property, v.2.property⟩,
      by rintro ⟨⟨_,_⟩,_,_⟩; rfl, by rintro ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl⟩
  rw [Fintype.card_congr (e.trans ep), Fintype.card_prod,
    card_binary, card_binary, ← he, sq]

lemma count_axis_pair :
    Fintype.card {v : (α → Bool ⊕ Unit) × (α' → Bool ⊕ Unit) //
      freq v.1 (.inl true) = freq v.2 (.inl true) ∧
        freq v.1 (.inl false) = freq v.2 (.inl false)} =
      ∑ t ∈ range (Fintype.card α + 1),
        (Fintype.card α).choose t * ((Fintype.card α').choose t * (2*t).choose t) := by
  let X (s : Finset α) :=
    {v : (s → Bool) × (α' → Bool ⊕ Unit) //
      freq v.1 true = freq v.2 (.inl true) ∧ freq v.1 false = freq v.2 (.inl false)}
  have hsplit : Fintype.card {v : (α → Bool ⊕ Unit) × (α' → Bool ⊕ Unit) //
      freq v.1 (.inl true) = freq v.2 (.inl true) ∧
        freq v.1 (.inl false) = freq v.2 (.inl false)} = ∑ s : Finset α, Fintype.card (X s) := by
    rw [card_partition (fun v : {v : (α → Bool ⊕ Unit) × (α' → Bool ⊕ Unit) //
        freq v.1 (.inl true) = freq v.2 (.inl true) ∧
        freq v.1 (.inl false) = freq v.2 (.inl false)} => marked v.val.1)]
    apply sum_congr rfl
    intro s _
    refine @Fintype.card_congr _ _ _ _ ?_
    refine (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun v : (α → Bool ⊕ Unit) × (α' → Bool ⊕ Unit) =>
        freq v.1 (.inl true) = freq v.2 (.inl true) ∧ freq v.1 (.inl false) = freq v.2 (.inl false))
      (fun v => marked v.1 = s)).trans ?_
    refine (Equiv.subtypeEquivRight (fun _ => and_comm)).trans ?_
    refine (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans ?_
    let e : ({v : ((α → Bool ⊕ Unit) × (α' → Bool ⊕ Unit)) // marked v.1 = s}) ≃
        ((s → Bool) × ({i : α // i ∉ s} → Unit)) × (α' → Bool ⊕ Unit) := by
      exact (show {v : ((α → Bool ⊕ Unit) × (α' → Bool ⊕ Unit)) // marked v.1 = s} ≃
          {f : α → Bool ⊕ Unit // marked f = s} × (α' → Bool ⊕ Unit) from
        ⟨fun v => (⟨v.val.1, v.property⟩, v.val.2),
          fun v => ⟨(v.1.val, v.2), v.1.property⟩, fun _ => rfl, fun _ => rfl⟩).trans
            (Equiv.prodCongr (colorFiber s) (Equiv.refl _))
    refine ((e.symm.subtypeEquiv (p := fun v =>
      freq v.1.1 true = freq v.2 (.inl true) ∧ freq v.1.1 false = freq v.2 (.inl false))
        ?_).symm).trans ?_
    · intro v
      symm
      change (freq (joinColors s v.1.1 v.1.2) (.inl true) = _ ∧
        freq (joinColors s v.1.1 v.1.2) (.inl false) = _) ↔ _
      rw [freq_join_inl, freq_join_inl] <;> rfl
    · refine
        { toFun := fun v => ⟨(v.val.1.1, v.val.2), v.property⟩
          invFun := fun v => ⟨((v.val.1, fun _ => ()), v.val.2), v.property⟩
          left_inv := ?_
          right_inv := fun _ => rfl }
      rintro ⟨⟨⟨p,q⟩,r⟩,h⟩
      congr
  rw [hsplit]
  have hlocal (s : Finset α) :
      Fintype.card (X s) = (Fintype.card α').choose s.card * (2*s.card).choose s.card := by
    rw [card_partition (fun v : X s => marked v.val.2)]
    have hterm (t : Finset α') :
        Fintype.card {v : X s // marked v.val.2 = t} =
          if t.card = s.card then (2*s.card).choose s.card else 0 := by
      let Y := {v : (s → Bool) × (t → Bool) //
        freq v.1 true = freq v.2 true ∧ freq v.1 false = freq v.2 false}
      have e : {v : X s // marked v.val.2 = t} ≃ Y := by
        refine (Equiv.subtypeSubtypeEquivSubtypeInter
          (fun v : (s → Bool) × (α' → Bool ⊕ Unit) =>
            freq v.1 true = freq v.2 (.inl true) ∧ freq v.1 false = freq v.2 (.inl false))
          (fun v => marked v.2 = t)).trans ?_
        refine (Equiv.subtypeEquivRight (fun _ => and_comm)).trans ?_
        refine (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans ?_
        let e' : ({v : ((s → Bool) × (α' → Bool ⊕ Unit)) // marked v.2 = t}) ≃
            (s → Bool) × ((t → Bool) × ({i : α' // i ∉ t} → Unit)) := by
          exact (show {v : ((s → Bool) × (α' → Bool ⊕ Unit)) // marked v.2 = t} ≃
              (s → Bool) × {f : α' → Bool ⊕ Unit // marked f = t} from
            ⟨fun v => (v.val.1, ⟨v.val.2, v.property⟩),
              fun v => ⟨(v.1, v.2.val), v.2.property⟩, fun _ => rfl, fun _ => rfl⟩).trans
                (Equiv.prodCongr (Equiv.refl _) (colorFiber t))
        refine ((e'.symm.subtypeEquiv (p := fun v =>
          freq v.1 true = freq v.2.1 true ∧ freq v.1 false = freq v.2.1 false)
            ?_).symm).trans ?_
        · intro v
          symm
          change (_ = freq (joinColors t v.2.1 v.2.2) (.inl true) ∧
            _ = freq (joinColors t v.2.1 v.2.2) (.inl false)) ↔ _
          rw [freq_join_inl, freq_join_inl] <;> rfl
        · refine
            { toFun := fun v => ⟨(v.val.1, v.val.2.1), v.property⟩
              invFun := fun v => ⟨(v.val.1,(v.val.2, fun _ => ())), v.property⟩
              left_inv := ?_
              right_inv := fun _ => rfl }
          rintro ⟨⟨p,⟨q,r⟩⟩,h⟩
          congr
      rw [@Fintype.card_congr _ _ _ _ e]
      have hiff (v : (s → Bool) × (t → Bool)) :
          (freq v.1 true = freq v.2 true ∧ freq v.1 false = freq v.2 false) ↔
            t.card = s.card ∧ freq v.1 true = freq v.2 true := by
        have h1 := freq_total v.1
        have h2 := freq_total v.2
        rw [Fintype.sum_bool, Fintype.card_coe] at h1 h2
        omega
      change Fintype.card (Subtype (fun v => _ ∧ _)) = _
      rw [@Fintype.card_congr _ _ _ _ (Equiv.subtypeEquivRight hiff)]
      exact (card_if_pred (t.card = s.card) (fun v : (s → Bool) × (t → Bool) => freq v.1 true = freq v.2 true)).trans (by
        split
        · have hcard : Fintype.card ↥s = Fintype.card ↥t := by
            simpa using (‹t.card = s.card›).symm
          simpa only [Fintype.card_coe] using card_balanced_bool (α := ↥s) (α' := ↥t) hcard
        · rfl)
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have he := Fintype.card_of_subtype (Finset.univ.filter (fun t : Finset α' => t.card = s.card))
      (p := fun t : Finset α' => t.card = s.card) (by simp)
    rw [← he, card_sets]
    rfl
  simp_rw [hlocal]
  exact sum_by_size (α := α) (fun t => (Fintype.card α').choose t * (2*t).choose t)

end

open OMA.S_mo_456293

noncomputable section
open Classical

abbrev Color := (Bool ⊕ Unit) ⊕ (Bool ⊕ Unit)

def onAxis (i : Fin 3) : Bool ⊕ Unit :=
  if i = 0 then .inr () else .inl (decide (i = 1))

def axisColor : Fin 3 × Bool ≃ Color := Equiv.ofBijective
  (fun s => if s.2 then .inl (onAxis s.1) else .inr (onAxis s.1)) (by decide)

lemma endpoint_freq {k : ℕ} (w : Fin k → Fin 3 × Bool) (i : Fin 3) :
    (∑ j, step (w j) i) =
      (freq (axisColor ∘ w) (.inl (onAxis i)) : ℤ) -
        (freq (axisColor ∘ w) (.inr (onAxis i)) : ℤ) := by
  simp only [freq, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  revert i
  have h (s : Fin 3 × Bool) (i : Fin 3) : step s i =
      (if axisColor s = .inl (onAxis i) then (1:ℤ) else 0) -
        (if axisColor s = .inr (onAxis i) then (1:ℤ) else 0) := by decide +revert
  exact h (w j)

lemma freq_marked {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    (w : α → β ⊕ γ) : (∑ a : β, freq w (.inl a)) = (marked w).card := by
  simp only [freq, marked, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  cases h : w i <;> simp [h]

lemma freq_unmarked {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    (w : α → β ⊕ γ) : (∑ a : γ, freq w (.inr a)) = Fintype.card α - (marked w).card := by
  have h := freq_total w
  rw [Fintype.sum_sum_type, freq_marked] at h
  omega

lemma sum_bool_unit {M : Type} [AddCommMonoid M] (f : Bool ⊕ Unit → M) :
    (∑ a, f a) = f (.inl true) + f (.inl false) + f (.inr ()) := by
  simp [Fintype.sum_sum_type, Fintype.sum_bool, add_comm]

lemma color_endpoint_iff {k p q : ℕ} (h : k = p+q) (w : Fin k → Fin 3 × Bool) :
    (∑ j, step (w j)) = Pi.single 0 ((p:ℤ)-q) ↔
      (marked (axisColor ∘ w)).card = p ∧
        freq (axisColor ∘ w) (.inl (.inl true)) = freq (axisColor ∘ w) (.inr (.inl true)) ∧
        freq (axisColor ∘ w) (.inl (.inl false)) = freq (axisColor ∘ w) (.inr (.inl false)) := by
  let f := axisColor ∘ w
  have hp := freq_marked f
  have hq := freq_unmarked f
  have hb := card_le_univ (marked f)
  rw [sum_bool_unit] at hp hq
  simp only [Fintype.card_fin] at hq hb
  have h0 := endpoint_freq w 0
  have h1 := endpoint_freq w 1
  have h2 := endpoint_freq w 2
  simp only [show onAxis 0 = .inr () by decide, show onAxis 1 = .inl true by decide,
    show onAxis 2 = .inl false by decide] at h0 h1 h2
  constructor
  · intro he
    have e0 := congrFun he 0
    have e1 := congrFun he 1
    have e2 := congrFun he 2
    simp only [Finset.sum_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide),
      Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide)] at e0 e1 e2
    rw [h0] at e0
    rw [h1] at e1
    rw [h2] at e2
    change (marked f).card = p ∧ freq f _ = freq f _ ∧ freq f _ = freq f _
    change (freq f _ : ℤ) - (freq f _ : ℤ) = _ at e0 e1 e2
    omega
  · rintro ⟨hm,hb1,hb2⟩
    change (marked f).card = p at hm
    change freq f _ = freq f _ at hb1 hb2
    ext i
    simp only [Finset.sum_apply]
    fin_cases i
    · simp only [Fin.reduceFinMk, h0, Pi.single_eq_same]
      change (freq f _ : ℤ) - (freq f _ : ℤ) = _
      omega
    · simp only [Fin.reduceFinMk, h1, Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide)]
      exact sub_eq_zero.mpr (by exact_mod_cast hb1)
    · simp only [Fin.reduceFinMk, h2, Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
      exact sub_eq_zero.mpr (by exact_mod_cast hb2)

lemma walks_signed_count (k p q : ℕ) (h : k = p+q) :
    walks 3 k (Pi.single 0 ((p:ℤ)-q)) =
      k.choose p * ∑ j ∈ range (p+1), p.choose j * (q.choose j * (2*j).choose j) := by
  let P (f : Fin k → Color) := (marked f).card = p ∧
    freq f (.inl (.inl true)) = freq f (.inr (.inl true)) ∧
    freq f (.inl (.inl false)) = freq f (.inr (.inl false))
  let Q (s : Finset (Fin k)) (v : (s → Bool ⊕ Unit) × ({i : Fin k // i ∉ s} → Bool ⊕ Unit)) :=
    s.card = p ∧
      freq v.1 (.inl true) = freq v.2 (.inl true) ∧ freq v.1 (.inl false) = freq v.2 (.inl false)
  let e : (Fin k → Fin 3 × Bool) ≃ (Fin k → Color) :=
    Equiv.arrowCongr (Equiv.refl _) axisColor
  have hw : walks 3 k (Pi.single 0 ((p:ℤ)-q)) = Fintype.card {v // P v} := by
    unfold walks
    rw [← Fintype.card_of_subtype _ (p := fun w : Fin k → Fin 3 × Bool =>
      (∑ j, step (w j)) = Pi.single 0 ((p:ℤ)-q)) (by simp)]
    exact Fintype.card_congr (e.subtypeEquiv (fun w => color_endpoint_iff h w))
  rw [hw, color_count P Q (fun s v => by
    simp only [P, Q, marked_join, freq_join_inl, freq_join_inr])]
  have hterm (s : Finset (Fin k)) :
      Fintype.card {v // Q s v} = if s.card = p then
      ∑ j ∈ range (p+1), p.choose j * (q.choose j * (2*j).choose j) else 0 := by
    unfold Q
    rw [card_if_pred]
    split
    · rename_i hs
      rw [count_axis_pair, Fintype.card_coe, hs]
      have hc : Fintype.card {i : Fin k // i ∉ s} = q := by
        have he := Fintype.card_subtype_compl (fun i : Fin k => i ∈ s)
        simpa [Fintype.card_fin, Fintype.card_coe, hs, h] using he
      rw [hc]
    · rfl
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have he := Fintype.card_of_subtype (Finset.univ.filter (fun t : Finset (Fin k) => t.card = p))
    (p := fun t : Finset (Fin k) => t.card = p) (by simp)
  rw [← he, card_sets, Fintype.card_fin]
  rfl

end

def bin (m j : ℕ) : ℝ := m.choose j

def central (j : ℕ) := bin (2*j) j

def trinomialTerm (m j : ℕ) := bin m j ^ 2 * central j

def trinomialSum (m : ℕ) := ∑ j ∈ Finset.range (m+1), trinomialTerm m j

lemma bin_middle (j : ℕ) :
    (j+1 : ℝ) * central (j+1) = 2 * (2*j+1 : ℝ) * central j := by
  have h₁ : (2*(j:ℝ)+1) * bin (2*j) j = bin (2*j+1) (j+1) * (j+1 : ℝ) := by
    unfold bin
    exact_mod_cast Nat.add_one_mul_choose_eq (2*j) j
  have h₂ : bin (2*j+1) (j+1) * (2*(j:ℝ)+1+1) =
      bin (2*j+1+1) (j+1) * (j+1 : ℝ) := by
    unfold bin
    have e : 2*j+1+1-(j+1) = j+1 := by omega
    simpa only [e, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      using congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_mul_succ_eq (2*j+1) (j+1))
  unfold central
  rw [show 2*(j+1) = 2*j+1+1 by omega]
  linear_combination -h₂ - 2*h₁

lemma bin_prev (m j : ℕ) :
    (m+1 : ℝ) * bin m j = ((m+1 : ℝ)-j) * bin (m+1) j := by
  by_cases hj : j ≤ m+1
  · have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_mul_succ_eq m j)
    simpa [bin, Nat.cast_sub hj, mul_comm] using h
  · simp [bin, Nat.choose_eq_zero_of_lt (show m < j by omega),
      Nat.choose_eq_zero_of_lt (show m+1 < j by omega)]

lemma term_prev (m j : ℕ) :
    (m+1 : ℝ)^2 * trinomialTerm m j =
      ((m+1 : ℝ)-j)^2 * trinomialTerm (m+1) j := by
  unfold trinomialTerm
  linear_combination central j *
    ((m+1 : ℝ) * bin m j + ((m+1 : ℝ)-j) * bin (m+1) j) * bin_prev m j

lemma term_next (m j : ℕ) (hj : j ≤ m) :
    (j+1 : ℝ)^3 * trinomialTerm m (j+1) =
      2*(2*j+1 : ℝ)*((m:ℝ)-j)^2 * trinomialTerm m j := by
  have h : (j+1 : ℝ) * bin m (j+1) = ((m:ℝ)-j) * bin m j := by
    have e := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq m j)
    simpa [bin, Nat.cast_sub hj, mul_comm] using e
  unfold trinomialTerm
  calc
    _ = ((j+1 : ℝ) * bin m (j+1))^2 * ((j+1 : ℝ) * central (j+1)) := by ring
    _ = _ := by rw [h, bin_middle]; ring

def telescoper (m j : ℕ) : ℝ := (j:ℝ)^3 * (3*j-4*m) * trinomialTerm m j

lemma term_telescopes (n j : ℕ) (hj : j ≤ n+2) :
    (n+2 : ℝ)^4 * trinomialTerm (n+2) j -
      (10*(n+2 : ℝ)^2-10*(n+2 : ℝ)+3)*(n+2 : ℝ)^2 * trinomialTerm (n+1) j +
      9*(n+2 : ℝ)^2*(n+1 : ℝ)^2 * trinomialTerm n j =
    telescoper (n+2) (j+1) - telescoper (n+2) j := by
  have h₁ : (n+2 : ℝ)^2 * trinomialTerm (n+1) j =
      ((n+2 : ℝ)-j)^2 * trinomialTerm (n+2) j := by
    convert term_prev (n+1) j using 1 <;> push_cast <;> ring
  have h₂ := term_prev n j
  have h₃ := term_next (n+2) j hj
  push_cast at h₃
  unfold telescoper
  push_cast
  linear_combination
    (-(10*(n+2 : ℝ)^2-10*(n+2 : ℝ)+3)+9*((n+1 : ℝ)-j)^2)*h₁ +
      (9*(n+2 : ℝ)^2)*h₂ - (3*((j:ℝ)+1)-4*((n:ℝ)+2))*h₃

lemma trinomialTerm_eq_zero {m j : ℕ} (h : m < j) : trinomialTerm m j = 0 := by
  simp [trinomialTerm, bin, Nat.choose_eq_zero_of_lt h]

lemma trinomial_recurrence (n : ℕ) :
    (n+2 : ℝ)^2 * trinomialSum (n+2) =
      (10*(n+2 : ℝ)^2-10*(n+2 : ℝ)+3) * trinomialSum (n+1) -
      9*(n+1 : ℝ)^2 * trinomialSum n := by
  have h := Finset.sum_congr (s₁ := Finset.range (n+3)) rfl
    (fun j hj => term_telescopes n j (by have hj' := Finset.mem_range.mp hj; omega))
  have h₁ : (∑ j ∈ Finset.range (n+3), trinomialTerm (n+1) j) =
      trinomialSum (n+1) := by
    rw [show n+3 = (n+1+1)+1 by omega, Finset.sum_range_succ,
      trinomialTerm_eq_zero (by omega), add_zero]
    rfl
  have h₂ : (∑ j ∈ Finset.range (n+3), trinomialTerm n j) = trinomialSum n := by
    rw [show n+3 = (n+1+1)+1 by omega, Finset.sum_range_succ,
      trinomialTerm_eq_zero (by omega), add_zero, Finset.sum_range_succ,
      trinomialTerm_eq_zero (by omega), add_zero]
    rfl
  have h₃ : (∑ j ∈ Finset.range (n+3), (telescoper (n+2) (j+1) - telescoper (n+2) j)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have he := Finset.sum_range_succ' (telescoper (n+2)) (n+3)
    rw [Finset.sum_range_succ, show telescoper (n+2) (n+3) = 0 by
      simp [telescoper, trinomialTerm_eq_zero (show n+2 < n+3 by omega)],
      show telescoper (n+2) 0 = 0 by simp [telescoper]] at he
    linarith
  rw [h₃, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h₁, h₂] at h
  change (n+2 : ℝ)^4 * trinomialSum (n+2) - _ + _ = 0 at h
  have hn : 0 < (n+2 : ℝ)^2 := by positivity
  apply (mul_right_inj' (ne_of_gt hn)).mp
  linear_combination h


lemma rational_ratio_bound (m : ℝ) (hm : 2 ≤ m) :
    (72*(2*m-1)*(10*m*m-10*m+3) -
      36*(m-1)*(2*m-1)*(2*m-3) / ((2*(m-1)-1)/(2*(m-1)+2))) /
      (1296*m^3) ≤ (2*m-1)/(2*m+2) := by
  have h₁ : 0 < m := by linarith
  have h₂ : 0 < 2*m-3 := by linarith
  have h₃ : 0 < 2*m+2 := by linarith
  have h₄ : 0 < m+1 := by linarith
  rw [show 2*(m-1)-1 = 2*m-3 by ring, show 2*(m-1)+2 = 2*m by ring]
  have he : (2*m-1)/(2*m+2) -
      (72*(2*m-1)*(10*m*m-10*m+3) -
      36*(m-1)*(2*m-1)*(2*m-3) / ((2*m-3)/(2*m))) / (1296*m^3) =
      (2*m-1)^2 / (6*m^3*(m+1)) := by
    field_simp
    ring
  have hp : 0 ≤ (2*m-1)^2 / (6*m^3*(m+1)) := by positivity
  linarith

lemma shifted_ratio_cube (m : ℝ) (hm : 1 ≤ m) :
    ((2*m-1)/(2*m+2))^2*(m+1)^3 ≤ m^3 := by
  have h : 0 < 2*m+2 := by linarith
  have he : m^3 - ((2*m-1)/(2*m+2))^2*(m+1)^3 = (3*m-1)/4 := by
    field_simp
    ring
  linarith
lemma ratio_induction (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (h0 : r 0 ≤ 1/4)
    (hrec : ∀ n, r (n+1) =
      (72*(2*((n:ℝ)+2)-1)*(10*((n:ℝ)+2)*((n:ℝ)+2)-10*((n:ℝ)+2)+3) -
      36*((n:ℝ)+1)*(2*((n:ℝ)+2)-1)*(2*((n:ℝ)+2)-3) / r n) /
      (1296*((n:ℝ)+2)^3)) :
    ∀ n, r n ≤ (2*((n:ℝ)+1)-1)/(2*((n:ℝ)+1)+2) := by
  intro n
  induction n with
  | zero => norm_num; exact h0
  | succ n ih =>
    have hb : 0 ≤ 36*((n:ℝ)+1)*(2*((n:ℝ)+2)-1)*(2*((n:ℝ)+2)-3) := by
      have hn := Nat.cast_nonneg (α := ℝ) n
      have h1 : 0 ≤ 2*((n:ℝ)+2)-1 := by linarith
      have h2 : 0 ≤ 2*((n:ℝ)+2)-3 := by linarith
      positivity
    have hdiv := div_le_div_of_nonneg_left hb (hr n) ih
    rw [hrec]
    calc
      _ ≤ (72*(2*((n:ℝ)+2)-1)*(10*((n:ℝ)+2)*((n:ℝ)+2)-10*((n:ℝ)+2)+3) -
        36*((n:ℝ)+1)*(2*((n:ℝ)+2)-1)*(2*((n:ℝ)+2)-3) /
          ((2*((n:ℝ)+1)-1)/(2*((n:ℝ)+1)+2))) / (1296*((n:ℝ)+2)^3) :=
        div_le_div_of_nonneg_right (sub_le_sub_left hdiv _) (by positivity)
      _ ≤ _ := by
        have hh := rational_ratio_bound ((n:ℝ)+2) (by have hn := Nat.cast_nonneg (α := ℝ) n; linarith)
        convert hh using 1 <;> push_cast <;> ring_nf

lemma square_decay (f : ℕ → ℝ) (hf : ∀ m, 0 < f m)
    (h4 : (f 4)^2 * 5^3 ≤ (9/100:ℝ))
    (hr : ∀ m, 5 ≤ m → f m / f (m-1) ≤
      (2*(m:ℝ)-1)/(2*(m:ℝ)+2)) :
    ∀ m, 4 ≤ m → (f m)^2*((m:ℝ)+1)^3 ≤ (9/100:ℝ) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => convert h4 using 1 <;> norm_num
  | succ m hm ih =>
    have hb := hr (m+1) (by omega)
    have hcube := shifted_ratio_cube ((m:ℝ)+1) (by have hn := Nat.cast_nonneg (α := ℝ) m; linarith)
    have hfm := hf m
    have hb' : f (m+1) ≤ f m * ((2*((m:ℝ)+1)-1)/(2*((m:ℝ)+1)+2)) := by
      rw [show m+1-1=m by omega] at hb
      have := (div_le_iff₀ hfm).mp hb
      push_cast at this
      nlinarith
    have hr0 : 0 ≤ (2*((m:ℝ)+1)-1)/(2*((m:ℝ)+1)+2) := by
      apply div_nonneg <;> have hn := Nat.cast_nonneg (α := ℝ) m <;> linarith
    have hsq := (sq_le_sq₀ (le_of_lt (hf (m+1)))
      (mul_nonneg (le_of_lt (hf m)) hr0)).mpr hb'
    calc
      _ ≤ (f m * ((2*((m:ℝ)+1)-1)/(2*((m:ℝ)+1)+2)))^2 * ((m:ℝ)+1+1)^3 := by
        push_cast
        exact mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = (f m)^2 * (((2*((m:ℝ)+1)-1)/(2*((m:ℝ)+1)+2))^2*((m:ℝ)+1+1)^3) := by ring
      _ ≤ (f m)^2*((m:ℝ)+1)^3 := mul_le_mul_of_nonneg_left hcube (sq_nonneg _)
      _ ≤ _ := ih

lemma square_to_rpow (x t : ℝ) (hx : 0 ≤ x) (ht : 0 < t)
    (h : x^2*t^3 ≤ (9/100:ℝ)) : x ≤ (3/10:ℝ)*t^(-(3/2:ℝ)) := by
  have he := Real.rpow_mul (le_of_lt ht) (-(3/2:ℝ)) 2
  norm_num [Real.rpow_neg, Real.rpow_natCast] at he
  have hp : (t^(-(3/2:ℝ)))^2*t^3 = 1 := by
    rw [← he]
    field_simp
  have hsq : x^2 ≤ ((3/10:ℝ)*t^(-(3/2:ℝ)))^2 := by
    apply (mul_le_mul_iff_left₀ (pow_pos ht 3)).mp
    nlinarith [hp]
  exact (sq_le_sq₀ hx (by positivity)).mp hsq

lemma rescaled_recurrence (a : ℕ → ℝ)
    (hf : ∀ m, a m = central m * trinomialSum m / 36^m) (n : ℕ) :
    (1296*(n+2 : ℝ)^3) * a (n+2) =
      (72*(2*(n+2 : ℝ)-1)*(10*(n+2 : ℝ)^2-10*(n+2 : ℝ)+3)) * a (n+1) -
      (36*(n+1 : ℝ)*(2*(n+2 : ℝ)-1)*(2*(n+2 : ℝ)-3)) * a n := by
  let P := 10*(n+2 : ℝ)^2-10*(n+2 : ℝ)+3
  have hc1 := bin_middle n
  have hc2 : (n+2 : ℝ) * central (n+2) = 2*(2*(n:ℝ)+3)*central (n+1) := by
    convert bin_middle (n+1) using 1 <;> push_cast <;> ring
  have hu := trinomial_recurrence n
  have hA : (n+2 : ℝ)^3 * (central (n+2) * trinomialSum (n+2)) =
      2*(2*(n:ℝ)+3)*P*(central (n+1)*trinomialSum (n+1)) -
        36*(n+1 : ℝ)*(2*(n:ℝ)+3)*(2*(n:ℝ)+1)*(central n*trinomialSum n) := by
    dsimp [P]
    linear_combination ((n:ℝ)+2)*central (n+2)*hu +
      ((10*((n:ℝ)+2)^2-10*((n:ℝ)+2)+3)*trinomialSum (n+1) -
        9*((n:ℝ)+1)^2*trinomialSum n)*hc2 -
      18*((n:ℝ)+1)*(2*(n:ℝ)+3)*trinomialSum n*hc1
  rw [hf (n+2), hf (n+1), hf n, pow_succ (36:ℝ) (n+1), pow_succ (36:ℝ) n]
  apply (mul_right_inj' (show (36:ℝ)^n ≠ 0 by positivity)).mp
  field_simp
  linear_combination 1296 * hA

lemma real_ratio_of_formula (a : ℕ → ℝ)
    (ha : ∀ m, 0 < a m)
    (hf : ∀ m, a m = central m * trinomialSum m / 36^m) (n : ℕ) :
    a (n+2) / a (n+1) =
      (72*(2*((n:ℝ)+2)-1)*(10*((n:ℝ)+2)*((n:ℝ)+2)-10*((n:ℝ)+2)+3) -
      36*((n:ℝ)+1)*(2*((n:ℝ)+2)-1)*(2*((n:ℝ)+2)-3) / (a (n+1)/a n)) /
      (1296*((n:ℝ)+2)^3) := by
  have hu := rescaled_recurrence a hf n
  have h0 := ne_of_gt (ha n)
  have h1 := ne_of_gt (ha (n+1))
  have h2 : (n:ℝ)+2 ≠ 0 := by positivity
  field_simp
  linear_combination hu

lemma nat_ratio_of_formula (a : ℕ → ℝ)
    (ha : ∀ m, 0 < a m)
    (hf : ∀ m, a m = central m * trinomialSum m / 36^m) (m : ℕ) (hm : 2 ≤ m) :
    a m / a (m-1) =
      ((72*(2*m-1)*(10*m*m-10*m+3):ℕ) -
        (36*(m-1)*(2*m-1)*(2*m-3):ℕ) / (a (m-1)/a (m-2))) /
          ((1296*m^3:ℕ):ℝ) := by
  have hA : 10*m ≤ 10*m*m := by
    calc
      10*m = 10*m*1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  push_cast [Nat.cast_sub (show 1 ≤ 2*m by omega), Nat.cast_sub hA,
    Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_sub (show 3 ≤ 2*m by omega)]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 2+n-1=n+1 by omega, show 2+n-2=n by omega, show 2+n=n+2 by omega]
  push_cast
  simpa only [show (n:ℝ)+2-1 = (n:ℝ)+1 by ring] using real_ratio_of_formula a ha hf n

def fastChoose (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

lemma fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
  unfold fastChoose
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹_›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def countComputed (k p q : ℕ) : ℕ :=
  fastChoose k p *
    ((List.range (p+1)).map (fun j => fastChoose p j * (fastChoose q j * fastChoose (2*j) j))).sum

lemma countComputed_eq (k p q : ℕ) :
    countComputed k p q = k.choose p * ∑ j ∈ range (p+1), p.choose j * (q.choose j * (2*j).choose j) := by
  simp only [countComputed, fastChoose_eq]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

def corrRounded (m : ℕ) : ℕ :=
  (2 * (countComputed (2*m) m m -
    (if m = 0 then 0 else countComputed (2*m) (m+1) (m-1))) * 10^15) / 36^m

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue0 : corrRounded 0 = 2000000000000000 := by decide

lemma corrSum1 : (∑ j ∈ range 1, corrRounded j) = 2000000000000000 := by
  rw [Finset.sum_range_one, corrValue0]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue1 : corrRounded 1 = 277777777777777 := by decide

lemma corrSum2 : (∑ j ∈ range 2, corrRounded j) = 2277777777777777 := by
  rw [show 2 = 1+1 by decide, Finset.sum_range_succ, corrSum1, corrValue1]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue2 : corrRounded 2 = 95679012345679 := by decide

lemma corrSum3 : (∑ j ∈ range 3, corrRounded j) = 2373456790123456 := by
  rw [show 3 = 2+1 by decide, Finset.sum_range_succ, corrSum2, corrValue2]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue3 : corrRounded 3 = 45653292181069 := by decide

lemma corrSum4 : (∑ j ∈ range 4, corrRounded j) = 2419110082304525 := by
  rw [show 4 = 3+1 by decide, Finset.sum_range_succ, corrSum3, corrValue3]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue4 : corrRounded 4 = 25855909922267 := by decide

lemma corrSum5 : (∑ j ∈ range 5, corrRounded j) = 2444965992226792 := by
  rw [show 5 = 4+1 by decide, Finset.sum_range_succ, corrSum4, corrValue4]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue5 : corrRounded 5 = 16285666882589 := by decide

lemma corrSum6 : (∑ j ∈ range 6, corrRounded j) = 2461251659109381 := by
  rw [show 6 = 5+1 by decide, Finset.sum_range_succ, corrSum5, corrValue5]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue6 : corrRounded 6 = 11029802843824 := by decide

lemma corrSum7 : (∑ j ∈ range 7, corrRounded j) = 2472281461953205 := by
  rw [show 7 = 6+1 by decide, Finset.sum_range_succ, corrSum6, corrValue6]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue7 : corrRounded 7 = 7875016356251 := by decide

lemma corrSum8 : (∑ j ∈ range 8, corrRounded j) = 2480156478309456 := by
  rw [show 8 = 7+1 by decide, Finset.sum_range_succ, corrSum7, corrValue7]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue8 : corrRounded 8 = 5852865886706 := by decide

lemma corrSum9 : (∑ j ∈ range 9, corrRounded j) = 2486009344196162 := by
  rw [show 9 = 8+1 by decide, Finset.sum_range_succ, corrSum8, corrValue8]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue9 : corrRounded 9 = 4489486831002 := by decide

lemma corrSum10 : (∑ j ∈ range 10, corrRounded j) = 2490498831027164 := by
  rw [show 10 = 9+1 by decide, Finset.sum_range_succ, corrSum9, corrValue9]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue10 : corrRounded 10 = 3532590245858 := by decide

lemma corrSum11 : (∑ j ∈ range 11, corrRounded j) = 2494031421273022 := by
  rw [show 11 = 10+1 by decide, Finset.sum_range_succ, corrSum10, corrValue10]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue11 : corrRounded 11 = 2838663064237 := by decide

lemma corrSum12 : (∑ j ∈ range 12, corrRounded j) = 2496870084337259 := by
  rw [show 12 = 11+1 by decide, Finset.sum_range_succ, corrSum11, corrValue11]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue12 : corrRounded 12 = 2321591361042 := by decide

lemma corrSum13 : (∑ j ∈ range 13, corrRounded j) = 2499191675698301 := by
  rw [show 13 = 12+1 by decide, Finset.sum_range_succ, corrSum12, corrValue12]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue13 : corrRounded 13 = 1927377370362 := by decide

lemma corrSum14 : (∑ j ∈ range 14, corrRounded j) = 2501119053068663 := by
  rw [show 14 = 13+1 by decide, Finset.sum_range_succ, corrSum13, corrValue13]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue14 : corrRounded 14 = 1620887165195 := by decide

lemma corrSum15 : (∑ j ∈ range 15, corrRounded j) = 2502739940233858 := by
  rw [show 15 = 14+1 by decide, Finset.sum_range_succ, corrSum14, corrValue14]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue15 : corrRounded 15 = 1378529734612 := by decide

lemma corrSum16 : (∑ j ∈ range 16, corrRounded j) = 2504118469968470 := by
  rw [show 16 = 15+1 by decide, Finset.sum_range_succ, corrSum15, corrValue15]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma countComputed16 : countComputed 32 16 16 = 28342398385058078078010 := by decide

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue16 : corrRounded 16 = 1184028880246 := by decide

lemma corrSum17 : (∑ j ∈ range 17, corrRounded j) = 2505302498848716 := by
  rw [show 17 = 16+1 by decide, Finset.sum_range_succ, corrSum16, corrValue16]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue17 : corrRounded 17 = 1025886391929 := by decide

lemma corrSum18 : (∑ j ∈ range 18, corrRounded j) = 2506328385240645 := by
  rw [show 18 = 17+1 by decide, Finset.sum_range_succ, corrSum17, corrValue17]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue18 : corrRounded 18 = 895808742567 := by decide

lemma corrSum19 : (∑ j ∈ range 19, corrRounded j) = 2507224193983212 := by
  rw [show 19 = 18+1 by decide, Finset.sum_range_succ, corrSum18, corrValue18]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue19 : corrRounded 19 = 787702615546 := by decide

lemma corrSum20 : (∑ j ∈ range 20, corrRounded j) = 2508011896598758 := by
  rw [show 20 = 19+1 by decide, Finset.sum_range_succ, corrSum19, corrValue19]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue20 : corrRounded 20 = 697016937679 := by decide

lemma corrSum21 : (∑ j ∈ range 21, corrRounded j) = 2508708913536437 := by
  rw [show 21 = 20+1 by decide, Finset.sum_range_succ, corrSum20, corrValue20]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue21 : corrRounded 21 = 620301926052 := by decide

lemma corrSum22 : (∑ j ∈ range 22, corrRounded j) = 2509329215462489 := by
  rw [show 22 = 21+1 by decide, Finset.sum_range_succ, corrSum21, corrValue21]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue22 : corrRounded 22 = 554907457085 := by decide

lemma corrSum23 : (∑ j ∈ range 23, corrRounded j) = 2509884122919574 := by
  rw [show 23 = 22+1 by decide, Finset.sum_range_succ, corrSum22, corrValue22]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue23 : corrRounded 23 = 498772891900 := by decide

lemma corrSum24 : (∑ j ∈ range 24, corrRounded j) = 2510382895811474 := by
  rw [show 24 = 23+1 by decide, Finset.sum_range_succ, corrSum23, corrValue23]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue24 : corrRounded 24 = 450278155494 := by decide

lemma corrSum25 : (∑ j ∈ range 25, corrRounded j) = 2510833173966968 := by
  rw [show 25 = 24+1 by decide, Finset.sum_range_succ, corrSum24, corrValue24]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue25 : corrRounded 25 = 408136596584 := by decide

lemma corrSum26 : (∑ j ∈ range 26, corrRounded j) = 2511241310563552 := by
  rw [show 26 = 25+1 by decide, Finset.sum_range_succ, corrSum25, corrValue25]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue26 : corrRounded 26 = 371316823798 := by decide

lemma corrSum27 : (∑ j ∈ range 27, corrRounded j) = 2511612627387350 := by
  rw [show 27 = 26+1 by decide, Finset.sum_range_succ, corrSum26, corrValue26]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue27 : corrRounded 27 = 338984946592 := by decide

lemma corrSum28 : (∑ j ∈ range 28, corrRounded j) = 2511951612333942 := by
  rw [show 28 = 27+1 by decide, Finset.sum_range_succ, corrSum27, corrValue27]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue28 : corrRounded 28 = 310461387614 := by decide

lemma corrSum29 : (∑ j ∈ range 29, corrRounded j) = 2512262073721556 := by
  rw [show 29 = 28+1 by decide, Finset.sum_range_succ, corrSum28, corrValue28]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue29 : corrRounded 29 = 285188236225 := by decide

lemma corrSum30 : (∑ j ∈ range 30, corrRounded j) = 2512547261957781 := by
  rw [show 30 = 29+1 by decide, Finset.sum_range_succ, corrSum29, corrValue29]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue30 : corrRounded 30 = 262704319418 := by decide

lemma corrSum31 : (∑ j ∈ range 31, corrRounded j) = 2512809966277199 := by
  rw [show 31 = 30+1 by decide, Finset.sum_range_succ, corrSum30, corrValue30]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue31 : corrRounded 31 = 242625985875 := by decide

lemma corrSum32 : (∑ j ∈ range 32, corrRounded j) = 2513052592263074 := by
  rw [show 32 = 31+1 by decide, Finset.sum_range_succ, corrSum31, corrValue31]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue32 : corrRounded 32 = 224632163388 := by decide

lemma corrSum33 : (∑ j ∈ range 33, corrRounded j) = 2513277224426462 := by
  rw [show 33 = 32+1 by decide, Finset.sum_range_succ, corrSum32, corrValue32]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue33 : corrRounded 33 = 208452643681 := by decide

lemma corrSum34 : (∑ j ∈ range 34, corrRounded j) = 2513485677070143 := by
  rw [show 34 = 33+1 by decide, Finset.sum_range_succ, corrSum33, corrValue33]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue34 : corrRounded 34 = 193858826785 := by decide

lemma corrSum35 : (∑ j ∈ range 35, corrRounded j) = 2513679535896928 := by
  rw [show 35 = 34+1 by decide, Finset.sum_range_succ, corrSum34, corrValue34]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue35 : corrRounded 35 = 180656355713 := by decide

lemma corrSum36 : (∑ j ∈ range 36, corrRounded j) = 2513860192252641 := by
  rw [show 36 = 35+1 by decide, Finset.sum_range_succ, corrSum35, corrValue35]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue36 : corrRounded 36 = 168679215518 := by decide

lemma corrSum37 : (∑ j ∈ range 37, corrRounded j) = 2514028871468159 := by
  rw [show 37 = 36+1 by decide, Finset.sum_range_succ, corrSum36, corrValue36]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue37 : corrRounded 37 = 157784975312 := by decide

lemma corrSum38 : (∑ j ∈ range 38, corrRounded j) = 2514186656443471 := by
  rw [show 38 = 37+1 by decide, Finset.sum_range_succ, corrSum37, corrValue37]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue38 : corrRounded 38 = 147850928674 := by decide

lemma corrSum39 : (∑ j ∈ range 39, corrRounded j) = 2514334507372145 := by
  rw [show 39 = 38+1 by decide, Finset.sum_range_succ, corrSum38, corrValue38]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue39 : corrRounded 39 = 138770944927 := by decide

lemma corrSum40 : (∑ j ∈ range 40, corrRounded j) = 2514473278317072 := by
  rw [show 40 = 39+1 by decide, Finset.sum_range_succ, corrSum39, corrValue39]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue40 : corrRounded 40 = 130452886460 := by decide

lemma corrSum41 : (∑ j ∈ range 41, corrRounded j) = 2514603731203532 := by
  rw [show 41 = 40+1 by decide, Finset.sum_range_succ, corrSum40, corrValue40]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue41 : corrRounded 41 = 122816479482 := by decide

lemma corrSum42 : (∑ j ∈ range 42, corrRounded j) = 2514726547683014 := by
  rw [show 42 = 41+1 by decide, Finset.sum_range_succ, corrSum41, corrValue41]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue42 : corrRounded 42 = 115791550044 := by decide

lemma corrSum43 : (∑ j ∈ range 43, corrRounded j) = 2514842339233058 := by
  rw [show 43 = 42+1 by decide, Finset.sum_range_succ, corrSum42, corrValue42]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue43 : corrRounded 43 = 109316555911 := by decide

lemma corrSum44 : (∑ j ∈ range 44, corrRounded j) = 2514951655788969 := by
  rw [show 44 = 43+1 by decide, Finset.sum_range_succ, corrSum43, corrValue43]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue44 : corrRounded 44 = 103337359278 := by decide

lemma corrSum45 : (∑ j ∈ range 45, corrRounded j) = 2515054993148247 := by
  rw [show 45 = 44+1 by decide, Finset.sum_range_succ, corrSum44, corrValue44]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue45 : corrRounded 45 = 97806196516 := by decide

lemma corrSum46 : (∑ j ∈ range 46, corrRounded j) = 2515152799344763 := by
  rw [show 46 = 45+1 by decide, Finset.sum_range_succ, corrSum45, corrValue45]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue46 : corrRounded 46 = 92680809844 := by decide

lemma corrSum47 : (∑ j ∈ range 47, corrRounded j) = 2515245480154607 := by
  rw [show 47 = 46+1 by decide, Finset.sum_range_succ, corrSum46, corrValue46]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue47 : corrRounded 47 = 87923712684 := by decide

lemma corrSum48 : (∑ j ∈ range 48, corrRounded j) = 2515333403867291 := by
  rw [show 48 = 47+1 by decide, Finset.sum_range_succ, corrSum47, corrValue47]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue48 : corrRounded 48 = 83501565844 := by decide

lemma corrSum49 : (∑ j ∈ range 49, corrRounded j) = 2515416905433135 := by
  rw [show 49 = 48+1 by decide, Finset.sum_range_succ, corrSum48, corrValue48]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue49 : corrRounded 49 = 79384645947 := by decide

lemma corrSum50 : (∑ j ∈ range 50, corrRounded j) = 2515496290079082 := by
  rw [show 50 = 49+1 by decide, Finset.sum_range_succ, corrSum49, corrValue49]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue50 : corrRounded 50 = 75546390953 := by decide

lemma corrSum51 : (∑ j ∈ range 51, corrRounded j) = 2515571836470035 := by
  rw [show 51 = 50+1 by decide, Finset.sum_range_succ, corrSum50, corrValue50]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue51 : corrRounded 51 = 71963010340 := by decide

lemma corrSum52 : (∑ j ∈ range 52, corrRounded j) = 2515643799480375 := by
  rw [show 52 = 51+1 by decide, Finset.sum_range_succ, corrSum51, corrValue51]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue52 : corrRounded 52 = 68613149718 := by decide

lemma corrSum53 : (∑ j ∈ range 53, corrRounded j) = 2515712412630093 := by
  rw [show 53 = 52+1 by decide, Finset.sum_range_succ, corrSum52, corrValue52]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue53 : corrRounded 53 = 65477601408 := by decide

lemma corrSum54 : (∑ j ∈ range 54, corrRounded j) = 2515777890231501 := by
  rw [show 54 = 53+1 by decide, Finset.sum_range_succ, corrSum53, corrValue53]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue54 : corrRounded 54 = 62539053985 := by decide

lemma corrSum55 : (∑ j ∈ range 55, corrRounded j) = 2515840429285486 := by
  rw [show 55 = 54+1 by decide, Finset.sum_range_succ, corrSum54, corrValue54]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue55 : corrRounded 55 = 59781874948 := by decide

lemma corrSum56 : (∑ j ∈ range 56, corrRounded j) = 2515900211160434 := by
  rw [show 56 = 55+1 by decide, Finset.sum_range_succ, corrSum55, corrValue55]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue56 : corrRounded 56 = 57191921621 := by decide

lemma corrSum57 : (∑ j ∈ range 57, corrRounded j) = 2515957403082055 := by
  rw [show 57 = 56+1 by decide, Finset.sum_range_succ, corrSum56, corrValue56]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue57 : corrRounded 57 = 54756376217 := by decide

lemma corrSum58 : (∑ j ∈ range 58, corrRounded j) = 2516012159458272 := by
  rw [show 58 = 57+1 by decide, Finset.sum_range_succ, corrSum57, corrValue57]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue58 : corrRounded 58 = 52463601616 := by decide

lemma corrSum59 : (∑ j ∈ range 59, corrRounded j) = 2516064623059888 := by
  rw [show 59 = 58+1 by decide, Finset.sum_range_succ, corrSum58, corrValue58]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue59 : corrRounded 59 = 50303014959 := by decide

lemma corrSum60 : (∑ j ∈ range 60, corrRounded j) = 2516114926074847 := by
  rw [show 60 = 59+1 by decide, Finset.sum_range_succ, corrSum59, corrValue59]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue60 : corrRounded 60 = 48264976601 := by decide

lemma corrSum61 : (∑ j ∈ range 61, corrRounded j) = 2516163191051448 := by
  rw [show 61 = 60+1 by decide, Finset.sum_range_succ, corrSum60, corrValue60]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue61 : corrRounded 61 = 46340692351 := by decide

lemma corrSum62 : (∑ j ∈ range 62, corrRounded j) = 2516209531743799 := by
  rw [show 62 = 61+1 by decide, Finset.sum_range_succ, corrSum61, corrValue61]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue62 : corrRounded 62 = 44522127214 := by decide

lemma corrSum63 : (∑ j ∈ range 63, corrRounded j) = 2516254053871013 := by
  rw [show 63 = 62+1 by decide, Finset.sum_range_succ, corrSum62, corrValue62]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue63 : corrRounded 63 = 42801929133 := by decide

lemma corrSum64 : (∑ j ∈ range 64, corrRounded j) = 2516296855800146 := by
  rw [show 64 = 63+1 by decide, Finset.sum_range_succ, corrSum63, corrValue63]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue64 : corrRounded 64 = 41173361433 := by decide

lemma corrSum65 : (∑ j ∈ range 65, corrRounded j) = 2516338029161579 := by
  rw [show 65 = 64+1 by decide, Finset.sum_range_succ, corrSum64, corrValue64]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue65 : corrRounded 65 = 39630242863 := by decide

lemma corrSum66 : (∑ j ∈ range 66, corrRounded j) = 2516377659404442 := by
  rw [show 66 = 65+1 by decide, Finset.sum_range_succ, corrSum65, corrValue65]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue66 : corrRounded 66 = 38166894272 := by decide

lemma corrSum67 : (∑ j ∈ range 67, corrRounded j) = 2516415826298714 := by
  rw [show 67 = 66+1 by decide, Finset.sum_range_succ, corrSum66, corrValue66]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue67 : corrRounded 67 = 36778091117 := by decide

lemma corrSum68 : (∑ j ∈ range 68, corrRounded j) = 2516452604389831 := by
  rw [show 68 = 67+1 by decide, Finset.sum_range_succ, corrSum67, corrValue67]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue68 : corrRounded 68 = 35459021067 := by decide

lemma corrSum69 : (∑ j ∈ range 69, corrRounded j) = 2516488063410898 := by
  rw [show 69 = 68+1 by decide, Finset.sum_range_succ, corrSum68, corrValue68]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue69 : corrRounded 69 = 34205246117 := by decide

lemma corrSum70 : (∑ j ∈ range 70, corrRounded j) = 2516522268657015 := by
  rw [show 70 = 69+1 by decide, Finset.sum_range_succ, corrSum69, corrValue69]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue70 : corrRounded 70 = 33012668653 := by decide

lemma corrSum71 : (∑ j ∈ range 71, corrRounded j) = 2516555281325668 := by
  rw [show 71 = 70+1 by decide, Finset.sum_range_succ, corrSum70, corrValue70]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue71 : corrRounded 71 = 31877501023 := by decide

lemma corrSum72 : (∑ j ∈ range 72, corrRounded j) = 2516587158826691 := by
  rw [show 72 = 71+1 by decide, Finset.sum_range_succ, corrSum71, corrValue71]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue72 : corrRounded 72 = 30796238206 := by decide

lemma corrSum73 : (∑ j ∈ range 73, corrRounded j) = 2516617955064897 := by
  rw [show 73 = 72+1 by decide, Finset.sum_range_succ, corrSum72, corrValue72]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue73 : corrRounded 73 = 29765633219 := by decide

lemma corrSum74 : (∑ j ∈ range 74, corrRounded j) = 2516647720698116 := by
  rw [show 74 = 73+1 by decide, Finset.sum_range_succ, corrSum73, corrValue73]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue74 : corrRounded 74 = 28782674965 := by decide

lemma corrSum75 : (∑ j ∈ range 75, corrRounded j) = 2516676503373081 := by
  rw [show 75 = 74+1 by decide, Finset.sum_range_succ, corrSum74, corrValue74]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue75 : corrRounded 75 = 27844568245 := by decide

lemma corrSum76 : (∑ j ∈ range 76, corrRounded j) = 2516704347941326 := by
  rw [show 76 = 75+1 by decide, Finset.sum_range_succ, corrSum75, corrValue75]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue76 : corrRounded 76 = 26948715698 := by decide

lemma corrSum77 : (∑ j ∈ range 77, corrRounded j) = 2516731296657024 := by
  rw [show 77 = 76+1 by decide, Finset.sum_range_succ, corrSum76, corrValue76]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue77 : corrRounded 77 = 26092701463 := by decide

lemma corrSum78 : (∑ j ∈ range 78, corrRounded j) = 2516757389358487 := by
  rw [show 78 = 77+1 by decide, Finset.sum_range_succ, corrSum77, corrValue77]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue78 : corrRounded 78 = 25274276379 := by decide

lemma corrSum79 : (∑ j ∈ range 79, corrRounded j) = 2516782663634866 := by
  rw [show 79 = 78+1 by decide, Finset.sum_range_succ, corrSum78, corrValue78]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue79 : corrRounded 79 = 24491344560 := by decide

lemma corrSum80 : (∑ j ∈ range 80, corrRounded j) = 2516807154979426 := by
  rw [show 80 = 79+1 by decide, Finset.sum_range_succ, corrSum79, corrValue79]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue80 : corrRounded 80 = 23741951202 := by decide

lemma corrSum81 : (∑ j ∈ range 81, corrRounded j) = 2516830896930628 := by
  rw [show 81 = 80+1 by decide, Finset.sum_range_succ, corrSum80, corrValue80]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue81 : corrRounded 81 = 23024271492 := by decide

lemma corrSum82 : (∑ j ∈ range 82, corrRounded j) = 2516853921202120 := by
  rw [show 82 = 81+1 by decide, Finset.sum_range_succ, corrSum81, corrValue81]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue82 : corrRounded 82 = 22336600519 := by decide

lemma corrSum83 : (∑ j ∈ range 83, corrRounded j) = 2516876257802639 := by
  rw [show 83 = 82+1 by decide, Finset.sum_range_succ, corrSum82, corrValue82]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue83 : corrRounded 83 = 21677344071 := by decide

lemma corrSum84 : (∑ j ∈ range 84, corrRounded j) = 2516897935146710 := by
  rw [show 84 = 83+1 by decide, Finset.sum_range_succ, corrSum83, corrValue83]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue84 : corrRounded 84 = 21045010239 := by decide

lemma corrSum85 : (∑ j ∈ range 85, corrRounded j) = 2516918980156949 := by
  rw [show 85 = 84+1 by decide, Finset.sum_range_succ, corrSum84, corrValue84]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue85 : corrRounded 85 = 20438201750 := by decide

lemma corrSum86 : (∑ j ∈ range 86, corrRounded j) = 2516939418358699 := by
  rw [show 86 = 85+1 by decide, Finset.sum_range_succ, corrSum85, corrValue85]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue86 : corrRounded 86 = 19855608951 := by decide

lemma corrSum87 : (∑ j ∈ range 87, corrRounded j) = 2516959273967650 := by
  rw [show 87 = 86+1 by decide, Finset.sum_range_succ, corrSum86, corrValue86]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue87 : corrRounded 87 = 19296003392 := by decide

lemma corrSum88 : (∑ j ∈ range 88, corrRounded j) = 2516978569971042 := by
  rw [show 88 = 87+1 by decide, Finset.sum_range_succ, corrSum87, corrValue87]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue88 : corrRounded 88 = 18758231939 := by decide

lemma corrSum89 : (∑ j ∈ range 89, corrRounded j) = 2516997328202981 := by
  rw [show 89 = 88+1 by decide, Finset.sum_range_succ, corrSum88, corrValue88]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue89 : corrRounded 89 = 18241211378 := by decide

lemma corrSum90 : (∑ j ∈ range 90, corrRounded j) = 2517015569414359 := by
  rw [show 90 = 89+1 by decide, Finset.sum_range_succ, corrSum89, corrValue89]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue90 : corrRounded 90 = 17743923461 := by decide

lemma corrSum91 : (∑ j ∈ range 91, corrRounded j) = 2517033313337820 := by
  rw [show 91 = 90+1 by decide, Finset.sum_range_succ, corrSum90, corrValue90]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue91 : corrRounded 91 = 17265410350 := by decide

lemma corrSum92 : (∑ j ∈ range 92, corrRounded j) = 2517050578748170 := by
  rw [show 92 = 91+1 by decide, Finset.sum_range_succ, corrSum91, corrValue91]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue92 : corrRounded 92 = 16804770423 := by decide

lemma corrSum93 : (∑ j ∈ range 93, corrRounded j) = 2517067383518593 := by
  rw [show 93 = 92+1 by decide, Finset.sum_range_succ, corrSum92, corrValue92]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue93 : corrRounded 93 = 16361154423 := by decide

lemma corrSum94 : (∑ j ∈ range 94, corrRounded j) = 2517083744673016 := by
  rw [show 94 = 93+1 by decide, Finset.sum_range_succ, corrSum93, corrValue93]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue94 : corrRounded 94 = 15933761896 := by decide

lemma corrSum95 : (∑ j ∈ range 95, corrRounded j) = 2517099678434912 := by
  rw [show 95 = 94+1 by decide, Finset.sum_range_succ, corrSum94, corrValue94]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue95 : corrRounded 95 = 15521837911 := by decide

lemma corrSum96 : (∑ j ∈ range 96, corrRounded j) = 2517115200272823 := by
  rw [show 96 = 95+1 by decide, Finset.sum_range_succ, corrSum95, corrValue95]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
lemma corrValue96 : corrRounded 96 = 15124670036 := by decide

lemma corrSum97 : (∑ j ∈ range 97, corrRounded j) = 2517130324942859 := by
  rw [show 97 = 96+1 by decide, Finset.sum_range_succ, corrSum96, corrValue96]

def scale : ℕ := 10^15

def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

structure Bound where
  ratio : ℕ
  term : ℕ
  total : ℕ
  deriving DecidableEq, Repr

def boundInit : Bound :=
  let ratio := ceilDiv scale 6
  ⟨ratio, ratio, scale + ratio⟩

def boundStep (m : ℕ) (q : Bound) : Bound :=
  let a := 72 * (2*m-1) * (10*m*m-10*m+3)
  let b := 36 * (m-1) * (2*m-1) * (2*m-3)
  let d := 1296 * m^3
  let ratio := ceilDiv ((a*q.ratio - b*scale)*scale) (d*q.ratio)
  let term := ceilDiv (q.term * ratio) scale
  ⟨ratio, term, q.total + term⟩

def boundBlock (start len : ℕ) (q : Bound) : Bound :=
  (List.range' start len).foldl (fun q m => boundStep m q) q

def originUpper (N : ℕ) : ℕ :=
  (boundBlock 2 (N-1) boundInit).total


lemma boundBlock_add (start len₁ len₂ : ℕ) (q : Bound) :
    boundBlock start (len₁ + len₂) q =
      boundBlock (start + len₁) len₂ (boundBlock start len₁ q) := by
  unfold boundBlock
  rw [← List.range'_append_1, List.foldl_append]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2_39 : boundBlock 2 39 ⟨166666666666667, 166666666666667, 1166666666666667⟩ = ⟨962965781354580, 913575387443, 1443296671019228⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_41_39 : boundBlock 41 39 ⟨962965781354580, 913575387443, 1443296671019228⟩ = ⟨981132448500669, 330671782645, 1464139295951976⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2_78 : boundBlock 2 78 ⟨166666666666667, 166666666666667, 1166666666666667⟩ = ⟨981132448500669, 330671782645, 1464139295951976⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_2_39]
  exact block_41_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_80_39 : boundBlock 80 39 ⟨981132448500669, 330671782645, 1464139295951976⟩ = ⟨987341884813647, 181424061361, 1473569751600752⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_119_39 : boundBlock 119 39 ⟨987341884813647, 181424061361, 1473569751600752⟩ = ⟨990476238462840, 118307106172, 1479237515362865⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_80_78 : boundBlock 80 78 ⟨981132448500669, 330671782645, 1464139295951976⟩ = ⟨990476238462840, 118307106172, 1479237515362865⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_80_39]
  exact block_119_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2_156 : boundBlock 2 156 ⟨166666666666667, 166666666666667, 1166666666666667⟩ = ⟨990476238462840, 118307106172, 1479237515362865⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_2_78]
  exact block_80_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_158_39 : boundBlock 158 39 ⟨990476238462840, 118307106172, 1479237515362865⟩ = ⟨992366436924640, 84855971563, 1483122453638678⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_197_39 : boundBlock 197 39 ⟨992366436924640, 84855971563, 1483122453638678⟩ = ⟨993630587603671, 64655059070, 1485998140285060⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_158_78 : boundBlock 158 78 ⟨990476238462840, 118307106172, 1479237515362865⟩ = ⟨993630587603671, 64655059070, 1485998140285060⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_158_39]
  exact block_197_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_236_39 : boundBlock 236 39 ⟨993630587603671, 64655059070, 1485998140285060⟩ = ⟨994535528190551, 51366152708, 1488237379465378⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_275_39 : boundBlock 275 39 ⟨994535528190551, 51366152708, 1488237379465378⟩ = ⟨995215317090041, 42078514003, 1490044889320095⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_236_78 : boundBlock 236 78 ⟨993630587603671, 64655059070, 1485998140285060⟩ = ⟨995215317090041, 42078514003, 1490044889320095⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_236_39]
  exact block_275_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_158_156 : boundBlock 158 156 ⟨990476238462840, 118307106172, 1479237515362865⟩ = ⟨995215317090041, 42078514003, 1490044889320095⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_158_78]
  exact block_236_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2_312 : boundBlock 2 312 ⟨166666666666667, 166666666666667, 1166666666666667⟩ = ⟨995215317090041, 42078514003, 1490044889320095⟩ := by
  rw [show 312 = 156 + 156 by decide, boundBlock_add, block_2_156]
  exact block_158_156

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_314_39 : boundBlock 314 39 ⟨995215317090041, 42078514003, 1490044889320095⟩ = ⟨995744685131778, 35287470306, 1491543665115734⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_353_39 : boundBlock 353 39 ⟨995744685131778, 35287470306, 1491543665115734⟩ = ⟨996168585500118, 30145015605, 1492812645484063⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_314_78 : boundBlock 314 78 ⟨995215317090041, 42078514003, 1490044889320095⟩ = ⟨996168585500118, 30145015605, 1492812645484063⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_314_39]
  exact block_353_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_392_39 : boundBlock 392 39 ⟨996168585500118, 30145015605, 1492812645484063⟩ = ⟨996515681792557, 26140610629, 1493905125000327⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_431_39 : boundBlock 431 39 ⟨996515681792557, 26140610629, 1493905125000327⟩ = ⟨996805113632803, 22950419644, 1494858558308345⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_392_78 : boundBlock 392 78 ⟨996168585500118, 30145015605, 1492812645484063⟩ = ⟨996805113632803, 22950419644, 1494858558308345⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_392_39]
  exact block_431_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_314_156 : boundBlock 314 156 ⟨995215317090041, 42078514003, 1490044889320095⟩ = ⟨996805113632803, 22950419644, 1494858558308345⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_314_78]
  exact block_392_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_470_39 : boundBlock 470 39 ⟨996805113632803, 22950419644, 1494858558308345⟩ = ⟨997050148918643, 20360150166, 1495700140710121⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_509_39 : boundBlock 509 39 ⟨997050148918643, 20360150166, 1495700140710121⟩ = ⟨997260275115076, 18222938373, 1496450159733183⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_470_78 : boundBlock 470 78 ⟨996805113632803, 22950419644, 1494858558308345⟩ = ⟨997260275115076, 18222938373, 1496450159733183⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_470_39]
  exact block_509_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_548_39 : boundBlock 548 39 ⟨997260275115076, 18222938373, 1496450159733183⟩ = ⟨997442456172350, 16435116297, 1497124098820942⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_587_39 : boundBlock 587 39 ⟨997442456172350, 16435116297, 1497124098820942⟩ = ⟨997601919231384, 14921638607, 1497734007510117⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_548_78 : boundBlock 548 78 ⟨997260275115076, 18222938373, 1496450159733183⟩ = ⟨997601919231384, 14921638607, 1497734007510117⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_548_39]
  exact block_587_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_470_156 : boundBlock 470 156 ⟨996805113632803, 22950419644, 1494858558308345⟩ = ⟨997601919231384, 14921638607, 1497734007510117⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_470_78]
  exact block_548_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_314_312 : boundBlock 314 312 ⟨995215317090041, 42078514003, 1490044889320095⟩ = ⟨997601919231384, 14921638607, 1497734007510117⟩ := by
  rw [show 312 = 156 + 156 by decide, boundBlock_add, block_314_156]
  exact block_470_156

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2_624 : boundBlock 2 624 ⟨166666666666667, 166666666666667, 1166666666666667⟩ = ⟨997601919231384, 14921638607, 1497734007510117⟩ := by
  rw [show 624 = 312 + 312 by decide, boundBlock_add, block_2_312]
  exact block_314_312

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_626_39 : boundBlock 626 39 ⟨997601919231384, 14921638607, 1497734007510117⟩ = ⟨997742664295905, 13626983373, 1498289422378361⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_665_39 : boundBlock 665 39 ⟨997742664295905, 13626983373, 1498289422378361⟩ = ⟨997867804376480, 12509284265, 1498798003056442⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_626_78 : boundBlock 626 78 ⟨997601919231384, 14921638607, 1497734007510117⟩ = ⟨997867804376480, 12509284265, 1498798003056442⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_626_39]
  exact block_665_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_704_39 : boundBlock 704 39 ⟨997867804376480, 12509284265, 1498798003056442⟩ = ⟨997979798437846, 11536438773, 1499265981953125⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_743_39 : boundBlock 743 39 ⟨997979798437846, 11536438773, 1499265981953125⟩ = ⟨998080614596293, 10683462533, 1499698488923285⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_704_78 : boundBlock 704 78 ⟨997867804376480, 12509284265, 1498798003056442⟩ = ⟨998080614596293, 10683462533, 1499698488923285⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_704_39]
  exact block_743_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_626_156 : boundBlock 626 156 ⟨997601919231384, 14921638607, 1497734007510117⟩ = ⟨998080614596293, 10683462533, 1499698488923285⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_626_78]
  exact block_704_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_782_39 : boundBlock 782 39 ⟨998080614596293, 10683462533, 1499698488923285⟩ = ⟨998171846774542, 9930651014, 1500099790002433⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_821_39 : boundBlock 821 39 ⟨998171846774542, 9930651014, 1500099790002433⟩ = ⟨998254799597220, 9262277090, 1500473465856396⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_782_78 : boundBlock 782 78 ⟨998080614596293, 10683462533, 1499698488923285⟩ = ⟨998254799597220, 9262277090, 1500473465856396⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_782_39]
  exact block_821_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_860_39 : boundBlock 860 39 ⟨998254799597220, 9262277090, 1500473465856396⟩ = ⟨998330551176689, 8665651978, 1500822547148330⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_899_39 : boundBlock 899 39 ⟨998330551176689, 8665651978, 1500822547148330⟩ = ⟨998400000227556, 8130437397, 1501149618600120⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_860_78 : boundBlock 860 78 ⟨998254799597220, 9262277090, 1500473465856396⟩ = ⟨998400000227556, 8130437397, 1501149618600120⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_860_39]
  exact block_899_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_782_156 : boundBlock 782 156 ⟨998080614596293, 10683462533, 1499698488923285⟩ = ⟨998400000227556, 8130437397, 1501149618600120⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_782_78]
  exact block_860_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_626_312 : boundBlock 626 312 ⟨997601919231384, 14921638607, 1497734007510117⟩ = ⟨998400000227556, 8130437397, 1501149618600120⟩ := by
  rw [show 312 = 156 + 156 by decide, boundBlock_add, block_626_156]
  exact block_782_156

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_938_39 : boundBlock 938 39 ⟨998400000227556, 8130437397, 1501149618600120⟩ = ⟨998463901891073, 7648134472, 1501456899959059⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_977_39 : boundBlock 977 39 ⟨998463901891073, 7648134472, 1501456899959059⟩ = ⟨998522895304599, 7211698966, 1501746309692711⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_938_78 : boundBlock 938 78 ⟨998400000227556, 8130437397, 1501149618600120⟩ = ⟨998522895304599, 7211698966, 1501746309692711⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_938_39]
  exact block_977_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1016_39 : boundBlock 1016 39 ⟨998522895304599, 7211698966, 1501746309692711⟩ = ⟨998577525053219, 6815248163, 1502019515604664⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1055_39 : boundBlock 1055 39 ⟨998577525053219, 6815248163, 1502019515604664⟩ = ⟨998628258030916, 6453835057, 1502277975430099⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1016_78 : boundBlock 1016 78 ⟨998522895304599, 7211698966, 1501746309692711⟩ = ⟨998628258030916, 6453835057, 1502277975430099⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_1016_39]
  exact block_1055_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_938_156 : boundBlock 938 156 ⟨998400000227556, 8130437397, 1501149618600120⟩ = ⟨998628258030916, 6453835057, 1502277975430099⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_938_78]
  exact block_1016_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1094_39 : boundBlock 1094 39 ⟨998628258030916, 6453835057, 1502277975430099⟩ = ⟨998675496817830, 6123272661, 1502522969674528⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1133_39 : boundBlock 1133 39 ⟨998675496817830, 6123272661, 1502522969674528⟩ = ⟨998719590385507, 5819996032, 1502755628388883⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1094_78 : boundBlock 1094 78 ⟨998628258030916, 6453835057, 1502277975430099⟩ = ⟨998719590385507, 5819996032, 1502755628388883⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_1094_39]
  exact block_1133_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1172_39 : boundBlock 1172 39 ⟨998719590385507, 5819996032, 1502755628388883⟩ = ⟨998760842732722, 5540952909, 1502976953160955⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1211_40 : boundBlock 1211 40 ⟨998760842732722, 5540952909, 1502976953160955⟩ = ⟨998800479903962, 5277178728, 1503193112480106⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1172_79 : boundBlock 1172 79 ⟨998719590385507, 5819996032, 1502755628388883⟩ = ⟨998800479903962, 5277178728, 1503193112480106⟩ := by
  rw [show 79 = 39 + 40 by decide, boundBlock_add, block_1172_39]
  exact block_1211_40

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1094_157 : boundBlock 1094 157 ⟨998628258030916, 6453835057, 1502277975430099⟩ = ⟨998800479903962, 5277178728, 1503193112480106⟩ := by
  rw [show 157 = 78 + 79 by decide, boundBlock_add, block_1094_78]
  exact block_1172_79

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_938_313 : boundBlock 938 313 ⟨998400000227556, 8130437397, 1501149618600120⟩ = ⟨998800479903962, 5277178728, 1503193112480106⟩ := by
  rw [show 313 = 156 + 157 by decide, boundBlock_add, block_938_156]
  exact block_1094_157

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_626_625 : boundBlock 626 625 ⟨997601919231384, 14921638607, 1497734007510117⟩ = ⟨998800479903962, 5277178728, 1503193112480106⟩ := by
  rw [show 625 = 312 + 313 by decide, boundBlock_add, block_626_312]
  exact block_938_313

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2_1249 : boundBlock 2 1249 ⟨166666666666667, 166666666666667, 1166666666666667⟩ = ⟨998800479903962, 5277178728, 1503193112480106⟩ := by
  rw [show 1249 = 624 + 625 by decide, boundBlock_add, block_2_624]
  exact block_626_625

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1251_39 : boundBlock 1251 39 ⟨998800479903962, 5277178728, 1503193112480106⟩ = ⟨998836758520947, 5039545721, 1503394110524718⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1290_39 : boundBlock 1290 39 ⟨998836758520947, 5039545721, 1503394110524718⟩ = ⟨998870907117981, 4819226796, 1503586193119317⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1251_78 : boundBlock 1251 78 ⟨998800479903962, 5277178728, 1503193112480106⟩ = ⟨998870907117981, 4819226796, 1503586193119317⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_1251_39]
  exact block_1290_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1329_39 : boundBlock 1329 39 ⟨998870907117981, 4819226796, 1503586193119317⟩ = ⟨998903107934380, 4614505903, 1503770000444229⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1368_39 : boundBlock 1368 39 ⟨998903107934380, 4614505903, 1503770000444229⟩ = ⟨998933522996645, 4423879644, 1503946110118424⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1329_78 : boundBlock 1329 78 ⟨998870907117981, 4819226796, 1503586193119317⟩ = ⟨998933522996645, 4423879644, 1503946110118424⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_1329_39]
  exact block_1368_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1251_156 : boundBlock 1251 156 ⟨998800479903962, 5277178728, 1503193112480106⟩ = ⟨998933522996645, 4423879644, 1503946110118424⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_1251_78]
  exact block_1329_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1407_39 : boundBlock 1407 39 ⟨998933522996645, 4423879644, 1503946110118424⟩ = ⟨998962296845200, 4246025922, 1504115044847023⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1446_39 : boundBlock 1446 39 ⟨998962296845200, 4246025922, 1504115044847023⟩ = ⟨998989558831313, 4079777928, 1504277278955932⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1407_78 : boundBlock 1407 78 ⟨998933522996645, 4423879644, 1503946110118424⟩ = ⟨998989558831313, 4079777928, 1504277278955932⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_1407_39]
  exact block_1446_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1485_39 : boundBlock 1485 39 ⟨998989558831313, 4079777928, 1504277278955932⟩ = ⟨999015425061229, 3924102407, 1504433244001158⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1524_39 : boundBlock 1524 39 ⟨999015425061229, 3924102407, 1504433244001158⟩ = ⟨999040000049152, 3778081437, 1504583333602639⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1485_78 : boundBlock 1485 78 ⟨998989558831313, 4079777928, 1504277278955932⟩ = ⟨999040000049152, 3778081437, 1504583333602639⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_1485_39]
  exact block_1524_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1407_156 : boundBlock 1407 156 ⟨998933522996645, 4423879644, 1503946110118424⟩ = ⟨999040000049152, 3778081437, 1504583333602639⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_1407_78]
  exact block_1485_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1251_312 : boundBlock 1251 312 ⟨998800479903962, 5277178728, 1503193112480106⟩ = ⟨999040000049152, 3778081437, 1504583333602639⟩ := by
  rw [show 312 = 156 + 156 by decide, boundBlock_add, block_1251_156]
  exact block_1407_156

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1563_39 : boundBlock 1563 39 ⟨999040000049152, 3778081437, 1504583333602639⟩ = ⟨999063378128696, 3640897086, 1504727907626788⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1602_39 : boundBlock 1602 39 ⟨999063378128696, 3640897086, 1504727907626788⟩ = ⟨999085644663012, 3511818403, 1504867295819298⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1563_78 : boundBlock 1563 78 ⟨999040000049152, 3778081437, 1504583333602639⟩ = ⟨999085644663012, 3511818403, 1504867295819298⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_1563_39]
  exact block_1602_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1641_39 : boundBlock 1641 39 ⟨999085644663012, 3511818403, 1504867295819298⟩ = ⟨999106877086319, 3390190378, 1505001800970529⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1680_39 : boundBlock 1680 39 ⟨999106877086319, 3390190378, 1505001800970529⟩ = ⟨999127145803602, 3275424522, 1505131701684149⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1641_78 : boundBlock 1641 78 ⟨999085644663012, 3511818403, 1504867295819298⟩ = ⟨999127145803602, 3275424522, 1505131701684149⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_1641_39]
  exact block_1680_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1563_156 : boundBlock 1563 156 ⟨999040000049152, 3778081437, 1504583333602639⟩ = ⟨999127145803602, 3275424522, 1505131701684149⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_1563_78]
  exact block_1641_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1719_39 : boundBlock 1719 39 ⟨999127145803602, 3275424522, 1505131701684149⟩ = ⟨999146514970529, 3166990783, 1505257254805787⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1758_39 : boundBlock 1758 39 ⟨999146514970529, 3166990783, 1505257254805787⟩ = ⟨999165043171777, 3064410617, 1505378697560059⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1719_78 : boundBlock 1719 78 ⟨999127145803602, 3275424522, 1505131701684149⟩ = ⟨999165043171777, 3064410617, 1505378697560059⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_1719_39]
  exact block_1758_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1797_39 : boundBlock 1797 39 ⟨999165043171777, 3064410617, 1505378697560059⟩ = ⟨999182784012887, 2967250993, 1505496249436810⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1836_40 : boundBlock 1836 40 ⟨999182784012887, 2967250993, 1505496249436810⟩ = ⟨999200213304882, 2872819729, 1505612986679471⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1797_79 : boundBlock 1797 79 ⟨999165043171777, 3064410617, 1505378697560059⟩ = ⟨999200213304882, 2872819729, 1505612986679471⟩ := by
  rw [show 79 = 39 + 40 by decide, boundBlock_add, block_1797_39]
  exact block_1836_40

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1719_157 : boundBlock 1719 157 ⟨999127145803602, 3275424522, 1505131701684149⟩ = ⟨999200213304882, 2872819729, 1505612986679471⟩ := by
  rw [show 157 = 78 + 79 by decide, boundBlock_add, block_1719_78]
  exact block_1797_79

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1563_313 : boundBlock 1563 313 ⟨999040000049152, 3778081437, 1504583333602639⟩ = ⟨999200213304882, 2872819729, 1505612986679471⟩ := by
  rw [show 313 = 156 + 157 by decide, boundBlock_add, block_1563_156]
  exact block_1719_157

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1251_625 : boundBlock 1251 625 ⟨998800479903962, 5277178728, 1503193112480106⟩ = ⟨999200213304882, 2872819729, 1505612986679471⟩ := by
  rw [show 625 = 312 + 313 by decide, boundBlock_add, block_1251_312]
  exact block_1563_313

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1876_39 : boundBlock 1876 39 ⟨999200213304882, 2872819729, 1505612986679471⟩ = ⟨999216505641764, 2785474293, 1505723265142122⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1915_39 : boundBlock 1915 39 ⟨999216505641764, 2785474293, 1505723265142122⟩ = ⟨999232147452846, 2702466955, 1505830224899515⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1876_78 : boundBlock 1876 78 ⟨999200213304882, 2872819729, 1505612986679471⟩ = ⟨999232147452846, 2702466955, 1505830224899515⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_1876_39]
  exact block_1915_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1954_39 : boundBlock 1954 39 ⟨999232147452846, 2702466955, 1505830224899515⟩ = ⟨999247176937129, 2623501951, 1505934029135030⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1993_39 : boundBlock 1993 39 ⟨999247176937129, 2623501951, 1505934029135030⟩ = ⟨999261629360292, 2548308956, 1506034830015066⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1954_78 : boundBlock 1954 78 ⟨999232147452846, 2702466955, 1505830224899515⟩ = ⟨999261629360292, 2548308956, 1506034830015066⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_1954_39]
  exact block_1993_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1876_156 : boundBlock 1876 156 ⟨999200213304882, 2872819729, 1505612986679471⟩ = ⟨999261629360292, 2548308956, 1506034830015066⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_1876_78]
  exact block_1954_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2032_39 : boundBlock 2032 39 ⟨999261629360292, 2548308956, 1506034830015066⟩ = ⟨999275537330953, 2476640448, 1506132769627385⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2071_39 : boundBlock 2071 39 ⟨999275537330953, 2476640448, 1506132769627385⟩ = ⟨999288931046284, 2408269404, 1506227980823398⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2032_78 : boundBlock 2032 78 ⟨999261629360292, 2548308956, 1506034830015066⟩ = ⟨999288931046284, 2408269404, 1506227980823398⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_2032_39]
  exact block_2071_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2110_39 : boundBlock 2110 39 ⟨999288931046284, 2408269404, 1506227980823398⟩ = ⟨999301838510878, 2342987262, 1506320587976033⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2149_39 : boundBlock 2149 39 ⟨999301838510878, 2342987262, 1506320587976033⟩ = ⟨999314285732199, 2280602122, 1506410707663074⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2110_78 : boundBlock 2110 78 ⟨999288931046284, 2408269404, 1506227980823398⟩ = ⟨999314285732199, 2280602122, 1506410707663074⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_2110_39]
  exact block_2149_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2032_156 : boundBlock 2032 156 ⟨999261629360292, 2548308956, 1506034830015066⟩ = ⟨999314285732199, 2280602122, 1506410707663074⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_2032_78]
  exact block_2110_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1876_312 : boundBlock 1876 312 ⟨999200213304882, 2872819729, 1505612986679471⟩ = ⟨999314285732199, 2280602122, 1506410707663074⟩ := by
  rw [show 312 = 156 + 156 by decide, boundBlock_add, block_1876_156]
  exact block_2032_156

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2188_39 : boundBlock 2188 39 ⟨999314285732199, 2280602122, 1506410707663074⟩ = ⟨999326296895497, 2220937139, 1506498449284250⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2227_39 : boundBlock 2227 39 ⟨999326296895497, 2220937139, 1506498449284250⟩ = ⟨999337894520650, 2163829117, 1506583915619532⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2188_78 : boundBlock 2188 78 ⟨999314285732199, 2280602122, 1506410707663074⟩ = ⟨999337894520650, 2163829117, 1506583915619532⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_2188_39]
  exact block_2227_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2266_39 : boundBlock 2266 39 ⟨999337894520650, 2163829117, 1506583915619532⟩ = ⟨999349099603084, 2109127230, 1506667203335568⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2305_39 : boundBlock 2305 39 ⟨999349099603084, 2109127230, 1506667203335568⟩ = ⟨999359931740619, 2056691907, 1506748403445461⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2266_78 : boundBlock 2266 78 ⟨999337894520650, 2163829117, 1506583915619532⟩ = ⟨999359931740619, 2056691907, 1506748403445461⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_2266_39]
  exact block_2305_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2188_156 : boundBlock 2188 156 ⟨999314285732199, 2280602122, 1506410707663074⟩ = ⟨999359931740619, 2056691907, 1506748403445461⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_2188_78]
  exact block_2266_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2344_39 : boundBlock 2344 39 ⟨999359931740619, 2056691907, 1506748403445461⟩ = ⟨999370409247863, 2006393807, 1506827601726619⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2383_39 : boundBlock 2383 39 ⟨999370409247863, 2006393807, 1506827601726619⟩ = ⟨999380549259541, 1958112930, 1506904879101711⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2344_78 : boundBlock 2344 78 ⟨999359931740619, 2056691907, 1506748403445461⟩ = ⟨999380549259541, 1958112930, 1506904879101711⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_2344_39]
  exact block_2383_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2422_39 : boundBlock 2422 39 ⟨999380549259541, 1958112930, 1506904879101711⟩ = ⟨999390367824008, 1911737808, 1506980311986715⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2461_40 : boundBlock 2461 40 ⟨999390367824008, 1911737808, 1506980311986715⟩ = ⟨999400119987998, 1866044691, 1507055838652984⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2422_79 : boundBlock 2422 79 ⟨999380549259541, 1958112930, 1506904879101711⟩ = ⟨999400119987998, 1866044691, 1507055838652984⟩ := by
  rw [show 79 = 39 + 40 by decide, boundBlock_add, block_2422_39]
  exact block_2461_40

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2344_157 : boundBlock 2344 157 ⟨999359931740619, 2056691907, 1506748403445461⟩ = ⟨999400119987998, 1866044691, 1507055838652984⟩ := by
  rw [show 157 = 78 + 79 by decide, boundBlock_add, block_2344_78]
  exact block_2422_79

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2188_313 : boundBlock 2188 313 ⟨999314285732199, 2280602122, 1506410707663074⟩ = ⟨999400119987998, 1866044691, 1507055838652984⟩ := by
  rw [show 313 = 156 + 157 by decide, boundBlock_add, block_2188_156]
  exact block_2344_157

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1876_625 : boundBlock 1876 625 ⟨999200213304882, 2872819729, 1505612986679471⟩ = ⟨999400119987998, 1866044691, 1507055838652984⟩ := by
  rw [show 625 = 312 + 313 by decide, boundBlock_add, block_1876_312]
  exact block_2188_313

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_1251_1250 : boundBlock 1251 1250 ⟨998800479903962, 5277178728, 1503193112480106⟩ = ⟨999400119987998, 1866044691, 1507055838652984⟩ := by
  rw [show 1250 = 625 + 625 by decide, boundBlock_add, block_1251_625]
  exact block_1876_625

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2_2499 : boundBlock 2 2499 ⟨166666666666667, 166666666666667, 1166666666666667⟩ = ⟨999400119987998, 1866044691, 1507055838652984⟩ := by
  rw [show 2499 = 1249 + 1250 by decide, boundBlock_add, block_2_1249]
  exact block_1251_1250

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2501_39 : boundBlock 2501 39 ⟨999400119987998, 1866044691, 1507055838652984⟩ = ⟨999409332557226, 1823219713, 1507127752514368⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2540_39 : boundBlock 2540 39 ⟨999409332557226, 1823219713, 1507127752514368⟩ = ⟨999418266444911, 1782008065, 1507198028749898⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2501_78 : boundBlock 2501 78 ⟨999400119987998, 1866044691, 1507055838652984⟩ = ⟨999418266444911, 1782008065, 1507198028749898⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_2501_39]
  exact block_2540_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2579_39 : boundBlock 2579 39 ⟨999418266444911, 1782008065, 1507198028749898⟩ = ⟨999426934107877, 1742325918, 1507266728584180⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2618_39 : boundBlock 2618 39 ⟨999426934107877, 1742325918, 1507266728584180⟩ = ⟨999435347271436, 1704094968, 1507333910084492⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2579_78 : boundBlock 2579 78 ⟨999418266444911, 1782008065, 1507198028749898⟩ = ⟨999435347271436, 1704094968, 1507333910084492⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_2579_39]
  exact block_2618_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2501_156 : boundBlock 2501 156 ⟨999400119987998, 1866044691, 1507055838652984⟩ = ⟨999435347271436, 1704094968, 1507333910084492⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_2501_78]
  exact block_2579_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2657_39 : boundBlock 2657 39 ⟨999435347271436, 1704094968, 1507333910084492⟩ = ⟨999443516982307, 1667241985, 1507399628367148⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2696_39 : boundBlock 2696 39 ⟨999443516982307, 1667241985, 1507399628367148⟩ = ⟨999451453657004, 1631698425, 1507463935787293⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2657_78 : boundBlock 2657 78 ⟨999435347271436, 1704094968, 1507333910084492⟩ = ⟨999451453657004, 1631698425, 1507463935787293⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_2657_39]
  exact block_2696_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2735_39 : boundBlock 2735 39 ⟨999451453657004, 1631698425, 1507463935787293⟩ = ⟨999459167126150, 1597400068, 1507526882114565⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2774_39 : boundBlock 2774 39 ⟨999459167126150, 1597400068, 1507526882114565⟩ = ⟨999466666675095, 1564286682, 1507588514694771⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2735_78 : boundBlock 2735 78 ⟨999451453657004, 1631698425, 1507463935787293⟩ = ⟨999466666675095, 1564286682, 1507588514694771⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_2735_39]
  exact block_2774_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2657_156 : boundBlock 2657 156 ⟨999435347271436, 1704094968, 1507333910084492⟩ = ⟨999466666675095, 1564286682, 1507588514694771⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_2657_78]
  exact block_2735_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2501_312 : boundBlock 2501 312 ⟨999400119987998, 1866044691, 1507055838652984⟩ = ⟨999466666675095, 1564286682, 1507588514694771⟩ := by
  rw [show 312 = 156 + 156 by decide, boundBlock_add, block_2501_156]
  exact block_2657_156

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2813_39 : boundBlock 2813 39 ⟨999466666675095, 1564286682, 1507588514694771⟩ = ⟨999473961081207, 1532301738, 1507648878599673⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2852_39 : boundBlock 2852 39 ⟨999473961081207, 1532301738, 1507648878599673⟩ = ⟨999481058648138, 1501392122, 1507708016765529⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2813_78 : boundBlock 2813 78 ⟨999466666675095, 1564286682, 1507588514694771⟩ = ⟨999481058648138, 1501392122, 1507708016765529⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_2813_39]
  exact block_2852_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2891_39 : boundBlock 2891 39 ⟨999481058648138, 1501392122, 1507708016765529⟩ = ⟨999487967237361, 1471507891, 1507765970121367⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2930_39 : boundBlock 2930 39 ⟨999487967237361, 1471507891, 1507765970121367⟩ = ⟨999494694297214, 1442602048, 1507822777708010⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2891_78 : boundBlock 2891 78 ⟨999481058648138, 1501392122, 1507708016765529⟩ = ⟨999494694297214, 1442602048, 1507822777708010⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_2891_39]
  exact block_2930_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2813_156 : boundBlock 2813 156 ⟨999466666675095, 1564286682, 1507588514694771⟩ = ⟨999494694297214, 1442602048, 1507822777708010⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_2813_78]
  exact block_2891_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2969_39 : boundBlock 2969 39 ⟨999494694297214, 1442602048, 1507822777708010⟩ = ⟨999501246889686, 1414630330, 1507878476788844⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3008_39 : boundBlock 3008 39 ⟨999501246889686, 1414630330, 1507878476788844⟩ = ⟨999507631715150, 1387551010, 1507933102952181⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2969_78 : boundBlock 2969 78 ⟨999494694297214, 1442602048, 1507822777708010⟩ = ⟨999507631715150, 1387551010, 1507933102952181⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_2969_39]
  exact block_3008_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3047_39 : boundBlock 3047 39 ⟨999507631715150, 1387551010, 1507933102952181⟩ = ⟨999513855135212, 1361324736, 1507986690207137⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3086_40 : boundBlock 3086 40 ⟨999513855135212, 1361324736, 1507986690207137⟩ = ⟨999520076793856, 1335273216, 1508040606345672⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3047_79 : boundBlock 3047 79 ⟨999507631715150, 1387551010, 1507933102952181⟩ = ⟨999520076793856, 1335273216, 1508040606345672⟩ := by
  rw [show 79 = 39 + 40 by decide, boundBlock_add, block_3047_39]
  exact block_3086_40

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2969_157 : boundBlock 2969 157 ⟨999494694297214, 1442602048, 1507822777708010⟩ = ⟨999520076793856, 1335273216, 1508040606345672⟩ := by
  rw [show 157 = 78 + 79 by decide, boundBlock_add, block_2969_78]
  exact block_3047_79

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2813_313 : boundBlock 2813 313 ⟨999466666675095, 1564286682, 1507588514694771⟩ = ⟨999520076793856, 1335273216, 1508040606345672⟩ := by
  rw [show 313 = 156 + 157 by decide, boundBlock_add, block_2813_156]
  exact block_2969_157

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2501_625 : boundBlock 2501 625 ⟨999400119987998, 1866044691, 1507055838652984⟩ = ⟨999520076793856, 1335273216, 1508040606345672⟩ := by
  rw [show 625 = 312 + 313 by decide, boundBlock_add, block_2501_312]
  exact block_2813_313

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3126_39 : boundBlock 3126 39 ⟨999520076793856, 1335273216, 1508040606345672⟩ = ⟨999525991473764, 1310663202, 1508092187322641⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3165_39 : boundBlock 3165 39 ⟨999525991473764, 1310663202, 1508092187322641⟩ = ⟨999531762140869, 1286799976, 1508142823549460⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3126_78 : boundBlock 3126 78 ⟨999520076793856, 1335273216, 1508040606345672⟩ = ⟨999531762140869, 1286799976, 1508142823549460⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_3126_39]
  exact block_3165_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3204_39 : boundBlock 3204 39 ⟨999531762140869, 1286799976, 1508142823549460⟩ = ⟨999537393991622, 1263652193, 1508192543518339⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3243_39 : boundBlock 3243 39 ⟨999537393991622, 1263652193, 1508192543518339⟩ = ⟨999542891975442, 1241190176, 1508241374532803⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3204_78 : boundBlock 3204 78 ⟨999531762140869, 1286799976, 1508142823549460⟩ = ⟨999542891975442, 1241190176, 1508241374532803⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_3204_39]
  exact block_3243_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3126_156 : boundBlock 3126 156 ⟨999520076793856, 1335273216, 1508040606345672⟩ = ⟨999542891975442, 1241190176, 1508241374532803⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_3126_78]
  exact block_3204_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3282_39 : boundBlock 3282 39 ⟨999542891975442, 1241190176, 1508241374532803⟩ = ⟨999548260809218, 1219385817, 1508289342770641⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3321_39 : boundBlock 3321 39 ⟨999548260809218, 1219385817, 1508289342770641⟩ = ⟨999553504990807, 1198212474, 1508336473343029⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3282_78 : boundBlock 3282 78 ⟨999542891975442, 1241190176, 1508241374532803⟩ = ⟨999553504990807, 1198212474, 1508336473343029⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_3282_39]
  exact block_3321_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3360_39 : boundBlock 3360 39 ⟨999553504990807, 1198212474, 1508336473343029⟩ = ⟨999558628811604, 1177644871, 1508382790349804⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3399_39 : boundBlock 3399 39 ⟨999558628811604, 1177644871, 1508382790349804⟩ = ⟨999563636368253, 1157659022, 1508428316931025⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3360_78 : boundBlock 3360 78 ⟨999553504990807, 1198212474, 1508336473343029⟩ = ⟨999563636368253, 1157659022, 1508428316931025⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_3360_39]
  exact block_3399_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3282_156 : boundBlock 3282 156 ⟨999542891975442, 1241190176, 1508241374532803⟩ = ⟨999563636368253, 1157659022, 1508428316931025⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_3282_78]
  exact block_3360_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3126_312 : boundBlock 3126 312 ⟨999520076793856, 1335273216, 1508040606345672⟩ = ⟨999563636368253, 1157659022, 1508428316931025⟩ := by
  rw [show 312 = 156 + 156 by decide, boundBlock_add, block_3126_156]
  exact block_3282_156

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3438_39 : boundBlock 3438 39 ⟨999563636368253, 1157659022, 1508428316931025⟩ = ⟨999568531573570, 1138232143, 1508473075315626⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3477_39 : boundBlock 3477 39 ⟨999568531573570, 1138232143, 1508473075315626⟩ = ⟨999573318166740, 1119342591, 1508517086867019⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3438_78 : boundBlock 3438 78 ⟨999563636368253, 1157659022, 1508428316931025⟩ = ⟨999573318166740, 1119342591, 1508517086867019⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_3438_39]
  exact block_3477_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3516_39 : boundBlock 3516 39 ⟨999573318166740, 1119342591, 1508517086867019⟩ = ⟨999577999722842, 1100969800, 1508560372126317⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3555_39 : boundBlock 3555 39 ⟨999577999722842, 1100969800, 1508560372126317⟩ = ⟨999582579661757, 1083094181, 1508602950852180⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3516_78 : boundBlock 3516 78 ⟨999573318166740, 1119342591, 1508517086867019⟩ = ⟨999582579661757, 1083094181, 1508602950852180⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_3516_39]
  exact block_3555_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3438_156 : boundBlock 3438 156 ⟨999563636368253, 1157659022, 1508428316931025⟩ = ⟨999582579661757, 1083094181, 1508602950852180⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_3438_78]
  exact block_3516_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3594_39 : boundBlock 3594 39 ⟨999582579661757, 1083094181, 1508602950852180⟩ = ⟨999587061256493, 1065697101, 1508644842058734⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3633_39 : boundBlock 3633 39 ⟨999587061256493, 1065697101, 1508644842058734⟩ = ⟨999591447640995, 1048760812, 1508686064051222⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3594_78 : boundBlock 3594 78 ⟨999582579661757, 1083094181, 1508602950852180⟩ = ⟨999591447640995, 1048760812, 1508686064051222⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_3594_39]
  exact block_3633_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3672_39 : boundBlock 3672 39 ⟨999591447640995, 1048760812, 1508686064051222⟩ = ⟨999595741817443, 1032268412, 1508726634459792⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3711_40 : boundBlock 3711 40 ⟨999595741817443, 1032268412, 1508726634459792⟩ = ⟨999600053329778, 1015797354, 1508767586068677⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3672_79 : boundBlock 3672 79 ⟨999591447640995, 1048760812, 1508686064051222⟩ = ⟨999600053329778, 1015797354, 1508767586068677⟩ := by
  rw [show 79 = 39 + 40 by decide, boundBlock_add, block_3672_39]
  exact block_3711_40

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3594_157 : boundBlock 3594 157 ⟨999582579661757, 1083094181, 1508602950852180⟩ = ⟨999600053329778, 1015797354, 1508767586068677⟩ := by
  rw [show 157 = 78 + 79 by decide, boundBlock_add, block_3594_78]
  exact block_3672_79

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3438_313 : boundBlock 3438 313 ⟨999563636368253, 1157659022, 1508428316931025⟩ = ⟨999600053329778, 1015797354, 1508767586068677⟩ := by
  rw [show 313 = 156 + 157 by decide, boundBlock_add, block_3438_156]
  exact block_3594_157

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3126_625 : boundBlock 3126 625 ⟨999520076793856, 1335273216, 1508040606345672⟩ = ⟨999600053329778, 1015797354, 1508767586068677⟩ := by
  rw [show 625 = 312 + 313 by decide, boundBlock_add, block_3126_312]
  exact block_3438_313

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2501_1250 : boundBlock 2501 1250 ⟨999400119987998, 1866044691, 1507055838652984⟩ = ⟨999600053329778, 1015797354, 1508767586068677⟩ := by
  rw [show 1250 = 625 + 625 by decide, boundBlock_add, block_2501_625]
  exact block_3126_625

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3751_39 : boundBlock 3751 39 ⟨999600053329778, 1015797354, 1508767586068677⟩ = ⟨999604169418936, 1000155496, 1508806888014397⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3790_39 : boundBlock 3790 39 ⟨999604169418936, 1000155496, 1508806888014397⟩ = ⟨999608201648895, 984910998, 1508845587921356⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3751_78 : boundBlock 3751 78 ⟨999600053329778, 1015797354, 1508767586068677⟩ = ⟨999608201648895, 984910998, 1508845587921356⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_3751_39]
  exact block_3790_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3829_39 : boundBlock 3829 39 ⟨999608201648895, 984910998, 1508845587921356⟩ = ⟨999612152556571, 970049867, 1508883701004611⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3868_39 : boundBlock 3868 39 ⟨999612152556571, 970049867, 1508883701004611⟩ = ⟨999616024577573, 955558737, 1508921241946183⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3829_78 : boundBlock 3829 78 ⟨999608201648895, 984910998, 1508845587921356⟩ = ⟨999616024577573, 955558737, 1508921241946183⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_3829_39]
  exact block_3868_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3751_156 : boundBlock 3751 156 ⟨999600053329778, 1015797354, 1508767586068677⟩ = ⟨999616024577573, 955558737, 1508921241946183⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_3751_78]
  exact block_3829_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3907_39 : boundBlock 3907 39 ⟨999616024577573, 955558737, 1508921241946183⟩ = ⟨999619820051210, 941424845, 1508958224918972⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3946_39 : boundBlock 3946 39 ⟨999619820051210, 941424845, 1508958224918972⟩ = ⟨999623541225201, 927635981, 1508994663609325⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3907_78 : boundBlock 3907 78 ⟨999616024577573, 955558737, 1508921241946183⟩ = ⟨999623541225201, 927635981, 1508994663609325⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_3907_39]
  exact block_3946_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3985_39 : boundBlock 3985 39 ⟨999623541225201, 927635981, 1508994663609325⟩ = ⟨999627190260118, 914180464, 1509030571237996⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4024_39 : boundBlock 4024 39 ⟨999627190260118, 914180464, 1509030571237996⟩ = ⟨999630769233566, 901047122, 1509065960580557⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3985_78 : boundBlock 3985 78 ⟨999623541225201, 927635981, 1508994663609325⟩ = ⟨999630769233566, 901047122, 1509065960580557⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_3985_39]
  exact block_4024_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3907_156 : boundBlock 3907 156 ⟨999616024577573, 955558737, 1508921241946183⟩ = ⟨999630769233566, 901047122, 1509065960580557⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_3907_78]
  exact block_3985_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3751_312 : boundBlock 3751 312 ⟨999600053329778, 1015797354, 1508767586068677⟩ = ⟨999630769233566, 901047122, 1509065960580557⟩ := by
  rw [show 312 = 156 + 156 by decide, boundBlock_add, block_3751_156]
  exact block_3907_156

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4063_39 : boundBlock 4063 39 ⟨999630769233566, 901047122, 1509065960580557⟩ = ⟨999634280144130, 888225255, 1509100843986245⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4102_39 : boundBlock 4102 39 ⟨999634280144130, 888225255, 1509100843986245⟩ = ⟨999637724915092, 875704626, 1509135233396428⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4063_78 : boundBlock 4063 78 ⟨999630769233566, 901047122, 1509065960580557⟩ = ⟨999637724915092, 875704626, 1509135233396428⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_4063_39]
  exact block_4102_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4141_39 : boundBlock 4141 39 ⟨999637724915092, 875704626, 1509135233396428⟩ = ⟨999641105397951, 863475411, 1509169140361612⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4180_39 : boundBlock 4180 39 ⟨999641105397951, 863475411, 1509169140361612⟩ = ⟨999644423375735, 851528206, 1509202576057497⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4141_78 : boundBlock 4141 78 ⟨999637724915092, 875704626, 1509135233396428⟩ = ⟨999644423375735, 851528206, 1509202576057497⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_4141_39]
  exact block_4180_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4063_156 : boundBlock 4063 156 ⟨999630769233566, 901047122, 1509065960580557⟩ = ⟨999644423375735, 851528206, 1509202576057497⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_4063_78]
  exact block_4141_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4219_39 : boundBlock 4219 39 ⟨999644423375735, 851528206, 1509202576057497⟩ = ⟨999647680566141, 839853988, 1509235551300830⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4258_39 : boundBlock 4258 39 ⟨999647680566141, 839853988, 1509235551300830⟩ = ⟨999650878624499, 828444105, 1509268076563924⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4219_78 : boundBlock 4219 78 ⟨999644423375735, 851528206, 1509202576057497⟩ = ⟨999650878624499, 828444105, 1509268076563924⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_4219_39]
  exact block_4258_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4297_39 : boundBlock 4297 39 ⟨999650878624499, 828444105, 1509268076563924⟩ = ⟨999654019146575, 817290255, 1509300161988567⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4336_40 : boundBlock 4336 40 ⟨999654019146575, 817290255, 1509300161988567⟩ = ⟨999657182038578, 806108018, 1509332623507621⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4297_79 : boundBlock 4297 79 ⟨999650878624499, 828444105, 1509268076563924⟩ = ⟨999657182038578, 806108018, 1509332623507621⟩ := by
  rw [show 79 = 39 + 40 by decide, boundBlock_add, block_4297_39]
  exact block_4336_40

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4219_157 : boundBlock 4219 157 ⟨999644423375735, 851528206, 1509202576057497⟩ = ⟨999657182038578, 806108018, 1509332623507621⟩ := by
  rw [show 157 = 78 + 79 by decide, boundBlock_add, block_4219_78]
  exact block_4297_79

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4063_313 : boundBlock 4063 313 ⟨999630769233566, 901047122, 1509065960580557⟩ = ⟨999657182038578, 806108018, 1509332623507621⟩ := by
  rw [show 313 = 156 + 157 by decide, boundBlock_add, block_4063_156]
  exact block_4219_157

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3751_625 : boundBlock 3751 625 ⟨999600053329778, 1015797354, 1508767586068677⟩ = ⟨999657182038578, 806108018, 1509332623507621⟩ := by
  rw [show 625 = 312 + 313 by decide, boundBlock_add, block_3751_312]
  exact block_4063_313

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4376_39 : boundBlock 4376 39 ⟨999657182038578, 806108018, 1509332623507621⟩ = ⟨999660210671565, 795448695, 1509363847765782⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4415_39 : boundBlock 4415 39 ⟨999660210671565, 795448695, 1509363847765782⟩ = ⟨999663186260123, 785022238, 1509394660991084⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4376_78 : boundBlock 4376 78 ⟨999657182038578, 806108018, 1509332623507621⟩ = ⟨999663186260123, 785022238, 1509394660991084⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_4376_39]
  exact block_4415_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4454_39 : boundBlock 4454 39 ⟨999663186260123, 785022238, 1509394660991084⟩ = ⟨999666110185708, 774821582, 1509425072123061⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4493_39 : boundBlock 4493 39 ⟨999666110185708, 774821582, 1509425072123061⟩ = ⟨999668983782221, 764839943, 1509455089831416⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4454_78 : boundBlock 4454 78 ⟨999663186260123, 785022238, 1509394660991084⟩ = ⟨999668983782221, 764839943, 1509455089831416⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_4454_39]
  exact block_4493_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4376_156 : boundBlock 4376 156 ⟨999657182038578, 806108018, 1509332623507621⟩ = ⟨999668983782221, 764839943, 1509455089831416⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_4376_78]
  exact block_4454_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4532_39 : boundBlock 4532 39 ⟨999668983782221, 764839943, 1509455089831416⟩ = ⟨999671808338033, 755070792, 1509484722526390⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4571_39 : boundBlock 4571 39 ⟨999671808338033, 755070792, 1509484722526390⟩ = ⟨999674585097912, 745507853, 1509513978368727⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4532_78 : boundBlock 4532 78 ⟨999668983782221, 764839943, 1509455089831416⟩ = ⟨999674585097912, 745507853, 1509513978368727⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_4532_39]
  exact block_4571_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4610_39 : boundBlock 4610 39 ⟨999674585097912, 745507853, 1509513978368727⟩ = ⟨999677315264855, 736145079, 1509542865279007⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4649_39 : boundBlock 4649 39 ⟨999677315264855, 736145079, 1509542865279007⟩ = ⟨999680000001821, 726976653, 1509571390946545⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4610_78 : boundBlock 4610 78 ⟨999674585097912, 745507853, 1509513978368727⟩ = ⟨999680000001821, 726976653, 1509571390946545⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_4610_39]
  exact block_4649_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4532_156 : boundBlock 4532 156 ⟨999668983782221, 764839943, 1509455089831416⟩ = ⟨999680000001821, 726976653, 1509571390946545⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_4532_78]
  exact block_4610_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4376_312 : boundBlock 4376 312 ⟨999657182038578, 806108018, 1509332623507621⟩ = ⟨999680000001821, 726976653, 1509571390946545⟩ := by
  rw [show 312 = 156 + 156 by decide, boundBlock_add, block_4376_156]
  exact block_4532_156

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4688_39 : boundBlock 4688 39 ⟨999680000001821, 726976653, 1509571390946545⟩ = ⟨999682640433385, 717996978, 1509599562838350⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4727_39 : boundBlock 4727 39 ⟨999682640433385, 717996978, 1509599562838350⟩ = ⟨999685237647311, 709200658, 1509627388207147⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4688_78 : boundBlock 4688 78 ⟨999680000001821, 726976653, 1509571390946545⟩ = ⟨999685237647311, 709200658, 1509627388207147⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_4688_39]
  exact block_4727_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4766_39 : boundBlock 4766 39 ⟨999685237647311, 709200658, 1509627388207147⟩ = ⟨999687792696040, 700582491, 1509654874099125⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4805_39 : boundBlock 4805 39 ⟨999687792696040, 700582491, 1509654874099125⟩ = ⟨999690306598120, 692137467, 1509682027361426⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4766_78 : boundBlock 4766 78 ⟨999685237647311, 709200658, 1509627388207147⟩ = ⟨999690306598120, 692137467, 1509682027361426⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_4766_39]
  exact block_4805_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4688_156 : boundBlock 4688 156 ⟨999680000001821, 726976653, 1509571390946545⟩ = ⟨999690306598120, 692137467, 1509682027361426⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_4688_78]
  exact block_4766_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4844_39 : boundBlock 4844 39 ⟨999690306598120, 692137467, 1509682027361426⟩ = ⟨999692780339553, 683860754, 1509708854649418⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4883_39 : boundBlock 4883 39 ⟨999692780339553, 683860754, 1509708854649418⟩ = ⟨999695214875088, 675747696, 1509735362433538⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4844_78 : boundBlock 4844 78 ⟨999690306598120, 692137467, 1509682027361426⟩ = ⟨999695214875088, 675747696, 1509735362433538⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_4844_39]
  exact block_4883_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4922_39 : boundBlock 4922 39 ⟨999695214875088, 675747696, 1509735362433538⟩ = ⟨999697611129447, 667793798, 1509761557005949⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4961_40 : boundBlock 4961 40 ⟨999697611129447, 667793798, 1509761557005949⟩ = ⟨999700029998500, 659796741, 1509788104283276⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4922_79 : boundBlock 4922 79 ⟨999695214875088, 675747696, 1509735362433538⟩ = ⟨999700029998500, 659796741, 1509788104283276⟩ := by
  rw [show 79 = 39 + 40 by decide, boundBlock_add, block_4922_39]
  exact block_4961_40

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4844_157 : boundBlock 4844 157 ⟨999690306598120, 692137467, 1509682027361426⟩ = ⟨999700029998500, 659796741, 1509788104283276⟩ := by
  rw [show 157 = 78 + 79 by decide, boundBlock_add, block_4844_78]
  exact block_4922_79

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4688_313 : boundBlock 4688 313 ⟨999680000001821, 726976653, 1509571390946545⟩ = ⟨999700029998500, 659796741, 1509788104283276⟩ := by
  rw [show 313 = 156 + 157 by decide, boundBlock_add, block_4688_156]
  exact block_4844_157

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_4376_625 : boundBlock 4376 625 ⟨999657182038578, 806108018, 1509332623507621⟩ = ⟨999700029998500, 659796741, 1509788104283276⟩ := by
  rw [show 625 = 312 + 313 by decide, boundBlock_add, block_4376_312]
  exact block_4688_313

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_3751_1250 : boundBlock 3751 1250 ⟨999600053329778, 1015797354, 1508767586068677⟩ = ⟨999700029998500, 659796741, 1509788104283276⟩ := by
  rw [show 1250 = 625 + 625 by decide, boundBlock_add, block_3751_625]
  exact block_4376_625

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2501_2500 : boundBlock 2501 2500 ⟨999400119987998, 1866044691, 1507055838652984⟩ = ⟨999700029998500, 659796741, 1509788104283276⟩ := by
  rw [show 2500 = 1250 + 1250 by decide, boundBlock_add, block_2501_1250]
  exact block_3751_1250

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2_4999 : boundBlock 2 4999 ⟨166666666666667, 166666666666667, 1166666666666667⟩ = ⟨999700029998500, 659796741, 1509788104283276⟩ := by
  rw [show 4999 = 2499 + 2500 by decide, boundBlock_add, block_2_2499]
  exact block_2501_2500

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5001_39 : boundBlock 5001 39 ⟨999700029998500, 659796741, 1509788104283276⟩ = ⟨999702351425218, 652152108, 1509813682981259⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5040_39 : boundBlock 5040 39 ⟨999702351425218, 652152108, 1509813682981259⟩ = ⟨999704637197455, 644653961, 1509838966481134⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5001_78 : boundBlock 5001 78 ⟨999700029998500, 659796741, 1509788104283276⟩ = ⟨999704637197455, 644653961, 1509838966481134⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_5001_39]
  exact block_5040_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5079_39 : boundBlock 5079 39 ⟨999704637197455, 644653961, 1509838966481134⟩ = ⟨999706888130369, 637298409, 1509863960417650⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5118_39 : boundBlock 5118 39 ⟨999706888130369, 637298409, 1509863960417650⟩ = ⟨999709105014458, 630081677, 1509888670276059⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5079_78 : boundBlock 5079 78 ⟨999704637197455, 644653961, 1509838966481134⟩ = ⟨999709105014458, 630081677, 1509888670276059⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_5079_39]
  exact block_5118_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5001_156 : boundBlock 5001 156 ⟨999700029998500, 659796741, 1509788104283276⟩ = ⟨999709105014458, 630081677, 1509888670276059⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_5001_78]
  exact block_5079_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5157_39 : boundBlock 5157 39 ⟨999709105014458, 630081677, 1509888670276059⟩ = ⟨999711288616485, 623000128, 1509913101397177⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5196_39 : boundBlock 5196 39 ⟨999711288616485, 623000128, 1509913101397177⟩ = ⟨999713439680360, 616050242, 1509937258982408⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5157_78 : boundBlock 5157 78 ⟨999709105014458, 630081677, 1509888670276059⟩ = ⟨999713439680360, 616050242, 1509937258982408⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_5157_39]
  exact block_5196_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5235_39 : boundBlock 5235 39 ⟨999713439680360, 616050242, 1509937258982408⟩ = ⟨999715558927988, 609228618, 1509961148098173⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5274_39 : boundBlock 5274 39 ⟨999715558927988, 609228618, 1509961148098173⟩ = ⟨999717647060075, 602531969, 1509984773680655⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5235_78 : boundBlock 5235 78 ⟨999713439680360, 616050242, 1509937258982408⟩ = ⟨999717647060075, 602531969, 1509984773680655⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_5235_39]
  exact block_5274_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5157_156 : boundBlock 5157 156 ⟨999709105014458, 630081677, 1509888670276059⟩ = ⟨999717647060075, 602531969, 1509984773680655⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_5157_78]
  exact block_5235_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5001_312 : boundBlock 5001 312 ⟨999700029998500, 659796741, 1509788104283276⟩ = ⟨999717647060075, 602531969, 1509984773680655⟩ := by
  rw [show 312 = 156 + 156 by decide, boundBlock_add, block_5001_156]
  exact block_5157_156

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5313_39 : boundBlock 5313 39 ⟨999717647060075, 602531969, 1509984773680655⟩ = ⟨999719704756900, 595957110, 1510008140539786⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5352_39 : boundBlock 5352 39 ⟨999719704756900, 595957110, 1510008140539786⟩ = ⟨999721732679057, 589500964, 1510031253363504⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5313_78 : boundBlock 5313 78 ⟨999717647060075, 602531969, 1509984773680655⟩ = ⟨999721732679057, 589500964, 1510031253363504⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_5313_39]
  exact block_5352_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5391_39 : boundBlock 5391 39 ⟨999721732679057, 589500964, 1510031253363504⟩ = ⟨999723731468158, 583160549, 1510054116721659⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5430_39 : boundBlock 5430 39 ⟨999723731468158, 583160549, 1510054116721659⟩ = ⟨999725701747513, 576932982, 1510076735069786⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5391_78 : boundBlock 5391 78 ⟨999721732679057, 589500964, 1510031253363504⟩ = ⟨999725701747513, 576932982, 1510076735069786⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_5391_39]
  exact block_5430_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5313_156 : boundBlock 5313 156 ⟨999717647060075, 602531969, 1509984773680655⟩ = ⟨999725701747513, 576932982, 1510076735069786⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_5313_78]
  exact block_5391_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5469_39 : boundBlock 5469 39 ⟨999725701747513, 576932982, 1510076735069786⟩ = ⟨999727644122775, 570815476, 1510099112752971⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5508_39 : boundBlock 5508 39 ⟨999727644122775, 570815476, 1510099112752971⟩ = ⟨999729559182565, 564805322, 1510121254009080⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5469_78 : boundBlock 5469 78 ⟨999725701747513, 576932982, 1510076735069786⟩ = ⟨999729559182565, 564805322, 1510121254009080⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_5469_39]
  exact block_5508_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5547_39 : boundBlock 5547 39 ⟨999729559182565, 564805322, 1510121254009080⟩ = ⟨999731447499062, 558899900, 1510143162972200⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5586_40 : boundBlock 5586 40 ⟨999731447499062, 558899900, 1510143162972200⟩ = ⟨999733357035984, 552949199, 1510165396625193⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5547_79 : boundBlock 5547 79 ⟨999729559182565, 564805322, 1510121254009080⟩ = ⟨999733357035984, 552949199, 1510165396625193⟩ := by
  rw [show 79 = 39 + 40 by decide, boundBlock_add, block_5547_39]
  exact block_5586_40

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5469_157 : boundBlock 5469 157 ⟨999725701747513, 576932982, 1510076735069786⟩ = ⟨999733357035984, 552949199, 1510165396625193⟩ := by
  rw [show 157 = 78 + 79 by decide, boundBlock_add, block_5469_78]
  exact block_5547_79

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5313_313 : boundBlock 5313 313 ⟨999717647060075, 602531969, 1509984773680655⟩ = ⟨999733357035984, 552949199, 1510165396625193⟩ := by
  rw [show 313 = 156 + 157 by decide, boundBlock_add, block_5313_156]
  exact block_5469_157

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5001_625 : boundBlock 5001 625 ⟨999700029998500, 659796741, 1509788104283276⟩ = ⟨999733357035984, 552949199, 1510165396625193⟩ := by
  rw [show 625 = 312 + 313 by decide, boundBlock_add, block_5001_312]
  exact block_5313_313

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5626_39 : boundBlock 5626 39 ⟨999733357035984, 552949199, 1510165396625193⟩ = ⟨999735192868893, 547248238, 1510186847304916⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5665_39 : boundBlock 5665 39 ⟨999735192868893, 547248238, 1510186847304916⟩ = ⟨999737003595295, 541644569, 1510208077600618⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5626_78 : boundBlock 5626 78 ⟨999733357035984, 552949199, 1510165396625193⟩ = ⟨999737003595295, 541644569, 1510208077600618⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_5626_39]
  exact block_5665_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5704_39 : boundBlock 5704 39 ⟨999737003595295, 541644569, 1510208077600618⟩ = ⟨999738789726720, 536135887, 1510229091260323⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5743_39 : boundBlock 5743 39 ⟨999738789726720, 536135887, 1510229091260323⟩ = ⟨999740551760895, 530719951, 1510249891943533⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5704_78 : boundBlock 5704 78 ⟨999737003595295, 541644569, 1510208077600618⟩ = ⟨999740551760895, 530719951, 1510249891943533⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_5704_39]
  exact block_5743_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5626_156 : boundBlock 5626 156 ⟨999733357035984, 552949199, 1510165396625193⟩ = ⟨999740551760895, 530719951, 1510249891943533⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_5626_78]
  exact block_5704_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5782_39 : boundBlock 5782 39 ⟨999740551760895, 530719951, 1510249891943533⟩ = ⟨999742290182207, 525394591, 1510270483223684⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5821_39 : boundBlock 5821 39 ⟨999742290182207, 525394591, 1510270483223684⟩ = ⟨999744005462149, 520157698, 1510290868590935⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5782_78 : boundBlock 5782 78 ⟨999740551760895, 530719951, 1510249891943533⟩ = ⟨999744005462149, 520157698, 1510290868590935⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_5782_39]
  exact block_5821_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5860_39 : boundBlock 5860 39 ⟨999744005462149, 520157698, 1510290868590935⟩ = ⟨999745698059743, 515007228, 1510311051454318⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5899_39 : boundBlock 5899 39 ⟨999745698059743, 515007228, 1510311051454318⟩ = ⟨999747368421949, 509941200, 1510331035144552⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5860_78 : boundBlock 5860 78 ⟨999744005462149, 520157698, 1510290868590935⟩ = ⟨999747368421949, 509941200, 1510331035144552⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_5860_39]
  exact block_5899_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5782_156 : boundBlock 5782 156 ⟨999740551760895, 530719951, 1510249891943533⟩ = ⟨999747368421949, 509941200, 1510331035144552⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_5782_78]
  exact block_5860_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5626_312 : boundBlock 5626 312 ⟨999733357035984, 552949199, 1510165396625193⟩ = ⟨999747368421949, 509941200, 1510331035144552⟩ := by
  rw [show 312 = 156 + 156 by decide, boundBlock_add, block_5626_156]
  exact block_5782_156

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5938_39 : boundBlock 5938 39 ⟨999747368421949, 509941200, 1510331035144552⟩ = ⟨999749016984063, 504957688, 1510350822916186⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5977_39 : boundBlock 5977 39 ⟨999749016984063, 504957688, 1510350822916186⟩ = ⟨999750644170091, 500054819, 1510370417949715⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5938_78 : boundBlock 5938 78 ⟨999747368421949, 509941200, 1510331035144552⟩ = ⟨999750644170091, 500054819, 1510370417949715⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_5938_39]
  exact block_5977_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6016_39 : boundBlock 6016 39 ⟨999750644170091, 500054819, 1510370417949715⟩ = ⟨999752250393116, 495230782, 1510389823353786⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6055_39 : boundBlock 6055 39 ⟨999752250393116, 495230782, 1510389823353786⟩ = ⟨999753836055642, 490483815, 1510409042167437⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6016_78 : boundBlock 6016 78 ⟨999750644170091, 500054819, 1510370417949715⟩ = ⟨999753836055642, 490483815, 1510409042167437⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_6016_39]
  exact block_6055_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5938_156 : boundBlock 5938 156 ⟨999747368421949, 509941200, 1510331035144552⟩ = ⟨999753836055642, 490483815, 1510409042167437⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_5938_78]
  exact block_6016_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6094_39 : boundBlock 6094 39 ⟨999753836055642, 490483815, 1510409042167437⟩ = ⟨999755401549937, 485812201, 1510428077361914⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6133_39 : boundBlock 6133 39 ⟨999755401549937, 485812201, 1510428077361914⟩ = ⟨999756947258353, 481214274, 1510446931842511⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6094_78 : boundBlock 6094 78 ⟨999753836055642, 490483815, 1510409042167437⟩ = ⟨999756947258353, 481214274, 1510446931842511⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_6094_39]
  exact block_6133_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6172_39 : boundBlock 6172 39 ⟨999756947258353, 481214274, 1510446931842511⟩ = ⟨999758473553637, 476688422, 1510465608450656⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6211_40 : boundBlock 6211 40 ⟨999758473553637, 476688422, 1510465608450656⟩ = ⟨999760019199233, 472119744, 1510484582085321⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6172_79 : boundBlock 6172 79 ⟨999756947258353, 481214274, 1510446931842511⟩ = ⟨999760019199233, 472119744, 1510484582085321⟩ := by
  rw [show 79 = 39 + 40 by decide, boundBlock_add, block_6172_39]
  exact block_6211_40

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6094_157 : boundBlock 6094 157 ⟨999753836055642, 490483815, 1510409042167437⟩ = ⟨999760019199233, 472119744, 1510484582085321⟩ := by
  rw [show 157 = 78 + 79 by decide, boundBlock_add, block_6094_78]
  exact block_6172_79

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5938_313 : boundBlock 5938 313 ⟨999747368421949, 509941200, 1510331035144552⟩ = ⟨999760019199233, 472119744, 1510484582085321⟩ := by
  rw [show 313 = 156 + 157 by decide, boundBlock_add, block_5938_156]
  exact block_6094_157

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5626_625 : boundBlock 5626 625 ⟨999733357035984, 552949199, 1510165396625193⟩ = ⟨999760019199233, 472119744, 1510484582085321⟩ := by
  rw [show 625 = 312 + 313 by decide, boundBlock_add, block_5626_312]
  exact block_5938_313

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5001_1250 : boundBlock 5001 1250 ⟨999700029998500, 659796741, 1509788104283276⟩ = ⟨999760019199233, 472119744, 1510484582085321⟩ := by
  rw [show 1250 = 625 + 625 by decide, boundBlock_add, block_5001_625]
  exact block_5626_625

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6251_39 : boundBlock 6251 39 ⟨999760019199233, 472119744, 1510484582085321⟩ = ⟨999761507274782, 467735117, 1510502906841372⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6290_39 : boundBlock 6290 39 ⟨999761507274782, 467735117, 1510502906841372⟩ = ⟨999762977009510, 463417939, 1510521061950697⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6251_78 : boundBlock 6251 78 ⟨999760019199233, 472119744, 1510484582085321⟩ = ⟨999762977009510, 463417939, 1510521061950697⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_6251_39]
  exact block_6290_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6329_39 : boundBlock 6329 39 ⟨999762977009510, 463417939, 1510521061950697⟩ = ⟨999764428740421, 459166768, 1510539050014798⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6368_39 : boundBlock 6368 39 ⟨999764428740421, 459166768, 1510539050014798⟩ = ⟨999765862796312, 454980199, 1510556873579772⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6329_78 : boundBlock 6329 78 ⟨999762977009510, 463417939, 1510521061950697⟩ = ⟨999765862796312, 454980199, 1510556873579772⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_6329_39]
  exact block_6368_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6251_156 : boundBlock 6251 156 ⟨999760019199233, 472119744, 1510484582085321⟩ = ⟨999765862796312, 454980199, 1510556873579772⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_6251_78]
  exact block_6329_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6407_39 : boundBlock 6407 39 ⟨999765862796312, 454980199, 1510556873579772⟩ = ⟨999767279498024, 450856862, 1510574535137586⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6446_39 : boundBlock 6446 39 ⟨999767279498024, 450856862, 1510574535137586⟩ = ⟨999768679158680, 446795436, 1510592037127709⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6407_78 : boundBlock 6407 78 ⟨999765862796312, 454980199, 1510556873579772⟩ = ⟨999768679158680, 446795436, 1510592037127709⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_6407_39]
  exact block_6446_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6485_39 : boundBlock 6485 39 ⟨999768679158680, 446795436, 1510592037127709⟩ = ⟨999770062083913, 442794624, 1510609381938654⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6524_39 : boundBlock 6524 39 ⟨999770062083913, 442794624, 1510609381938654⟩ = ⟨999771428572093, 438853168, 1510626571909113⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6485_78 : boundBlock 6485 78 ⟨999768679158680, 446795436, 1510592037127709⟩ = ⟨999771428572093, 438853168, 1510626571909113⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_6485_39]
  exact block_6524_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6407_156 : boundBlock 6407 156 ⟨999765862796312, 454980199, 1510556873579772⟩ = ⟨999771428572093, 438853168, 1510626571909113⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_6407_78]
  exact block_6485_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6251_312 : boundBlock 6251 312 ⟨999760019199233, 472119744, 1510484582085321⟩ = ⟨999771428572093, 438853168, 1510626571909113⟩ := by
  rw [show 312 = 156 + 156 by decide, boundBlock_add, block_6251_156]
  exact block_6407_156

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6563_39 : boundBlock 6563 39 ⟨999771428572093, 438853168, 1510626571909113⟩ = ⟨999772778914535, 434969838, 1510643609329201⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6602_39 : boundBlock 6602 39 ⟨999772778914535, 434969838, 1510643609329201⟩ = ⟨999774113395717, 431143447, 1510660496442044⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6563_78 : boundBlock 6563 78 ⟨999771428572093, 438853168, 1510626571909113⟩ = ⟨999774113395717, 431143447, 1510660496442044⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_6563_39]
  exact block_6602_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6641_39 : boundBlock 6641 39 ⟨999774113395717, 431143447, 1510660496442044⟩ = ⟨999775432293466, 427372830, 1510677235444839⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6680_39 : boundBlock 6680 39 ⟨999775432293466, 427372830, 1510677235444839⟩ = ⟨999776735879163, 423656854, 1510693828490030⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6641_78 : boundBlock 6641 78 ⟨999774113395717, 431143447, 1510660496442044⟩ = ⟨999776735879163, 423656854, 1510693828490030⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_6641_39]
  exact block_6680_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6563_156 : boundBlock 6563 156 ⟨999771428572093, 438853168, 1510626571909113⟩ = ⟨999776735879163, 423656854, 1510693828490030⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_6563_78]
  exact block_6641_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6719_39 : boundBlock 6719 39 ⟨999776735879163, 423656854, 1510693828490030⟩ = ⟨999778024417922, 419994418, 1510710277686480⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6758_39 : boundBlock 6758 39 ⟨999778024417922, 419994418, 1510710277686480⟩ = ⟨999779298168773, 416384445, 1510726585100659⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6719_78 : boundBlock 6719 78 ⟨999776735879163, 423656854, 1510693828490030⟩ = ⟨999779298168773, 416384445, 1510726585100659⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_6719_39]
  exact block_6758_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6797_39 : boundBlock 6797 39 ⟨999779298168773, 416384445, 1510726585100659⟩ = ⟨999780557384832, 412825897, 1510742752757717⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6836_40 : boundBlock 6836 40 ⟨999780557384832, 412825897, 1510742752757717⟩ = ⟨999781834049010, 409228450, 1510759191871135⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6797_79 : boundBlock 6797 79 ⟨999779298168773, 416384445, 1510726585100659⟩ = ⟨999781834049010, 409228450, 1510759191871135⟩ := by
  rw [show 79 = 39 + 40 by decide, boundBlock_add, block_6797_39]
  exact block_6836_40

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6719_157 : boundBlock 6719 157 ⟨999776735879163, 423656854, 1510693828490030⟩ = ⟨999781834049010, 409228450, 1510759191871135⟩ := by
  rw [show 157 = 78 + 79 by decide, boundBlock_add, block_6719_78]
  exact block_6797_79

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6563_313 : boundBlock 6563 313 ⟨999771428572093, 438853168, 1510626571909113⟩ = ⟨999781834049010, 409228450, 1510759191871135⟩ := by
  rw [show 313 = 156 + 157 by decide, boundBlock_add, block_6563_156]
  exact block_6719_157

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6251_625 : boundBlock 6251 625 ⟨999760019199233, 472119744, 1510484582085321⟩ = ⟨999781834049010, 409228450, 1510759191871135⟩ := by
  rw [show 625 = 312 + 313 by decide, boundBlock_add, block_6251_312]
  exact block_6563_313

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6876_39 : boundBlock 6876 39 ⟨999781834049010, 409228450, 1510759191871135⟩ = ⟨999783064575013, 405770962, 1510775082472138⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6915_39 : boundBlock 6915 39 ⟨999783064575013, 405770962, 1510775082472138⟩ = ⟨999784281297747, 402361888, 1510790839202471⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6876_78 : boundBlock 6876 78 ⟨999781834049010, 409228450, 1510759191871135⟩ = ⟨999784281297747, 402361888, 1510790839202471⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_6876_39]
  exact block_6915_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6954_39 : boundBlock 6954 39 ⟨999784281297747, 402361888, 1510790839202471⟩ = ⟨999785484448171, 399000280, 1510806463931288⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6993_39 : boundBlock 6993 39 ⟨999785484448171, 399000280, 1510806463931288⟩ = ⟨999786674252122, 395685227, 1510821958491424⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6954_78 : boundBlock 6954 78 ⟨999784281297747, 402361888, 1510790839202471⟩ = ⟨999786674252122, 395685227, 1510821958491424⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_6954_39]
  exact block_6993_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6876_156 : boundBlock 6876 156 ⟨999781834049010, 409228450, 1510759191871135⟩ = ⟨999786674252122, 395685227, 1510821958491424⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_6876_78]
  exact block_6954_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7032_39 : boundBlock 7032 39 ⟨999786674252122, 395685227, 1510821958491424⟩ = ⟨999787850930451, 392415825, 1510837324680409⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7071_39 : boundBlock 7071 39 ⟨999787850930451, 392415825, 1510837324680409⟩ = ⟨999789014699165, 389191200, 1510852564261028⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7032_78 : boundBlock 7032 78 ⟨999786674252122, 395685227, 1510821958491424⟩ = ⟨999789014699165, 389191200, 1510852564261028⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_7032_39]
  exact block_7071_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7110_39 : boundBlock 7110 39 ⟨999789014699165, 389191200, 1510852564261028⟩ = ⟨999790165769556, 386010497, 1510867678962466⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7149_39 : boundBlock 7149 39 ⟨999790165769556, 386010497, 1510867678962466⟩ = ⟨999791304348332, 382872881, 1510882670480944⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7110_78 : boundBlock 7110 78 ⟨999789014699165, 389191200, 1510852564261028⟩ = ⟨999791304348332, 382872881, 1510882670480944⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_7110_39]
  exact block_7149_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7032_156 : boundBlock 7032 156 ⟨999786674252122, 395685227, 1510821958491424⟩ = ⟨999791304348332, 382872881, 1510882670480944⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_7032_78]
  exact block_7110_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6876_312 : boundBlock 6876 312 ⟨999781834049010, 409228450, 1510759191871135⟩ = ⟨999791304348332, 382872881, 1510882670480944⟩ := by
  rw [show 312 = 156 + 156 by decide, boundBlock_add, block_6876_156]
  exact block_7032_156

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7188_39 : boundBlock 7188 39 ⟨999791304348332, 382872881, 1510882670480944⟩ = ⟨999792430637735, 379777544, 1510897540480549⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7227_39 : boundBlock 7227 39 ⟨999792430637735, 379777544, 1510897540480549⟩ = ⟨999793544835669, 376723693, 1510912290594259⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7188_78 : boundBlock 7188 78 ⟨999791304348332, 382872881, 1510882670480944⟩ = ⟨999793544835669, 376723693, 1510912290594259⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_7188_39]
  exact block_7227_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7266_39 : boundBlock 7266 39 ⟨999793544835669, 376723693, 1510912290594259⟩ = ⟨999794647135809, 373710551, 1510926922424470⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7305_39 : boundBlock 7305 39 ⟨999794647135809, 373710551, 1510926922424470⟩ = ⟨999795737727716, 370737361, 1510941437543592⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7266_78 : boundBlock 7266 78 ⟨999793544835669, 376723693, 1510912290594259⟩ = ⟨999795737727716, 370737361, 1510941437543592⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_7266_39]
  exact block_7305_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7188_156 : boundBlock 7188 156 ⟨999791304348332, 382872881, 1510882670480944⟩ = ⟨999795737727716, 370737361, 1510941437543592⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_7188_78]
  exact block_7266_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7344_39 : boundBlock 7344 39 ⟨999795737727716, 370737361, 1510941437543592⟩ = ⟨999796816796945, 367803389, 1510955837495036⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7383_39 : boundBlock 7383 39 ⟨999796816796945, 367803389, 1510955837495036⟩ = ⟨999797884525151, 364907913, 1510970123793803⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7344_78 : boundBlock 7344 78 ⟨999795737727716, 370737361, 1510941437543592⟩ = ⟨999797884525151, 364907913, 1510970123793803⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_7344_39]
  exact block_7383_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7422_39 : boundBlock 7422 39 ⟨999797884525151, 364907913, 1510970123793803⟩ = ⟨999798941090191, 362050227, 1510984297927082⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7461_40 : boundBlock 7461 40 ⟨999798941090191, 362050227, 1510984297927082⟩ = ⟨999800013332889, 359157802, 1510998720512718⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7422_79 : boundBlock 7422 79 ⟨999797884525151, 364907913, 1510970123793803⟩ = ⟨999800013332889, 359157802, 1510998720512718⟩ := by
  rw [show 79 = 39 + 40 by decide, boundBlock_add, block_7422_39]
  exact block_7461_40

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7344_157 : boundBlock 7344 157 ⟨999795737727716, 370737361, 1510941437543592⟩ = ⟨999800013332889, 359157802, 1510998720512718⟩ := by
  rw [show 157 = 78 + 79 by decide, boundBlock_add, block_7344_78]
  exact block_7422_79

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7188_313 : boundBlock 7188 313 ⟨999791304348332, 382872881, 1510882670480944⟩ = ⟨999800013332889, 359157802, 1510998720512718⟩ := by
  rw [show 313 = 156 + 157 by decide, boundBlock_add, block_7188_156]
  exact block_7344_157

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6876_625 : boundBlock 6876 625 ⟨999781834049010, 409228450, 1510759191871135⟩ = ⟨999800013332889, 359157802, 1510998720512718⟩ := by
  rw [show 625 = 312 + 313 by decide, boundBlock_add, block_6876_312]
  exact block_7188_313

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_6251_1250 : boundBlock 6251 1250 ⟨999760019199233, 472119744, 1510484582085321⟩ = ⟨999800013332889, 359157802, 1510998720512718⟩ := by
  rw [show 1250 = 625 + 625 by decide, boundBlock_add, block_6251_625]
  exact block_6876_625

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5001_2500 : boundBlock 5001 2500 ⟨999700029998500, 659796741, 1509788104283276⟩ = ⟨999800013332889, 359157802, 1510998720512718⟩ := by
  rw [show 2500 = 1250 + 1250 by decide, boundBlock_add, block_5001_1250]
  exact block_6251_1250

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7501_39 : boundBlock 7501 39 ⟨999800013332889, 359157802, 1510998720512718⟩ = ⟨999801047815280, 356374583, 1511012671885401⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7540_39 : boundBlock 7540 39 ⟨999801047815280, 356374583, 1511012671885401⟩ = ⟨999802071650494, 353627125, 1511026515429859⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7501_78 : boundBlock 7501 78 ⟨999800013332889, 359157802, 1510998720512718⟩ = ⟨999802071650494, 353627125, 1511026515429859⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_7501_39]
  exact block_7540_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7579_39 : boundBlock 7579 39 ⟨999802071650494, 353627125, 1511026515429859⟩ = ⟨999803085002066, 350914788, 1511040252527920⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7618_39 : boundBlock 7618 39 ⟨999803085002066, 350914788, 1511040252527920⟩ = ⟨999804088030197, 348236950, 1511053884536874⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7579_78 : boundBlock 7579 78 ⟨999802071650494, 353627125, 1511026515429859⟩ = ⟨999804088030197, 348236950, 1511053884536874⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_7579_39]
  exact block_7618_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7501_156 : boundBlock 7501 156 ⟨999800013332889, 359157802, 1510998720512718⟩ = ⟨999804088030197, 348236950, 1511053884536874⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_7501_78]
  exact block_7579_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7657_39 : boundBlock 7657 39 ⟨999804088030197, 348236950, 1511053884536874⟩ = ⟨999805080891842, 345592995, 1511067412789759⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7696_39 : boundBlock 7696 39 ⟨999805080891842, 345592995, 1511067412789759⟩ = ⟨999806063740790, 342982330, 1511080838596094⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7657_78 : boundBlock 7657 78 ⟨999804088030197, 348236950, 1511053884536874⟩ = ⟨999806063740790, 342982330, 1511080838596094⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_7657_39]
  exact block_7696_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7735_39 : boundBlock 7735 39 ⟨999806063740790, 342982330, 1511080838596094⟩ = ⟨999807036727743, 340404369, 1511094163242445⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7774_39 : boundBlock 7774 39 ⟨999807036727743, 340404369, 1511094163242445⟩ = ⟨999808000000394, 337858542, 1511107387992861⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7735_78 : boundBlock 7735 78 ⟨999806063740790, 342982330, 1511080838596094⟩ = ⟨999808000000394, 337858542, 1511107387992861⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_7735_39]
  exact block_7774_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7657_156 : boundBlock 7657 156 ⟨999804088030197, 348236950, 1511053884536874⟩ = ⟨999808000000394, 337858542, 1511107387992861⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_7657_78]
  exact block_7735_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7501_312 : boundBlock 7501 312 ⟨999800013332889, 359157802, 1510998720512718⟩ = ⟨999808000000394, 337858542, 1511107387992861⟩ := by
  rw [show 312 = 156 + 156 by decide, boundBlock_add, block_7501_156]
  exact block_7657_156

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7813_39 : boundBlock 7813 39 ⟨999808000000394, 337858542, 1511107387992861⟩ = ⟨999808953703502, 335344290, 1511120514089304⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7852_39 : boundBlock 7852 39 ⟨999808953703502, 335344290, 1511120514089304⟩ = ⟨999809897978964, 332861071, 1511133542752317⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7813_78 : boundBlock 7813 78 ⟨999808000000394, 337858542, 1511107387992861⟩ = ⟨999809897978964, 332861071, 1511133542752317⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_7813_39]
  exact block_7852_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7891_39 : boundBlock 7891 39 ⟨999809897978964, 332861071, 1511133542752317⟩ = ⟨999810832965885, 330408348, 1511146475181432⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7930_39 : boundBlock 7930 39 ⟨999810832965885, 330408348, 1511146475181432⟩ = ⟨999811758800647, 327985598, 1511159312555498⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7891_78 : boundBlock 7891 78 ⟨999809897978964, 332861071, 1511133542752317⟩ = ⟨999811758800647, 327985598, 1511159312555498⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_7891_39]
  exact block_7930_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7813_156 : boundBlock 7813 156 ⟨999808000000394, 337858542, 1511107387992861⟩ = ⟨999811758800647, 327985598, 1511159312555498⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_7813_78]
  exact block_7891_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7969_39 : boundBlock 7969 39 ⟨999811758800647, 327985598, 1511159312555498⟩ = ⟨999812675616975, 325592316, 1511172056033300⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8008_39 : boundBlock 8008 39 ⟨999812675616975, 325592316, 1511172056033300⟩ = ⟨999813583546001, 323228001, 1511184706754072⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7969_78 : boundBlock 7969 78 ⟨999811758800647, 327985598, 1511159312555498⟩ = ⟨999813583546001, 323228001, 1511184706754072⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_7969_39]
  exact block_8008_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8047_39 : boundBlock 8047 39 ⟨999813583546001, 323228001, 1511184706754072⟩ = ⟨999814482716328, 320892158, 1511197265837544⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8086_40 : boundBlock 8086 40 ⟨999814482716328, 320892158, 1511197265837544⟩ = ⟨999815395975982, 318525504, 1511210052910186⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8047_79 : boundBlock 8047 79 ⟨999813583546001, 323228001, 1511184706754072⟩ = ⟨999815395975982, 318525504, 1511210052910186⟩ := by
  rw [show 79 = 39 + 40 by decide, boundBlock_add, block_8047_39]
  exact block_8086_40

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7969_157 : boundBlock 7969 157 ⟨999811758800647, 327985598, 1511159312555498⟩ = ⟨999815395975982, 318525504, 1511210052910186⟩ := by
  rw [show 157 = 78 + 79 by decide, boundBlock_add, block_7969_78]
  exact block_8047_79

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7813_313 : boundBlock 7813 313 ⟨999808000000394, 337858542, 1511107387992861⟩ = ⟨999815395975982, 318525504, 1511210052910186⟩ := by
  rw [show 313 = 156 + 157 by decide, boundBlock_add, block_7813_156]
  exact block_7969_157

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7501_625 : boundBlock 7501 625 ⟨999800013332889, 359157802, 1510998720512718⟩ = ⟨999815395975982, 318525504, 1511210052910186⟩ := by
  rw [show 625 = 312 + 313 by decide, boundBlock_add, block_7501_312]
  exact block_7813_313

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8126_39 : boundBlock 8126 39 ⟨999815395975982, 318525504, 1511210052910186⟩ = ⟨999816277788330, 316245894, 1511222429724015⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8165_39 : boundBlock 8165 39 ⟨999816277788330, 316245894, 1511222429724015⟩ = ⟨999817151216285, 313993347, 1511234718175776⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8126_78 : boundBlock 8126 78 ⟨999815395975982, 318525504, 1511210052910186⟩ = ⟨999817151216285, 313993347, 1511234718175776⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_8126_39]
  exact block_8165_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8204_39 : boundBlock 8204 39 ⟨999817151216285, 313993347, 1511234718175776⟩ = ⟨999818016378861, 311767414, 1511246919311931⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8243_39 : boundBlock 8243 39 ⟨999818016378861, 311767414, 1511246919311931⟩ = ⟨999818873392832, 309567660, 1511259034161650⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8204_78 : boundBlock 8204 78 ⟨999817151216285, 313993347, 1511234718175776⟩ = ⟨999818873392832, 309567660, 1511259034161650⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_8204_39]
  exact block_8243_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8126_156 : boundBlock 8126 156 ⟨999815395975982, 318525504, 1511210052910186⟩ = ⟨999818873392832, 309567660, 1511259034161650⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_8126_78]
  exact block_8204_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8282_39 : boundBlock 8282 39 ⟨999818873392832, 309567660, 1511259034161650⟩ = ⟨999819722372780, 307393649, 1511271063737219⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8321_39 : boundBlock 8321 39 ⟨999819722372780, 307393649, 1511271063737219⟩ = ⟨999820563431149, 305244967, 1511283009034294⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8282_78 : boundBlock 8282 78 ⟨999818873392832, 309567660, 1511259034161650⟩ = ⟨999820563431149, 305244967, 1511283009034294⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_8282_39]
  exact block_8321_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8360_39 : boundBlock 8360 39 ⟨999820563431149, 305244967, 1511283009034294⟩ = ⟨999821396678295, 303121200, 1511294871032402⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8399_39 : boundBlock 8399 39 ⟨999821396678295, 303121200, 1511294871032402⟩ = ⟨999822222222535, 301021941, 1511306650695048⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8360_78 : boundBlock 8360 78 ⟨999820563431149, 305244967, 1511283009034294⟩ = ⟨999822222222535, 301021941, 1511306650695048⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_8360_39]
  exact block_8399_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8282_156 : boundBlock 8282 156 ⟨999818873392832, 309567660, 1511259034161650⟩ = ⟨999822222222535, 301021941, 1511306650695048⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_8282_78]
  exact block_8360_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8126_312 : boundBlock 8126 312 ⟨999815395975982, 318525504, 1511210052910186⟩ = ⟨999822222222535, 301021941, 1511306650695048⟩ := by
  rw [show 312 = 156 + 156 by decide, boundBlock_add, block_8126_156]
  exact block_8282_156

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8438_39 : boundBlock 8438 39 ⟨999822222222535, 301021941, 1511306650695048⟩ = ⟨999823040170190, 298946808, 1511318348970389⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8477_39 : boundBlock 8477 39 ⟨999823040170190, 298946808, 1511318348970389⟩ = ⟨999823850625634, 296895406, 1511329966791406⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8438_78 : boundBlock 8438 78 ⟨999822222222535, 301021941, 1511306650695048⟩ = ⟨999823850625634, 296895406, 1511329966791406⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_8438_39]
  exact block_8477_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8516_39 : boundBlock 8516 39 ⟨999823850625634, 296895406, 1511329966791406⟩ = ⟨999824653691340, 294867361, 1511341505076092⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8555_39 : boundBlock 8555 39 ⟨999824653691340, 294867361, 1511341505076092⟩ = ⟨999825449467917, 292862301, 1511352964727923⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8516_78 : boundBlock 8516 78 ⟨999823850625634, 296895406, 1511329966791406⟩ = ⟨999825449467917, 292862301, 1511352964727923⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_8516_39]
  exact block_8555_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8438_156 : boundBlock 8438 156 ⟨999822222222535, 301021941, 1511306650695048⟩ = ⟨999825449467917, 292862301, 1511352964727923⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_8438_78]
  exact block_8516_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8594_39 : boundBlock 8594 39 ⟨999825449467917, 292862301, 1511352964727923⟩ = ⟨999826238054158, 290879863, 1511364346636003⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8633_39 : boundBlock 8633 39 ⟨999826238054158, 290879863, 1511364346636003⟩ = ⟨999827019547079, 288919691, 1511375651675480⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8594_78 : boundBlock 8594 78 ⟨999825449467917, 292862301, 1511352964727923⟩ = ⟨999827019547079, 288919691, 1511375651675480⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_8594_39]
  exact block_8633_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8672_39 : boundBlock 8672 39 ⟨999827019547079, 288919691, 1511375651675480⟩ = ⟨999827794041958, 286981435, 1511386880707703⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8711_40 : boundBlock 8711 40 ⟨999827794041958, 286981435, 1511386880707703⟩ = ⟨999828581224210, 285015888, 1511398319596408⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8672_79 : boundBlock 8672 79 ⟨999827019547079, 288919691, 1511375651675480⟩ = ⟨999828581224210, 285015888, 1511398319596408⟩ := by
  rw [show 79 = 39 + 40 by decide, boundBlock_add, block_8672_39]
  exact block_8711_40

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8594_157 : boundBlock 8594 157 ⟨999825449467917, 292862301, 1511352964727923⟩ = ⟨999828581224210, 285015888, 1511398319596408⟩ := by
  rw [show 157 = 78 + 79 by decide, boundBlock_add, block_8594_78]
  exact block_8672_79

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8438_313 : boundBlock 8438 313 ⟨999822222222535, 301021941, 1511306650695048⟩ = ⟨999828581224210, 285015888, 1511398319596408⟩ := by
  rw [show 313 = 156 + 157 by decide, boundBlock_add, block_8438_156]
  exact block_8594_157

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8126_625 : boundBlock 8126 625 ⟨999815395975982, 318525504, 1511210052910186⟩ = ⟨999828581224210, 285015888, 1511398319596408⟩ := by
  rw [show 625 = 312 + 313 by decide, boundBlock_add, block_8126_312]
  exact block_8438_313

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7501_1250 : boundBlock 7501 1250 ⟨999800013332889, 359157802, 1510998720512718⟩ = ⟨999828581224210, 285015888, 1511398319596408⟩ := by
  rw [show 1250 = 625 + 625 by decide, boundBlock_add, block_7501_625]
  exact block_8126_625

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8751_39 : boundBlock 8751 39 ⟨999828581224210, 285015888, 1511398319596408⟩ = ⟨999829341828595, 283120989, 1511409397249640⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8790_39 : boundBlock 8790 39 ⟨999829341828595, 283120989, 1511409397249640⟩ = ⟨999830095713022, 281246995, 1511420401420970⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8751_78 : boundBlock 8751 78 ⟨999828581224210, 285015888, 1511398319596408⟩ = ⟨999830095713022, 281246995, 1511420401420970⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_8751_39]
  exact block_8790_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8829_39 : boundBlock 8829 39 ⟨999830095713022, 281246995, 1511420401420970⟩ = ⟨999830842966156, 279393581, 1511431332919148⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8868_39 : boundBlock 8868 39 ⟨999830842966156, 279393581, 1511431332919148⟩ = ⟨999831583675110, 277560436, 1511442192540567⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8829_78 : boundBlock 8829 78 ⟨999830095713022, 281246995, 1511420401420970⟩ = ⟨999831583675110, 277560436, 1511442192540567⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_8829_39]
  exact block_8868_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8751_156 : boundBlock 8751 156 ⟨999828581224210, 285015888, 1511398319596408⟩ = ⟨999831583675110, 277560436, 1511442192540567⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_8751_78]
  exact block_8829_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8907_39 : boundBlock 8907 39 ⟨999831583675110, 277560436, 1511442192540567⟩ = ⟨999832317925476, 275747243, 1511452981069406⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8946_39 : boundBlock 8946 39 ⟨999832317925476, 275747243, 1511452981069406⟩ = ⟨999833045801361, 273953713, 1511463699277946⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8907_78 : boundBlock 8907 78 ⟨999831583675110, 277560436, 1511442192540567⟩ = ⟨999833045801361, 273953713, 1511463699277946⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_8907_39]
  exact block_8946_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8985_39 : boundBlock 8985 39 ⟨999833045801361, 273953713, 1511463699277946⟩ = ⟨999833767385417, 272179543, 1511474347926963⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9024_39 : boundBlock 9024 39 ⟨999833767385417, 272179543, 1511474347926963⟩ = ⟨999834482758873, 270424438, 1511484927765570⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8985_78 : boundBlock 8985 78 ⟨999833045801361, 273953713, 1511463699277946⟩ = ⟨999834482758873, 270424438, 1511484927765570⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_8985_39]
  exact block_9024_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8907_156 : boundBlock 8907 156 ⟨999831583675110, 277560436, 1511442192540567⟩ = ⟨999834482758873, 270424438, 1511484927765570⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_8907_78]
  exact block_8985_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8751_312 : boundBlock 8751 312 ⟨999828581224210, 285015888, 1511398319596408⟩ = ⟨999834482758873, 270424438, 1511484927765570⟩ := by
  rw [show 312 = 156 + 156 by decide, boundBlock_add, block_8751_156]
  exact block_8907_156

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9063_39 : boundBlock 9063 39 ⟨999834482758873, 270424438, 1511484927765570⟩ = ⟨999835192001568, 268688117, 1511495439531704⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9102_39 : boundBlock 9102 39 ⟨999835192001568, 268688117, 1511495439531704⟩ = ⟨999835895191975, 266970296, 1511505883952235⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9063_78 : boundBlock 9063 78 ⟨999834482758873, 270424438, 1511484927765570⟩ = ⟨999835895191975, 266970296, 1511505883952235⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_9063_39]
  exact block_9102_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9141_39 : boundBlock 9141 39 ⟨999835895191975, 266970296, 1511505883952235⟩ = ⟨999836592407237, 265270704, 1511516261743175⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9180_39 : boundBlock 9180 39 ⟨999836592407237, 265270704, 1511516261743175⟩ = ⟨999837283723188, 263589069, 1511526573610052⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9141_78 : boundBlock 9141 78 ⟨999835895191975, 266970296, 1511505883952235⟩ = ⟨999837283723188, 263589069, 1511526573610052⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_9141_39]
  exact block_9180_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9063_156 : boundBlock 9063 156 ⟨999834482758873, 270424438, 1511484927765570⟩ = ⟨999837283723188, 263589069, 1511526573610052⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_9063_78]
  exact block_9141_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9219_39 : boundBlock 9219 39 ⟨999837283723188, 263589069, 1511526573610052⟩ = ⟨999837969214388, 261925127, 1511536820247873⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9258_39 : boundBlock 9258 39 ⟨999837969214388, 261925127, 1511536820247873⟩ = ⟨999838648954141, 260278619, 1511547002341478⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9219_78 : boundBlock 9219 78 ⟨999837283723188, 263589069, 1511526573610052⟩ = ⟨999838648954141, 260278619, 1511547002341478⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_9219_39]
  exact block_9258_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9297_39 : boundBlock 9297 39 ⟨999838648954141, 260278619, 1511547002341478⟩ = ⟨999839323014531, 258649288, 1511557120565600⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9336_40 : boundBlock 9336 40 ⟨999839323014531, 258649288, 1511557120565600⟩ = ⟨999840008533106, 256995766, 1511567432581006⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9297_79 : boundBlock 9297 79 ⟨999838648954141, 260278619, 1511547002341478⟩ = ⟨999840008533106, 256995766, 1511567432581006⟩ := by
  rw [show 79 = 39 + 40 by decide, boundBlock_add, block_9297_39]
  exact block_9336_40

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9219_157 : boundBlock 9219 157 ⟨999837283723188, 263589069, 1511526573610052⟩ = ⟨999840008533106, 256995766, 1511567432581006⟩ := by
  rw [show 157 = 78 + 79 by decide, boundBlock_add, block_9219_78]
  exact block_9297_79

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9063_313 : boundBlock 9063 313 ⟨999834482758873, 270424438, 1511484927765570⟩ = ⟨999840008533106, 256995766, 1511567432581006⟩ := by
  rw [show 313 = 156 + 157 by decide, boundBlock_add, block_9063_156]
  exact block_9219_157

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8751_625 : boundBlock 8751 625 ⟨999828581224210, 285015888, 1511398319596408⟩ = ⟨999840008533106, 256995766, 1511567432581006⟩ := by
  rw [show 625 = 312 + 313 by decide, boundBlock_add, block_8751_312]
  exact block_9063_313

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9376_39 : boundBlock 9376 39 ⟨999840008533106, 256995766, 1511567432581006⟩ = ⟨999840671305127, 255400474, 1511577423456288⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9415_39 : boundBlock 9415 39 ⟨999840671305127, 255400474, 1511577423456288⟩ = ⟨999841328608674, 253821619, 1511587352444673⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9376_78 : boundBlock 9376 78 ⟨999840008533106, 256995766, 1511567432581006⟩ = ⟨999841328608674, 253821619, 1511587352444673⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_9376_39]
  exact block_9415_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9454_39 : boundBlock 9454 39 ⟨999841328608674, 253821619, 1511587352444673⟩ = ⟨999841980511149, 252258963, 1511597220182465⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9493_39 : boundBlock 9493 39 ⟨999841980511149, 252258963, 1511597220182465⟩ = ⟨999842627078851, 250712276, 1511607027296780⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9454_78 : boundBlock 9454 78 ⟨999841328608674, 253821619, 1511587352444673⟩ = ⟨999842627078851, 250712276, 1511607027296780⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_9454_39]
  exact block_9493_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9376_156 : boundBlock 9376 156 ⟨999840008533106, 256995766, 1511567432581006⟩ = ⟨999842627078851, 250712276, 1511607027296780⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_9376_78]
  exact block_9454_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9532_39 : boundBlock 9532 39 ⟨999842627078851, 250712276, 1511607027296780⟩ = ⟨999843268376997, 249181332, 1511616774405902⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9571_39 : boundBlock 9571 39 ⟨999843268376997, 249181332, 1511616774405902⟩ = ⟨999843904469747, 247665904, 1511626462119238⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9532_78 : boundBlock 9532 78 ⟨999842627078851, 250712276, 1511607027296780⟩ = ⟨999843904469747, 247665904, 1511626462119238⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_9532_39]
  exact block_9571_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9610_39 : boundBlock 9610 39 ⟨999843904469747, 247665904, 1511626462119238⟩ = ⟨999844535420223, 246165768, 1511636091037393⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9649_39 : boundBlock 9649 39 ⟨999844535420223, 246165768, 1511636091037393⟩ = ⟨999845161290529, 244680721, 1511645661752741⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9610_78 : boundBlock 9610 78 ⟨999843904469747, 247665904, 1511626462119238⟩ = ⟨999845161290529, 244680721, 1511645661752741⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_9610_39]
  exact block_9649_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9532_156 : boundBlock 9532 156 ⟨999842627078851, 250712276, 1511607027296780⟩ = ⟨999845161290529, 244680721, 1511645661752741⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_9532_78]
  exact block_9610_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9376_312 : boundBlock 9376 312 ⟨999840008533106, 256995766, 1511567432581006⟩ = ⟨999845161290529, 244680721, 1511645661752741⟩ := by
  rw [show 312 = 156 + 156 by decide, boundBlock_add, block_9376_156]
  exact block_9532_156

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9688_39 : boundBlock 9688 39 ⟨999845161290529, 244680721, 1511645661752741⟩ = ⟨999845782141776, 243210546, 1511655174849389⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9727_39 : boundBlock 9727 39 ⟨999845782141776, 243210546, 1511655174849389⟩ = ⟨999846398034097, 241755037, 1511664630903206⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9688_78 : boundBlock 9688 78 ⟨999845161290529, 244680721, 1511645661752741⟩ = ⟨999846398034097, 241755037, 1511664630903206⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_9688_39]
  exact block_9727_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9766_39 : boundBlock 9766 39 ⟨999846398034097, 241755037, 1511664630903206⟩ = ⟨999847009026667, 240313988, 1511674030482040⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9805_39 : boundBlock 9805 39 ⟨999847009026667, 240313988, 1511674030482040⟩ = ⟨999847615177726, 238887199, 1511683374145796⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9766_78 : boundBlock 9766 78 ⟨999846398034097, 241755037, 1511664630903206⟩ = ⟨999847615177726, 238887199, 1511683374145796⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_9766_39]
  exact block_9805_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9688_156 : boundBlock 9688 156 ⟨999845161290529, 244680721, 1511645661752741⟩ = ⟨999847615177726, 238887199, 1511683374145796⟩ := by
  rw [show 156 = 78 + 78 by decide, boundBlock_add, block_9688_78]
  exact block_9766_78

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9844_39 : boundBlock 9844 39 ⟨999847615177726, 238887199, 1511683374145796⟩ = ⟨999848216544592, 237474472, 1511692662446662⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9883_39 : boundBlock 9883 39 ⟨999848216544592, 237474472, 1511692662446662⟩ = ⟨999848813183683, 236075617, 1511701895929202⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9844_78 : boundBlock 9844 78 ⟨999847615177726, 238887199, 1511683374145796⟩ = ⟨999848813183683, 236075617, 1511701895929202⟩ := by
  rw [show 78 = 39 + 39 by decide, boundBlock_add, block_9844_39]
  exact block_9883_39

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9922_39 : boundBlock 9922 39 ⟨999848813183683, 236075617, 1511701895929202⟩ = ⟨999849405150534, 234690439, 1511711075130595⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9961_40 : boundBlock 9961 40 ⟨999849405150534, 234690439, 1511711075130595⟩ = ⟨999850007499813, 233283760, 1511720433864291⟩ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9922_79 : boundBlock 9922 79 ⟨999848813183683, 236075617, 1511701895929202⟩ = ⟨999850007499813, 233283760, 1511720433864291⟩ := by
  rw [show 79 = 39 + 40 by decide, boundBlock_add, block_9922_39]
  exact block_9961_40

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9844_157 : boundBlock 9844 157 ⟨999847615177726, 238887199, 1511683374145796⟩ = ⟨999850007499813, 233283760, 1511720433864291⟩ := by
  rw [show 157 = 78 + 79 by decide, boundBlock_add, block_9844_78]
  exact block_9922_79

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9688_313 : boundBlock 9688 313 ⟨999845161290529, 244680721, 1511645661752741⟩ = ⟨999850007499813, 233283760, 1511720433864291⟩ := by
  rw [show 313 = 156 + 157 by decide, boundBlock_add, block_9688_156]
  exact block_9844_157

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_9376_625 : boundBlock 9376 625 ⟨999840008533106, 256995766, 1511567432581006⟩ = ⟨999850007499813, 233283760, 1511720433864291⟩ := by
  rw [show 625 = 312 + 313 by decide, boundBlock_add, block_9376_312]
  exact block_9688_313

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_8751_1250 : boundBlock 8751 1250 ⟨999828581224210, 285015888, 1511398319596408⟩ = ⟨999850007499813, 233283760, 1511720433864291⟩ := by
  rw [show 1250 = 625 + 625 by decide, boundBlock_add, block_8751_625]
  exact block_9376_625

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_7501_2500 : boundBlock 7501 2500 ⟨999800013332889, 359157802, 1510998720512718⟩ = ⟨999850007499813, 233283760, 1511720433864291⟩ := by
  rw [show 2500 = 1250 + 1250 by decide, boundBlock_add, block_7501_1250]
  exact block_8751_1250

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_5001_5000 : boundBlock 5001 5000 ⟨999700029998500, 659796741, 1509788104283276⟩ = ⟨999850007499813, 233283760, 1511720433864291⟩ := by
  rw [show 5000 = 2500 + 2500 by decide, boundBlock_add, block_5001_2500]
  exact block_7501_2500

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_2_9999 : boundBlock 2 9999 ⟨166666666666667, 166666666666667, 1166666666666667⟩ = ⟨999850007499813, 233283760, 1511720433864291⟩ := by
  rw [show 9999 = 4999 + 5000 by decide, boundBlock_add, block_2_4999]
  exact block_5001_5000

lemma originUpper_10000 : originUpper 10000 = 1511720433864291 := by
  exact congrArg Bound.total block_2_9999


lemma le_ceilDiv_mul (a b : ℕ) (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  have h := Nat.mod_add_div (a+b-1) b
  have hm := Nat.mod_lt (a+b-1) hb
  unfold ceilDiv
  rw [Nat.mul_comm b] at h
  omega

lemma ceilDiv_upper (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / b ≤ ceilDiv a b := by
  apply (div_le_iff₀ (by exact_mod_cast hb)).mpr
  exact_mod_cast le_ceilDiv_mul a b hb

lemma ratio_upper (a b d S q : ℕ) (hd : 0 < d) (hS : 0 < S) (hq : 0 < q)
    (x : ℝ) (hx : 0 < x) (hbound : x ≤ q / (S : ℝ))
    (hpos : 0 ≤ (a : ℝ) - b / x) :
    ((a : ℝ) - b / x) / d ≤
      ceilDiv ((a*q - b*S)*S) (d*q) / (S : ℝ) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hS' : (0:ℝ) < S := by exact_mod_cast hS
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hcross : x * S ≤ (q : ℝ) := (le_div_iff₀ hS').mp hbound
  have hb : (0:ℝ) ≤ b := by positivity
  have hax : (b : ℝ) ≤ a*x := by
    have := (div_le_iff₀ hx).mp (show (b:ℝ)/x ≤ a by linarith)
    nlinarith
  have hnat : b*S ≤ a*q := by
    have hh : (b:ℝ)*S ≤ a*q := by nlinarith
    exact_mod_cast hh
  have hceil := ceilDiv_upper ((a*q-b*S)*S) (d*q) (Nat.mul_pos hd hq)
  simp only [Nat.cast_mul, Nat.cast_sub hnat] at hceil
  have hfrac : (b:ℝ)*S/q ≤ b/x := by
    apply (div_le_div_iff₀ hq' hx).mpr
    nlinarith
  have hmono : ((a : ℝ) - b / x) / d ≤
      (((a:ℝ)*q-b*S)*S)/(d*q) / S := by
    calc
      _ ≤ ((a:ℝ)-b*S/q)/d := by
        exact div_le_div_of_nonneg_right (sub_le_sub_left hfrac _) (le_of_lt hd')
      _ = _ := by field_simp
  exact hmono.trans (div_le_div_of_nonneg_right hceil (le_of_lt hS'))



lemma product_upper (S t q : ℕ) (hS : 0 < S) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hut : u ≤ t/(S:ℝ)) (hvq : v ≤ q/(S:ℝ)) :
    u*v ≤ ceilDiv (t*q) S / (S:ℝ) := by
  have hS' : (0:ℝ) < S := by exact_mod_cast hS
  calc
    u*v ≤ (t/(S:ℝ))*(q/(S:ℝ)) :=
      mul_le_mul hut hvq hv (by positivity)
    _ = (((t*q:ℕ):ℝ)/S)/S := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_upper (t*q) S hS) (le_of_lt hS')

structure Valid (f : ℕ → ℝ) (m : ℕ) (q : Bound) : Prop where
  ratio : f m / f (m-1) ≤ q.ratio / (scale:ℝ)
  term : f m ≤ q.term / (scale:ℝ)
  total : (∑ i ∈ Finset.range (m+1), f i) ≤ q.total / (scale:ℝ)

lemma valid_step (f : ℕ → ℝ) (m : ℕ) (hm : 2 ≤ m)
    (hf : ∀ i, 0 < f i) (q : Bound)
    (hvalid : Valid f (m-1) q)
    (hrec : f m / f (m-1) =
      ((72*(2*m-1)*(10*m*m-10*m+3):ℕ) -
        (36*(m-1)*(2*m-1)*(2*m-3):ℕ) / (f (m-1)/f (m-2))) /
          ((1296*m^3:ℕ):ℝ)) :
    Valid f m (boundStep m q) := by
  let a := 72*(2*m-1)*(10*m*m-10*m+3)
  let b := 36*(m-1)*(2*m-1)*(2*m-3)
  let d := 1296*m^3
  have hd : 0 < d := by dsimp [d]; positivity
  have hS : 0 < scale := by norm_num [scale]
  have hx : 0 < f (m-1) / f (m-2) := div_pos (hf _) (hf _)
  have hratio : f (m-1)/f (m-2) ≤ q.ratio/(scale:ℝ) := by
    simpa [show m-1-1 = m-2 by omega] using hvalid.ratio
  have hqr : 0 < q.ratio := by
    by_contra hh
    have hz : q.ratio = 0 := Nat.eq_zero_of_not_pos hh
    rw [hz, Nat.cast_zero, zero_div] at hratio
    linarith
  have hpositive : 0 ≤ (a:ℝ) - b/(f (m-1)/f (m-2)) := by
    have hdiv : 0 ≤ ((a:ℝ) - b/(f (m-1)/f (m-2))) / d := by
      rw [← hrec]
      exact le_of_lt (div_pos (hf _) (hf _))
    rcases div_nonneg_iff.mp hdiv with h | h
    · exact h.1
    · have hd' : (0:ℝ) < d := by exact_mod_cast hd
      linarith [h.2]
  have hr := ratio_upper a b d scale q.ratio hd hS hqr
    (f (m-1)/f (m-2)) hx hratio hpositive
  have hr' : f m / f (m-1) ≤ (boundStep m q).ratio/(scale:ℝ) := by
    rw [hrec]
    exact hr
  have ht : f m ≤ (boundStep m q).term/(scale:ℝ) := by
    have hp := product_upper scale q.term (boundStep m q).ratio hS
      (f (m-1)) (f m/f (m-1)) (le_of_lt (hf _)) (le_of_lt (div_pos (hf _) (hf _))) hvalid.term hr'
    rw [mul_div_cancel₀ _ (ne_of_gt (hf _))] at hp
    exact hp
  refine ⟨hr', ht, ?_⟩
  rw [Finset.sum_range_succ]
  have he : (boundStep m q).total/(scale:ℝ) =
      q.total/(scale:ℝ)+(boundStep m q).term/(scale:ℝ) := by
    simp only [boundStep, Nat.cast_add, add_div]
  rw [he]
  have hs := hvalid.total
  rw [show m-1+1=m by omega] at hs
  exact add_le_add hs ht

lemma valid_init (f : ℕ → ℝ) (hf0 : f 0 = 1) (hf1 : f 1 = 1/6) :
    Valid f 1 boundInit := by
  constructor <;> norm_num [Finset.sum_range_succ, hf0, hf1, boundInit, scale, ceilDiv]

lemma valid_block (f : ℕ → ℝ) (hf : ∀ i, 0 < f i)
    (hrec : ∀ m, 2 ≤ m → f m / f (m-1) =
      ((72*(2*m-1)*(10*m*m-10*m+3):ℕ) -
        (36*(m-1)*(2*m-1)*(2*m-3):ℕ) / (f (m-1)/f (m-2))) /
          ((1296*m^3:ℕ):ℝ))
    (start len : ℕ) (hstart : 2 ≤ start) (q : Bound)
    (hq : Valid f (start-1) q) :
    Valid f (start+len-1) (boundBlock start len q) := by
  induction len with
  | zero => simpa [boundBlock] using hq
  | succ len ih =>
    rw [show len+1 = len+1 by rfl, boundBlock_add]
    have hnew := valid_step f (start+len) (by omega) hf
      (boundBlock start len q) ih (hrec _ (by omega))
    simpa [boundBlock, List.range', Nat.add_assoc] using hnew


def e1 : Fin 3 → ℤ := Pi.single 0 1

def e2 : Fin 3 → ℤ := Pi.single 0 2

def coordSum (x : Fin 3 → ℤ) : ℤ := ∑ i, x i

def endpoint {k : ℕ} (w : Fin k → Fin 3 × Bool) : Fin 3 → ℤ :=
  ∑ j, step (w j)

lemma coordSum_add (x y : Fin 3 → ℤ) :
    coordSum (x + y) = coordSum x + coordSum y := by
  simp [coordSum, Finset.sum_add_distrib]

lemma coordSum_step (s : Fin 3 × Bool) :
    coordSum (step s) = if s.2 then 1 else -1 := by
  simp [coordSum, step, Pi.single_apply]

lemma endpoint_cons {k : ℕ} (s : Fin 3 × Bool) (w : Fin k → Fin 3 × Bool) :
    endpoint (Fin.cons s w) = step s + endpoint w := by
  simp [endpoint, Fin.sum_univ_succ]

lemma endpoint_head_tail {k : ℕ} (w : Fin (k + 1) → Fin 3 × Bool) :
    endpoint w = step (w 0) + endpoint (Fin.tail w) := by
  rw [← endpoint_cons, Fin.cons_self_tail]

lemma endpoint_parity {k : ℕ} (w : Fin k → Fin 3 × Bool) :
    coordSum (endpoint w) ≡ (k : ℤ) [ZMOD 2] := by
  induction k with
  | zero => simp [endpoint, coordSum]
  | succ k ih =>
    rw [endpoint_head_tail, coordSum_add, coordSum_step]
    have hs : (if (w 0).2 then (1 : ℤ) else -1) ≡ 1 [ZMOD 2] := by
      split <;> decide
    simpa [Nat.cast_succ, add_comm] using hs.add (ih (Fin.tail w))

lemma walks_zero_of_parity {k : ℕ} {x : Fin 3 → ℤ}
    (h : ¬ coordSum x ≡ (k : ℤ) [ZMOD 2]) : walks 3 k x = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  have he : endpoint w = x := (Finset.mem_filter.mp hw).2
  exact h (he ▸ endpoint_parity w)

lemma walks_odd_zero (m : ℕ) : walks 3 (2*m + 1) 0 = 0 := by
  apply walks_zero_of_parity
  simp [coordSum, Int.ModEq, Int.add_emod]

lemma walks_even_e1 (m : ℕ) : walks 3 (2*m) e1 = 0 := by
  apply walks_zero_of_parity
  simp [e1, coordSum, Pi.single_apply, Int.ModEq]

lemma walks_odd_e2 (m : ℕ) : walks 3 (2*m + 1) e2 = 0 := by
  apply walks_zero_of_parity
  simp [e2, coordSum, Pi.single_apply, Int.ModEq, Int.add_emod]

def WalkTo (k : ℕ) (x : Fin 3 → ℤ) :=
  {w : Fin k → Fin 3 × Bool // endpoint w = x}

instance (k : ℕ) (x : Fin 3 → ℤ) : Fintype (WalkTo k x) := by
  unfold WalkTo
  infer_instance

lemma walks_eq_card (k : ℕ) (x : Fin 3 → ℤ) :
    walks 3 k x = Fintype.card (WalkTo k x) := by
  symm
  unfold WalkTo
  exact Fintype.card_of_subtype _ (fun w => by simp [endpoint])

def walkSplit (k : ℕ) (x : Fin 3 → ℤ) :
    WalkTo (k+1) x ≃ Σ s : Fin 3 × Bool, WalkTo k (x - step s) where
  toFun w := ⟨w.val 0, ⟨Fin.tail w.val, by
    have hw := w.property
    rw [endpoint_head_tail] at hw
    calc
      _ = (step (w.val 0) + endpoint (Fin.tail w.val)) - step (w.val 0) := by abel
      _ = _ := congrArg (fun y => y - step (w.val 0)) hw⟩⟩
  invFun sw := ⟨Fin.cons sw.1 sw.2.val, by
    rw [endpoint_cons, sw.2.property]
    abel⟩
  left_inv w := Subtype.ext (Fin.cons_self_tail _)
  right_inv := by
    rintro ⟨s, w⟩
    dsimp only
    apply Sigma.ext (@Fin.cons_zero k (fun _ => Fin 3 × Bool) s w.val)
    exact (Subtype.heq_iff_coe_eq (fun w' => by
      simp only [@Fin.cons_zero k (fun _ => Fin 3 × Bool) s w.val])).2
      (@Fin.tail_cons k (fun _ => Fin 3 × Bool) s w.val)

def directionPerm (s : Fin 3 × Bool) (v : Fin 3 × Bool) : Fin 3 × Bool :=
  (Equiv.swap 0 s.1 v.1, if s.2 then !v.2 else v.2)

def pointPerm (s : Fin 3 × Bool) (x : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun i => if s.2 then -x (Equiv.swap 0 s.1 i) else x (Equiv.swap 0 s.1 i)

lemma directionPerm_inv (s v : Fin 3 × Bool) :
    directionPerm s (directionPerm s v) = v := by
  cases s with
  | mk i b => cases b <;> simp [directionPerm]

lemma step_directionPerm (s v : Fin 3 × Bool) :
    step (directionPerm s v) = pointPerm s (step v) := by
  ext i
  have he : i = Equiv.swap 0 s.1 v.1 ↔ Equiv.swap 0 s.1 i = v.1 := by
    rw [← (Equiv.swap 0 s.1).apply_eq_iff_eq, Equiv.swap_apply_self]
  cases s with
  | mk j b =>
    cases v with
    | mk l c =>
      cases b <;> cases c <;> simp_all [directionPerm, pointPerm, step, Pi.single_apply, apply_ite Neg.neg]

lemma endpoint_directionPerm {k : ℕ} (s : Fin 3 × Bool) (w : Fin k → Fin 3 × Bool) :
    endpoint (fun i => directionPerm s (w i)) = pointPerm s (endpoint w) := by
  ext i
  unfold endpoint
  simp only [Finset.sum_apply, step_directionPerm]
  cases s with
  | mk j b => cases b <;> simp [pointPerm, Finset.sum_neg_distrib]

lemma pointPerm_source (s : Fin 3 × Bool) : pointPerm s e1 = 0 - step s := by
  ext i
  have he : Equiv.swap 0 s.1 i = 0 ↔ i = s.1 := by
    rw [← (Equiv.swap 0 s.1).apply_eq_iff_eq, Equiv.swap_apply_self,
      Equiv.swap_apply_left]
  cases s with
  | mk j b => cases b <;> simp_all [pointPerm, e1, step, Pi.single_apply, apply_ite Neg.neg]

lemma pointPerm_inv (s : Fin 3 × Bool) (x : Fin 3 → ℤ) :
    pointPerm s (pointPerm s x) = x := by
  ext i
  cases s with
  | mk j b => cases b <;> simp [pointPerm]

def permWalk (k : ℕ) (s : Fin 3 × Bool) : WalkTo k e1 ≃ WalkTo k (0 - step s) where
  toFun w := ⟨_, by rw [endpoint_directionPerm, w.property, pointPerm_source]⟩
  invFun w := ⟨_, by
    rw [endpoint_directionPerm, w.property, ← pointPerm_source, pointPerm_inv]⟩
  left_inv w := Subtype.ext (funext fun i => directionPerm_inv s (w.val i))
  right_inv w := Subtype.ext (funext fun i => directionPerm_inv s (w.val i))

lemma walks_succ_zero (k : ℕ) : walks 3 (k+1) 0 = 6 * walks 3 k e1 := by
  rw [walks_eq_card, Fintype.card_congr (walkSplit k 0), Fintype.card_sigma]
  have h (s : Fin 3 × Bool) :
      Fintype.card (WalkTo k (0 - step s)) = walks 3 k e1 := by
    rw [walks_eq_card]
    exact Fintype.card_congr (permWalk k s).symm
  simp_rw [h]
  simp [Fintype.card_prod]

def flipDirection (s : Fin 3 × Bool) : Fin 3 × Bool :=
  (s.1, if s.1 = 0 then !s.2 else s.2)

lemma flipDirection_inv (s : Fin 3 × Bool) :
    flipDirection (flipDirection s) = s := by
  rcases s with ⟨i, b⟩
  by_cases h : i = 0 <;> simp [flipDirection, h]

lemma flipDirection_step (s : Fin 3 × Bool) :
    step (flipDirection s) = step s - Pi.single 0 (2 * step s 0) := by
  ext i
  rcases s with ⟨j, b⟩
  by_cases hj : j = 0
  · subst j
    cases b <;> by_cases hi : i = 0 <;> simp [flipDirection, step, Pi.single_apply, hi]
  · cases b <;> by_cases hi : i = 0 <;>
      simp [flipDirection, step, Pi.single_apply, hj, hi, Ne.symm hj]

def reflectWalk : {k : ℕ} → ℤ → (Fin k → Fin 3 × Bool) → (Fin k → Fin 3 × Bool)
  | 0, _, w => w
  | k+1, a, w => if a = 0 then fun i => flipDirection (w i)
      else Fin.cons (w 0) (reflectWalk (a - step (w 0) 0) (Fin.tail w))

lemma reflectWalk_inv {k : ℕ} (a : ℤ) (w : Fin k → Fin 3 × Bool) :
    reflectWalk a (reflectWalk a w) = w := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    by_cases ha : a = 0
    · subst a
      simp [reflectWalk, flipDirection_inv]
    · simp only [reflectWalk, if_neg ha, Fin.cons_zero, Fin.tail_cons]
      rw [ih, Fin.cons_self_tail]

lemma endpoint_flip {k : ℕ} (w : Fin k → Fin 3 × Bool) :
    endpoint (fun i => flipDirection (w i)) =
      endpoint w - Pi.single 0 (2 * endpoint w 0) := by
  ext i
  simp only [endpoint, Finset.sum_apply, flipDirection_step, Pi.sub_apply]
  simp only [Pi.single_apply]
  by_cases hi : i = 0
  · subst i
    simp only [ite_true, Finset.sum_sub_distrib, ← Finset.mul_sum]
  · simp [hi]

lemma step_coordinate_bounds (s : Fin 3 × Bool) :
    -1 ≤ step s 0 ∧ step s 0 ≤ 1 := by
  rcases s with ⟨i,b⟩
  cases b <;> by_cases h : (0 : Fin 3) = i <;> simp [step, Pi.single_apply, h]

lemma endpoint_reflect {k : ℕ} (a : ℤ) (w : Fin k → Fin 3 × Bool)
    (ha : 0 ≤ a) (hx : a ≤ endpoint w 0) :
    endpoint (reflectWalk a w) =
      endpoint w - Pi.single 0 (2 * (endpoint w 0 - a)) := by
  induction k generalizing a with
  | zero =>
    have ha0 : a = 0 := by simpa [endpoint] using le_antisymm hx ha
    subst a
    simp [endpoint, reflectWalk]
  | succ k ih =>
    by_cases ha0 : a = 0
    · subst a
      simpa [reflectWalk] using endpoint_flip w
    · have hbounds := step_coordinate_bounds (w 0)
      have htail : endpoint w 0 = step (w 0) 0 + endpoint (Fin.tail w) 0 := by
        rw [endpoint_head_tail]; rfl
      have hnonneg : 0 ≤ a - step (w 0) 0 := by omega
      have hle : a - step (w 0) 0 ≤ endpoint (Fin.tail w) 0 := by omega
      simp only [reflectWalk, if_neg ha0, endpoint_cons]
      rw [ih _ _ hnonneg hle, endpoint_head_tail]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      split <;> ring

lemma walks_e2_le_zero (m : ℕ) : walks 3 m e2 ≤ walks 3 m 0 := by
  rw [walks_eq_card, walks_eq_card]
  let f : WalkTo m e2 → WalkTo m 0 := fun w =>
    ⟨reflectWalk 1 w.val, by
      rw [endpoint_reflect 1 w.val (by norm_num) (by rw [w.property]; norm_num [e2]),
        w.property]
      ext i
      simp [e2, Pi.single_apply]
      ⟩
  apply Fintype.card_le_of_injective f
  intro v w hvw
  apply Subtype.ext
  have hh := congrArg (fun t : WalkTo m 0 => reflectWalk 1 t.val) hvw
  simpa [f, reflectWalk_inv] using hh


noncomputable def prob (k : ℕ) (x : Fin 3 → ℤ) : ℝ :=
  (walks 3 k x : ℝ) / 6 ^ k

noncomputable def origin (m : ℕ) : ℝ := prob (2*m) 0

noncomputable def displaced (m : ℕ) : ℝ := prob (2*m) e2

lemma return_walk_exists (m : ℕ) : Nonempty (WalkTo (2*m) 0) := by
  induction m with
  | zero =>
    exact ⟨⟨Fin.elim0, by simp [endpoint]⟩⟩
  | succ m ih =>
    rcases ih with ⟨w⟩
    rw [show 2*(m+1) = (2*m+1)+1 by omega]
    refine ⟨⟨Fin.cons (0, true) (Fin.cons (0, false) w.val), ?_⟩⟩
    rw [endpoint_cons, endpoint_cons, w.property]
    ext i
    by_cases hi : i = 0 <;> simp [step, Pi.single_apply, hi]

lemma origin_pos (m : ℕ) : 0 < origin m := by
  have hw : 0 < walks 3 (2*m) 0 := by
    rw [walks_eq_card]
    exact Fintype.card_pos_iff.mpr (return_walk_exists m)
  unfold origin prob
  exact div_pos (by exact_mod_cast hw) (by positivity)

lemma origin_one : origin 1 = 1/6 := by
  have hw : walks 3 2 0 = 6 := by decide
  norm_num [origin, prob, hw]

lemma prob_nonneg (k : ℕ) (x : Fin 3 → ℤ) : 0 ≤ prob k x := by
  unfold prob
  positivity

lemma prob_succ_zero (k : ℕ) : prob (k+1) 0 = prob k e1 := by
  unfold prob
  rw [walks_succ_zero, Nat.cast_mul, pow_succ]
  push_cast
  ring

lemma origin_zero : origin 0 = 1 := by
  have h : walks 3 0 0 = 1 := by decide
  simp [origin, prob, h]

lemma green_e1 (hs : Summable origin) : G 3 e1 = (∑' m, origin m) - 1 := by
  have heven : (fun m => prob (2*m) e1) = fun _ : ℕ => (0 : ℝ) := by
    funext m
    simp [prob, walks_even_e1]
  have hodd : (fun m => prob (2*m+1) e1) = fun m => origin (m+1) := by
    funext m
    rw [← prob_succ_zero, origin, show 2*(m+1) = (2*m+1)+1 by omega]
  have hsum := tsum_even_add_odd
    (f := fun k => prob k e1) (by rw [heven]; exact summable_zero)
    (by rw [hodd]; exact (summable_nat_add_iff 1).mpr hs)
  rw [heven, hodd, tsum_zero, zero_add] at hsum
  have hshift := hs.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, origin_zero] at hshift
  have hg : G 3 e1 = ∑' k, prob k e1 := by
    unfold G prob
    norm_num
  linarith

lemma green_e2 (hs : Summable displaced) : G 3 e2 = ∑' m, displaced m := by
  have hodd : (fun m => prob (2*m+1) e2) = fun _ : ℕ => (0 : ℝ) := by
    funext m
    simp [prob, walks_odd_e2]
  have hsum := tsum_even_add_odd
    (f := fun k => prob k e2) hs (by rw [hodd]; exact summable_zero)
  rw [hodd, tsum_zero, add_zero] at hsum
  change (∑' m, displaced m) = _ at hsum
  unfold G prob at *
  norm_num
  exact hsum.symm

lemma green_gap_of_bounds (hs : Summable origin)
    (hcomp : ∀ m, displaced m ≤ origin m)
    (hpartial : (∑ m ∈ Finset.range 10001, origin m) ≤ 1511720433864291 / 10^15)
    (htail : (∑' m, origin (m+10001)) ≤ 1 / 200)
    (hcorr : (2517130324942859 : ℝ) / 10^15 ≤
      ∑ m ∈ Finset.range 97, 2 * (origin m - displaced m)) :
    2 * G 3 e2 < G 3 e1 := by
  have hb : Summable displaced :=
    hs.of_nonneg_of_le (fun m => prob_nonneg (2*m) e2) hcomp
  rw [green_e1 hs, green_e2 hb]
  have h₁ := hs.sum_add_tsum_nat_add 10001
  have h₂ := ((hs.sub hb).mul_left (2 : ℝ)).sum_le_tsum (Finset.range 97)
    (fun m _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (hcomp m)))
  rw [(hs.sub hb).tsum_mul_left, hs.tsum_sub hb] at h₂
  linarith

lemma summable_of_majorant (h : ∀ m, 16 ≤ m → origin m ≤ (1/4:ℝ)*(m:ℝ)^(-(3/2:ℝ))) :
    Summable origin := by
  apply (summable_nat_add_iff 16).mp
  have hmaj := (Real.summable_nat_rpow.mpr (by norm_num : (-(3/2:ℝ)) < -1)).mul_left (1/4:ℝ)
  exact ((summable_nat_add_iff 16).mpr hmaj).of_nonneg_of_le
    (fun m => prob_nonneg (2*(m+16)) 0) (fun m => h (m+16) (by omega))

lemma power_tail : (∑' m : ℕ, ((m+10001 : ℕ):ℝ)^(-(3/2 : ℝ))) ≤ 1/50 := by
  have ha : AntitoneOn (fun x : ℝ => x^(-(3/2 : ℝ))) (Set.Ici (10000 : ℝ)) := by
    apply (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num)).mono
    intro x hx
    exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 10000) hx
  have hi := ha.tsum_comp_add_le_integral 10000
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num))
    (fun x hx => Real.rpow_nonneg (le_of_lt (lt_trans (by norm_num) hx)) _)
  rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num : (0:ℝ) < (10000:ℕ))] at hi
  norm_num at hi
  simpa only [Nat.cast_add, Nat.cast_ofNat, add_assoc,
    show (10000:ℝ)+1 = 10001 by norm_num] using hi

lemma tail_of_majorant (h : ∀ m, 16 ≤ m → origin m ≤ (1/4:ℝ)*(m:ℝ)^(-(3/2:ℝ))) :
    (∑' m, origin (m+10001)) ≤ 1 / 200 := by
  have hs := (summable_nat_add_iff 10001).mpr (summable_of_majorant h)
  have hp := (summable_nat_add_iff 10001).mpr
    (Real.summable_nat_rpow.mpr (by norm_num : (-(3/2 : ℝ)) < -1))
  have he := hs.tsum_le_tsum (fun m => h (m+10001) (by omega)) (hp.mul_left (1/4:ℝ))
  rw [hp.tsum_mul_left] at he
  linarith [power_tail]

lemma countComputed_return (m : ℕ) : countComputed (2*m) m m = walks 3 (2*m) 0 := by
  rw [countComputed_eq, ← walks_signed_count (2*m) m m (by omega)]
  simp

lemma countComputed_displaced (m : ℕ) :
    (if m = 0 then 0 else countComputed (2*m) (m+1) (m-1)) = walks 3 (2*m) e2 := by
  by_cases hm : m = 0
  · subst m
    decide
  · rw [if_neg hm, countComputed_eq, ← walks_signed_count (2*m) (m+1) (m-1) (by omega)]
    have hs : (((m+1:ℕ):ℤ)) - (((m-1:ℕ):ℤ)) = 2 := by
      push_cast [Nat.cast_sub (show 1 ≤ m by omega)]
      ring
    rw [hs, e2]

lemma origin_countComputed (m : ℕ) : origin m = (countComputed (2*m) m m : ℝ) / 36^m := by
  rw [origin, prob, countComputed_return, pow_mul]
  norm_num

lemma origin_formula (m : ℕ) : origin m = central m * trinomialSum m / 36^m := by
  rw [origin_countComputed, countComputed_eq]
  unfold central trinomialSum bin trinomialTerm
  push_cast
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  simp [bin, central, mul_comm, pow_two, mul_assoc]

lemma origin_ratio_bound (m : ℕ) (hm : 1 ≤ m) :
    origin m / origin (m-1) ≤ (2*(m:ℝ)-1)/(2*(m:ℝ)+2) := by
  have hr := ratio_induction (fun n => origin (n+1)/origin n)
    (fun n => div_pos (origin_pos _) (origin_pos _)) (by norm_num [origin_one, origin_zero])
    (fun n => real_ratio_of_formula origin origin_pos origin_formula n) (m-1)
  have he : ((m-1:ℕ):ℝ)+1 = (m:ℝ) := by exact_mod_cast (show m-1+1=m by omega)
  simpa only [show m-1+1=m by omega, he] using hr

lemma origin_square_decay (m : ℕ) (hm : 16 ≤ m) :
    (origin m)^2*((m:ℝ)+1)^3 ≤ (1/16:ℝ) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [origin_countComputed, countComputed16]
    norm_num
  | succ m hm ih =>
    have hb := origin_ratio_bound (m+1) (by omega)
    have hcube := shifted_ratio_cube ((m:ℝ)+1) (by have hn := Nat.cast_nonneg (α := ℝ) m; linarith)
    have hfm := origin_pos m
    have hb' : origin (m+1) ≤ origin m * ((2*((m:ℝ)+1)-1)/(2*((m:ℝ)+1)+2)) := by
      rw [show m+1-1=m by omega] at hb
      have hh := (div_le_iff₀ hfm).mp hb
      simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using hh
    have hr0 : 0 ≤ (2*((m:ℝ)+1)-1)/(2*((m:ℝ)+1)+2) := by
      apply div_nonneg <;> have hn := Nat.cast_nonneg (α := ℝ) m <;> linarith
    have hsq := (sq_le_sq₀ (le_of_lt (origin_pos (m+1)))
      (mul_nonneg hfm.le hr0)).mpr hb'
    calc
      _ ≤ (origin m * ((2*((m:ℝ)+1)-1)/(2*((m:ℝ)+1)+2)))^2 * ((m:ℝ)+1+1)^3 := by
        push_cast
        exact mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = (origin m)^2 * (((2*((m:ℝ)+1)-1)/(2*((m:ℝ)+1)+2))^2*((m:ℝ)+1+1)^3) := by ring
      _ ≤ (origin m)^2*((m:ℝ)+1)^3 := mul_le_mul_of_nonneg_left hcube (sq_nonneg _)
      _ ≤ _ := ih

lemma origin_majorized (m : ℕ) (hm : 16 ≤ m) :
    origin m ≤ (1/4:ℝ)*(m:ℝ)^(-(3/2:ℝ)) := by
  have ht : (0:ℝ) < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have ht' : 0 < (m:ℝ)+1 := by positivity
  have he := Real.rpow_mul ht'.le (-(3/2:ℝ)) 2
  norm_num [Real.rpow_neg, Real.rpow_natCast] at he
  have hp : (((m:ℝ)+1)^(-(3/2:ℝ)))^2*((m:ℝ)+1)^3 = 1 := by
    rw [← he]
    field_simp
  have hs : (origin m)^2 ≤ ((1/4:ℝ)*((m:ℝ)+1)^(-(3/2:ℝ)))^2 := by
    apply (mul_le_mul_iff_left₀ (pow_pos ht' 3)).mp
    nlinarith [hp, origin_square_decay m hm]
  have hpoint := (sq_le_sq₀ (origin_pos m).le (by positivity)).mp hs
  have hpow : ((m:ℝ)+1)^(-(3/2:ℝ)) ≤ (m:ℝ)^(-(3/2:ℝ)) :=
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num)) ht ht' (by linarith)
  exact hpoint.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))

lemma corrRounded_le (m : ℕ) : (corrRounded m : ℝ) / 10^15 ≤
    2 * (origin m - displaced m) := by
  have hc : walks 3 (2*m) e2 ≤ walks 3 (2*m) 0 := walks_e2_le_zero (2*m)
  have hd : (0:ℝ) < 36^m := by positivity
  have he : (0:ℝ) < 10^15 := by norm_num
  have h := Nat.div_mul_le_self
    (2 * (walks 3 (2*m) 0 - walks 3 (2*m) e2) * 10^15) (36^m)
  rw [← countComputed_return m, ← countComputed_displaced m] at h
  change corrRounded m * 36^m ≤ _ at h
  rw [countComputed_return m, countComputed_displaced m] at h
  have hcast := (show (corrRounded m : ℝ) * 36^m ≤
    2 * ((walks 3 (2*m) 0 : ℝ) - (walks 3 (2*m) e2 : ℝ)) * 10^15 by
      have h' := (show ((corrRounded m * 36^m : ℕ) : ℝ) ≤
          ((2 * (walks 3 (2*m) 0 - walks 3 (2*m) e2) * 10^15 : ℕ) : ℝ) from by exact_mod_cast h)
      simpa only [Nat.cast_mul, Nat.cast_sub hc, Nat.cast_pow, Nat.cast_ofNat] using h')
  rw [origin, displaced, prob, prob, pow_mul]
  norm_num only [show (6:ℝ)^2=36 by norm_num]
  rw [← sub_div, ← mul_div_assoc]
  have hdiv := (div_le_div_iff₀ he hd).mpr hcast
  norm_num only [show (10:ℝ)^15 = 1000000000000000 by norm_num] at hdiv
  exact hdiv

/-- Compare return counts and displacement counts at every even time. -/
lemma displaced_le_origin (m : ℕ) : displaced m ≤ origin m := by
  unfold displaced origin prob
  exact div_le_div_of_nonneg_right (by exact_mod_cast walks_e2_le_zero (2*m)) (by positivity)

lemma origin_ratio_recurrence (m : ℕ) (hm : 2 ≤ m) :
    origin m / origin (m-1) =
      ((72*(2*m-1)*(10*m*m-10*m+3):ℕ) -
        (36*(m-1)*(2*m-1)*(2*m-3):ℕ) / (origin (m-1)/origin (m-2))) /
          ((1296*m^3:ℕ):ℝ) :=
  nat_ratio_of_formula origin origin_pos origin_formula m hm

/-- The finite return sum is bounded by the directed integer recurrence. -/
lemma origin_partial_upper :
    (∑ m ∈ Finset.range 10001, origin m) ≤ 1511720433864291 / 10^15 := by
  have hv := valid_block origin origin_pos origin_ratio_recurrence 2 9999 (by decide)
    boundInit (valid_init origin origin_zero origin_one)
  have ht := hv.total
  change (∑ m ∈ Finset.range 10001, origin m) ≤
    (boundBlock 2 9999 boundInit).total / (scale:ℝ) at ht
  have he : (boundBlock 2 9999 boundInit).total = 1511720433864291 := originUpper_10000
  rw [he] at ht
  norm_num [scale] at ht ⊢
  exact ht

lemma correction_partial_lower :
    (2517130324942859 : ℝ) / 10^15 ≤
      ∑ m ∈ Finset.range 97, 2 * (origin m - displaced m) := by
  have h := Finset.sum_le_sum (s := Finset.range 97) (fun m _ => corrRounded_le m)
  rw [← Finset.sum_div, ← Nat.cast_sum, corrSum97] at h
  exact h

lemma green_gap : 2 * G 3 e2 < G 3 e1 :=
  green_gap_of_bounds (summable_of_majorant origin_majorized) displaced_le_origin
    origin_partial_upper (tail_of_majorant origin_majorized) correction_partial_lower

lemma d_e2_e1 : d 3 e2 e1 = (G 3 e1)⁻¹ := by
  have h1 : e2 ≠ e1 := by decide
  have h2 : e2 - e1 = e1 := by decide
  have h3 : (1 : ℝ) / (2 - ((3 : ℕ) : ℝ)) = -1 := by norm_num
  simp only [d, if_neg h1, h2, h3, Real.rpow_neg_one]

lemma d_e1_0 : d 3 e1 0 = (G 3 e1)⁻¹ := by
  have h1 : e1 ≠ 0 := by decide
  have h3 : (1 : ℝ) / (2 - ((3 : ℕ) : ℝ)) = -1 := by norm_num
  simp only [d, if_neg h1, sub_zero, h3, Real.rpow_neg_one]

lemma d_e2_0 : d 3 e2 0 = (G 3 e2)⁻¹ := by
  have h1 : e2 ≠ 0 := by decide
  have h3 : (1 : ℝ) / (2 - ((3 : ℕ) : ℝ)) = -1 := by norm_num
  simp only [d, if_neg h1, sub_zero, h3, Real.rpow_neg_one]

lemma triangle_fails : d 3 e2 e1 + d 3 e1 0 < d 3 e2 0 := by
  have hnonneg (m : ℕ) : 0 ≤ displaced m := prob_nonneg (2*m) e2
  have hs : Summable displaced :=
    (summable_of_majorant origin_majorized).of_nonneg_of_le
      hnonneg displaced_le_origin
  have hterm : displaced 1 ≤ G 3 e2 := by
    rw [green_e2 hs]
    simpa only [Finset.sum_singleton] using
      hs.sum_le_tsum ({1} : Finset ℕ) (fun m _ => hnonneg m)
  have hwalk : walks 3 2 e2 = 1 := by decide
  have hg2 : 0 < G 3 e2 := by
    apply lt_of_lt_of_le _ hterm
    norm_num [displaced, prob, hwalk]
  rw [d_e2_0, d_e2_e1, d_e1_0]
  have hinv : (G 3 e1)⁻¹ < (2 * G 3 e2)⁻¹ :=
    inv_strictAnti₀ (by positivity) green_gap
  rw [mul_inv] at hinv
  linarith

end OMA.P_mo_456293

open OMA.S_mo_456293 OMA.P_mo_456293 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456293.main) := by
  intro h
  exact (not_le_of_gt triangle_fails) ((h 3 le_rfl).2.2 e2 e1 0)
