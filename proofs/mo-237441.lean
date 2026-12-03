import OMAStatements.S_mo_237441

open OMA.S_mo_237441

namespace OMAMo237441

def Square {α : Type} [LinearOrder α] (f : Fin 4 → α) : Prop :=
  f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3

def Round {α : Type} [LinearOrder α] (f : Fin 4 → α) : Prop :=
  f 0 < f 1 ∧ f 2 < f 3 ∧ f 0 < f 2

instance {α : Type} [LinearOrder α] (f : Fin 4 → α) : Decidable (Square f) := by
  unfold Square
  infer_instance

instance {α : Type} [LinearOrder α] (f : Fin 4 → α) : Decidable (Round f) := by
  unfold Round
  infer_instance

def squareCoeff (k : ℕ) : ℕ :=
  Fintype.card {g : Fin 4 → Fin k // Function.Surjective g ∧ Square g}

def roundCoeff (k : ℕ) : ℕ :=
  Fintype.card {g : Fin 4 → Fin k // Function.Surjective g ∧ Round g}

lemma squareEmbed {α β : Type} [LinearOrder α] [LinearOrder β]
    (e : α ↪o β) (f : Fin 4 → α) : Square (e ∘ f) ↔ Square f := by
  simp only [Square, Function.comp_apply, ne_eq, e.injective.eq_iff]

lemma roundEmbed {α β : Type} [LinearOrder α] [LinearOrder β]
    (e : α ↪o β) (f : Fin 4 → α) : Round (e ∘ f) ↔ Round f := by
  simp only [Round, Function.comp_apply, e.lt_iff_lt]

abbrev Sized (α : Type) (k : ℕ) := {s : Finset α // s.card = k}

lemma cardSized (α : Type) [Fintype α] (k : ℕ) :
    Nat.card (Sized α k) = (Fintype.card α).choose k := by
  let s := (Finset.univ : Finset α).powersetCard k
  have e : Sized α k ≃ ↥s :=
    Equiv.subtypeEquivRight fun t => by
      change t.card = k ↔ t ∈ (Finset.univ : Finset α).powersetCard k
      simp [Finset.mem_powersetCard]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  simp [s, Finset.card_powersetCard]

def wordRange {α : Type} [DecidableEq α] (f : Fin 4 → α) : Finset α :=
  Finset.univ.image f

lemma memWordRange {α : Type} [DecidableEq α] (f : Fin 4 → α) (a : α) :
    a ∈ wordRange f ↔ ∃ i, f i = a := by
  simp [wordRange]

lemma orderedRange {α : Type} [LinearOrder α] {k : ℕ} (s : Sized α k)
    {g : Fin 4 → Fin k} (hg : Function.Surjective g) :
    wordRange (s.val.orderEmbOfFin s.property ∘ g) = s.val := by
  ext a
  rw [memWordRange]
  constructor
  · rintro ⟨i, rfl⟩
    exact s.val.orderEmbOfFin_mem s.property _
  · intro ha
    have h : a ∈ Set.range (s.val.orderEmbOfFin s.property) := by
      rw [Finset.range_orderEmbOfFin]
      exact ha
    obtain ⟨j, rfl⟩ := h
    obtain ⟨i, rfl⟩ := hg j
    exact ⟨i, rfl⟩

abbrev WordTest := {α : Type} → [LinearOrder α] → (Fin 4 → α) → Prop

abbrev Ranked (p : WordTest) (k : ℕ) :=
  {g : Fin 4 → Fin k // Function.Surjective g ∧ p g}

set_option maxHeartbeats 1000000 in
lemma cardWords {α : Type} [Fintype α] [LinearOrder α] (p : WordTest)
    (hp : ∀ {β γ : Type} [LinearOrder β] [LinearOrder γ]
      (e : β ↪o γ) (f : Fin 4 → β), p (e ∘ f) ↔ p f) :
    Nat.card {f : Fin 4 → α // p f} =
      ∑ k : Fin 5, (Fintype.card α).choose k.val * Nat.card (Ranked p k.val) := by
  classical
  let X := {f : Fin 4 → α // p f}
  let T := Σ k : Fin 5, Σ s : Sized α k.val, Ranked p k.val
  let enc : T → X := fun z =>
    ⟨z.2.1.val.orderEmbOfFin z.2.1.property ∘ z.2.2.val,
      (hp _ _).mpr z.2.2.property.2⟩
  have encRange (z : T) : wordRange (enc z).val = z.2.1.val :=
    orderedRange z.2.1 z.2.2.property.1
  have hinj : Function.Injective enc := by
    rintro ⟨k, s, g⟩ ⟨l, t, h⟩ he
    have hrs : s.val = t.val :=
      (encRange ⟨k, s, g⟩).symm.trans
        ((congrArg (fun x : X => wordRange x.val) he).trans (encRange ⟨l, t, h⟩))
    have hkl : k = l :=
      Fin.ext (s.property.symm.trans ((congrArg Finset.card hrs).trans t.property))
    subst l
    have hst : s = t := Subtype.ext hrs
    subst t
    have hgh : g = h := by
      apply Subtype.ext
      funext i
      exact (s.val.orderEmbOfFin s.property).injective (congrArg (fun x : X => x.val i) he)
    subst h
    rfl
  have hsurj : Function.Surjective enc := by
    intro x
    have hc : (wordRange x.val).card ≤ 4 := by
      unfold wordRange
      simpa using (Finset.card_image_le (s := Finset.univ) (f := x.val))
    let k : Fin 5 := ⟨(wordRange x.val).card, by omega⟩
    let s : Sized α k.val := ⟨wordRange x.val, rfl⟩
    let e := s.val.orderEmbOfFin s.property
    have hx (i : Fin 4) : ∃ j, e j = x.val i := by
      change x.val i ∈ Set.range (s.val.orderEmbOfFin s.property)
      rw [Finset.range_orderEmbOfFin]
      exact (memWordRange _ _).mpr ⟨i, rfl⟩
    choose g hg using hx
    have he : e ∘ g = x.val := funext hg
    have hgs : Function.Surjective g := by
      intro j
      have hj : e j ∈ wordRange x.val := s.val.orderEmbOfFin_mem s.property j
      obtain ⟨i, hi⟩ := (memWordRange _ _).mp hj
      exact ⟨i, e.injective ((hg i).trans hi)⟩
    have hgp : p g := (hp e g).mp (he.symm ▸ x.property)
    exact ⟨⟨k, s, ⟨g, hgs, hgp⟩⟩, Subtype.ext he⟩
  let (k : Fin 5) : Fintype (Sized α k.val) := Fintype.ofFinite _
  calc
    Nat.card X = Nat.card T := Nat.card_congr (Equiv.ofBijective enc ⟨hinj, hsurj⟩).symm
    _ = ∑ k : Fin 5, ∑ _s : Sized α k.val, Nat.card (Ranked p k.val) := by
      unfold T
      rw [Nat.card_sigma]
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.card_sigma]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ,
        Fintype.card_eq_nat_card, cardSized]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma squareCoeffs : ∀ k : Fin 5, squareCoeff k = ![0, 0, 2, 12, 24] k := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma roundCoeffs : ∀ k : Fin 5, roundCoeff k = ![0, 0, 0, 2, 3] k := by
  decide

lemma cardSquare {α : Type} [Fintype α] [LinearOrder α] :
    Nat.card {f : Fin 4 → α // Square f} =
      2 * (Fintype.card α).choose 2 + 12 * (Fintype.card α).choose 3 +
        24 * (Fintype.card α).choose 4 := by
  rw [cardWords (@Square) (@squareEmbed)]
  have hc (k : Fin 5) : Nat.card (Ranked (@Square) k.val) = ![0, 0, 2, 12, 24] k :=
    Nat.card_eq_fintype_card.trans (squareCoeffs k)
  simp only [hc, Fin.sum_univ_five]
  let n := Fintype.card α
  change n.choose 0 * 0 + n.choose 1 * 0 + n.choose 2 * 2 + n.choose 3 * 12 +
    n.choose 4 * 24 = _
  ring

lemma cardRound {α : Type} [Fintype α] [LinearOrder α] :
    Nat.card {f : Fin 4 → α // Round f} =
      2 * (Fintype.card α).choose 3 + 3 * (Fintype.card α).choose 4 := by
  rw [cardWords (@Round) (@roundEmbed)]
  have hc (k : Fin 5) : Nat.card (Ranked (@Round) k.val) = ![0, 0, 0, 2, 3] k :=
    Nat.card_eq_fintype_card.trans (roundCoeffs k)
  simp only [hc, Fin.sum_univ_five]
  let n := Fintype.card α
  change n.choose 0 * 0 + n.choose 1 * 0 + n.choose 2 * 0 + n.choose 3 * 2 +
    n.choose 4 * 3 = _
  ring

lemma cardLocal {m d : ℕ} (S : Support m d) :
    Nat.card (LocalCircuit d S.val) = d + 2 := by
  let erase : ↥S.val → LocalCircuit d S.val := fun x =>
    ⟨S.val.erase x, Finset.erase_subset _ _, by
      rw [Finset.card_erase_of_mem x.property, S.property]
      omega⟩
  have hi : Function.Injective erase := by
    intro x y he
    have h : S.val.erase x = S.val.erase y := congrArg Subtype.val he
    apply Subtype.ext
    by_contra hne
    have hx : (x : Fin m) ∈ S.val.erase y := Finset.mem_erase.mpr ⟨hne, x.property⟩
    rw [← h] at hx
    exact (Finset.mem_erase.mp hx).1 rfl
  have hs : Function.Surjective erase := by
    intro U
    have hc : (S.val \ U.val).card = 1 := by
      rw [Finset.card_sdiff_of_subset U.property.1, S.property, U.property.2]
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
    have hxS : x ∈ S.val := by
      have hx' : x ∈ S.val \ U.val := by rw [hx]; simp
      exact (Finset.mem_sdiff.mp hx').1
    refine ⟨⟨x, hxS⟩, Subtype.ext ?_⟩
    change S.val.erase x = U.val
    rw [← Finset.sdiff_singleton_eq_erase, ← hx,
      Finset.sdiff_sdiff_eq_self U.property.1]
  rw [← Nat.card_congr (Equiv.ofBijective erase ⟨hi, hs⟩),
    Nat.card_eq_fintype_card, Fintype.card_coe]
  exact S.property

lemma cardFamilies {ι : Type} [Fintype ι] (β : ι → Type) [∀ i, Finite (β i)] (n : ℕ)
    (h : ∀ i, Nat.card (β i) = n) :
    Nat.card (Σ i, β i) = Nat.card ι * n := by
  rw [Nat.card_sigma, Finset.sum_const_nat (fun i _ => h i), Finset.card_univ,
    Nat.card_eq_fintype_card]

end OMAMo237441

open OMAMo237441

theorem OMA.solution : type_of% @OMA.S_mo_237441.main := by
  intro m d _ key hk
  let supportFintype : Fintype (Support m d) := Fintype.ofFinite _
  have hs : Nat.card (Support m d) = m.choose (d + 2) := by
    simpa only [Fintype.card_fin] using cardSized (Fin m) (d + 2)
  have localCounts (S : Support m d) :
      Nat.card {f : Fin 4 → LocalCircuit d S.val //
        f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3} =
        2 * (d + 2).choose 2 + 12 * (d + 2).choose 3 + 24 * (d + 2).choose 4 ∧
      Nat.card {f : Fin 4 → LocalCircuit d S.val //
        key (f 0).val < key (f 1).val ∧ key (f 2).val < key (f 3).val ∧
        key (f 0).val < key (f 2).val} =
        2 * (d + 2).choose 3 + 3 * (d + 2).choose 4 := by
    let circuitOrder : LinearOrder (LocalCircuit d S.val) :=
      LinearOrder.lift' (fun c => key c.val) (fun _ _ h => Subtype.ext (hk h))
    let circuitFintype : Fintype (LocalCircuit d S.val) := Fintype.ofFinite _
    have hn : Fintype.card (LocalCircuit d S.val) = d + 2 :=
      Fintype.card_eq_nat_card.trans (cardLocal S)
    constructor
    · change Nat.card {f : Fin 4 → LocalCircuit d S.val // Square f} = _
      rw [cardSquare, hn]
    · change Nat.card {f : Fin 4 → LocalCircuit d S.val // Round f} = _
      rw [cardRound, hn]
  constructor
  · unfold SquareSymbols
    rw [cardFamilies _ _ (fun S => (localCounts S).1), hs]
  · unfold RoundSymbols
    rw [cardFamilies _ _ (fun S => (localCounts S).2), hs]
