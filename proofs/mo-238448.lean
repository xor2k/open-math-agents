import OMAStatements.S_mo_238448
import Mathlib

open OMA.S_mo_238448

private lemma third_private {n m : ℕ} {s t : Fin m → Fin n} {e f : Edge n m}
    (h : third s t e = .inr f) : e = f := by
  rcases e with ⟨v, j⟩ | ⟨v, j, b⟩
  · simp only [third] at h
    split at h
    · split at h
      · cases h
      · simpa using h
    · simpa using h
  · simpa [third] using h

private lemma third_public {n m : ℕ} {s t : Fin m → Fin n} {e : Edge n m} {i : Fin m}
    (h : third s t e = .inl i) :
    ∃ v, e = .inl (v, i.castSucc) ∧ (v = s i ∨ v = t i) := by
  rcases e with ⟨v, j⟩ | ⟨v, j, b⟩
  · simp only [third] at h
    split at h
    next hj =>
      split at h
      next hv =>
        have hi : (⟨j.val, hj⟩ : Fin m) = i := Sum.inl.inj h
        have hji : j = i.castSucc := Fin.ext (congrArg (fun x : Fin m => x.val) hi)
        exact ⟨v, by rw [hji], hi ▸ hv⟩
      · cases h
    · cases h
  · cases h

private lemma third_at_endpoint {n m : ℕ} {s t : Fin m → Fin n} (i : Fin m) {v : Fin n}
    (hv : v = s i ∨ v = t i) : third s t (.inl (v, i.castSucc)) = .inl i := by
  simp [third, i.isLt, hv]

private def auxiliaryColour (a : Fin 3) (b : Bool) : Fin 3 :=
  if b then a + 2 else a + 1

private lemma colour_ne_auxiliary : ∀ (a : Fin 3) (b : Bool), a ≠ auxiliaryColour a b := by
  decide

private lemma auxiliary_ne_auxiliary :
    ∀ (a : Fin 3) (b d : Bool), b ≠ d → auxiliaryColour a b ≠ auxiliaryColour a d := by
  decide

private def extendColour {n m : ℕ} (c : Fin n → Fin 3) : Edge n m → Fin 3
  | .inl (v, _) => c v
  | .inr (v, _, b) => auxiliaryColour (c v) b

private lemma extendColour_ne_of_first_or_second {n m : ℕ} (c : Fin n → Fin 3)
    {e f : Edge n m} (hne : e ≠ f) (h : first e = first f ∨ second e = second f) :
    extendColour c e ≠ extendColour c f := by
  rcases e with ⟨v, i⟩ | ⟨v, i, b⟩ <;> rcases f with ⟨w, j⟩ | ⟨w, j, d⟩
  · have heq : v = w ∧ i.val = j.val := by simpa [first, second] using h
    obtain ⟨rfl, hij⟩ := heq
    obtain rfl : i = j := Fin.ext hij
    exact (hne rfl).elim
  · have hvw : v = w := h.elim (congrArg Prod.fst) (congrArg Prod.fst)
    subst w
    exact colour_ne_auxiliary (c v) d
  · have hvw : v = w := h.elim (congrArg Prod.fst) (congrArg Prod.fst)
    subst w
    exact (colour_ne_auxiliary (c v) b).symm
  · have heq : v = w ∧ i.val = j.val := by simpa [first, second] using h
    obtain ⟨rfl, hij⟩ := heq
    obtain rfl : i = j := Fin.ext hij
    exact auxiliary_ne_auxiliary (c v) b d (fun hbd => hne (by rw [hbd]))

private lemma extendColour_ne_of_third {n m : ℕ} {s t : Fin m → Fin n}
    {c : Fin n → Fin 3} (hc : ∀ i, c (s i) ≠ c (t i)) {e f : Edge n m}
    (hne : e ≠ f) (h : third s t e = third s t f) : extendColour c e ≠ extendColour c f := by
  cases he : third s t e with
  | inl i =>
      obtain ⟨v, rfl, hv⟩ := third_public he
      obtain ⟨w, rfl, hw⟩ := third_public (h.symm.trans he)
      rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
      · exact (hne rfl).elim
      · exact hc i
      · exact (hc i).symm
      · exact (hne rfl).elim
  | inr g =>
      exact (hne ((third_private he).trans (third_private (h.symm.trans he)).symm)).elim

private lemma equal_of_two_avoided_colours :
    ∀ x y a b : Fin 3, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_238448.main := by
  intro n m k hk s t hst
  let j₀ : Fin k := ⟨0, by omega⟩
  let j₁ : Fin k := ⟨1, by omega⟩
  let j₂ : Fin k := ⟨2, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro e f h
    have h₀ : first e = first f := by simpa [coord, j₀] using congrFun h j₀
    have h₁ : second e = second f := by simpa [coord, j₁] using congrFun h j₁
    have h₂ : third s t e = third s t f := by simpa [coord, j₂] using congrFun h j₂
    rcases e with ⟨v, i⟩ | ⟨v, i, b⟩ <;> rcases f with ⟨w, j⟩ | ⟨w, j, d⟩
    · simp only [first, Prod.mk.injEq] at h₀
      obtain ⟨rfl, hij⟩ := h₀
      obtain rfl : i = j := Fin.ext hij
      rfl
    · simp only [first, second, Prod.mk.injEq] at h₀ h₁
      omega
    · simp only [first, second, Prod.mk.injEq] at h₀ h₁
      omega
    · simpa [third] using h₂
  · simp [Edge]
    ring
  · constructor
    · rintro ⟨c, hc⟩
      refine ⟨extendColour c, fun e f hne ⟨j, h⟩ => ?_⟩
      by_cases h₀ : j.val = 0
      · exact extendColour_ne_of_first_or_second c hne (.inl (by simpa [coord, h₀] using h))
      by_cases h₁ : j.val = 1
      · exact extendColour_ne_of_first_or_second c hne (.inr (by simpa [coord, h₀, h₁] using h))
      by_cases h₂ : j.val = 2
      · exact extendColour_ne_of_third hc hne (by simpa [coord, h₀, h₁, h₂] using h)
      exact (hne (by simpa [coord, h₀, h₁, h₂] using h)).elim
    · rintro ⟨c, hc⟩
      have neFirst {e f : Edge n m} (hne : e ≠ f) (h : first e = first f) : c e ≠ c f :=
        hc e f hne ⟨j₀, by simpa [coord, j₀] using h⟩
      have neSecond {e f : Edge n m} (hne : e ≠ f) (h : second e = second f) : c e ≠ c f :=
        hc e f hne ⟨j₁, by simpa [coord, j₁] using h⟩
      -- Consecutive edges of the chain both avoid the two auxiliary colours.
      have step (v : Fin n) (i : Fin m) :
          c (.inl (v, i.castSucc)) = c (.inl (v, i.succ)) := by
        let a : Edge n m := .inr (v, i, false)
        let b : Edge n m := .inr (v, i, true)
        have hab : c a ≠ c b := neSecond (by simp [a, b]) rfl
        exact equal_of_two_avoided_colours _ _ _ _ hab
          (neSecond (by simp [a]) rfl) (neSecond (by simp [b]) rfl)
          (neFirst (by simp [a]) rfl) (neFirst (by simp [b]) rfl)
      have chain (v : Fin n) (i : Fin (m + 1)) :
          c (.inl (v, i)) = c (.inl (v, 0)) := by
        induction i using Fin.induction with
        | zero => rfl
        | succ i ih => exact (step v i).symm.trans ih
      refine ⟨fun v => c (.inl (v, 0)), fun i => ?_⟩
      have hne : c (.inl (s i, i.castSucc)) ≠ c (.inl (t i, i.castSucc)) := by
        apply hc _ _ (by simpa using hst i)
        refine ⟨j₂, ?_⟩
        simp [coord, j₂, third_at_endpoint i (Or.inl rfl), third_at_endpoint i (Or.inr rfl)]
      simpa only [chain] using hne
