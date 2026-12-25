import OMAStatements.S_mo_499987

namespace OMA.S_mo_499987.Sol2

open OMA.S_mo_499987

theorem bB {L : Type} [AddCommGroup L] (B : L →+ L →+ ℤ) (x y : L × ℤ) :
    blowB B x y = B x.1 y.1 - x.2 * y.2 := rfl

theorem bDc {L : Type} [AddCommGroup L] {n : ℕ} (D : Fin n → L) (S : Finset (Fin n)) (i : Fin n) :
    blowD D S (Fin.castSucc i) = (D i, if i ∈ S then -1 else 0) := by
  simp [blowD]

theorem bDl {L : Type} [AddCommGroup L] {n : ℕ} (D : Fin n → L) (S : Finset (Fin n)) :
    blowD D S (Fin.last n) = (0, 1) := by
  simp [blowD]

theorem p1 (L : Type) [AddCommGroup L] (B : L →+ L →+ ℤ) (K : L) (z : ℤ) (n : ℕ)
    (D : Fin n → L) (S : Finset (Fin n)) :
    chiRen (blowB B) (K, 1) z 2 0 0 (blowD D S) = chiRen B K z 2 0 0 D := by
  unfold chiRen
  rw [Fin.sum_univ_castSucc]
  simp only [bDc, bDl, bB]
  have : ∀ i : Fin n, (-(((B (D i) (D i) - (if i ∈ S then -1 else 0) * (if i ∈ S then -1 else 0) : ℤ) : ℚ)
      + ((B K (D i) - 1 * (if i ∈ S then -1 else 0) : ℤ) : ℚ)) / 2)
      = (-((B (D i) (D i) : ℚ) + B K (D i)) / 2) := by
    intro i
    split_ifs <;> push_cast <;> ring
  simp only [this]
  push_cast
  simp
  ring

theorem p2 (a b c : ℤ)
    (H : ∀ (L : Type) [AddCommGroup L] (B : L →+ L →+ ℤ), (∀ x y, B x y = B y x) →
        ∀ (K : L) (z : ℤ) (n : ℕ) (D : Fin n → L) (S : Finset (Fin n)), S.card = 1 ∨ S.card = 2 →
          chiRen (blowB B) (K, 1) z a b c (blowD D S) = chiRen B K z a b c D) :
    b = 0 ∧ a + c = 2 := by
  have h1 := H Unit 0 (fun _ _ => rfl) () 0 1 (fun _ => ()) {0} (Or.inl rfl)
  have h2 := H Unit 0 (fun _ _ => rfl) () 0 2 (fun _ => ()) Finset.univ (Or.inr rfl)
  simp [chiRen, Fin.sum_univ_succ, bB, blowD, Fin.snoc] at h1 h2
  constructor
  · have : (b : ℚ) = 0 := by linarith
    exact_mod_cast this
  · have : (a : ℚ) + c = 2 := by linarith
    exact_mod_cast this

end OMA.S_mo_499987.Sol2

open OMA.S_mo_499987.Sol2 in
theorem OMA.solution : type_of% @OMA.S_mo_499987.main := by
  refine ⟨fun L _ B _ K z n D S _ => ⟨p1 L B K z n D S, ?_⟩, p2⟩
  simp [OMA.S_mo_499987.blowD, Fin.sum_univ_castSucc, Prod.fst_sum]
