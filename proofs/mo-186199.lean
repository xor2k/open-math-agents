import OMAStatements.S_mo_186199
import Mathlib

namespace OMA.S_mo_186199

def mn {n : ℕ} (t : I n → ℕ) : ℕ := Finset.univ.inf' Finset.univ_nonempty t

lemma mn_le {n : ℕ} (t : I n → ℕ) (i : I n) : mn t ≤ t i :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma mn_ex {n : ℕ} (t : I n → ℕ) : ∃ j, mn t = t j := by
  obtain ⟨j, _, h⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := I n)) t
  exact ⟨j, h⟩

lemma le_bound {n : ℕ} (d : I n → I n → ℕ) (i j : I n) : d i j ≤ bound d :=
  Finset.le_sup (f := fun p : I n × I n => d p.1 p.2) (Finset.mem_univ (i, j))

lemma norm_lt {n : ℕ} (d : I n → I n → ℕ) (t : GoodCoord d) (i : I n) :
    t.1 i - mn t.1 < bound d + 1 := by
  obtain ⟨j, hj⟩ := mn_ex t.1
  have := (t.2 i j).1
  have := le_bound d i j
  omega

def F {n : ℕ} (d : I n → I n → ℕ) (t : GoodCoord d) : Board d :=
  fun i => ⟨t.1 i - mn t.1, norm_lt d t i⟩

lemma F_adm {n : ℕ} (d : I n → I n → ℕ) (t : GoodCoord d) : Admissible d (F d t) := by
  refine ⟨?_, ?_⟩
  · intro i j
    have h := t.2 i j
    have := mn_le t.1 i
    have := mn_le t.1 j
    simp only [F]
    omega
  · obtain ⟨j, hj⟩ := mn_ex t.1
    exact ⟨j, by simp [F, hj]⟩

lemma mn_shift {n : ℕ} (t u : I n → ℕ) (c : ℤ) (h : ∀ i, (t i : ℤ) = u i + c) :
    (mn t : ℤ) = mn u + c := by
  obtain ⟨j0, h0⟩ := mn_ex t
  obtain ⟨j1, h1⟩ := mn_ex u
  have a := mn_le t j1
  have b := mn_le u j0
  have c0 := h j0
  have c1 := h j1
  omega

lemma F_eq_iff {n : ℕ} (d : I n → I n → ℕ) (t u : GoodCoord d) :
    F d t = F d u ↔ (shiftSetoid d).r t u := by
  constructor
  · intro h
    refine ⟨(mn t.1 : ℤ) - mn u.1, fun i => ?_⟩
    have := congrArg (fun v => (v i).val) h
    simp only [F] at this
    have := mn_le t.1 i
    have := mn_le u.1 i
    omega
  · rintro ⟨c, hc⟩
    funext i
    apply Fin.ext
    have := mn_shift t.1 u.1 c hc
    have := hc i
    have := mn_le t.1 i
    have := mn_le u.1 i
    simp only [F]
    omega

theorem sol : ∀ (n : ℕ) (d : I n → I n → ℕ),
      (∀ i, d i i = 0) →
      (∀ i j, d i j = d j i) →
      (∀ i j k, d i k ≤ d i j + d j k) →
      Nat.card (Quotient (shiftSetoid d)) = answer d := by
  intro n d _ _ _
  classical
  let G : Quotient (shiftSetoid d) → {v : Board d // Admissible d v} :=
    Quotient.lift (fun t => ⟨F d t, F_adm d t⟩) (fun a b h => Subtype.ext ((F_eq_iff d a b).2 h))
  have hG : Function.Bijective G := by
    constructor
    · intro x y
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      intro h
      apply Quotient.sound
      exact (F_eq_iff d _ _).1 (congrArg Subtype.val h)
    · rintro ⟨v, hv, j, hj⟩
      refine ⟨Quotient.mk _ ⟨fun i => (v i).val, hv⟩, ?_⟩
      apply Subtype.ext
      funext i
      apply Fin.ext
      have : mn (fun i => (v i).val) = 0 := by
        apply Nat.eq_zero_of_le_zero
        calc mn (fun i => (v i).val) ≤ (v j).val := mn_le _ j
          _ = 0 := hj
      show (v i).val - mn (fun i => (v i).val) = (v i).val
      omega
  rw [Nat.card_congr (Equiv.ofBijective G hG), Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold answer
  congr

end OMA.S_mo_186199

theorem OMA.solution : type_of% @OMA.S_mo_186199.main := OMA.S_mo_186199.sol
