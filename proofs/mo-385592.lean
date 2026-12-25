import OMAStatements.S_mo_385592
import Mathlib

namespace OMA_Helpers

open OMA.S_mo_385592

lemma exists_idx {X : Type} (f : ℕ → X) (l : List X) (h : ∀ x ∈ l, x ∈ Set.range f) :
    ∃ L : List ℕ, L.map f = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a t ih =>
    obtain ⟨L, hL⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨i, hi⟩ := h a List.mem_cons_self
    exact ⟨i :: L, by simp [hi, hL]⟩

lemma exists_bound (L : List ℕ) : ∃ B, ∀ i ∈ L, i < B := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a t ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨a + B + 1, fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with h | h
    · omega
    · have := hB i h
      omega

/-- One player can force the set of moves to be closed under a given function. -/
lemma force_closed {X : Type} [Nonempty X] (F : List X → X) (p : ℕ) (hp : p < 2) :
    ∃ σ : List X → X, ∀ f : ℕ → X,
      (∀ n, f (2 * n + p) = σ (history f (2 * n + p))) →
      ∀ l : List X, (∀ x ∈ l, x ∈ Set.range f) → F l ∈ Set.range f := by
  classical
  refine ⟨fun h => F ((((Encodable.decode (Nat.unpair (h.length / 2)).1 : Option (List ℕ)).getD
    []).map (fun i => h.getD i (Classical.arbitrary X)))), fun f hf l hl => ?_⟩
  obtain ⟨L, rfl⟩ := exists_idx f l hl
  obtain ⟨B, hB⟩ := exists_bound L
  refine ⟨2 * Nat.pair (Encodable.encode L) B + p, ?_⟩
  have hle : B ≤ Nat.pair (Encodable.encode L) B := Nat.right_le_pair _ _
  rw [hf]
  have hlen : (history f (2 * Nat.pair (Encodable.encode L) B + p)).length / 2
      = Nat.pair (Encodable.encode L) B := by
    simp only [history, List.length_map, List.length_range]
    omega
  simp only [hlen, Nat.unpair_pair, Encodable.encodek, Option.getD_some]
  congr 1
  apply List.map_congr_left
  intro i hi
  have h1 := hB i hi
  have h2 : i < 2 * Nat.pair (Encodable.encode L) B + p := by omega
  simp [history, List.getD_eq_getElem?_getD, h2]

/-- Any countable nonempty set closed under a strategy is the set of moves of a play. -/
lemma realize {X : Type} (σ : List X → X) (p : ℕ) (hp : p < 2) (M : Set X)
    (hc : M.Countable) (hne : M.Nonempty)
    (hM : ∀ l : List X, (∀ x ∈ l, x ∈ M) → σ l ∈ M) :
    ∃ f : ℕ → X, (∀ n, f (2 * n + p) = σ (history f (2 * n + p))) ∧ Set.range f = M := by
  obtain ⟨m, rfl⟩ := hc.exists_eq_range hne
  let next : List X → X := fun h => if h.length % 2 = p then σ h else m (h.length / 2)
  let g : ℕ → List X := fun n => Nat.rec [] (fun _ h => h ++ [next h]) n
  let f : ℕ → X := fun n => next (g n)
  have hg : ∀ n, g n = history f n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have h1 : g (n + 1) = g n ++ [f n] := rfl
      rw [h1, ih]
      simp [history, List.range_succ]
  have hf : ∀ n, f n = if n % 2 = p then σ (history f n) else m (n / 2) := by
    intro n
    have h1 : f n = next (history f n) := by rw [← hg]
    have h2 : (history f n).length = n := by simp [history]
    rw [h1]
    simp only [next, h2]
  refine ⟨f, fun n => ?_, ?_⟩
  · rw [hf, if_pos (by omega)]
  · apply Set.Subset.antisymm
    · rintro _ ⟨n, rfl⟩
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rw [hf]
        split_ifs
        · apply hM
          intro x hx
          simp only [history, List.mem_map, List.mem_range] at hx
          obtain ⟨i, hi, rfl⟩ := hx
          exact ih i hi
        · exact ⟨_, rfl⟩
    · rintro _ ⟨n, rfl⟩
      refine ⟨2 * n + (1 - p), ?_⟩
      rw [hf, if_neg (by omega)]
      congr 1
      omega

lemma club_iff {X : Type} [Nonempty X] (A : Set (Set X)) (p : ℕ) (hp : p < 2) :
    (∃ σ : List X → X, ∀ f : ℕ → X,
      (∀ n, f (2 * n + p) = σ (history f (2 * n + p))) → Set.range f ∈ A) ↔
    ContainsClub A := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, fun M hc hne hM => ?_⟩
    obtain ⟨f, hf, rfl⟩ := realize σ p hp M hc hne hM
    exact hσ f hf
  · rintro ⟨F, hF⟩
    obtain ⟨σ, hσ⟩ := force_closed F p hp
    exact ⟨σ, fun f hf => hF _ (Set.countable_range f) (Set.range_nonempty f) (hσ f hf)⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_385592.main := by
  intro X _ A
  have h1 : OMA.S_mo_385592.IWins A ↔ OMA.S_mo_385592.ContainsClub A :=
    OMA_Helpers.club_iff A 0 (by norm_num)
  have h2 : OMA.S_mo_385592.IIWins A ↔ OMA.S_mo_385592.ContainsClub Aᶜ :=
    OMA_Helpers.club_iff Aᶜ 1 (by norm_num)
  exact ⟨h1, h2, or_congr h1 h2⟩
