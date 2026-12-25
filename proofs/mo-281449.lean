import OMAStatements.S_mo_281449

/-!
Source: https://mathoverflow.net/questions/281449
Credit: @Kay0k1

Structural connection between the Big Five subsystems of second-order arithmetic
(omega-models closed under reducibility, join, and jump operators) and
computational-complexity degree ideals (preorders with least upper bound join).

For any reduction structure (alpha, le, join, bot, jump) modeling Turing
reducibility with jump (or polynomial-time reducibility for RCA-like ideals):
1. Join characterization: in every RCA-model M, x in M and y in M iff join x y in M.
2. Minimal RCA-model: the principal ideal down(bot) is the unique minimal RCA-model.
3. Strict separation RCA < ACA: no principal ideal down(g) is an ACA-model
   (since jump g lies outside down(g)), and in particular down(bot) is not ACA.
4. Non-collapsing arithmetical hierarchy: every ACA-model contains all finite
   jump iterates jump^[n](bot), and le (jump^[m] bot) (jump^[n] bot) iff m <= n.
5. Non-vacuous witness: there exists a concrete reduction structure with an
   explicit RCA-model that is not ACA and an explicit ACA-model.
-/

private lemma le_jump_iter {α : Type} (S : OMA.S_mo_281449.RedStruct α) (x : α) (k : ℕ) :
    S.le x (S.jump^[k] x) := by
  induction k with
  | zero => exact S.le_refl x
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact S.le_trans ih (S.le_jump _)

private lemma jump_iter_mono {α : Type} (S : OMA.S_mo_281449.RedStruct α) {m n : ℕ}
    (hmn : m ≤ n) : S.le (S.jump^[m] S.bot) (S.jump^[n] S.bot) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact le_jump_iter S (S.jump^[m] S.bot) k

theorem OMA.solution : type_of% @OMA.S_mo_281449.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α S M ⟨_, hdown, hjoin⟩ x y
    constructor
    · rintro ⟨hx, hy⟩
      exact hjoin hx hy
    · intro hxy
      exact ⟨hdown (S.le_join_left x y) hxy, hdown (S.le_join_right x y) hxy⟩
  · intro α S
    constructor
    · refine ⟨S.le_refl S.bot, ?_, ?_⟩
      · intro x y hxy hy
        exact S.le_trans hxy hy
      · intro x y hx hy
        exact S.join_le hx hy
    · intro M ⟨hbot, hdown, _⟩ x hx
      exact hdown hx hbot
  · intro α S g ⟨_, hjump⟩
    have hg : g ∈ OMA.S_mo_281449.down S g := S.le_refl g
    exact S.not_jump_le g (hjump hg)
  · intro α S M ⟨⟨hbot, _, _⟩, hjump⟩
    constructor
    · intro n
      induction n with
      | zero => simpa using hbot
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hjump ih
    · intro m n
      constructor
      · intro hle
        by_contra hgt
        have hnm : n + 1 ≤ m := by omega
        have h1 : S.le (S.jump (S.jump^[n] S.bot)) (S.jump^[m] S.bot) := by
          rw [← Function.iterate_succ_apply' S.jump n S.bot]
          exact jump_iter_mono S hnm
        exact S.not_jump_le (S.jump^[n] S.bot) (S.le_trans h1 hle)
      · exact jump_iter_mono S
  · let S : OMA.S_mo_281449.RedStruct ℕ := {
      le := (· ≤ ·)
      join := max
      bot := 0
      jump := Nat.succ
      le_refl := le_refl
      le_trans := le_trans
      le_bot := Nat.zero_le
      le_join_left := le_max_left
      le_join_right := le_max_right
      join_le := max_le
      le_jump := Nat.le_succ
      not_jump_le := fun x h => by omega
    }
    refine ⟨ℕ, S, ?_, ?_, ?_⟩
    · refine ⟨Nat.le_refl 0, fun hxy hy => Nat.le_trans hxy hy, fun hx hy => Nat.max_le.mpr ⟨hx, hy⟩⟩
    · intro ⟨_, hjump⟩
      exact S.not_jump_le 0 (hjump (Nat.le_refl 0))
    · exact ⟨⟨trivial, fun _ _ => trivial, fun _ _ => trivial⟩, fun _ => trivial⟩
