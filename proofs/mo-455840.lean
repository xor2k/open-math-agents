import OMAStatements.S_mo_455840
import Mathlib

namespace OMA.S_mo_455840_aux

def SS : List (List (Fin 4)) := [[0, 1, 1, 2, 1], [0, 1, 1, 2, 2], [0, 1, 1, 2, 3], [0, 1, 2, 3, 0], [0, 1, 3, 0, 2], [0, 2, 3, 0, 1], [0, 3, 0, 2, 3], [1, 1, 2, 1, 2], [1, 1, 2, 2, 3], [1, 1, 2, 3, 0], [1, 2, 1, 2, 3], [1, 2, 2, 3, 0], [1, 2, 3, 0, 1], [1, 2, 3, 0, 2], [1, 2, 3, 0, 3], [1, 3, 0, 2, 3], [2, 1, 2, 3, 0], [2, 2, 3, 0, 1], [2, 3, 0, 1, 1], [2, 3, 0, 1, 2], [2, 3, 0, 1, 3], [2, 3, 0, 2, 3], [2, 3, 0, 3, 0], [3, 0, 1, 1, 2], [3, 0, 1, 2, 3], [3, 0, 1, 3, 0], [3, 0, 2, 3, 0], [3, 0, 3, 0, 2]]

def im (w : List (Fin 4)) : List (Fin 4) :=
  w.flatMap (fun x => [OMA.S_mo_455840.sub x 0, OMA.S_mo_455840.sub x 1])

lemma closure_ok : ∀ w ∈ SS, ((im (w.take 3)).drop 0).take 5 ∈ SS ∧ ((im (w.take 3)).drop 1).take 5 ∈ SS := by
  decide +kernel

lemma claim_ok : ∀ w ∈ SS, ∀ w' ∈ SS, ∀ p < 2, ∀ p' < 2,
    (∀ k < 8, (im w).getD (p + k) 0 = (im w').getD (p' + k) 0) → p = p' ∧ w.getD 0 0 = w'.getD 0 0 := by
  decide +kernel

lemma stream (u : ℕ → Fin 4) (h0 : ∀ n, u (2 * n) = OMA.S_mo_455840.sub (u n) 0)
    (h1 : ∀ n, u (2 * n + 1) = OMA.S_mo_455840.sub (u n) 1) (q t : ℕ) (ht : t < 10) :
    u (2 * q + t) = (im [u q, u (q + 1), u (q + 2), u (q + 3), u (q + 4)]).getD t 0 := by
  have a0 := h0 q
  have a1 := h1 q
  have a2 := h0 (q + 1)
  have a3 := h1 (q + 1)
  have a4 := h0 (q + 2)
  have a5 := h1 (q + 2)
  have a6 := h0 (q + 3)
  have a7 := h1 (q + 3)
  have a8 := h0 (q + 4)
  have a9 := h1 (q + 4)
  have e2 : 2 * (q + 1) = 2 * q + 2 := by ring
  have e4 : 2 * (q + 2) = 2 * q + 4 := by ring
  have e6 : 2 * (q + 3) = 2 * q + 6 := by ring
  have e8 : 2 * (q + 4) = 2 * q + 8 := by ring
  rw [e2] at a2 a3
  rw [e4] at a4 a5
  rw [e6] at a6 a7
  rw [e8] at a8 a9
  interval_cases t <;> simp [im, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]

lemma inv (u : ℕ → Fin 4) (h0 : ∀ n, u (2 * n) = OMA.S_mo_455840.sub (u n) 0)
    (h1 : ∀ n, u (2 * n + 1) = OMA.S_mo_455840.sub (u n) 1) :
    ∀ n, [u n, u (n + 1), u (n + 2), u (n + 3), u (n + 4)] ∈ SS := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n = 0
    · subst hn
      have b0 := h0 0
      have b1 := h1 0
      have b2 := h0 1
      have b3 := h1 1
      have b4 := h0 2
      simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one] at b0 b1 b2 b3 b4
      have c : u 0 = 0 ∨ u 0 = 1 := by
        generalize u 0 = x at b0
        revert x; decide
      rcases c with c | c
      · rw [c] at b0 b1
        have : u 1 = 1 := by rw [b1]; rfl
        rw [this] at b2 b3
        have h2 : u 2 = 1 := by rw [b2]; rfl
        have h3 : u 3 = 2 := by rw [b3]; rfl
        rw [h2] at b4
        have h4 : u 4 = 1 := by rw [b4]; rfl
        simp only [Nat.zero_add, c, this, h2, h3, h4]
        decide
      · rw [c] at b0 b1
        have : u 1 = 2 := by rw [b1]; rfl
        rw [this] at b2 b3
        have h2 : u 2 = 3 := by rw [b2]; rfl
        have h3 : u 3 = 0 := by rw [b3]; rfl
        rw [h2] at b4
        have h4 : u 4 = 2 := by rw [b4]; rfl
        simp only [Nat.zero_add, c, this, h2, h3, h4]
        decide
    · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
      · have hm : m < 2 * m := by omega
        have ih' := ih m hm
        have := (closure_ok _ ih').1
        have a0 := h0 m
        have a1 := h1 m
        have a2 := h0 (m + 1)
        have a3 := h1 (m + 1)
        have a4 := h0 (m + 2)
        have e2 : 2 * (m + 1) = 2 * m + 2 := by ring
        have e4 : 2 * (m + 2) = 2 * m + 4 := by ring
        rw [e2] at a2 a3
        rw [e4] at a4
        convert this using 1
        simp [im, a0, a1, a2, a3, a4]
      · have hm : m < 2 * m + 1 := by omega
        have ih' := ih m hm
        have := (closure_ok _ ih').2
        have a1 := h1 m
        have a2 := h0 (m + 1)
        have a3 := h1 (m + 1)
        have a4 := h0 (m + 2)
        have a5 := h1 (m + 2)
        have e2 : 2 * (m + 1) = 2 * m + 2 := by ring
        have e4 : 2 * (m + 2) = 2 * m + 4 := by ring
        rw [e2] at a2 a3
        rw [e4] at a4 a5
        convert this using 1
        simp [im, a1, a2, a3, a4, a5]

end OMA.S_mo_455840_aux

theorem OMA.solution : type_of% @OMA.S_mo_455840.main := by
  intro u h0 h1 i j hw
  open OMA.S_mo_455840_aux in
  have hi : ∀ k < 8, u (i + k) = (im [u (i / 2), u (i / 2 + 1), u (i / 2 + 2), u (i / 2 + 3), u (i / 2 + 4)]).getD (i % 2 + k) 0 := by
    intro k hk
    have := stream u h0 h1 (i / 2) (i % 2 + k) (by omega)
    rw [← this]; congr 1; omega
  open OMA.S_mo_455840_aux in
  have hj : ∀ k < 8, u (j + k) = (im [u (j / 2), u (j / 2 + 1), u (j / 2 + 2), u (j / 2 + 3), u (j / 2 + 4)]).getD (j % 2 + k) 0 := by
    intro k hk
    have := stream u h0 h1 (j / 2) (j % 2 + k) (by omega)
    rw [← this]; congr 1; omega
  have := OMA.S_mo_455840_aux.claim_ok _ (OMA.S_mo_455840_aux.inv u h0 h1 (i / 2)) _
    (OMA.S_mo_455840_aux.inv u h0 h1 (j / 2)) (i % 2) (by omega) (j % 2) (by omega)
    (fun k hk => by rw [← hi k hk, ← hj k hk]; exact hw k hk)
  simpa using this
