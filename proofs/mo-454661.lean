import OMAStatements.S_mo_454661

open OMA.S_mo_454661

private def mo454661a : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 2 * Equiv.swap 0 1

private def mo454661b : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 2 3

private def mo454661walk : List Bool → Fin 4 → Fin 4
  | [], x => x
  | b :: w, x => mo454661walk w (if b then mo454661b x else mo454661a x)

private def mo454661words : List (List Bool) :=
  [[], [false], [true], [false, false], [false, true], [true, false],
    [false, false, true], [false, true, false], [true, false, false],
    [true, false, true], [false, false, true, false], [false, true, false, false]]

private lemma mo454661reach :
    ∀ x y u v : Fin 4, (x = y ↔ u = v) →
      mo454661words.any
        (fun w => decide (mo454661walk w x = u ∧ mo454661walk w y = v)) = true := by
  decide

private lemma mo454661preserve (R : Fin 4 → Fin 4 → Prop)
    (ha : ∀ x y, R x y → R (mo454661a x) (mo454661a y))
    (hb : ∀ x y, R x y → R (mo454661b x) (mo454661b y)) :
    ∀ w x y, R x y → R (mo454661walk w x) (mo454661walk w y) := by
  intro w
  induction w with
  | nil => exact fun x y h => h
  | cons b w ih =>
    intro x y h
    cases b
    · exact ih _ _ (ha x y h)
    · exact ih _ _ (hb x y h)

private lemma mo454661all (R : Fin 4 → Fin 4 → Prop)
    (ha : ∀ x y, R x y → R (mo454661a x) (mo454661a y))
    (hb : ∀ x y, R x y → R (mo454661b x) (mo454661b y)) :
    ∀ (f : Equiv.Perm (Fin 4)) x y, R x y → R (f x) (f y) := by
  intro f x y h
  have hr := mo454661reach x y (f x) (f y) (f.injective.eq_iff.symm)
  obtain ⟨w, _, hw⟩ := List.any_eq_true.mp hr
  obtain ⟨hx, hy⟩ := of_decide_eq_true hw
  simpa only [hx, hy] using mo454661preserve R ha hb w x y h

theorem OMA.solution : type_of% @OMA.S_mo_454661.main := by
  refine ⟨mo454661all, ?_⟩
  intro hall
  let H : Subgroup (Equiv.Perm (Fin 4)) := Equiv.Perm.sign.ker
  obtain ⟨R, hR⟩ := hall 4 H
  have ha : mo454661a ∈ H := by
    change Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 0 1) = 1
    rw [map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]
    decide
  have hb : mo454661b ∈ H := by
    change Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) = 1
    rw [map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
    decide
  have hs : Equiv.swap (0 : Fin 4) 1 ∈ H :=
    (hR _).mpr (mo454661all R ((hR _).mp ha) ((hR _).mp hb) _)
  change Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) = 1 at hs
  rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)] at hs
  exact (by decide : (-1 : ℤˣ) ≠ 1) hs
