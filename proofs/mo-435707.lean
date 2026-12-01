import OMAStatements.S_mo_435707

namespace OMA.Mo435707

open Quiver OMA.S_mo_435707

private theorem not_finiteDimensional_of_cycle {V : Type*} [Quiver V] {a : V}
    (p : Path a a) (hp : p.length ≠ 0) : ¬ FiniteDimensional ℂ (PathSpace V) := by
  intro h
  let powers : ℕ → Path a a := Nat.rec Path.nil (fun _ q => q.comp p)
  have hlen (n : ℕ) : (powers n).length = n * p.length := by
    induction n with
    | zero => simp [powers]
    | succ n ih =>
      change ((powers n).comp p).length = (n + 1) * p.length
      rw [Path.length_comp, ih, Nat.succ_mul]
  have : Finite (Σ a b : V, Path a b) :=
    Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℂ))
  have : Finite ℕ := Finite.of_injective
    (fun n => (⟨a, a, powers n⟩ : Σ a b : V, Path a b)) (by
      intro n m heq
      have hl := congrArg (fun t : Σ a b : V, Path a b => t.2.2.length) heq
      change (powers n).length = (powers m).length at hl
      rw [hlen, hlen] at hl
      exact Nat.mul_right_cancel (Nat.pos_of_ne_zero hp) hl)
  exact not_finite ℕ

private theorem finiteDimensional_of_acyclic {V : Type*} [Finite V] [Quiver V]
    [∀ a b : V, Subsingleton (a ⟶ b)] (h : ∀ (a : V) (p : Path a a), p.length = 0) :
    FiniteDimensional ℂ (PathSpace V) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  -- The reversed vertex list is a chain for positive-length reachability.
  let R (x y : V) : Prop := ∃ q : Path y x, q.length ≠ 0
  let _ : Trans R R R := ⟨by
    rintro x y z ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨q.comp p, by simp only [Path.length_comp]; omega⟩⟩
  have nodup {a b : V} (p : Path a b) : (b :: p.toList).Nodup := by
    have hc : List.IsChain R (b :: p.toList) :=
      p.isChain_cons_toList_nonempty.imp (by
        rintro x y ⟨e⟩
        exact ⟨e.toPath, by simp⟩)
    refine hc.pairwise.imp ?_
    rintro x _ ⟨q, hq⟩ rfl
    exact hq (h x q)
  have (a b : V) : Finite (Path a b) :=
    Finite.of_injective (fun p : Path a b => (⟨b :: p.toList, nodup p⟩ : {l : List V // l.Nodup}))
      (fun p q heq => Path.toList_inj.mp (List.cons.inj (congrArg Subtype.val heq)).2)
  exact Finsupp.basisSingleOne.finiteDimensional_of_finite

private theorem same_square_edges : ∀ x y : Fin 4,
    (Nonempty (cyclicSquare.Hom x y) ∨ Nonempty (cyclicSquare.Hom y x)) ↔
    (Nonempty (orderedSquare.Hom x y) ∨ Nonempty (orderedSquare.Hom y x)) := by
  simp only [Quiver.Hom, nonempty_plift, nonempty_prop]
  decide

private theorem cyclic_square_infinite : ¬ FiniteDimensional ℂ (@PathSpace _ cyclicSquare) := by
  let _ : Quiver (Fin 4) := cyclicSquare
  have e01 : (0 : Fin 4) ⟶ 1 := ⟨by decide⟩
  have e12 : (1 : Fin 4) ⟶ 2 := ⟨by decide⟩
  have e23 : (2 : Fin 4) ⟶ 3 := ⟨by decide⟩
  have e30 : (3 : Fin 4) ⟶ 0 := ⟨by decide⟩
  exact not_finiteDimensional_of_cycle (((e01.toPath.cons e12).cons e23).cons e30) (by simp)

private theorem ordered_square_finite : FiniteDimensional ℂ (@PathSpace _ orderedSquare) := by
  let _ : Quiver (Fin 4) := orderedSquare
  have (a b : Fin 4) : Subsingleton (a ⟶ b) := inferInstanceAs (Subsingleton (PLift _))
  have hlen {a b : Fin 4} (p : Quiver.Path a b) : a.val + p.length ≤ b.val := by
    induction p with
    | nil => simp
    | @cons b c p e ih =>
      have hbc : b.val < c.val := (show PLift (_ ∧ _) from e).down.1
      rw [Path.length_cons]
      omega
  refine finiteDimensional_of_acyclic fun a p => ?_
  have h := hlen p
  omega

end OMA.Mo435707

open OMA.Mo435707 in
theorem OMA.solution : type_of% @OMA.S_mo_435707.main := by
  refine ⟨?_, same_square_edges, cyclic_square_infinite, ordered_square_finite⟩
  intro V _ _ _
  refine ⟨?_, finiteDimensional_of_acyclic⟩
  intro h a p
  by_contra hp
  exact not_finiteDimensional_of_cycle p hp h
