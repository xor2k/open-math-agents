import OMAStatements.S_mo_346266

open OMA.S_mo_346266

namespace OMA_Helpers

abbrev q : QuiverData 1 := fun _ _ => 0

def rep (d : ℕ) : Rep ℚ q where
  dim := fun _ => d
  arrow := by
    intro i j a
    exact Fin.elim0 a

lemma acyclic : Acyclic q := by
  intro i hi
  cases hi with
  | single h => exact (lt_irrefl 0) h
  | tail _ h => exact (lt_irrefl 0) h

lemma pre : Preprojective (rep 1) := by
  refine ⟨1, rep 0, ?_, ?_⟩
  · rw [Iterates]
    refine ⟨rep 1, by rw [Iterates], ?_⟩
    refine ⟨⟨0, fun _ => rfl⟩, ?_⟩
    intro Z tf
    refine ⟨⟨fun _ => 0, by intro i j a; exact Fin.elim0 a⟩, ?_, ?_⟩
    · intro e
      have he : e = 0 := by
        funext i j a
        exact Fin.elim0 a
      rw [he, map_zero]
      rfl
    · rintro ⟨v, c⟩ _
      congr 1
      funext i
      apply LinearMap.ext
      intro x
      funext k
      exact Fin.elim0 k
  · intro i
    change Subsingleton (Fin 0 → ℚ)
    infer_instance

lemma inv_zero {X Y : Rep ℚ q} (h : InvTau X Y) (v : Y.space 0) : v = 0 := by
  obtain ⟨ℓ, H⟩ := h
  let idY : Hom Y Y := ⟨fun _ => LinearMap.id, by intro i j a; exact Fin.elim0 a⟩
  let zeroY : Hom Y Y := ⟨fun _ => 0, by intro i j a; exact Fin.elim0 a⟩
  have eq : idY = zeroY := by
    apply (H Y ℓ).unique
    all_goals
      intro e
      apply congrArg ℓ.val
      funext i j a
      exact Fin.elim0 a
  exact congrArg (fun f : Hom Y Y => f.vertex 0 v) eq

end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346266.main) := by
  intro h
  obtain ⟨s, P', Y, hs, _, hit, f, hinj⟩ := h ℚ 1 q acyclic (rep 1) pre 1
  cases s with
  | zero => omega
  | succ t =>
    rw [Iterates] at hit
    obtain ⟨Z, _, hz⟩ := hit
    have eq := hinj 0 ((inv_zero hz (f.vertex 0 (fun _ => 1))).trans
      (inv_zero hz (f.vertex 0 0)).symm)
    exact one_ne_zero (congrFun eq (0 : Fin 1))
