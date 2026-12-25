import OMAReductions.R_mo_336798_R1

-- Credit: @GusEllerm

namespace OMA.P_mo_336798_R1_H1

open OMA.S_mo_336798
open scoped Classical

private def phi (C : Fin 3 → Fin 3 → Prop × Prop) (p : Fin 3 → Prop × Prop) :
    Fin 3 → Fin 3 → Fin 3 → Prop × Prop :=
  fun i r s =>
    if r = i then
      if s = i then (True, False)
      else p s
    else
      if s = i then p r
      else C r s

private lemma factor_eq {n : ℕ} (G : SimpleGraph (Fin n)) (a : Triple n) (v : Fin n) :
    (fun i => initialColor G (Function.update a i v)) =
      phi (initialColor G a) (fun j => (v = a j, G.Adj v (a j))) := by
  funext i r s
  simp only [initialColor, phi]
  by_cases hr : r = i <;> by_cases hs : s = i
  · subst hr
    subst hs
    simp
  · subst hr
    simp [hs]
  · subst hs
    simp only [hr, ite_false, ite_true, Function.update_self, Function.update_of_ne hr,
      Prod.mk.injEq]
    exact ⟨propext eq_comm, propext (G.adj_comm (a r) v)⟩
  · simp [hr, hs]

private lemma count_map_eq_ncard {n : ℕ} {α : Type*} [DecidableEq α] (f : Fin n → α) (p : α) :
    Multiset.count p ((Finset.univ : Finset (Fin n)).val.map f) =
      {v : Fin n | f v = p}.ncard := by
  rw [Multiset.count_map]
  have hcard :
      (Multiset.filter (fun v : Fin n => p = f v) (Finset.univ : Finset (Fin n)).val).card =
        ((Finset.univ : Finset (Fin n)).filter (fun v => f v = p)).card := by
    change ((Finset.univ : Finset (Fin n)).filter (fun v => p = f v)).card = _
    congr 1
    ext v
    simp [eq_comm]
  rw [hcard, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp

theorem main : OMA.R_mo_336798_R1.H1 := by
  intro n G hprof a b hab
  let profA : Fin n → Fin 3 → Prop × Prop := fun v j => (v = a j, G.Adj v (a j))
  let profB : Fin n → Fin 3 → Prop × Prop := fun v j => (v = b j, G.Adj v (b j))
  have hmult : (Finset.univ : Finset (Fin n)).val.map profA =
      (Finset.univ : Finset (Fin n)).val.map profB := by
    ext p
    rw [count_map_eq_ncard, count_map_eq_ncard]
    exact hprof a b hab p
  unfold replacementColors
  have hA : (fun v i => initialColor G (Function.update a i v)) =
      phi (initialColor G a) ∘ profA := by
    funext v
    exact factor_eq G a v
  have hB : (fun v i => initialColor G (Function.update b i v)) =
      phi (initialColor G b) ∘ profB := by
    funext v
    exact factor_eq G b v
  rw [hA, hB, hab, ← Multiset.map_map, ← Multiset.map_map, hmult]

end OMA.P_mo_336798_R1_H1

theorem OMA.solution : OMA.R_mo_336798_R1.H1 := OMA.P_mo_336798_R1_H1.main
