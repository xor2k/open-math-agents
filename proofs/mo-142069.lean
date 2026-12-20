import OMAStatements.S_mo_142069
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_142069.main) := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfun : (fun i : Fin 4 => LinearMap.toSpanSingleton ℂ (Fin 4 → ℂ) (Pi.single i 1) (1 : ℂ))
      = ⇑(Pi.basisFun ℂ (Fin 4)) := by
    funext i
    simp [Pi.basisFun_apply]
  let D : OMA.S_mo_142069.SiegelOldData 2 (Fin 4 → ℂ) ℂ :=
    { f := 1
      f_ne_zero := one_ne_zero
      π := fun i => LinearMap.toSpanSingleton ℂ (Fin 4 → ℂ) (Pi.single i 1)
      basis_independent := by
        rw [hfun]; exact (Pi.basisFun ℂ (Fin 4)).linearIndependent
      basis_span := by
        rw [hfun]; exact (Pi.basisFun ℂ (Fin 4)).span_eq
      finrank_eq := by simp
      T := 0
      a_p := 0
      eigen := by simp
      U := 0
      spinPoly := 0 }
  obtain ⟨M, -, hM⟩ := h D
  exact (Matrix.charpoly_monic M).ne_zero hM
