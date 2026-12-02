import OMAStatements.S_mo_222508

theorem OMA.solution : type_of% @OMA.S_mo_222508.main := by
  intro n l μ _ _ P m v t hnonzero hle hinj
  let : PartialOrder (OMA.S_mo_222508.Tab n l μ) := P
  let : LE (OMA.S_mo_222508.Tab n l μ) := P.toLE
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hsum i
  by_contra hi
  let support := Finset.univ.filter (fun j => c j ≠ 0)
  have hsupport : support.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨k, hk, hmax⟩ := support.exists_maximalFor t hsupport
  have hk_ne : c k ≠ 0 := (Finset.mem_filter.mp hk).2
  -- At the maximal tabloid, every other summand vanishes.
  have hvanish (j : Fin m) (_ : j ∈ Finset.univ) (hjk : j ≠ k) :
      c j * v j (t k) = 0 := by
    by_contra hprod
    have hc : c j ≠ 0 := fun h => hprod (by simp [h])
    have hv : v j (t k) ≠ 0 := fun h => hprod (by simp [h])
    have hj : j ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    have hkj : t k ≤ t j := hle j (t k) hv
    exact hjk (hinj (le_antisymm (hmax hj hkj) hkj))
  have heval : ∑ j, c j * v j (t k) = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun hsum (t k)
  rw [Finset.sum_eq_single k hvanish (by simp)] at heval
  exact (mul_ne_zero hk_ne (hnonzero k)) heval
