import OMAStatements.S_mo_203462
import Mathlib

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_203462.main := by
  intro K _ d m hm p hp hnp y
  classical
  have hL : ∀ i j : Fin m, ∃ L : MvPolynomial (Fin 3) K, i ≠ j →
      L.IsHomogeneous 1 ∧ eval (p j) L = 0 ∧ eval (p i) L ≠ 0 := by
    intro i j
    by_cases hij : i = j
    · exact ⟨0, fun h => absurd hij h⟩
    · have : ∃ a b : Fin 3, p j a * p i b - p j b * p i a ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        obtain ⟨k, hk⟩ : ∃ k, p j k ≠ 0 := by
          by_contra h0
          push_neg at h0
          exact hp j (funext h0)
        apply hnp i j hij ((p i k) / (p j k))
        funext l
        have := hcon k l
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, eq_div_iff hk]
        linear_combination this
      obtain ⟨a, b, hab⟩ := this
      refine ⟨C (p j a) * X b - C (p j b) * X a, fun _ => ⟨?_, ?_, ?_⟩⟩
      · apply IsHomogeneous.sub
        · simpa using (isHomogeneous_C_mul_X (p j a) b)
        · simpa using (isHomogeneous_C_mul_X (p j b) a)
      · simp; ring
      · simpa using hab
  choose L hL using hL
  have hk : ∀ i, ∃ k, p i k ≠ 0 := by
    intro i
    by_contra h0
    push_neg at h0
    exact hp i (funext h0)
  choose k hk using hk
  let G : Fin m → MvPolynomial (Fin 3) K := fun i =>
    (∏ j ∈ Finset.univ.erase i, L i j) * (X (k i)) ^ (d - (m - 1))
  have hGh : ∀ i, (G i).IsHomogeneous d := by
    intro i
    have h1 : (∏ j ∈ Finset.univ.erase i, L i j).IsHomogeneous (∑ j ∈ Finset.univ.erase i, 1) :=
      IsHomogeneous.prod _ _ _ (fun j hj => (hL i j (Finset.ne_of_mem_erase hj).symm).1)
    have h2 : ((X (k i) : MvPolynomial (Fin 3) K) ^ (d - (m - 1))).IsHomogeneous (d - (m - 1)) := by
      simpa using (isHomogeneous_X K (k i)).pow (d - (m - 1))
    have := h1.mul h2
    have e : (∑ j ∈ Finset.univ.erase i, 1) + (d - (m - 1)) = d := by
      simp [Finset.card_erase_of_mem]
      omega
    rw [e] at this
    exact this
  have hGv : ∀ i j, i ≠ j → eval (p j) (G i) = 0 := by
    intro i j hij
    simp only [G, map_mul]
    rw [map_prod]
    rw [Finset.prod_eq_zero (i := j) (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)
      (((hL i j hij).2.1))]
    simp
  have hGi : ∀ i, eval (p i) (G i) ≠ 0 := by
    intro i
    simp only [G, map_mul, map_pow, eval_X]
    rw [map_prod]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) (pow_ne_zero _ (hk i))
    intro j hj
    exact (hL i j (Finset.ne_of_mem_erase hj).symm).2.2
  refine ⟨∑ i, C (y i / eval (p i) (G i)) * G i, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro i _
    simpa using (isHomogeneous_C (Fin 3) (y i / eval (p i) (G i))).mul (hGh i)
  · intro j
    rw [map_sum]
    rw [Finset.sum_eq_single j]
    · simp only [map_mul, eval_C]
      field_simp [hGi j]
    · intro i _ hij
      simp [hGv i j hij]
    · simp
