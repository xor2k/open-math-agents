import OMAStatements.S_mo_267736

theorem OMA.solution : type_of% @OMA.S_mo_267736.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ A _ _ η h2 h
    have h0 : η * η = 0 := by
      have h1 : (2 : K) • (η * η) = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp h
      calc η * η = (2 : K)⁻¹ • ((2 : K) • (η * η)) := by
            rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
        _ = 0 := by rw [h1, smul_zero]
    exact ⟨h0, fun x => by rw [← mul_assoc, h0, zero_mul]⟩
  · intro K _ H1 H2 _ _ _ _ w α _
    rw [SetLike.not_le_iff_exists]
    constructor
    · rintro ⟨β, hβ, hn⟩
      exact ⟨β, hβ, fun c hc => hn (Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩)⟩
    · rintro ⟨β, hβ, hn⟩
      refine ⟨β, hβ, fun hm => ?_⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
      exact hn c hc.symm
  · intro K _ α
    refine ⟨?_, ?_, ?_⟩
    · intro c
      funext i
      fin_cases i <;> simp [OMA.S_mo_267736.aomoto1, OMA.S_mo_267736.aomoto0] <;> ring
    · intro x
      simp [OMA.S_mo_267736.aomoto1, OMA.S_mo_267736.aomoto2]
      ring
    · intro hα
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hα
      have hi' : α i ≠ 0 := hi
      obtain ⟨v, hv⟩ : ∃ v : Fin 3 → K, v 0 * α 0 + v 1 * α 1 + v 2 * α 2 = 1 := by
        refine ⟨Pi.single i (α i)⁻¹, ?_⟩
        have h := Finset.sum_eq_single (s := Finset.univ) (f := fun j =>
          (Pi.single i (α i)⁻¹ : Fin 3 → K) j * α j) i
          (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)
        rw [Fin.sum_univ_three] at h
        rw [h, Pi.single_eq_same, inv_mul_cancel₀ hi']
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro c hc
        exact (mul_eq_zero.mp (congrFun hc i)).resolve_left hi'
      · intro x hx
        have h0 : α 1 * x 2 - α 2 * x 1 = 0 := congrFun hx 0
        have h1 : α 2 * x 0 - α 0 * x 2 = 0 := congrFun hx 1
        have h2 : α 0 * x 1 - α 1 * x 0 = 0 := congrFun hx 2
        refine ⟨v 0 * x 0 + v 1 * x 1 + v 2 * x 2, ?_⟩
        funext j
        fin_cases j
        · change x 0 = α 0 * _
          linear_combination -x 0 * hv - v 1 * h2 + v 2 * h1
        · change x 1 = α 1 * _
          linear_combination -x 1 * hv + v 0 * h2 - v 2 * h0
        · change x 2 = α 2 * _
          linear_combination -x 2 * hv - v 0 * h1 + v 1 * h0
      · intro y hy
        have hy' : α 0 * y 0 + α 1 * y 1 + α 2 * y 2 = 0 := hy
        refine ⟨OMA.S_mo_267736.aomoto1 y v, ?_⟩
        funext j
        fin_cases j
        · change y 0 = α 1 * (y 0 * v 1 - y 1 * v 0) - α 2 * (y 2 * v 0 - y 0 * v 2)
          linear_combination -y 0 * hv + v 0 * hy'
        · change y 1 = α 2 * (y 1 * v 2 - y 2 * v 1) - α 0 * (y 0 * v 1 - y 1 * v 0)
          linear_combination -y 1 * hv + v 1 * hy'
        · change y 2 = α 0 * (y 2 * v 0 - y 0 * v 2) - α 1 * (y 1 * v 2 - y 2 * v 1)
          linear_combination -y 2 * hv + v 2 * hy'
      · intro z
        refine ⟨fun j => z * v j, ?_⟩
        change z = α 0 * (z * v 0) + α 1 * (z * v 1) + α 2 * (z * v 2)
        linear_combination -z * hv
