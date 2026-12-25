import OMAStatements.S_mo_337878
import Mathlib

open OMA.S_mo_337878

theorem OMA.solution : type_of% @OMA.S_mo_337878.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ V _ _ _ S F
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq S F
    constructor
    · constructor
      · rintro ⟨hsup, hinf⟩
        rw [hsup, hinf, finrank_top, finrank_bot, add_zero] at hdim
        exact ⟨hdim.symm, hinf⟩
      · rintro ⟨heq, hinf⟩
        rw [hinf, finrank_bot, add_zero] at hdim
        refine ⟨Submodule.eq_top_of_finrank_eq (by omega), hinf⟩
    · rintro ⟨hsup, hinf⟩
      let φ : (S × F) →ₗ[K] V := S.subtype.coprod F.subtype
      refine ⟨LinearEquiv.ofBijective φ ⟨?_, ?_⟩⟩
      · rw [injective_iff_map_eq_zero]
        rintro ⟨s, f⟩ hsf
        change s.1 + f.1 = 0 at hsf
        have hs_eq : s.1 = -f.1 := eq_neg_of_add_eq_zero_left hsf
        have hs_mem : s.1 ∈ S ⊓ F := ⟨s.2, hs_eq ▸ F.neg_mem f.2⟩
        rw [hinf] at hs_mem
        have hs0 : s.1 = 0 := hs_mem
        have hf0 : f.1 = 0 := by rw [hs0, zero_add] at hsf; exact hsf
        exact Prod.ext (Subtype.ext hs0) (Subtype.ext hf0)
      · intro v
        have hv : v ∈ S ⊔ F := by rw [hsup]; trivial
        rw [Submodule.mem_sup] at hv
        obtain ⟨s, hs, f, hf, rfl⟩ := hv
        exact ⟨(⟨s, hs⟩, ⟨f, hf⟩), rfl⟩
  · intro K _ A
    have h0 : (∀ c : K, ∃ d : K, A.mulVec (c • stdE 0) = d • stdE 0) ↔ A 1 0 = 0 := by
      constructor
      · intro h
        obtain ⟨d, hd⟩ := h 1
        have h1 := congrFun hd 1
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stdE] using h1
      · intro hA c
        refine ⟨c * A 0 0, ?_⟩
        funext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stdE, hA, mul_comm]
    have h1 : (∀ c : K, ∃ d : K, A.mulVec (c • stdE 1) = d • stdE 1) ↔ A 0 1 = 0 := by
      constructor
      · intro h
        obtain ⟨d, hd⟩ := h 1
        have h0' := congrFun hd 0
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stdE] using h0'
      · intro hA c
        refine ⟨c * A 1 1, ?_⟩
        funext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stdE, hA, mul_comm]
    exact ⟨h0, h1, ⟨fun ⟨a, b⟩ => ⟨h0.mp a, h1.mp b⟩, fun ⟨a, b⟩ => ⟨h0.mpr a, h1.mpr b⟩⟩⟩
  · intro K _
    dsimp only
    refine ⟨by simp [Matrix.det_fin_two], ?_, ?_⟩
    · intro c
      refine ⟨c, ?_⟩
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stdE]
    · intro h
      obtain ⟨d, hd⟩ := h 1
      have h0 := congrFun hd 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stdE] at h0
