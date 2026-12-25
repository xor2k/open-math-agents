import OMAStatements.S_mo_390457
import Mathlib

open OMA.S_mo_390457

theorem OMA.solution : type_of% @OMA.S_mo_390457.main := by
  have hker : ∀ (k : Type _) [Field k] (g : Matrix.GeneralLinearGroup (Fin 2) k),
      (∀ v : Fin 2 → k, v ≠ 0 → ∃ c : k, g.val.mulVec v = c • v) ↔ g ∈ scalarSub k := by
    intro k _ g
    constructor
    · intro h
      have h0_ne : (![1, 0] : Fin 2 → k) ≠ 0 := fun h0 => one_ne_zero (congrFun h0 0)
      have h1_ne : (![0, 1] : Fin 2 → k) ≠ 0 := fun h0 => one_ne_zero (congrFun h0 1)
      have h11_ne : (![1, 1] : Fin 2 → k) ≠ 0 := fun h0 => one_ne_zero (congrFun h0 0)
      obtain ⟨c0, hc0⟩ := h ![1, 0] h0_ne
      obtain ⟨c1, hc1⟩ := h ![0, 1] h1_ne
      obtain ⟨c2, hc2⟩ := h ![1, 1] h11_ne
      have hg00 : g.val 0 0 = c0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc0 0
      have hg10 : g.val 1 0 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc0 1
      have hg01 : g.val 0 1 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc1 0
      have hg11 : g.val 1 1 = c1 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc1 1
      have hsum0 : g.val 0 0 + g.val 0 1 = c2 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc2 0
      have hsum1 : g.val 1 0 + g.val 1 1 = c2 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc2 1
      have hceq : c0 = c1 := by
        rw [hg00, hg01, add_zero] at hsum0
        rw [hg10, hg11, zero_add] at hsum1
        exact hsum0.trans hsum1.symm
      have hc0_ne : c0 ≠ 0 := by
        intro hc00
        have hmat : g.val = 0 := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [hg00, hg01, hg10, hg11, ← hceq, hc00]
        have hmul : g.val * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val = 1 :=
          congrArg Units.val (mul_inv_cancel g)
        rw [hmat, zero_mul] at hmul
        exact zero_ne_one (congrFun (congrFun hmul 0) 0)
      refine ⟨Units.mk0 c0 hc0_ne, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hg00, hg01, hg10, hg11, ← hceq]
    · rintro ⟨c, hc⟩ v _
      refine ⟨(c : k), ?_⟩
      rw [hc, Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨hker, ?_, ?_⟩
  · intro k _ q hq
    have hout : Quotient.out q ∈ scalarSub k := (hker k (Quotient.out q)).mp hq
    have hmk : (QuotientGroup.mk (Quotient.out q) : Matrix.GeneralLinearGroup (Fin 2) k ⧸ scalarSub k) = q :=
      Quotient.out_eq q
    rw [← hmk]
    exact (QuotientGroup.eq_one_iff _).mpr hout
  · intro G _
    let φ : torsorAut G →* G :=
      { toFun := fun f => f.1 1
        map_one' := rfl
        map_mul' := fun a b => by
          change a.1 (b.1 1) = a.1 1 * b.1 1
          have h := a.2 1 (b.1 1)
          simpa using h }
    refine ⟨MulEquiv.ofBijective φ ⟨?_, ?_⟩⟩
    · intro a b hab
      apply Subtype.ext
      apply Equiv.ext
      intro x
      have ha : a.1 x = a.1 1 * x := by simpa using a.2 1 x
      have hb : b.1 x = b.1 1 * x := by simpa using b.2 1 x
      rw [ha, hb]
      exact congrArg (· * x) hab
    · intro g
      refine ⟨⟨Equiv.mulLeft g, fun x y => by simp [mul_assoc]⟩, mul_one g⟩
