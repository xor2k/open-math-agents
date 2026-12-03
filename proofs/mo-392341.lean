import OMAStatements.S_mo_392341

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_392341.main := by
  refine ⟨?_, ?_⟩
  · intro m n A b ⟨x₀, hx₀⟩
    constructor
    · rintro ⟨B, hB⟩ ⟨d, hd0, hd⟩
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hd0
      let k : ℕ := B.natAbs + (x₀ j).natAbs + 1
      let y : Fin n → ℤ := fun t => x₀ t + (k : ℤ) * d t
      have hy : ∀ i, (∑ t, A i t * y t) ≤ b i := by
        intro i
        have hsum : (∑ t, A i t * y t) = (∑ t, A i t * x₀ t) + (k : ℤ) * (∑ t, A i t * d t) := by
          simp only [y, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro t _
          ring
        rw [hsum]
        have h1 := hx₀ i
        have h2 : (k : ℤ) * (∑ t, A i t * d t) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) (hd i)
        linarith
      have hBy := hB y hy j
      have hd1 : (1 : ℤ) ≤ |d j| := Int.one_le_abs hj
      have hk : B + 1 + |x₀ j| ≤ (k : ℤ) := by
        dsimp [k]
        push_cast
        linarith [le_abs_self B]
      have hmul : (k : ℤ) ≤ (k : ℤ) * |d j| := by
        nlinarith [Int.natCast_nonneg k]
      have habs : |(k : ℤ) * d j| ≤ |y j| + |x₀ j| := by
        have : (k : ℤ) * d j = y j - x₀ j := by simp [y]
        rw [this]
        exact abs_sub (y j) (x₀ j)
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg k)] at habs
      linarith
    · intro hnd
      by_contra hnoB
      let S : Set (Fin n → ℤ) := {x | ∀ i, (∑ j, A i j * x j) ≤ b i}
      have hS_inf : S.Infinite := by
        intro hS_fin
        apply hnoB
        refine ⟨∑ x ∈ hS_fin.toFinset, ∑ j, |x j|, ?_⟩
        intro x hx j
        have hx_mem : x ∈ hS_fin.toFinset := hS_fin.mem_toFinset.mpr hx
        have h1 : |x j| ≤ ∑ t, |x t| :=
          Finset.single_le_sum (fun t _ => abs_nonneg (x t)) (Finset.mem_univ j)
        have h2 : (∑ t, |x t|) ≤ ∑ y ∈ hS_fin.toFinset, ∑ t, |y t| :=
          Finset.single_le_sum (fun y _ => Finset.sum_nonneg (fun t _ => abs_nonneg (y t))) hx_mem
        exact h1.trans h2
      let e := hS_inf.natEmbedding
      let f : ℕ → (Fin m → ℕ) := fun k i => (b i - ∑ j, A i j * (e k).1 j).toNat
      obtain ⟨k, l, hkl, hfl⟩ := wellQuasiOrdered_le f
      refine hnd ⟨(e l).1 - (e k).1, ?_, ?_⟩
      · exact sub_ne_zero.mpr (fun heq => hkl.ne (e.injective (Subtype.ext heq.symm)))
      · intro i
        have hki : 0 ≤ b i - ∑ j, A i j * (e k).1 j := sub_nonneg.mpr ((e k).2 i)
        have hli : 0 ≤ b i - ∑ j, A i j * (e l).1 j := sub_nonneg.mpr ((e l).2 i)
        have hle : (f k i : ℤ) ≤ (f l i : ℤ) := Int.ofNat_le.mpr (hfl i)
        simp only [f, Int.toNat_of_nonneg hki, Int.toNat_of_nonneg hli] at hle
        have hsum : (∑ j, A i j * ((e l).1 j - (e k).1 j)) =
            (∑ j, A i j * (e l).1 j) - (∑ j, A i j * (e k).1 j) := by
          simp only [mul_sub, Finset.sum_sub_distrib]
        change (∑ j, A i j * ((e l).1 j - (e k).1 j)) ≤ 0
        rw [hsum]
        linarith
  · intro B
    let k : ℤ := max B 0 + 1
    refine ⟨![![1], ![-1]], ![k, -k], ![k], ?_, ?_⟩
    · intro y
      constructor
      · intro hy
        ext j
        fin_cases j
        have h0 := hy 0
        have h1 := hy 1
        simp at h0 h1 ⊢
        omega
      · rintro rfl i
        fin_cases i <;> simp
    · simp only [Matrix.cons_val_zero, k]
      rw [abs_of_nonneg (by omega)]
      omega
