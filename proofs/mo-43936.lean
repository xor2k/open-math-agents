import OMAStatements.S_mo_43936
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_43936.main := by
  refine ⟨?_, ?_⟩
  · intro F _ v hv n hn L h hL k g hg hk f hfL hf0
    rw [hv g f hg hf0]
    have h1 := hL f hfL hf0
    have hc : ⌈(k : ℚ) + (v h : ℚ) / n⌉ ≤ k + v f := by
      rw [Int.ceil_le]
      have hnq : (0 : ℚ) < n := by exact_mod_cast hn
      have : (v h : ℚ) / n ≤ v f := by
        rw [div_le_iff₀ hnq]
        have : ((v h : ℤ) : ℚ) ≤ ((n * v f : ℤ) : ℚ) := by exact_mod_cast h1
        push_cast at this
        linarith
      push_cast
      linarith
    linarith
  · refine ⟨(2, 3), ?_, ?_⟩
    · ext m
      simp only [OMA.S_mo_43936.Sec, Set.mem_setOf_eq, Prod.fst_sub, Prod.snd_sub]
      omega
    · intro k
      refine ⟨(0, -k - 4), ?_, ?_, ?_⟩
      · intro f hf
        simp only [OMA.S_mo_43936.Sec, Set.mem_setOf_eq] at hf
        simp only [OMA.S_mo_43936.val, Prod.fst_add, Prod.snd_add]
        omega
      · have e : (k : ℚ) + ((OMA.S_mo_43936.val (2, 3) : ℤ) : ℚ) / 3 = ((k + 3 : ℤ) : ℚ) := by
          norm_num [OMA.S_mo_43936.val]
        rw [e, Int.ceil_intCast]
        simp only [OMA.S_mo_43936.val]
        omega
      · have e : (k : ℚ) + ((OMA.S_mo_43936.val (2, 3) : ℤ) : ℚ) / 3 = ((k + 3 : ℤ) : ℚ) := by
          norm_num [OMA.S_mo_43936.val]
        rw [e, Int.floor_intCast]
        simp only [OMA.S_mo_43936.val]
        omega
