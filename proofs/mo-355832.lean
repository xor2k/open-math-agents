import OMAStatements.S_mo_355832
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_355832.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n x
    refine ⟨n + 1, Nat.succ_pos n, ?_⟩
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · intro m hm h
    have h1 := congrFun h m
    simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, mul_one] at h1
    rw [ZMod.natCast_eq_zero_iff] at h1
    have := Nat.le_of_dvd hm h1
    omega
  · intro ι _ A _ h x
    choose f hf hx using fun i => h i (x i)
    refine ⟨∏ i, f i, Finset.prod_pos fun i _ => hf i, ?_⟩
    funext i
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem f (Finset.mem_univ i)
    rw [Pi.smul_apply, Pi.zero_apply, hc, mul_comm, mul_nsmul', hx i, nsmul_zero]
