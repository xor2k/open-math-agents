import OMAStatements.S_mo_77296
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_77296.main := by
  intro K V _ _ _ _ N hN3
  have hN4 : N ^ 4 = 0 := by rw [pow_succ, hN3, zero_mul]
  have hN5 : N ^ 5 = 0 := by rw [pow_succ, hN4, zero_mul]
  have hN6 : N ^ 6 = 0 := by rw [pow_succ, hN5, zero_mul]
  have hpow : ∀ k : ℕ, 3 ≤ k → N ^ k = 0 := fun k hk ↦ by
    obtain ⟨t, rfl⟩ : ∃ t, k = 3 + t := ⟨k - 3, by omega⟩
    rw [pow_add, hN3, zero_mul]
  refine ⟨fun h2 ↦ ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · dsimp only
    have hsm : ∀ (a b : K) (X Y : Module.End K V), (a • X) * (b • Y) = (a * b) • (X * Y) :=
      fun a b X Y ↦ by rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    constructor
    · have hsub : 1 + N + (1 / 2 : K) • N ^ 2 - 1 = N + (1 / 2 : K) • N ^ 2 := by abel
      rw [hsub]
      have hsq : (N + (1 / 2 : K) • N ^ 2) ^ 2 = N ^ 2 := by
        rw [sq, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
          smul_mul_assoc, smul_smul, ← sq, show N * N ^ 2 = N ^ 3 by rw [← pow_succ'],
          show N ^ 2 * N = N ^ 3 by rw [← pow_succ],
          show N ^ 2 * N ^ 2 = N ^ 4 by rw [← pow_add], hN3, hN4]
        simp
      rw [pow_succ, hsq, mul_add, mul_smul_comm, show N ^ 2 * N = N ^ 3 by rw [← pow_succ],
        show N ^ 2 * N ^ 2 = N ^ 4 by rw [← pow_add], hN3, hN4]
      simp
    · simp only [sub_mul, add_mul, mul_add, mul_sub, one_mul, mul_one, smul_mul_assoc,
        mul_smul_comm, smul_smul]
      rw [show N * N = N ^ 2 by rw [← sq],
        show N * N ^ 2 = N ^ 3 by rw [← pow_succ'],
        show N ^ 2 * N = N ^ 3 by rw [← pow_succ],
        show N ^ 2 * N ^ 2 = N ^ 4 by rw [← pow_add], hN3, hN4]
      have h1 : (1 / 2 : K) + 1 / 2 = 1 := by field_simp; ring
      simp only [smul_zero, add_zero, sub_zero, zero_add]
      calc _ = 1 + ((1 / 2 : K) + 1 / 2 - 1) • N ^ 2 := by rw [sub_smul, add_smul, one_smul]; abel
        _ = 1 := by rw [h1, sub_self, zero_smul, add_zero]
  · rintro _ ⟨v, rfl⟩
    change (N * N ^ 2) v = 0
    rw [← pow_succ', hN3]; rfl
  · intro v hv
    change (N ^ 2) v = 0
    rw [sq, Module.End.mul_apply, hv, map_zero]
  · rintro _ ⟨v, rfl⟩
    exact ⟨N v, by change N (N v) = (N ^ 2) v; rw [sq]; rfl⟩
  · rintro _ ⟨v, rfl⟩
    change (N ^ 2 * N) v = 0
    rw [← pow_succ, hN3]; rfl
  · refine Submodule.finrank_mono ?_
    rintro _ ⟨v, rfl⟩
    exact ⟨N v, by change N (N v) = (N ^ 2) v; rw [sq]; rfl⟩
  · have hr1_eq : Module.finrank K (LinearMap.range N) =
        Module.finrank K (LinearMap.range (N ^ 2)) +
        Module.finrank K (LinearMap.range N ⊓ LinearMap.ker N : Submodule K V) := by
      let f : LinearMap.range N →ₗ[K] V := N.domRestrict (LinearMap.range N)
      have hker_f : Module.finrank K (LinearMap.ker f) =
          Module.finrank K (LinearMap.range N ⊓ LinearMap.ker N : Submodule K V) := by
        let e : LinearMap.ker f ≃ₗ[K] (LinearMap.range N ⊓ LinearMap.ker N : Submodule K V) :=
          { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
            invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        exact e.finrank_eq
      have hrng_f : LinearMap.range f = LinearMap.range (N ^ 2) := by
        ext w; constructor
        · rintro ⟨⟨_, ⟨v, rfl⟩⟩, rfl⟩; exact ⟨v, by change (N ^ 2) v = N (N v); rw [sq]; rfl⟩
        · rintro ⟨v, rfl⟩; exact ⟨⟨N v, ⟨v, rfl⟩⟩, by change N (N v) = (N ^ 2) v; rw [sq]; rfl⟩
      have hrk := LinearMap.finrank_range_add_finrank_ker f
      rw [hrng_f, hker_f] at hrk
      exact hrk.symm
    have hle_inf : (LinearMap.range (N ^ 2) : Submodule K V) ≤
        (LinearMap.range N ⊓ LinearMap.ker N : Submodule K V) := by
      refine le_inf ?_ ?_
      · rintro _ ⟨v, rfl⟩; exact ⟨N v, by rw [sq]; rfl⟩
      · rintro _ ⟨v, rfl⟩; change (N * N ^ 2) v = 0; rw [← pow_succ', hN3]; rfl
    have hinf_le : Module.finrank K (LinearMap.range N ⊓ LinearMap.ker N : Submodule K V) ≤
        Module.finrank K (LinearMap.ker N) := Submodule.finrank_mono inf_le_right
    have h2_le_inf : Module.finrank K (LinearMap.range (N ^ 2)) ≤
        Module.finrank K (LinearMap.range N ⊓ LinearMap.ker N : Submodule K V) :=
      Submodule.finrank_mono hle_inf
    have hrk1 := LinearMap.finrank_range_add_finrank_ker N
    omega
