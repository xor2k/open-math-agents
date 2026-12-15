import OMAStatements.S_mo_262667
import Mathlib.Data.ZMod.Basic

open OMA.S_mo_262667

namespace KummerProof

private theorem detect {A : Type*} [AddCommGroup A] {p : ℕ}
    {H : ℕ → Type*} [∀ n, AddCommGroup (H n)]
    {τ : ∀ n, H (n + 1) →+ H n} {κ : ∀ n, A →+ H n}
    (hp : 2 ≤ p) (hc : HasTorsionFreeCoords A) (hs : IsKummerSystem p H τ κ)
    (x : A) (hx : IsNonTorsion x) (m : ℤ) (hm : m ≠ 0) :
    ∃ n : ℕ, m • κ n x ≠ 0 := by
  obtain ⟨f, hf⟩ := hc x hx
  let n := (m * f x).natAbs
  refine ⟨n, fun h => ?_⟩
  rw [← map_zsmul] at h
  obtain ⟨b, hb⟩ := (hs.1 n _).mp h
  have he := congrArg f hb
  rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul] at he
  have hd : (↑(p ^ n : ℕ) : ℤ) ∣ m * f x := ⟨f b, he.symm⟩
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at hd
  have hle : p ^ n ≤ n := Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero hm hf)) hd
  exact (Nat.lt_pow_self hp).not_ge hle

end KummerProof

open KummerProof

theorem OMA.solution : type_of% @OMA.S_mo_262667.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ p H _ τ κ hp hc hs
    exact detect hp hc hs
  · intro A _ p H G _ _ τ σ κ ψ hp hc hs _ ht x hx m hm
    by_contra hn
    have hz : ∀ n, ψ n (m • κ n x) = 0 := by
      intro n
      rw [map_zsmul]
      exact Classical.byContradiction fun h => hn ⟨n, h⟩
    obtain ⟨k, hk, hzero⟩ := ht (fun n => m • κ n x)
      (fun n => by rw [map_zsmul, hs.2]) hz
    obtain ⟨n, hne⟩ := detect hp hc hs x hx (k * m) (mul_ne_zero hk hm)
    exact hne (by rw [mul_smul]; exact hzero n)
  · intro p hp
    let H := fun n : ℕ => ZMod (p ^ n)
    let τ : ∀ n, H (n + 1) →+ H n := fun n =>
      (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))).toAddMonoidHom
    let κ : ∀ n, ℤ →+ H n := fun n => (Int.castRingHom (ZMod (p ^ n))).toAddMonoidHom
    have hc : HasTorsionFreeCoords ℤ := by
      intro x hx
      exact ⟨AddMonoidHom.id ℤ, by simpa using hx 1 one_ne_zero⟩
    have hx : IsNonTorsion (1 : ℤ) := by
      intro m hm
      simpa [zsmul_eq_mul] using hm
    have hs : IsKummerSystem p H τ κ := by
      constructor
      · intro n a
        change (a : ZMod (p ^ n)) = 0 ↔ _
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [dvd_def, zsmul_eq_mul, Int.cast_id]
        exact exists_congr fun _ => eq_comm
      · intro n a
        exact map_intCast (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n))
          (ZMod (p ^ n))) a
    exact ⟨ℤ, inferInstance, 1, H, H, inferInstance, inferInstance, τ, τ, κ,
      fun _ => 0, hc, hx, hs, fun n h => map_zero (τ n), detect hp hc hs 1 hx,
      fun _ => rfl⟩
