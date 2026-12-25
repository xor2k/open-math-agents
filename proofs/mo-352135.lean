import OMAStatements.S_mo_352135
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352135.main := by
  intro S ℓ hℓ
  have hgcd_dvd : (∃ d ∈ S, ¬ ℓ ∣ d) ↔ ¬ ℓ ∣ S.gcd id := by
    constructor
    · rintro ⟨d, hd, hnd⟩ hdvd
      exact hnd (hdvd.trans (Finset.gcd_dvd hd))
    · intro hnd
      by_contra hall
      push Not at hall
      exact hnd (Finset.dvd_gcd hall)
  have hkill : ∀ (A : Type) [AddCommGroup A] (x : A),
      (∀ d ∈ S, d • x = 0) → (S.gcd id) • x = 0 := by
    intro A _ x hx
    classical
    clear hgcd_dvd
    induction S using Finset.induction with
    | empty => simp
    | @insert a s _ ih =>
      rw [Finset.gcd_insert]
      have hxa : a • x = 0 := hx a (Finset.mem_insert_self a s)
      have hxs : s.gcd id • x = 0 := ih (fun d hd ↦ hx d (Finset.mem_insert_of_mem hd))
      let g : ℕ := s.gcd id
      have hbez : (Nat.gcd a g : ℤ) =
          (a : ℤ) * Nat.gcdA a g + (g : ℤ) * Nat.gcdB a g :=
        Nat.gcd_eq_gcd_ab a g
      have hz : ((Nat.gcd a g : ℕ) : ℤ) • x = 0 := by
        rw [hbez, add_smul, mul_comm (a : ℤ), mul_comm (g : ℤ),
          mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, hxa, hxs, smul_zero, smul_zero, add_zero]
      exact (natCast_zsmul x _).symm.trans hz
  refine ⟨hgcd_dvd, hkill, fun A _ x hnd ⟨k, hk⟩ hx ↦ ?_⟩
  let g : ℕ := S.gcd id
  have hgx : g • x = 0 := hkill A x hx
  have hcop : Nat.Coprime g (ℓ ^ k) :=
    ((hℓ.coprime_iff_not_dvd.mpr hnd).symm).pow_right k
  have hbez : (1 : ℤ) = (g : ℤ) * Nat.gcdA g (ℓ ^ k) +
      ((ℓ ^ k : ℕ) : ℤ) * Nat.gcdB g (ℓ ^ k) := by
    have h := Nat.gcd_eq_gcd_ab g (ℓ ^ k)
    rwa [hcop.gcd_eq_one, Nat.cast_one] at h
  calc x = (1 : ℤ) • x := (one_zsmul x).symm
    _ = ((g : ℤ) * Nat.gcdA g (ℓ ^ k) +
          ((ℓ ^ k : ℕ) : ℤ) * Nat.gcdB g (ℓ ^ k)) • x := by rw [← hbez]
    _ = Nat.gcdA g (ℓ ^ k) • (g • x) +
          Nat.gcdB g (ℓ ^ k) • (ℓ ^ k • x) := by
        rw [add_smul, mul_comm (g : ℤ), mul_comm ((ℓ ^ k : ℕ) : ℤ),
          mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]
    _ = 0 := by rw [hgx, hk, smul_zero, smul_zero, add_zero]
