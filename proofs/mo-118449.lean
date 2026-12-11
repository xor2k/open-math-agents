import OMAStatements.S_mo_118449
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring

namespace OMA.S_mo_118449_Proof

open OMA.S_mo_118449

private lemma npowG_eq_pow {G : Type} [Group G] (g : G) : ∀ n : Nat, npowG g n = g ^ n
  | 0 => by simp [npowG]
  | n + 1 => by simp [npowG, npowG_eq_pow g n, pow_succ]

private lemma zpowG_eq_zpow {G : Type} [Group G] (g : G) : ∀ k : Int, zpowG g k = g ^ k
  | Int.ofNat n => by simp [zpowG, npowG_eq_pow]
  | Int.negSucc n => by simp [zpowG, npowG_eq_pow, zpow_negSucc]

private lemma int_no_sqrt_two (p q : Int) (hq : q ≠ 0) : 2 * (q * q) ≠ p * p := by
  intro h
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hs : IsSquare ((2 : ℕ) : ℚ) := by
    refine ⟨(p : ℚ) / (q : ℚ), ?_⟩
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hq' hq')]
    exact_mod_cast h
  exact Nat.prime_two.prime.not_isSquare (Rat.isSquare_natCast_iff.mp hs)

private lemma iter_inv {E : Type} (γ : E → E) (S : E → Prop)
    (hγ : ∀ x, S (γ x) ↔ S x) : ∀ k x, S (iter γ k x) ↔ S x
  | 0, x => Iff.rfl
  | k + 1, x => by
    change S (γ (iter γ k x)) ↔ S x
    rw [hγ, iter_inv γ S hγ k x]

private lemma rearrange_mul {G : Type} [CommGroup G] (a b c d e f : G) :
    (a * b) * (c * d) * (e * f) = (a * c * e) * (b * d * f) := by
  rw [mul_mul_mul_comm a b c d, mul_mul_mul_comm (a * c) (b * d) e f]

end OMA.S_mo_118449_Proof

open OMA.S_mo_118449 OMA.S_mo_118449_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_118449.main := by
  refine ⟨?_, ?_, int_no_sqrt_two, ?_, ?_⟩
  · intro U Kstar _ _ ρ eps hρ _
    have hmul (a₁ a₂ b : U × Int) :
        tameSymbol ρ eps (a₁.1 * a₂.1, a₁.2 + a₂.2) b =
          tameSymbol ρ eps a₁ b * tameSymbol ρ eps a₂ b := by
      simp only [tameSymbol, zpowG_eq_zpow, add_mul, hρ,
        neg_add, zpow_add, mul_zpow]
      apply rearrange_mul
    refine ⟨hmul, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b₁ b₂
      simp only [tameSymbol, zpowG_eq_zpow, mul_add, hρ, zpow_add, mul_zpow]
      apply rearrange_mul
    · intro a b
      let x := ρ a.1 ^ b.2
      let y := ρ b.1 ^ a.2
      refine ⟨x * y⁻¹, ?_⟩
      simp only [tameSymbol, zpowG_eq_zpow, zpow_neg, mul_comm b.2 a.2]
      change eps ^ (a.2 * b.2) * x * y⁻¹ =
        eps ^ (a.2 * b.2) * y * x⁻¹ * ((x * y⁻¹) * (x * y⁻¹))
      simp [mul_assoc]
    · intro u w
      simp [tameSymbol, zpowG_eq_zpow]
    · intro a
      simp [tameSymbol, zpowG_eq_zpow, zpow_neg, mul_assoc]
    · intro a b c
      refine ⟨tameSymbol ρ eps c b, ?_⟩
      rw [two_mul, hmul a (c.1 * c.1, c.2 + c.2) b, hmul c c b]
    · intro u
      have hev : tameSymbol ρ eps (u, 0) (1, 1) = ρ u := by
        simp [tameSymbol, zpowG_eq_zpow]
      refine ⟨hev, ?_⟩
      rw [hev]
      simp only [sameModSq, one_mul, eq_comm]
    · intro u m
      refine ⟨ρ u ^ m, ?_⟩
      simp [tameSymbol, zpowG_eq_zpow, two_mul, zpow_add]
  · intro κ _ h2 α hα
    constructor
    · rintro ⟨a₁, b₁, a₂, b₂, _, hpoly⟩
      have h10 : a₁ * a₂ = 1 := by simpa using hpoly 1 0
      have h01 : b₁ * b₂ = -α := by simpa using hpoly 0 1
      have h11 : (a₁ + b₁) * (a₂ + b₂) = 1 - α := by simpa using hpoly 1 1
      have hsum : a₁ * b₂ + b₁ * a₂ = 0 := by
        calc
          a₁ * b₂ + b₁ * a₂ = (a₁ + b₁) * (a₂ + b₂) - a₁ * a₂ - b₁ * b₂ := by ring
          _ = 0 := by
            rw [h11, h10, h01]
            ring
      refine ⟨a₁ * b₂, ?_⟩
      calc
        (a₁ * b₂) * (a₁ * b₂) =
            a₁ * b₂ * (a₁ * b₂ + b₁ * a₂) - (a₁ * a₂) * (b₁ * b₂) := by ring
        _ = α := by
          rw [hsum, h10, h01]
          ring
    · rintro ⟨r, hr⟩
      refine ⟨1, r, 1, -r, ?_, ?_⟩
      · intro hdet
        have hr0 : 2 * r = 0 := by
          calc
            2 * r = -(1 * (-r) - 1 * r) := by ring
            _ = 0 := by rw [hdet, neg_zero]
        rcases mul_eq_zero.mp hr0 with hz | hz
        · exact h2 hz
        · apply hα
          rw [← hr, hz, mul_zero]
      · intro x y
        rw [← hr]
        ring
  · intro R _ ϖ r
    have hid (u y z : R) :
        (ϖ * u + r * y) * (ϖ * u + r * y) - (r * r) * (y * y) - ϖ * (z * z) =
          ϖ * (u * (ϖ * u + 2 * r * y) - z * z) := by ring
    refine ⟨hid, ?_, ?_, ?_⟩
    · intro hinj u y z
      rw [← sub_eq_zero, hid, ← sub_eq_zero (a := u * (ϖ * u + 2 * r * y))]
      exact ⟨hinj _, fun h => by rw [h, mul_zero]⟩
    · simp [mat3Det]
    · intro α m x y z
      refine ⟨?_, ?_⟩
      · have hp : npowR ϖ m * npowR ϖ m * (z * z) =
            (npowR ϖ m * z) * (npowR ϖ m * z) := by ring
        rw [hp]
      · simp [mat3Det]
  · refine ⟨?_, ?_, ?_⟩
    · rintro E τ γ _ _ ⟨e, k, hk⟩ ⟨S, hτ, hγ⟩
      have h1 := iter_inv γ S hγ k e
      rw [hk] at h1
      have h2 := hτ e
      tauto
    · rintro ⟨S, h1, h2⟩
      have ha := h1 true
      have hb := h2 true
      tauto
    · refine ⟨fun b => b = true, ?_, fun _ => Iff.rfl⟩
      intro b
      cases b <;> simp
