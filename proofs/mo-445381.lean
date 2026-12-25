import OMAStatements.S_mo_445381
import Mathlib

open OMA.S_mo_445381

namespace OMA445381

lemma part1 (V : Type u) [CommMonoid V] (B : Set (V × V × V × V)) :
    (∀ t ∈ B, bittnerClass V B t.1 - bittnerClass V B t.2.1 =
      bittnerClass V B t.2.2.1 - bittnerClass V B t.2.2.2) ∧
    bittnerClass V B 1 = 1 ∧
    (∀ X Y : V, bittnerClass V B (X * Y) = bittnerClass V B X * bittnerClass V B Y) ∧
    (∀ (S : Type u) [CommRing S] (χ : V →* S),
      (∀ t ∈ B, χ t.1 - χ t.2.1 = χ t.2.2.1 - χ t.2.2.2) →
      ∃! Φ : BittnerRing V B →+* S, ∀ X : V, Φ (bittnerClass V B X) = χ X) := by
  have hrel : ∀ t ∈ B, bittnerClass V B t.1 - bittnerClass V B t.2.1 =
      bittnerClass V B t.2.2.1 - bittnerClass V B t.2.2.2 := fun t ht => by
    have hmem : (MonoidAlgebra.of ℤ V t.1 - MonoidAlgebra.of ℤ V t.2.1) -
        (MonoidAlgebra.of ℤ V t.2.2.1 - MonoidAlgebra.of ℤ V t.2.2.2) ∈ bittnerIdeal V B :=
      Ideal.subset_span ⟨t, ht, rfl⟩
    have h0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    rw [map_sub, map_sub, map_sub] at h0
    exact sub_eq_zero.mp h0
  refine ⟨hrel, by
      show Ideal.Quotient.mk (bittnerIdeal V B) (MonoidAlgebra.single 1 1) = 1
      rw [← MonoidAlgebra.one_def, map_one],
    fun X Y => by
      show Ideal.Quotient.mk (bittnerIdeal V B) (MonoidAlgebra.single (X * Y) 1) =
        Ideal.Quotient.mk (bittnerIdeal V B) (MonoidAlgebra.single X 1) *
        Ideal.Quotient.mk (bittnerIdeal V B) (MonoidAlgebra.single Y 1)
      rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul],
    fun S _ χ hχ => ?_⟩
  let φ0 : MonoidAlgebra ℤ V →ₐ[ℤ] S := MonoidAlgebra.lift ℤ S V χ
  have hφ0_of : ∀ X : V, φ0 (MonoidAlgebra.of ℤ V X) = χ X := fun X => by
    simp [φ0, MonoidAlgebra.lift_single, MonoidAlgebra.of_apply]
  have hker : ∀ r ∈ bittnerIdeal V B, φ0 r = 0 := by
    intro r hr
    refine Submodule.span_induction ?_ (map_zero φ0)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun c a _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hr
    rintro _ ⟨t, ht, rfl⟩
    simp only [map_sub, hφ0_of]
    exact sub_eq_zero.mpr (hχ t ht)
  let Φ : BittnerRing V B →+* S := Ideal.Quotient.lift (bittnerIdeal V B) φ0.toRingHom hker
  refine ⟨Φ, fun X => ?_, fun Φ' hΦ' => ?_⟩
  · change φ0 (MonoidAlgebra.of ℤ V X) = χ X
    exact hφ0_of X
  · apply Ideal.Quotient.ringHom_ext
    apply MonoidAlgebra.ringHom_ext'
    · apply RingHom.ext_int
    · ext X
      change Φ' (bittnerClass V B X) = φ0 (MonoidAlgebra.of ℤ V X)
      rw [hΦ' X, hφ0_of X]

lemma part2 (V : Type u) [CommMonoid V] (B : Set (V × V × V × V)) (p : ℕ)
    (S : Type u) [CommRing S] (hp : IsUnit ((p : ℕ) : S))
    (χ : V →* S) (hχ : ∀ t ∈ B, χ t.1 - χ t.2.1 = χ t.2.2.1 - χ t.2.2.2) :
    ∃! Ψ : BittnerInvP V B p →+* S,
      ∀ X : V, Ψ (algebraMap (BittnerRing V B) (BittnerInvP V B p) (bittnerClass V B X)) = χ X := by
  obtain ⟨Φ, hΦ, hΦ_uniq⟩ := (part1 V B).2.2.2 S χ hχ
  have hunit : IsUnit (Φ ((p : ℕ) : BittnerRing V B)) := by
    rw [map_natCast]; exact hp
  let Ψ : BittnerInvP V B p →+* S :=
    IsLocalization.Away.lift ((p : ℕ) : BittnerRing V B) hunit
  refine ⟨Ψ, fun X => ?_, fun Ψ' hΨ' => ?_⟩
  · rw [IsLocalization.Away.lift_eq]
    exact hΦ X
  · apply IsLocalization.ringHom_ext (Submonoid.powers ((p : ℕ) : BittnerRing V B))
    have hcomp : Ψ'.comp (algebraMap (BittnerRing V B) (BittnerInvP V B p)) = Φ := by
      apply hΦ_uniq
      intro X; exact hΨ' X
    have hcomp2 : Ψ.comp (algebraMap (BittnerRing V B) (BittnerInvP V B p)) = Φ := by
      apply RingHom.ext; intro r; exact IsLocalization.Away.lift_eq _ hunit r
    exact hcomp.trans hcomp2.symm

lemma part3 (R : Type u) [CommRing R] (p : ℕ) (x : R) :
    algebraMap R (Localization.Away ((p : ℕ) : R)) x = 0 ↔ ∃ n : ℕ, (p : R) ^ n * x = 0 := by
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers ((p : ℕ) : R))]
  constructor
  · rintro ⟨⟨y, n, rfl⟩, hy⟩; exact ⟨n, hy⟩
  · rintro ⟨n, hn⟩; exact ⟨⟨(p : R) ^ n, n, rfl⟩, hn⟩

lemma part4 (R : Type u) [CommRing R] (X Y Bl E L : R) (c : ℕ) (hc : 1 ≤ c)
    (hrel : X - Y = Bl - E) (hE : E = Y * ∑ j ∈ Finset.range c, L ^ j) :
    Bl = X + Y * ∑ j ∈ Finset.range (c - 1), L ^ (j + 1) := by
  have hsum : ∑ j ∈ Finset.range c, L ^ j = 1 + ∑ j ∈ Finset.range (c - 1), L ^ (j + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
    rw [Nat.add_sub_cancel, Finset.sum_range_succ', pow_zero, add_comm]
  rw [hE, hsum] at hrel
  linear_combination -hrel

lemma part5 (q : ℤ) :
    (q ^ 2 + q + 1) + 1 * q = q ^ 2 + 2 * q + 1 ∧
    (q ^ 2 + q + 1) - 1 = (q ^ 2 + 2 * q + 1) - (1 + q) := by
  constructor <;> ring

end OMA445381

theorem OMA.solution : type_of% @OMA.S_mo_445381.main :=
  ⟨OMA445381.part1, OMA445381.part2, OMA445381.part3, OMA445381.part4, OMA445381.part5⟩
