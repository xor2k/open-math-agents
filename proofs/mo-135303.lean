import OMAStatements.S_mo_135303
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

namespace OMA.S_mo_135303_aux

open OMA.S_mo_135303

private lemma add_map_zero {R : Type*} [Ring R] (f : R → R)
    (hf : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have h : f 0 + f 0 = f 0 + 0 := by
    rw [← hf, add_zero, add_zero]
  exact add_left_cancel h

private lemma add_map_neg {R : Type*} [Ring R] (f : R → R)
    (hf : ∀ x y, f (x + y) = f x + f y) (x : R) : f (-x) = -f x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← hf, neg_add_cancel, add_map_zero f hf]

private lemma add_map_sub {R : Type*} [Ring R] (f : R → R)
    (hf : ∀ x y, f (x + y) = f x + f y) (x y : R) : f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, hf, add_map_neg f hf, sub_eq_add_neg]

private lemma add_map_two_mul {R : Type*} [Ring R] (f : R → R)
    (hf : ∀ x y, f (x + y) = f x + f y) (x : R) : f (2 * x) = 2 * f x := by
  rw [two_mul, hf, two_mul]

private lemma part1 {R : Type*} [Ring R] (d σ : R → R) (hd : IsParityDGA d σ)
    (a b : R) (hσa : σ a = -a) (hda : d a = 0) (hσb : σ b = -b)
    (hdb : d b = superComm 3 3 a a) :
    d (masseyCube a b) = 0 ∧
    masseyCube a b = -masseyTriple σ a a b b ∧
    (∀ b' : R, d b' = superComm 3 3 a a →
      masseyCube a b' - masseyCube a b = superComm 3 5 a (b' - b) ∧
      d (b' - b) = 0) ∧
    (∀ w : R, σ w = w →
      let a' := a + d w
      let b' := b + 2 * (w * a - a * w + w * d w)
      σ a' = -a' ∧ d a' = 0 ∧ σ b' = -b' ∧ d b' = superComm 3 3 a' a' ∧
      masseyCube a' b' - masseyCube a b =
        d (w * b - b * w + 2 * (w * w * a - w * a * w + w * w * d w))) := by
  rcases hd with ⟨hd_add, _, hσ_add, hσ_mul, hσ_inv, hd_σ, hd_d, hd_leibniz⟩
  have hdb' : d b = a * a + a * a := by
    simpa [superComm] using hdb
  have hσd : ∀ x, σ (d x) = -d (σ x) := fun x => by
    have h := congrArg Neg.neg (hd_σ x)
    simpa using h.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [masseyCube, superComm]
    norm_num
    rw [hd_add, hd_leibniz, hd_leibniz, hda, hσa, hσb, hdb']
    noncomm_ring
  · simp only [masseyCube, masseyTriple, superComm]
    norm_num
    rw [hσa]
    noncomm_ring
  · intro b' hdb2
    refine ⟨?_, ?_⟩
    · simp only [masseyCube, superComm]
      norm_num
      noncomm_ring
    · rw [add_map_sub d hd_add, hdb2, hdb, sub_self]
  · intro w hσw
    dsimp only
    have hσdw : σ (d w) = -d w := by
      rw [hσd w, hσw]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hσ_add, hσa, hσdw]
      abel
    · rw [hd_add, hda, hd_d, add_zero]
    · rw [hσ_add, hσb, add_map_two_mul σ hσ_add, hσ_add, add_map_sub σ hσ_add,
          hσ_mul, hσ_mul, hσ_mul, hσw, hσa, hσdw]
      noncomm_ring
    · simp only [superComm]
      norm_num
      rw [hd_add, hdb', add_map_two_mul d hd_add, hd_add, add_map_sub d hd_add,
          hd_leibniz, hd_leibniz, hd_leibniz, hda, hσw, hσa, hd_d]
      noncomm_ring
    · simp only [masseyCube, superComm]
      norm_num
      simp only [add_map_two_mul d hd_add, hd_add, add_map_sub d hd_add, hd_leibniz,
        hdb', hda, hd_d, hσ_mul, hσw, hσb, hσa]
      simp only [two_mul]
      noncomm_ring

private lemma part2 {R : Type*} [Ring R] (d σ : R → R) (hd : IsParityDGA d σ)
    (x y z u v : R) (hdx : d x = 0) (hdy : d y = 0) (hdz : d z = 0)
    (hdu : d u = x * y) (hdv : d v = y * z) :
    d (masseyTriple σ x z u v) = 0 ∧
    (∀ u' v' : R, d u' = x * y → d v' = y * z →
      masseyTriple σ x z u' v' - masseyTriple σ x z u v =
        σ x * (v' - v) - (u' - u) * z ∧
      d (u' - u) = 0 ∧ d (v' - v) = 0) ∧
    (∀ w : R,
      d (u + w * y) = (x + d w) * y ∧
      masseyTriple σ (x + d w) z (u + w * y) v - masseyTriple σ x z u v =
        -d (σ w * v)) ∧
    (σ u = -(σ x * σ y) → ∀ w : R,
      d (v + σ y * w) = y * (z + d w) ∧
      masseyTriple σ x (z + d w) u (v + σ y * w) - masseyTriple σ x z u v =
        -d (σ u * w)) := by
  rcases hd with ⟨hd_add, _, hσ_add, hσ_mul, hσ_inv, hd_σ, hd_d, hd_leibniz⟩
  have hσd : ∀ a, σ (d a) = -d (σ a) := fun a => by
    have h := congrArg Neg.neg (hd_σ a)
    simpa using h.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [masseyTriple]
    rw [add_map_sub d hd_add, hd_leibniz, hd_leibniz, hd_σ, hdx, add_map_zero σ hσ_add,
        hσ_inv, hdv, hdu, hdz]
    noncomm_ring
  · intro u' v' hdu' hdv'
    refine ⟨?_, ?_, ?_⟩
    · simp only [masseyTriple]
      noncomm_ring
    · rw [add_map_sub d hd_add, hdu', hdu, sub_self]
    · rw [add_map_sub d hd_add, hdv', hdv, sub_self]
  · intro w
    refine ⟨?_, ?_⟩
    · rw [hd_add, hd_leibniz, hdu, hdy]
      noncomm_ring
    · simp only [masseyTriple]
      rw [hσ_add, hd_leibniz, hσ_inv, hdv, hσd]
      noncomm_ring
  · intro _ w
    refine ⟨?_, ?_⟩
    · rw [hd_add, hd_leibniz, hd_σ, hdy, add_map_zero σ hσ_add, hσ_inv, hdv]
      noncomm_ring
    · simp only [masseyTriple]
      rw [hd_leibniz, hd_σ, hdu, hσ_inv, hσ_mul]
      noncomm_ring

private lemma part3 {R : Type*} [Ring R] :
    (∀ x y z : R,
      superComm 1 2 x (superComm 1 1 y z) +
      superComm 1 2 y (superComm 1 1 z x) +
      superComm 1 2 z (superComm 1 1 x y) = 0) ∧
    (∀ (d σ : R → R), IsParityDGA d σ →
      ∀ x y : R, σ x = -x → σ y = -y →
        d (superComm 1 1 x y) = superComm 2 1 (d x) y - superComm 1 2 x (d y)) := by
  refine ⟨?_, ?_⟩
  · intro x y z
    simp only [superComm]
    norm_num
    noncomm_ring
  · intro d σ hd x y hσx hσy
    rcases hd with ⟨hd_add, _, _, _, _, _, _, hd_leibniz⟩
    simp only [superComm]
    norm_num
    rw [hd_add, hd_leibniz, hd_leibniz, hσx, hσy]
    noncomm_ring

private lemma part4 {R : Type*} [CommRing R] (d₃ : R → R) (hd₃ : IsDerivation d₃)
    (t u : R) (hdt : d₃ t = u) :
    (∀ k : ℕ, d₃ (t ^ (k + 1)) = ((k + 1 : ℕ) : R) * t ^ k * u) ∧
    (∀ {M : Type*} [AddCommGroup M] (d₅ : R →+ M),
      (∀ x, d₅ (d₃ x) = 0) →
      ∀ k : ℕ, (k + 1) • d₅ (t ^ k * u) = 0) := by
  rcases hd₃ with ⟨hd_add, hd_mul⟩
  have hpow : ∀ k : ℕ, d₃ (t ^ (k + 1)) = ((k + 1 : ℕ) : R) * t ^ k * u := by
    intro k
    induction k with
    | zero =>
      simp [hdt]
    | succ k ih =>
      rw [pow_succ t (k + 1), hd_mul, ih, hdt]
      push_cast
      ring
  refine ⟨hpow, ?_⟩
  intro M _ d₅ hd₅ k
  have h1 : (k + 1) • d₅ (t ^ k * u) = d₅ ((k + 1) • (t ^ k * u)) :=
    (map_nsmul d₅ (k + 1) (t ^ k * u)).symm
  rw [h1, nsmul_eq_mul, ← mul_assoc, ← hpow k, hd₅]

end OMA.S_mo_135303_aux

theorem OMA.solution : type_of% @OMA.S_mo_135303.main :=
  ⟨fun d σ hd a b hσa hda hσb hdb => OMA.S_mo_135303_aux.part1 d σ hd a b hσa hda hσb hdb,
   fun d σ hd x y z u v hdx hdy hdz hdu hdv =>
     OMA.S_mo_135303_aux.part2 d σ hd x y z u v hdx hdy hdz hdu hdv,
   OMA.S_mo_135303_aux.part3,
   fun d₃ hd₃ t u hdt => OMA.S_mo_135303_aux.part4 d₃ hd₃ t u hdt⟩
