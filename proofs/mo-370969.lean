import OMAStatements.S_mo_370969
open OMA.S_mo_370969
open Matrix
open scoped BigOperators

lemma mo370969_pow (p k : ℕ) [Fact p.Prime] (L : Type*) [Field L] [CharP L p] [IsAlgClosed L] :
    Function.Bijective (fun x : L => x ^ p ^ k) := by
  constructor
  · intro x y h
    change iterateFrobenius L p k x = iterateFrobenius L p k y at h
    exact RingHom.injective (iterateFrobenius L p k) h
  · intro y
    exact IsAlgClosed.exists_pow_nat_eq y (pow_pos (Fact.out : p.Prime).pos _)

lemma mo370969_matrix (n : ℕ) (L : Type*) [Field L] (A : Matrix (Fin n) (Fin n) L)
    (b : Fin n → L) : (∃! x, A.mulVec x = b) ↔ A.det ≠ 0 := by
  constructor
  · rintro ⟨x, hx, hu⟩ hdet
    have hh : ∃ y : Fin n → L, y ≠ 0 ∧ A.mulVec y = 0 := by
      exact Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    obtain ⟨y, hy, hz⟩ := hh
    have he := hu (x + y) (by
      change A.mulVec (x + y) = b
      rw [Matrix.mulVec_add, hx, hz, add_zero])
    exact hy (add_left_cancel (he.trans (add_zero x).symm))
  · intro h
    have : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr h)
    refine ⟨(⅟ A).mulVec b, ?_, ?_⟩
    · change A.mulVec ((⅟ A).mulVec b) = b
      rw [Matrix.mulVec_mulVec, mul_invOf_self, Matrix.one_mulVec]
    · intro y hy
      change A.mulVec y = b at hy
      rw [← hy, Matrix.mulVec_mulVec, invOf_mul_self, Matrix.one_mulVec]

theorem OMA.solution : type_of% @OMA.S_mo_370969.main := by
  intro p hp K hK hchar L hL hAlg hClosure n a b
  have : CharP L p := (Algebra.charP_iff K L p).mp hchar
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  let t (i : Fin n) := n - 1 - (i : ℕ)
  let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => a i j ^ p ^ t i
  let B : Matrix (Fin n) (Fin n) L := A.map (algebraMap K L)
  let c : Fin n → L := fun i => algebraMap K L (b i) ^ p ^ t i
  let F : (Fin n → L) → (Fin n → L) := fun x j => x j ^ p ^ (n - 1)
  have hF : Function.Bijective F := by
    have h := mo370969_pow p (n - 1) L
    exact ⟨fun x y he => funext fun j => h.1 (congrFun he j),
      fun y => ⟨fun j => (h.2 (y j)).choose, funext fun j => (h.2 (y j)).choose_spec⟩⟩
  have hr (x : Fin n → L) :
      (∀ i : Fin n, ∑ j, algebraMap K L (a i j) * x j ^ p ^ (i : ℕ) =
        algebraMap K L (b i)) ↔ B.mulVec (F x) = c := by
    rw [funext_iff]
    apply forall_congr' fun i => ?_
    have hi : (i : ℕ) + t i = n - 1 := by
      dsimp [t]
      omega
    let f := iterateFrobenius L p (t i)
    have hf : Function.Injective f := RingHom.injective f
    rw [← hf.eq_iff]
    change f (∑ j, algebraMap K L (a i j) * x j ^ p ^ (i : ℕ)) = f (algebraMap K L (b i)) ↔ _
    rw [map_sum]
    simp only [map_mul, map_pow]
    change (∑ j, (algebraMap K L (a i j)) ^ p ^ t i *
      ((x j) ^ p ^ t i) ^ p ^ (i : ℕ)) = c i ↔ _
    simp only [Matrix.mulVec, dotProduct, B, A, Matrix.map_apply, Matrix.of_apply, map_pow, F]
    rw [show p ^ (n - 1) = p ^ t i * p ^ (i : ℕ) by rw [← pow_add, add_comm, hi]]
    simp only [pow_mul]
  have he : (∃! x : Fin n → L, ∀ i : Fin n, ∑ j, algebraMap K L (a i j) * x j ^ p ^ (i : ℕ) =
      algebraMap K L (b i)) ↔ ∃! y, B.mulVec y = c := by
    constructor
    · rintro ⟨x, hx, hu⟩
      refine ⟨F x, (hr x).mp hx, ?_⟩
      intro y hy
      obtain ⟨z, rfl⟩ := hF.2 y
      exact congrArg F (hu z ((hr z).mpr hy))
    · rintro ⟨y, hy, hu⟩
      obtain ⟨x, rfl⟩ := hF.2 y
      exact ⟨x, (hr x).mpr hy, fun z hz => hF.1 (hu (F z) ((hr z).mp hz))⟩
  rw [he, mo370969_matrix]
  change B.det ≠ 0 ↔ A.det ≠ 0
  rw [show B.det = algebraMap K L A.det by exact (RingHom.map_det _ _).symm, ← map_zero (algebraMap K L)]
  exact not_congr (RingHom.injective (algebraMap K L)).eq_iff
