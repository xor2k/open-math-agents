import OMAStatements.S_mse_3676029

open OMA.S_mse_3676029
open DirectSum

namespace OMA.P_mse_3676029

variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
variable (𝒜 : ℕ → Submodule A R) [GradedAlgebra 𝒜]

theorem homogeneous_induction {P : R → Prop} (h0 : P 0)
    (hh : ∀ i x, x ∈ 𝒜 i → P x)
    (ha : ∀ x y, P x → P y → P (x + y)) (x : R) : P x := by
  suffices h : ∀ z, P ((decomposeAddEquiv 𝒜).symm z) by simpa using h (decompose 𝒜 x)
  intro z
  induction z using DirectSum.induction_on with
  | zero => simpa using h0
  | of i y =>
    change P ((decompose 𝒜).symm (DirectSum.of _ i y))
    rw [decompose_symm_of]
    exact hh i y y.property
  | add x y hx hy => simpa only [map_add] using ha _ _ hx hy

theorem mem_veronese {d i : ℕ} {x : R} (hd : d ∣ i) (hx : x ∈ 𝒜 i) :
    x ∈ veroneseSubalgebra 𝒜 d := by
  obtain ⟨k, rfl⟩ := hd
  exact Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨k, hx⟩)

theorem power_mem {d i : ℕ} {x : R} (hx : x ∈ 𝒜 i) :
    x ^ d ∈ veroneseSubalgebra 𝒜 d :=
  mem_veronese 𝒜 (dvd_mul_right d i) (by simpa using SetLike.pow_mem_graded d hx)

noncomputable def projection (d : ℕ) : R →+ R :=
  (DirectSum.toAddMonoid fun i : ℕ =>
    if d ∣ i then (𝒜 i).subtype.toAddMonoidHom else 0).comp (decomposeAddEquiv 𝒜).toAddMonoidHom

theorem projection_homogeneous (d i : ℕ) (x : R) (hx : x ∈ 𝒜 i) :
    projection 𝒜 d x = if d ∣ i then x else 0 := by
  change DirectSum.toAddMonoid _ (decompose 𝒜 (⟨x, hx⟩ : 𝒜 i)) = _
  rw [decompose_coe, DirectSum.toAddMonoid_of]
  split <;> simp_all

noncomputable def retraction (d : ℕ) : R →ₗ[veroneseSubalgebra 𝒜 d] veroneseSubalgebra 𝒜 d := by
  let V := veroneseSubalgebra 𝒜 d
  let p := projection 𝒜 d
  have hp : ∀ x, p x ∈ V := by
    refine homogeneous_induction 𝒜 (P := fun x ↦ p x ∈ V) ?_ ?_ ?_
    · rw [map_zero]
      exact V.zero_mem
    · intro i x hx
      change projection 𝒜 d x ∈ V
      rw [projection_homogeneous 𝒜 d i x hx]
      split
      · exact mem_veronese 𝒜 ‹d ∣ i› hx
      · exact V.zero_mem
    · intro x y hx hy
      rw [map_add]
      exact V.add_mem hx hy
  have hmul (i : ℕ) (a : R) (ha : a ∈ 𝒜 i) (hi : d ∣ i) : ∀ x, p (a * x) = a * p x := by
    refine homogeneous_induction 𝒜 (P := fun x ↦ p (a * x) = a * p x) ?_ ?_ ?_
    · simp
    · intro j x hx
      change projection 𝒜 d (a * x) = a * projection 𝒜 d x
      rw [projection_homogeneous 𝒜 d (i + j) _ (SetLike.mul_mem_graded ha hx),
        projection_homogeneous 𝒜 d j x hx]
      by_cases hj : d ∣ j
      · rw [if_pos ((Nat.dvd_add_iff_right hi).1 hj), if_pos hj]
      · rw [if_neg (fun h ↦ hj ((Nat.dvd_add_iff_right hi).2 h)), if_neg hj, mul_zero]
    · intro x y hx hy
      simp only [mul_add, map_add, hx, hy]
  refine { toFun := fun x ↦ ⟨p x, hp x⟩, map_add' := ?_, map_smul' := ?_ }
  · intro x y
    exact Subtype.ext (map_add p x y)
  · intro a x
    apply Subtype.ext
    change p ((a : R) * x) = (a : R) * p x
    have ha : ∀ y, p ((a : R) * y) = (a : R) * p y := by
      refine Algebra.adjoin_induction (p := fun b _ ↦ ∀ y, p (b * y) = b * p y)
        ?_ ?_ ?_ ?_ a.property
      · intro b hb
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hb
        exact hmul (d * k) b hk (dvd_mul_right d k)
      · intro b
        apply hmul 0 _ _ (dvd_zero d)
        rw [Algebra.algebraMap_eq_smul_one]
        exact (𝒜 0).smul_mem b (SetLike.one_mem_graded 𝒜)
      · intro b c _ _ hb hc y
        rw [add_mul, map_add, hb, hc, add_mul]
      · intro b c _ _ hb hc y
        rw [mul_assoc, hb, hc, mul_assoc]
    exact ha x

theorem retraction_surjective (d : ℕ) : Function.Surjective (retraction 𝒜 d) := by
  have h1 : retraction 𝒜 d 1 = 1 := by
    apply Subtype.ext
    change projection 𝒜 d 1 = 1
    rw [projection_homogeneous 𝒜 d 0 1 (SetLike.one_mem_graded 𝒜), if_pos (dvd_zero d)]
  intro a
  refine ⟨a • (1 : R), ?_⟩
  rw [map_smul, h1, smul_eq_mul, mul_one]

theorem homogeneous_generators [Algebra.FiniteType A R] :
    ∃ s : Finset R, Algebra.adjoin A (s : Set R) = ⊤ ∧ ∀ x ∈ s, ∃ i, x ∈ 𝒜 i := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := A) (A := R)
  let f (j : Σ x : s, (decompose 𝒜 x.1).support) : R := (decompose 𝒜 j.1.1 j.2 : R)
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [← top_le_iff, ← hs, Algebra.adjoin_le_iff]
    intro x hx
    rw [← sum_support_decompose 𝒜 x]
    refine sum_mem fun i hi ↦ Algebra.subset_adjoin ?_
    exact Finset.mem_image.mpr ⟨⟨⟨x, hx⟩, i, hi⟩, Finset.mem_univ _, rfl⟩
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨j.2, (decompose 𝒜 j.1.1 j.2).property⟩

end OMA.P_mse_3676029

open OMA.P_mse_3676029

theorem OMA.solution : type_of% @OMA.S_mse_3676029.main := by
  classical
  intro A R _ _ _ 𝒜 _ d hd
  let V := veroneseSubalgebra 𝒜 d
  change Algebra.IsIntegral V R ∧ (Algebra.FiniteType A R ↔
    Algebra.FiniteType A V ∧ Module.Finite V R)
  have integral_power {B : Type} [CommRing B] [Algebra B R] {x : R}
      (h : ∃ b : B, algebraMap B R b = x ^ d) : IsIntegral B x := by
    obtain ⟨b, hb⟩ := h
    exact IsIntegral.of_pow hd (hb ▸ isIntegral_algebraMap)
  refine ⟨⟨homogeneous_induction 𝒜 (isIntegral_zero : IsIntegral V (0 : R))
    (fun i x hx ↦ integral_power ⟨⟨x ^ d, power_mem 𝒜 hx⟩, rfl⟩)
    (fun _ _ hx hy ↦ hx.add hy)⟩, ?_⟩
  constructor
  · intro h
    obtain ⟨s, hs, hh⟩ := homogeneous_generators 𝒜
    let f (x : s) : V :=
      ⟨x.1 ^ d, by obtain ⟨i, hi⟩ := hh x x.property; exact power_mem 𝒜 hi⟩
    let B := Algebra.adjoin A (Set.range f)
    letI : Algebra.FiniteType A B := Algebra.FiniteType.adjoin_of_finite (Set.finite_range f)
    letI : Algebra.FiniteType B R := Algebra.FiniteType.of_restrictScalars_finiteType A B R
    haveI : Algebra.IsIntegral B R := by
      constructor
      have hle : Algebra.adjoin A (s : Set R) ≤ (integralClosure B R).restrictScalars A := by
        apply Algebra.adjoin_le
        intro x hx
        exact integral_power ⟨⟨f ⟨x, hx⟩, Algebra.subset_adjoin ⟨⟨x, hx⟩, rfl⟩⟩, rfl⟩
      intro x
      exact hle (hs ▸ Algebra.mem_top)
    letI : Module.Finite B R := Algebra.IsIntegral.finite
    haveI : Module.Finite B V :=
      Module.Finite.of_surjective ((retraction 𝒜 d).restrictScalars B) (retraction_surjective 𝒜 d)
    exact ⟨Algebra.FiniteType.trans ‹Algebra.FiniteType A B› (Module.Finite.finiteType V),
      Module.Finite.of_restrictScalars_finite B V R⟩
  · rintro ⟨hV, hR⟩
    exact Algebra.FiniteType.trans hV (Module.Finite.finiteType R)
