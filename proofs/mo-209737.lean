import OMAStatements.S_mo_209737
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace OMA.S_mo_209737.Proof

private lemma pair_zero_right {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (E : EllipticPairing F V) (u : V) : E.pair u 0 = 0 := by
  simpa using E.pair_smul_right 0 u 0

private lemma pair_sub_left {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (E : EllipticPairing F V) (u₁ u₂ v : V) :
    E.pair (u₁ - u₂) v = E.pair u₁ v - E.pair u₂ v := by
  rw [sub_eq_add_neg, E.pair_add_left, ← neg_one_smul F u₂, E.pair_smul_left]
  ring

private lemma part1 {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (E : EllipticPairing F V) (ρ : V)
    (hLStar : E.LStar ρ = 0) (hpair : E.pair E.one ρ = 1) :
    (∀ f, (∃ u, E.L u = f) → E.pair f ρ = 0) ∧
    (∀ u₁ u₂, E.L u₁ = E.L u₂ ↔ ∃ c : F, u₁ = u₂ + c • E.one) ∧
    (∀ f, (∃ u, E.L u = f) → ∃! u₀, E.L u₀ = f ∧ E.pair u₀ ρ = 0) ∧
    (E.LStar E.one = 0 → ∀ f, (∃ u, E.L u = f) → E.pair f E.one = 0) := by
  have hL_one : E.L E.one = 0 := (E.ker_L E.one).mpr ⟨1, by simp⟩
  have hdiff : ∀ u₁ u₂, E.L u₁ = E.L u₂ ↔ ∃ c : F, u₁ = u₂ + c • E.one := by
    intro u₁ u₂
    rw [← sub_eq_zero, ← map_sub, E.ker_L]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, eq_add_of_sub_eq' hc⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c, by abel⟩
  refine ⟨?_, hdiff, ?_, ?_⟩
  · rintro f ⟨u, rfl⟩
    rw [E.adjoint, hLStar, pair_zero_right]
  · rintro f ⟨u, rfl⟩
    refine ⟨u - E.pair u ρ • E.one, ⟨?_, ?_⟩, ?_⟩
    · rw [map_sub, map_smul, hL_one, smul_zero, sub_zero]
    · rw [pair_sub_left, E.pair_smul_left, hpair, mul_one, sub_self]
    · rintro v ⟨hvL, hvρ⟩
      obtain ⟨c, hc⟩ := (hdiff v (u - E.pair u ρ • E.one)).mp (by
        rw [hvL, map_sub, map_smul, hL_one, smul_zero, sub_zero])
      have h0 : E.pair v ρ = 0 := hvρ
      rw [hc, E.pair_add_left, E.pair_smul_left, hpair, pair_sub_left, E.pair_smul_left,
        hpair, mul_one, sub_self, zero_add, mul_one] at h0
      rw [hc, h0, zero_smul, add_zero]
  · rintro h1 f ⟨u, rfl⟩
    rw [E.adjoint, h1, pair_zero_right]

private lemma sum_mulVec_mul {F : Type} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (u v : Fin n → F) :
    (∑ i : Fin n, (A.mulVec u) i * v i) = ∑ j : Fin n, u j * (A.transpose.mulVec v) j := by
  calc
    (∑ i : Fin n, (A.mulVec u) i * v i)
        = ∑ i : Fin n, (∑ j : Fin n, A i j * u j) * v i := rfl
    _ = ∑ i : Fin n, ∑ j : Fin n, A i j * u j * v i := by simp only [Finset.sum_mul]
    _ = ∑ j : Fin n, ∑ i : Fin n, u j * (A.transpose j i * v i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        simp [Matrix.transpose_apply]
        ring
    _ = ∑ j : Fin n, u j * (A.transpose.mulVec v) j := by
        simp only [← Finset.mul_sum, Matrix.mulVec, dotProduct]

private lemma part2 {F : Type} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (ρ : Fin n → F)
    (hker : ∀ u, A.mulVec u = 0 ↔ ∃ c : F, u = fun _ => c)
    (hρ : A.transpose.mulVec ρ = 0)
    (hsum : (∑ i : Fin n, ρ i) = 1) :
    (∀ ψ, A.transpose.mulVec ψ = 0 ↔ ∃ c : F, ψ = c • ρ) ∧
    (∀ f, (∃ u, A.mulVec u = f) ↔ ∑ i : Fin n, f i * ρ i = 0) ∧
    (∀ f, ∑ i : Fin n, f i * ρ i = 0 →
      ∃! u, A.mulVec u = f ∧ ∑ i : Fin n, u i * ρ i = 0) := by
  have hn : 0 < n := by
    by_contra hn0
    have h0 : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst h0
    simp at hsum
  let one : Fin n → F := fun _ => 1
  have hone_ne : one ≠ 0 := by
    intro h
    have := congr_fun h ⟨0, hn⟩
    simp [one] at this
  have hρ_ne : ρ ≠ 0 := by
    intro h
    simp [h] at hsum
  have hker_eq : LinearMap.ker A.mulVecLin = Submodule.span F {one} := by
    ext u
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, hker, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, by ext; simp [one]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c, by ext; simp [one]⟩
  have hker_dim : Module.finrank F (LinearMap.ker A.mulVecLin) = 1 := by
    rw [hker_eq, finrank_span_singleton hone_ne]
  have hfin_pi : Module.finrank F (Fin n → F) = n := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hrank : A.rank + 1 = n := by
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [← Matrix.rank, hker_dim, hfin_pi] at h
    exact h
  have hkerT_dim : Module.finrank F (LinearMap.ker A.transpose.mulVecLin) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker A.transpose.mulVecLin
    rw [← Matrix.rank, Matrix.rank_transpose, hfin_pi] at h
    omega
  have hspan_le : Submodule.span F {ρ} ≤ LinearMap.ker A.transpose.mulVecLin :=
    (Submodule.span_singleton_le_iff_mem ρ _).mpr (by
      rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply])
  have hkerT_eq : Submodule.span F {ρ} = LinearMap.ker A.transpose.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [finrank_span_singleton hρ_ne, hkerT_dim])
  have h1 : ∀ ψ, A.transpose.mulVec ψ = 0 ↔ ∃ c : F, ψ = c • ρ := by
    intro ψ
    rw [← Matrix.mulVecLin_apply, ← LinearMap.mem_ker, ← hkerT_eq, Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
  let φ : (Fin n → F) →ₗ[F] F :=
    { toFun := fun f => ∑ i : Fin n, f i * ρ i
      map_add' := fun f g => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
        RingHom.id_apply] }
  have hrange_le : LinearMap.range A.mulVecLin ≤ LinearMap.ker φ := by
    rintro f ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    change ∑ i : Fin n, (A.mulVecLin u) i * ρ i = 0
    rw [Matrix.mulVecLin_apply, sum_mulVec_mul, hρ]
    simp
  have hφ_surj : Function.Surjective φ := fun x =>
    ⟨fun _ => x, by simp [φ, ← Finset.mul_sum, hsum]⟩
  have hkerφ_dim : Module.finrank F (LinearMap.ker φ) = A.rank := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self, hfin_pi] at h
    omega
  have hrange_eq : LinearMap.range A.mulVecLin = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hrange_le (by rw [← Matrix.rank, hkerφ_dim])
  have h2 : ∀ f, (∃ u, A.mulVec u = f) ↔ ∑ i : Fin n, f i * ρ i = 0 := by
    intro f
    simpa [LinearMap.mem_range, LinearMap.mem_ker, φ] using SetLike.ext_iff.mp hrange_eq f
  let E : EllipticPairing F (Fin n → F) :=
    { pair := fun u v => ∑ i : Fin n, u i * v i
      pair_add_left := fun u₁ u₂ v => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      pair_smul_left := fun c u v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      pair_add_right := fun u v₁ v₂ => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      pair_smul_right := fun c u v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]
      L := A.mulVecLin
      LStar := A.transpose.mulVecLin
      adjoint := fun u v => sum_mulVec_mul A u v
      one := one
      ker_L := fun u => by
        simp only [Matrix.mulVecLin_apply, hker]
        constructor
        · rintro ⟨c, rfl⟩
          exact ⟨c, by ext; simp [one]⟩
        · rintro ⟨c, rfl⟩
          exact ⟨c, by ext; simp [one]⟩ }
  have hp1 := (part1 E ρ hρ (by simpa [E, one] using hsum)).2.2.1
  refine ⟨h1, h2, fun f hf => hp1 f ((h2 f).mpr hf)⟩

private lemma part3 :
    (∀ u, nonDivMatrix.mulVec u = 0 ↔ ∃ c : ℚ, u = fun _ => c) ∧
    nonDivMatrix.transpose.mulVec nonDivDensity = 0 ∧
    (∀ i : Fin 3, 0 < nonDivDensity i) ∧
    (∑ i : Fin 3, nonDivDensity i) = 1 ∧
    (∃ f₁ : Fin 3 → ℚ, (∑ i : Fin 3, f₁ i) = 0 ∧ ¬ ∃ u, nonDivMatrix.mulVec u = f₁) ∧
    (∃ f₂ : Fin 3 → ℚ, (∑ i : Fin 3, f₂ i) ≠ 0 ∧ ∃ u, nonDivMatrix.mulVec u = f₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    constructor
    · intro h
      have h0 := congr_fun h 0
      have h1 := congr_fun h 1
      have h2 := congr_fun h 2
      simp [nonDivMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
      refine ⟨u 0, ?_⟩
      funext i
      fin_cases i
      · rfl
      · change u 1 = u 0
        linarith
      · change u 2 = u 0
        linarith
    · rintro ⟨c, rfl⟩
      ext i
      fin_cases i <;> simp [nonDivMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · ext i
    fin_cases i <;> simp [nonDivMatrix, nonDivDensity, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      norm_num
  · intro i
    fin_cases i <;> simp [nonDivDensity] <;> norm_num
  · simp [nonDivDensity, Fin.sum_univ_three]
    norm_num
  · refine ⟨![-1, 0, 1], by simp [Fin.sum_univ_three], ?_⟩
    rintro ⟨u, hu⟩
    have h0 := congr_fun hu 0
    have h1 := congr_fun hu 1
    have h2 := congr_fun hu 2
    simp [nonDivMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
    linarith
  · refine ⟨![1, 1, -1], by simp [Fin.sum_univ_three], ![0, 0, 1], ?_⟩
    ext i
    fin_cases i <;> simp [nonDivMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

end OMA.S_mo_209737.Proof

theorem OMA.solution : type_of% @OMA.S_mo_209737.main :=
  ⟨fun E ρ hLStar hpair => OMA.S_mo_209737.Proof.part1 E ρ hLStar hpair,
   fun A ρ hker hρ hsum => OMA.S_mo_209737.Proof.part2 A ρ hker hρ hsum,
   OMA.S_mo_209737.Proof.part3⟩
