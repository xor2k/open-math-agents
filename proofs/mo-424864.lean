import OMAStatements.S_mo_424864
import Mathlib

/-! The set `M(m,n)` is closed under products and conjugate transposes (monomial matrices:
`(P_sigma D_d)(P_tau D_e) = P_(tau sigma) D_(d')` with `d'(j) = d(tau^-1 j) e(j)`), so it is a
subgroup of the unitary group; its elements are unitary since the diagonal entries have modulus one.
The map `(sigma, d) -> P_sigma D_d` from permutations times `m`-th roots of unity is injective
(read off the nonzero entries) with image `M(m,n)`, giving the order `n! m^n`. -/

namespace OMA.P424864
open OMA.S_mo_424864

lemma entry {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : Fin n → ℂ) (i j : Fin n) :
    (σ.permMatrix ℂ * Matrix.diagonal d) i j = if σ i = j then d j else 0 := by
  simp [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.diagonal_apply]

lemma M_mul {m n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ M m n) (hB : B ∈ M m n) :
    A * B ∈ M m n := by
  obtain ⟨σ, d, hd, rfl⟩ := hA
  obtain ⟨τ, e, he, rfl⟩ := hB
  refine ⟨τ * σ, fun j => d (τ⁻¹ j) * e j, fun j => by rw [mul_pow, hd, he, one_mul], ?_⟩
  ext i j
  rw [Matrix.mul_apply, entry]
  simp_rw [entry]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases h : τ (σ i) = j
    · have : τ⁻¹ j = σ i := by rw [← h]; simp
      simp [h, this]
    · simp [h]
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

lemma M_star {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ M m n) : star A ∈ M m n := by
  obtain ⟨σ, d, hd, rfl⟩ := hA
  refine ⟨σ⁻¹, fun j => starRingEnd ℂ (d (σ j)), fun j => by rw [← map_pow, hd, map_one], ?_⟩
  ext i j
  rw [entry, Matrix.star_apply, entry]
  by_cases h : σ⁻¹ i = j
  · have : σ j = i := by rw [← h]; simp
    simp [h, this]
  · have : ¬ σ j = i := fun h' => h (by rw [← h']; simp)
    rw [if_neg h, if_neg this]
    simp

lemma M_unitary {m n : ℕ} (hm : 1 ≤ m) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ M m n) :
    A ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  obtain ⟨σ, d, hd, rfl⟩ := hA
  have hn : ∀ i, d i * starRingEnd ℂ (d i) = 1 := by
    intro i
    have h1 : ‖d i‖ ^ m = 1 := by rw [← norm_pow, hd, norm_one]
    have h2 : ‖d i‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp h1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h2]; simp
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [Matrix.star_apply, entry]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases h : i = j
    · subst h; simp [hn]
    · have : ¬ σ j = σ i := fun h' => h (σ.injective h').symm
      simp [this, h]
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

lemma M_one (m n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ M m n :=
  ⟨1, fun _ => 1, fun _ => one_pow _, by ext i j; simp [entry]⟩

noncomputable def Hsub (m n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n) ℂ) where
  carrier := {U | (U : Matrix (Fin n) (Fin n) ℂ) ∈ M m n}
  mul_mem' := fun ha hb => M_mul ha hb
  one_mem' := M_one m n
  inv_mem' := fun ha => M_star ha


noncomputable def phi (m n : ℕ) (p : Equiv.Perm (Fin n) × (Fin n → rootsOfUnity m ℂ)) :
    Matrix (Fin n) (Fin n) ℂ :=
  p.1.permMatrix ℂ * Matrix.diagonal (fun i => ((p.2 i : ℂˣ) : ℂ))

lemma phi_inj (m n : ℕ) : Function.Injective (phi m n) := by
  rintro ⟨σ, d⟩ ⟨τ, e⟩ h
  have h' : ∀ i j, (if σ i = j then ((d j : ℂˣ) : ℂ) else 0) =
      (if τ i = j then ((e j : ℂˣ) : ℂ) else 0) := by
    intro i j
    have := congrFun (congrFun h i) j
    simpa only [phi, entry] using this
  have hσ : σ = τ := by
    refine Equiv.ext fun i => ?_
    have := h' i (σ i)
    rw [if_pos rfl] at this
    by_contra hne
    rw [if_neg (fun h'' => hne h''.symm)] at this
    exact (d (σ i)).1.ne_zero this
  subst hσ
  have : d = e := by
    funext j
    have := h' (σ.symm j) j
    simp only [Equiv.apply_symm_apply, if_true] at this
    exact Subtype.ext (Units.ext this)
  rw [this]


lemma range_phi (m n : ℕ) (hm : 1 ≤ m) : Set.range (phi m n) = M m n := by
  ext U
  constructor
  · rintro ⟨⟨σ, d⟩, rfl⟩
    refine ⟨σ, fun i => ((d i : ℂˣ) : ℂ), fun i => ?_, rfl⟩
    exact (mem_rootsOfUnity' m _).mp (d i).2
  · rintro ⟨σ, d, hd, rfl⟩
    have hne : ∀ i, d i ≠ 0 := fun i h => by
      have := hd i
      rw [h, zero_pow (by omega)] at this
      exact zero_ne_one this
    refine ⟨(σ, fun i => ⟨Units.mk0 (d i) (hne i), ?_⟩), ?_⟩
    · rw [mem_rootsOfUnity']
      simpa using hd i
    · simp [phi]

lemma card_M (m n : ℕ) (hm : 1 ≤ m) : Nat.card (M m n) = n.factorial * m ^ n := by
  have : NeZero m := ⟨by omega⟩
  rw [← range_phi m n hm, ← Nat.card_congr (Equiv.ofInjective (phi m n) (phi_inj m n))]
  rw [Nat.card_prod, Nat.card_fun, Complex.card_rootsOfUnity]
  simp [Nat.card_eq_fintype_card, Fintype.card_perm]

end OMA.P424864

theorem OMA.solution : type_of% @OMA.S_mo_424864.main := by
  intro m n hm hn
  refine ⟨OMA.P424864.Hsub m n, fun U => Iff.rfl,
    fun U hU => OMA.P424864.M_unitary hm hU, ?_⟩
  rw [← OMA.P424864.card_M m n hm]
  exact Nat.card_congr
    { toFun := fun U => ⟨(U.1 : Matrix (Fin n) (Fin n) ℂ), U.2⟩
      invFun := fun U => ⟨⟨U.1, OMA.P424864.M_unitary hm U.2⟩, U.2⟩
      left_inv := fun U => rfl
      right_inv := fun U => rfl }
