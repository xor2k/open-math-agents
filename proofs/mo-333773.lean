import OMAStatements.S_mo_333773
import Mathlib.NumberTheory.Padics.Hensel

open OMA.S_mo_333773
open Polynomial
open Matrix

section
variable [Fact (Nat.Prime 11)]

lemma oma_padic_root :
    ∃ x : ℤ_[11], x ^ 2 - 3 * x + 1 = 0 ∧ 2 * x - 3 ≠ 0 := by
  let F : ℤ_[11][X] := X ^ 2 - C 3 * X + 1
  have he (z : ℤ_[11]) : aeval z F = z ^ 2 - 3 * z + 1 := by simp [F]
  have hd (z : ℤ_[11]) : aeval z (derivative F) = 2 * z - 3 := by
    simp [F, derivative_pow, derivative_mul]
  have hu : ‖(15 : ℤ_[11])‖ = 1 := by
    apply le_antisymm (PadicInt.norm_le_one _)
    by_contra! h
    obtain ⟨k, hk⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp h
    have hh := congrArg (PadicInt.toZMod : ℤ_[11] →+* ZMod 11) hk
    rw [map_mul] at hh
    change PadicInt.toZMod (↑(15 : ℕ) : ℤ_[11]) =
      PadicInt.toZMod (↑(11 : ℕ) : ℤ_[11]) * PadicInt.toZMod k at hh
    rw [map_natCast, map_natCast] at hh
    have h₀ : (11 : ZMod 11) = 0 := ZMod.natCast_self 11
    have h₁₅ : (15 : ZMod 11) ≠ 0 := by
      intro hz
      have hval := congrArg ZMod.val hz
      change ZMod.val (↑(15 : ℕ) : ZMod 11) = ZMod.val 0 at hval
      rw [ZMod.val_natCast, ZMod.val_zero] at hval
      norm_num at hval
    exact h₁₅ (by simpa [h₀] using hh)
  have hh : ‖aeval (9 : ℤ_[11]) F‖ < ‖aeval (9 : ℤ_[11]) (derivative F)‖ ^ 2 := by
    rw [he, hd]
    have h₁ : (9 : ℤ_[11]) ^ 2 - 3 * 9 + 1 = 55 := by norm_num
    have h₂ : (2 : ℤ_[11]) * 9 - 3 = 15 := by norm_num
    rw [h₁, h₂, hu, one_pow]
    apply (PadicInt.norm_lt_one_iff_dvd _).mpr
    exact ⟨5, by norm_num⟩
  obtain ⟨x, hx, _, hdx, _⟩ := hensels_lemma hh
  rw [he] at hx
  rw [hd, hd] at hdx
  have h₃ : (2 : ℤ_[11]) * 9 - 3 = 15 := by norm_num
  rw [h₃, hu] at hdx
  exact ⟨x, hx, fun h => by simp [h] at hdx⟩

def oma_nat_matrix : Matrix (Fin 2) (Fin 2) ℕ :=
  !![2, 1; 1, 1]

def oma_element : Matrix.SpecialLinearGroup (Fin 2) (Localization.Away (11 : ℤ)) :=
  ⟨!![2, 1; 1, 1], by norm_num [Matrix.det_fin_two]⟩

lemma oma_cast_element :
    (Matrix.SpecialLinearGroup.map (awayToPadic 11) oma_element).1 =
      oma_nat_matrix.map (Nat.castRingHom ℚ_[11]) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    change awayToPadic 11 _ = (Nat.castRingHom ℚ_[11]) _ <;>
    norm_num [oma_nat_matrix, oma_element]
  exact map_ofNat (awayToPadic 11) 2

end

lemma oma_nat_matrix_strict :
    StrictMono (fun k : ℕ => (oma_nat_matrix ^ k) 0 0) := by
  have hs (k : ℕ) :
      (oma_nat_matrix ^ (k + 1)) 0 0 =
        2 * (oma_nat_matrix ^ k) 0 0 + (oma_nat_matrix ^ k) 1 0 := by
    rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two]
    simp [oma_nat_matrix]
  have hp (k : ℕ) : 0 < (oma_nat_matrix ^ k) 0 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hs]
      omega
  apply strictMono_nat_of_lt_succ
  intro k
  have h := hp k
  change (oma_nat_matrix ^ k) 0 0 < (oma_nat_matrix ^ (k + 1)) 0 0
  rw [hs]
  omega

section
variable [Fact (Nat.Prime 11)]

lemma oma_element_injective : Function.Injective (fun k : ℕ => oma_element ^ k) := by
  intro k l h
  have h' := congrArg (Matrix.SpecialLinearGroup.map (awayToPadic 11)) h
  simp only [map_pow] at h'
  have h'' := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) ℚ_[11] => g.1) h'
  simp only [Matrix.SpecialLinearGroup.coe_pow, oma_cast_element, ← Matrix.map_pow] at h''
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ_[11] => M 0 0) h''
  change ((oma_nat_matrix ^ k) 0 0 : ℚ_[11]) = ((oma_nat_matrix ^ l) 0 0 : ℚ_[11]) at he
  exact oma_nat_matrix_strict.injective (Nat.cast_injective he)

end

section
variable [Fact (Nat.Prime 11)]

lemma oma_lattice_fixed
    (v : Module.Basis (Fin 2) ℚ_[11] (Fin 2 → ℚ_[11]))
    (a : Fin 2 → ℤ)
    (T : (Fin 2 → ℚ_[11]) →ₗ[ℚ_[11]] (Fin 2 → ℚ_[11]))
    (u : Fin 2 → ℤ_[11]ˣ)
    (he : ∀ i, T (v i) = ((u i : ℤ_[11]) : ℚ_[11]) • v i) :
    (apartmentLattice v a).map (T.restrictScalars ℤ_[11]) = apartmentLattice v a := by
  let w : Fin 2 → Fin 2 → ℚ_[11] := fun i => (11 : ℚ_[11]) ^ (a i) • v i
  have hw (i : Fin 2) :
      T.restrictScalars ℤ_[11] (w i) = (u i : ℤ_[11]) • w i := by
    change T ((11 : ℚ_[11]) ^ (a i) • v i) = _
    rw [map_smul, he, smul_comm]
    rfl
  change (Submodule.span ℤ_[11] (Set.range w)).map _ = _
  rw [Submodule.map_span]
  have hr : (T.restrictScalars ℤ_[11]) '' Set.range w =
      Set.range (fun i => T.restrictScalars ℤ_[11] (w i)) := by
    ext z
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨w i, ⟨i, rfl⟩, rfl⟩
  rw [hr]
  change Submodule.span ℤ_[11] (Set.range fun i => T.restrictScalars ℤ_[11] (w i)) =
    Submodule.span ℤ_[11] (Set.range w)
  simp_rw [hw]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hm := Submodule.smul_mem
      (Submodule.span ℤ_[11] (Set.range fun j => (u j : ℤ_[11]) • w j))
      ((u i)⁻¹ : ℤ_[11]ˣ).val
      (Submodule.subset_span (Set.mem_range_self i))
    simpa [smul_smul] using hm

lemma oma_power_eigen
    (v : Module.Basis (Fin 2) ℚ_[11] (Fin 2 → ℚ_[11]))
    (u : Fin 2 → ℤ_[11]ˣ)
    (he : ∀ i, Matrix.toLin' (Matrix.SpecialLinearGroup.map (awayToPadic 11) oma_element).1
      (v i) = ((u i : ℤ_[11]) : ℚ_[11]) • v i)
    (k : ℕ) (i : Fin 2) :
    Matrix.toLin' (Matrix.SpecialLinearGroup.map (awayToPadic 11) (oma_element ^ k)).1
      (v i) = (((u i ^ k : ℤ_[11]ˣ) : ℤ_[11]) : ℚ_[11]) • v i := by
  simp only [map_pow, Matrix.SpecialLinearGroup.coe_pow]
  induction k with
  | zero => simp [Matrix.toLin'_one]
  | succ k ih =>
    rw [pow_succ', Matrix.toLin'_mul, LinearMap.comp_apply, ih, map_smul, he, smul_smul]
    simp [pow_succ', mul_comm]

lemma oma_powers_stabilize
    (v : Module.Basis (Fin 2) ℚ_[11] (Fin 2 → ℚ_[11]))
    (u : Fin 2 → ℤ_[11]ˣ)
    (he : ∀ i, Matrix.toLin' (Matrix.SpecialLinearGroup.map (awayToPadic 11) oma_element).1
      (v i) = ((u i : ℤ_[11]) : ℚ_[11]) • v i) :
    Set.range (fun k : ℕ => oma_element ^ k) ⊆ apartmentStabilizer 11 2 v := by
  rintro _ ⟨k, rfl⟩ a
  refine ⟨1, ?_⟩
  rw [oma_lattice_fixed v a _ (fun i => u i ^ k) (oma_power_eigen v u he k)]
  simp

end

section
variable [Fact (Nat.Prime 11)]

lemma oma_eigenbasis :
    ∃ (v : Module.Basis (Fin 2) ℚ_[11] (Fin 2 → ℚ_[11])) (u : Fin 2 → ℤ_[11]ˣ),
      ∀ i, Matrix.toLin' (Matrix.SpecialLinearGroup.map (awayToPadic 11) oma_element).1
        (v i) = ((u i : ℤ_[11]) : ℚ_[11]) • v i := by
  obtain ⟨x, hx, hne⟩ := oma_padic_root
  let y : ℤ_[11] := 3 - x
  have hy : y ^ 2 - 3 * y + 1 = 0 := by
    dsimp [y]
    linear_combination hx
  have hxy : x * y = 1 := by
    dsimp [y]
    linear_combination -hx
  have hdiff : x ≠ y := by
    intro h
    apply hne
    dsimp [y] at h
    linear_combination h
  let u₀ : ℤ_[11]ˣ := ⟨x, y, hxy, by rwa [mul_comm]⟩
  let u : Fin 2 → ℤ_[11]ˣ := ![u₀, u₀⁻¹]
  let z : Fin 2 → ℚ_[11] := fun i => ((u i : ℤ_[11]) : ℚ_[11])
  have hz₀ : z 0 = (x : ℚ_[11]) := rfl
  have hz₁ : z 1 = (y : ℚ_[11]) := rfl
  have hroot (i : Fin 2) : z i ^ 2 - 3 * z i + 1 = 0 := by
    fin_cases i
    · change z 0 ^ 2 - 3 * z 0 + 1 = 0
      rw [hz₀]
      simpa only [map_add, map_sub, map_pow, map_mul, map_ofNat, map_one, map_zero,
        PadicInt.algebraMap_apply] using
        congrArg (algebraMap ℤ_[11] ℚ_[11]) hx
    · change z 1 ^ 2 - 3 * z 1 + 1 = 0
      rw [hz₁]
      simpa only [map_add, map_sub, map_pow, map_mul, map_ofNat, map_one, map_zero,
        PadicInt.algebraMap_apply] using
        congrArg (algebraMap ℤ_[11] ℚ_[11]) hy
  let P : Matrix (Fin 2) (Fin 2) ℚ_[11] := fun i j => ![1, z j - 2] i
  have hdet : P.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    change 1 * (z 1 - 2) - 1 * (z 0 - 2) ≠ 0
    intro h
    apply hdiff
    apply Subtype.val_injective
    rw [← hz₀, ← hz₁]
    linear_combination -h
  have hunit : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hdet)
  let e := P.toLinearEquiv' hunit.invertible
  let v := (Pi.basisFun ℚ_[11] (Fin 2)).map e
  have hv (i : Fin 2) : v i = ![1, z i - 2] := by
    dsimp only [v, e]
    rw [Module.Basis.map_apply, Pi.basisFun_apply]
    change (P.toLinearEquiv' hunit.invertible).toLinearMap (Pi.single i 1) = _
    rw [Matrix.toLinearEquiv'_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]
    rfl
  refine ⟨v, u, fun i => ?_⟩
  change _ = z i • v i
  rw [hv, oma_cast_element, Matrix.toLin'_apply]
  ext j
  fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, oma_nat_matrix]
  linear_combination -(hroot i)

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333773.main) := by
  intro h
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨v, u, he⟩ := oma_eigenbasis
  exact (Set.infinite_range_of_injective oma_element_injective)
    ((h 11 2 (by decide) v).subset (oma_powers_stabilize v u he))
