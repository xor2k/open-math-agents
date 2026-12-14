import OMAStatements.S_mo_322617
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.Ring

open Matrix OMA.S_mo_322617
namespace TorsorProof
variable {R : Type} [CommRing R] {n : ℕ}

def shear (R : Type) [CommRing R] {i j : Fin n} (h : i ≠ j) : GL (Fin n) R :=
  ⟨transvection i j 1, transvection i j (-1),
    by simp [transvection_mul_transvection_same i j h],
    by simp [transvection_mul_transvection_same i j h]⟩

lemma orthBad [Nontrivial R] (hn : 2 ≤ n) : ¬ (orthSubgroup n R).Normal := by
  intro H
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, hn⟩
  have hij : i ≠ j := by simp [i,j]
  let a := shear R hij
  let p : GL (Fin n) R := ⟨swap R i j, swap R i j, swap_mul_self _ _, swap_mul_self _ _⟩
  have hp : p ∈ orthSubgroup n R := by
    change swap R i j * (swap R i j)ᵀ = 1
    rw [transpose_swap, swap_mul_self]
  have h := H.conj_mem p hp a⁻¹
  rw [inv_inv] at h
  let b := a⁻¹ * p * a
  change b.val * b.valᵀ = 1 at h
  have ab : a.val * b.val = p.val * a.val := by
    simp [b, ← Matrix.mul_assoc]
  have eq : p.val * (a.val * a.valᵀ) = (a.val * a.valᵀ) * p.val := by
    have e : p.valᵀ = p.val := transpose_swap _ _
    calc
      _ = (p.val * a.val) * (p.val * a.val)ᵀ * p.val := by
        rw [transpose_mul, e]
        simp only [Matrix.mul_assoc, show p.val * p.val = 1 from swap_mul_self _ _, Matrix.mul_one]
      _ = _ := by rw [← ab, transpose_mul, Matrix.mul_assoc a.val b.val, ← Matrix.mul_assoc b.val, h]; simp
  have t := congrArg (fun M : Matrix (Fin n) (Fin n) R => M i j) eq
  change (swap R i j * (a.val * a.valᵀ)) i j = ((a.val * a.valᵀ) * swap R i j) i j at t
  rw [swap_mul_apply_left, mul_swap_apply_right] at t
  simp [a, shear, transvection, Matrix.add_mul, Matrix.mul_add, single_mul_single_same,
    single_apply_of_row_ne hij, single_apply_of_row_ne hij.symm,
    single_apply_of_col_ne _ _ hij, single_apply_of_col_ne _ _ hij.symm] at t

lemma spBad [Nontrivial R] (hn : 2 ≤ n) : ¬ (spSubgroup n R).Normal := by
  intro H
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, hn⟩
  have hij : i ≠ j := by simp [i,j]
  let a := shear R hij
  let g : GL (Fin n ⊕ Fin n) R :=
    ⟨fromBlocks a.val 0 0 1, fromBlocks (a⁻¹).val 0 0 1,
      by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩
  let I : Matrix (Fin n) (Fin n) R := 1
  let x : GL (Fin n ⊕ Fin n) R :=
    ⟨fromBlocks I I 0 I, fromBlocks I (-I) 0 I,
      by simp [fromBlocks_multiply, I], by simp [fromBlocks_multiply, I]⟩
  have hx : x ∈ spSubgroup n R := by
    change x.val * J _ _ * x.valᵀ = J _ _
    simp [x, I, J, fromBlocks_multiply, fromBlocks_transpose]
  have h := H.conj_mem x hx g
  let y := g * x * g⁻¹
  change y.val * J _ _ * y.valᵀ = J _ _ at h
  have hy : y.val = fromBlocks I a.val 0 I := by
    simp [y, g, x, I, fromBlocks_multiply]
  rw [hy] at h
  have t := congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R =>
    M (.inl i) (.inl j)) h
  simp [I, J, fromBlocks_multiply, fromBlocks_transpose, a, shear, transvection,
    Matrix.single, hij, hij.symm] at t

lemma spOne (R : Type) [CommRing R] :
    spSubgroup 1 R = (GeneralLinearGroup.det : GL (Fin 1 ⊕ Fin 1) R →* Rˣ).ker := by
  ext g
  let l : Fin 1 ⊕ Fin 1 := .inl 0
  let r : Fin 1 ⊕ Fin 1 := .inr 0
  have hd : g.val.det = g.val l l * g.val r r - g.val l r * g.val r l := by
    rw [← det_submatrix_equiv_self (finSumFinEquiv (m := 1) (n := 1)).symm,
      det_fin_two]
    rfl
  have he : g.val * J _ _ * g.valᵀ = g.val.det • J _ _ := by
    rw [hd]
    ext (i | i) (j | j) <;> rw [Subsingleton.elim i (0 : Fin 1), Subsingleton.elim j (0 : Fin 1)] <;>
      simp [mul_apply, Fintype.sum_sum_type, J, l, r] <;> ring
  change g.val * J _ _ * g.valᵀ = J _ _ ↔ GeneralLinearGroup.det g = 1
  rw [he, Units.ext_iff]
  change _ ↔ g.val.det = 1
  constructor
  · intro h
    simpa [r, l, J] using congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R =>
      M r l) h
  · intro h
    simp [h]

lemma similitude (hn : 0 < n) (B : Matrix (Fin n) (Fin n) R)
    (S K : Subgroup (GL (Fin n ⊕ Fin n) R))
    (F : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)
    (hf : F = fromBlocks 0 B 1 0)
    (hs : ∀ g, g ∈ S ↔ ∃ u : Rˣ, g.val * F * g.valᵀ = (u : R) • F)
    (hk : ∀ g, g ∈ K ↔ g.val * F * g.valᵀ = F) :
    ∃ μ : S →* Rˣ,
      (∀ g : S, g.1.1 * F * g.1.1ᵀ = (μ g : R) • F) ∧
      (∀ g : S, g ∈ μ.ker ↔ g.1 ∈ K) ∧ Nonempty ((S ⧸ μ.ker) ≃* Rˣ) := by
  have inj : Function.Injective (fun u : Rˣ => (u : R) • F) := by
    intro u v e
    let i : Fin n := ⟨0, hn⟩
    apply Units.ext
    simpa [hf] using congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R =>
      M (.inr i) (.inl i)) e
  have ex (g : S) := (hs g.val).mp g.property
  let f (g : S) := (ex g).choose
  have spec (g : S) : g.1.1 * F * g.1.1ᵀ = (f g : R) • F := (ex g).choose_spec
  let μ : S →* Rˣ :=
    { toFun := f
      map_one' := by
        apply inj
        dsimp only
        rw [← spec]
        simp
      map_mul' := by
        intro a b
        apply inj
        dsimp only
        rw [← spec]
        change a.1.1 * b.1.1 * F * (a.1.1 * b.1.1)ᵀ = _
        rw [transpose_mul, Matrix.mul_assoc a.1.1 b.1.1,
          ← Matrix.mul_assoc _ b.1.1ᵀ, Matrix.mul_assoc a.1.1, spec,
          Matrix.mul_smul, Matrix.smul_mul, spec, smul_smul, Units.val_mul, mul_comm] }
  refine ⟨μ, spec, ?_, ⟨QuotientGroup.quotientKerEquivOfSurjective μ ?_⟩⟩
  · intro g
    rw [MonoidHom.mem_ker, hk, spec]
    change f g = 1 ↔ _
    exact ⟨fun h => by simp [h], fun h => inj (by simpa using h)⟩
  · intro u
    let D (v : Rˣ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
      fromBlocks ((v : R) • (1 : Matrix (Fin n) (Fin n) R)) 0 0 1
    let g : GL (Fin n ⊕ Fin n) R :=
      ⟨D u, D u⁻¹, by simp [D, fromBlocks_multiply, smul_smul],
        by simp [D, fromBlocks_multiply, smul_smul]⟩
    have e : g.val * F * g.valᵀ = (u : R) • F := by
      simp [g, D, hf, fromBlocks_multiply, fromBlocks_transpose, fromBlocks_smul]
    let x : S := ⟨g, (hs g).mpr ⟨u, e⟩⟩
    exact ⟨x, inj ((spec x).symm.trans e)⟩

def unitDiag (i : Fin n) (u : Rˣ) : GL (Fin n) R :=
  let D (v : Rˣ) := diagonal (fun k : Fin n => if k = i then (v : R) else 1)
  ⟨D u, D u⁻¹, by
    ext a b
    by_cases h : a = b <;> simp [D, one_apply, h]
    split <;> simp_all,
    by
      ext a b
      by_cases h : a = b <;> simp [D, one_apply, h]
      split <;> simp_all⟩

lemma detDiag (i : Fin n) (u : Rˣ) : GeneralLinearGroup.det (unitDiag i u) = u := by
  apply Units.ext
  change (unitDiag i u).val.det = _
  simp [unitDiag, det_diagonal]

lemma orthDiag (i : Fin n) (u : mu2Subgroup R) : unitDiag i u.val ∈ orthSubgroup n R := by
  have e : (u.val : R) * u.val = 1 := by
    have h : u.val ^ 2 = 1 := u.property
    simpa [sq] using congrArg Units.val h
  change (unitDiag i u.val).val * (unitDiag i u.val).valᵀ = 1
  ext a b
  by_cases h : a = b <;> simp [unitDiag, one_apply, h]
  split <;> simp_all

lemma orthDet (hn : 0 < n) :
    ∃ d : orthSubgroup n R →* mu2Subgroup R,
      (∀ g : orthSubgroup n R, (d g : Rˣ) = GeneralLinearGroup.det g.1) ∧
      (∀ g : orthSubgroup n R, g ∈ d.ker ↔ g.1 ∈ slSubgroup n R) ∧
      Nonempty ((orthSubgroup n R ⧸ d.ker) ≃* mu2Subgroup R) := by
  let f := (GeneralLinearGroup.det : GL (Fin n) R →* Rˣ).comp (orthSubgroup n R).subtype
  have hf (g : orthSubgroup n R) : f g ∈ mu2Subgroup R := by
    change (GeneralLinearGroup.det g.val) ^ 2 = 1
    apply Units.ext
    rw [sq, Units.val_mul]
    change g.1.1.det * g.1.1.det = (1 : R)
    have h : g.1.1 * g.1.1ᵀ = 1 := g.property
    simpa [det_mul] using congrArg Matrix.det h
  let d := f.codRestrict (mu2Subgroup R) hf
  refine ⟨d, fun _ => rfl, ?_, ⟨QuotientGroup.quotientKerEquivOfSurjective d ?_⟩⟩
  · intro g
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    rfl
  · intro u
    let i : Fin n := ⟨0, hn⟩
    exact ⟨⟨unitDiag i u.val, orthDiag i u⟩, Subtype.ext (detDiag i u.val)⟩

lemma slScalar (g : GL (Fin n) R) (u : Rˣ) (e : g.val = (u : R) • 1) :
    g ∈ slSubgroup n R ↔ u ^ n = 1 := by
  change GeneralLinearGroup.det g = 1 ↔ _
  rw [Units.ext_iff, Units.ext_iff (u := u ^ n)]
  change g.val.det = (1 : R) ↔ _
  simp [e, det_smul]

lemma orthScalar (hn : 0 < n) (g : GL (Fin n) R) (u : Rˣ) (e : g.val = (u : R) • 1) :
    g ∈ orthSubgroup n R ↔ u ∈ mu2Subgroup R := by
  change g.val * g.valᵀ = 1 ↔ u ^ 2 = 1
  rw [e, sq, Units.ext_iff, Units.val_mul]
  simp only [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, smul_smul, Units.val_one]
  constructor
  · intro h
    let i : Fin n := ⟨0, hn⟩
    simpa using congrArg (fun M : Matrix (Fin n) (Fin n) R => M i i) h
  · intro h
    simp [h]

end TorsorProof
open TorsorProof

theorem OMA.solution : type_of% @OMA.S_mo_322617.main := by
  refine ⟨?_, ⟨spOne, fun _ _ _ _ hn => spBad hn, ?_⟩,
    ⟨fun _ _ _ _ hn => orthBad hn, ?_⟩, ?_⟩
  · intro R _ n hn
    have surj : Function.Surjective (GeneralLinearGroup.det : GL (Fin n) R →* Rˣ) :=
      fun u => ⟨unitDiag ⟨0, hn⟩ u, detDiag _ _⟩
    refine ⟨inferInstance, ⟨QuotientGroup.quotientKerEquivOfSurjective _ surj⟩, ?_⟩
    intro g
    constructor
    · rintro ⟨h, u, e⟩
      exact ⟨u, (slScalar g u e).mp h, e⟩
    · rintro ⟨u, h, e⟩
      exact ⟨(slScalar g u e).mpr h, u, e⟩
  · intro R _ n hn
    exact similitude hn (-1) (gspSubgroup n R) (spSubgroup n R) (J _ _) rfl
      (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  · intro R _ n hn
    refine ⟨orthDet hn, ?_⟩
    intro g
    constructor
    · rintro ⟨h, u, e⟩
      exact ⟨u, (orthScalar hn g u e).mp h, e⟩
    · rintro ⟨u, h, e⟩
      exact ⟨(orthScalar hn g u e).mpr h, u, e⟩
  · intro R _ n hn
    exact similitude hn 1 (splitOrthSimSubgroup n R) (splitOrthSubgroup n R)
      (splitForm n R) rfl (fun _ => Iff.rfl) (fun _ => Iff.rfl)
