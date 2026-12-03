import OMAStatements.S_mo_404537
import Mathlib

open Matrix
open scoped MatrixGroups

theorem OMA.solution : type_of% @OMA.S_mo_404537.main := by
  intro n F _ _ hn
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let H₂ : Subgroup Fˣ := (powMonoidHom n : Fˣ →* Fˣ).range
  let ψ : GL (Fin n) F →* Fˣ ⧸ H₂ :=
    (QuotientGroup.mk' H₂).comp GeneralLinearGroup.det
  have hcenter : Subgroup.center (GL (Fin n) F) ≤ ψ.ker := by
    intro g hg
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    rw [GeneralLinearGroup.center_eq_range_scalar] at hg
    obtain ⟨u, rfl⟩ := hg
    refine ⟨u, ?_⟩
    simp [powMonoidHom_apply, GeneralLinearGroup.det_scalar]
  let φ : PGL(Fin n, F) →* Fˣ ⧸ H₂ :=
    QuotientGroup.lift (Subgroup.center (GL (Fin n) F)) ψ hcenter
  have hφ_surj : Function.Surjective φ := by
    intro q
    obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective H₂ q
    obtain ⟨g, hg⟩ := GeneralLinearGroup.det_surjective (n := Fin n) d
    refine ⟨ProjGenLinGroup.mk g, ?_⟩
    change ψ g = QuotientGroup.mk' H₂ d
    simp [ψ, hg]
  have hφ_ker : φ.ker = (ProjectiveSpecialLinearGroup.toPGL (n := Fin n) (R := F)).range := by
    ext x
    induction x using ProjGenLinGroup.induction_on with | mk g =>
    simp only [MonoidHom.mem_ker, MonoidHom.mem_range]
    change ψ g = 1 ↔ _
    rw [MonoidHom.comp_apply, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    constructor
    · rintro ⟨u, hu⟩
      rw [powMonoidHom_apply] at hu
      have hr : (u⁻¹) ^ Fintype.card (Fin n) * g.det = 1 := by
        rw [Fintype.card_fin, inv_pow, hu, inv_mul_cancel]
      simp only [Units.ext_iff, Units.val_mul, Units.val_pow_eq_pow_val,
        GeneralLinearGroup.val_det_apply, ← Matrix.det_smul g.1 (u⁻¹).1, Units.val_one] at hr
      use QuotientGroup.mk ⟨(u⁻¹).1 • g.1, hr⟩
      change ProjGenLinGroup.mk (SpecialLinearGroup.toGL _) = ProjGenLinGroup.mk g
      rw [ProjGenLinGroup.mk_eq_mk_iff]
      refine ⟨u, Units.ext ?_⟩
      simp only [Units.val_mul, GeneralLinearGroup.coe_scalar]
      change ((u⁻¹).1 • g.1) * Matrix.diagonal (fun _ => u.1) = g.1
      ext i j
      simp [Matrix.mul_diagonal]
      rw [mul_assoc, mul_comm (g.1 i j) (u : F), ← mul_assoc, inv_mul_cancel₀ u.ne_zero, one_mul]
    · rintro ⟨X, hX⟩
      induction X using QuotientGroup.induction_on with | H X =>
      rw [ProjectiveSpecialLinearGroup.toPGL_mk, ProjGenLinGroup.mk_eq_mk_iff] at hX
      obtain ⟨u, hu⟩ := hX
      refine ⟨u, ?_⟩
      have hdet := congrArg GeneralLinearGroup.det hu
      have hX1 : GeneralLinearGroup.det (SpecialLinearGroup.toGL X) = 1 :=
        Units.ext (by simp [SpecialLinearGroup.toGL])
      simp only [map_mul, hX1, one_mul, GeneralLinearGroup.det_scalar,
        Fintype.card_fin] at hdet
      simpa [powMonoidHom_apply] using hdet
  rw [← hφ_ker]
  have e : PGL(Fin n, F) ⧸ φ.ker ≃* Fˣ ⧸ H₂ :=
    QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj
  rw [Subgroup.index_eq_card, Nat.card_congr e.toEquiv, ← Subgroup.index_eq_card]
  rw [IsCyclic.index_powMonoidHom_range, Nat.card_eq_fintype_card, Fintype.card_units,
    Nat.gcd_comm]
