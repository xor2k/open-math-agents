import OMAStatements.S_mo_107260
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

open Matrix GeneralLinearGroup

theorem OMA.solution : type_of% @OMA.S_mo_107260.main := by
  intro F _ n hn
  let i : Fin n := ⟨0, hn⟩
  letI : Nonempty (Fin n) := ⟨i⟩
  have hs (a : F) : Matrix.scalar (Fin n) a = a • (1 : Matrix (Fin n) (Fin n) F) := by
    ext j k
    by_cases h : j = k <;> simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, h]
  let G := Matrix.GeneralLinearGroup (Fin n) F
  have hc (A : Matrix.GeneralLinearGroup (Fin n) F) :
      A ∈ Subgroup.center G ↔ ∃ c : Fˣ, A.val = (c : F) • (1 : Matrix (Fin n) (Fin n) F) := by
    rw [mem_center_iff_val_mem_range_scalar]
    constructor
    · rintro ⟨a, ha⟩
      have h : a ≠ 0 := by
        intro e
        apply A.ne_zero
        rw [← ha, e, map_zero]
      exact ⟨Units.mk0 a h, ha.symm.trans (hs a)⟩
    · rintro ⟨c, h⟩
      exact ⟨c.val, (hs c.val).trans h.symm⟩
  refine ⟨hc, ?_⟩
  let f : Fˣ →* Subgroup.center G :=
    (GeneralLinearGroup.scalar (Fin n)).codRestrict (Subgroup.center G)
      (fun c => (hc _).mpr ⟨c, hs c.val⟩)
  suffices h : Function.Bijective f from ⟨(MulEquiv.ofBijective f h).symm⟩
  constructor
  · intro a b hab
    have e : Matrix.scalar (Fin n) a.val = Matrix.scalar (Fin n) b.val :=
      congrArg (fun x : Subgroup.center G => x.val.val) hab
    apply Units.ext
    simpa [hs] using congrArg (fun M => M i i) e
  · intro A
    obtain ⟨c, h⟩ := (hc A.val).mp A.property
    exact ⟨c, Subtype.ext (Units.ext ((hs c.val).trans h.symm))⟩
