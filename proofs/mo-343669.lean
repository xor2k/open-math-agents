import OMAStatements.S_mo_343669

open OMA.S_mo_343669

theorem OMA.solution : type_of% @OMA.S_mo_343669.main := by
  intro R instR A instLieA instAlgA L g instLieg instAlgg
  have bracket_closed (x y : A 0) (hx : L.d 0 x = 0) (hy : L.d 0 y = 0) :
      L.d 0 ⁅x, y⁆ = 0 := by
    have hbr : L.bracket 0 0 x y = ⁅x, y⁆ :=
      L.bracket_zero x y
    let p : A (0 + 1) := by
      exact L.bracket 1 0 (L.d 0 x) y
    let q : A (0 + 1) := by
      exact L.bracket 0 1 x (L.d 0 y)
    have hleib : L.d 0 (L.bracket 0 0 x y) = p + koszul R 0 1 • q := by
      exact L.leibniz 0 0 x y
    have hp : p = 0 := by
      simp only [p, hx, map_zero, LinearMap.zero_apply]
    have hq : q = 0 := by
      simp only [q, hy, map_zero]
    simpa only [hbr, hp, hq, smul_zero, add_zero] using hleib
  let Z : LieSubalgebra R (A 0) :=
    { LinearMap.ker (L.d 0) with
      lie_mem' := by
        intro x y hx hy
        change x ∈ LinearMap.ker (L.d 0) at hx
        change y ∈ LinearMap.ker (L.d 0) at hy
        change ⁅x, y⁆ ∈ LinearMap.ker (L.d 0)
        exact LinearMap.mem_ker.mpr
          (bracket_closed x y (LinearMap.mem_ker.mp hx) (LinearMap.mem_ker.mp hy)) }
  have hZ (x : A 0) : x ∈ Z ↔ L.d 0 x = 0 := by
    change x ∈ LinearMap.ker (L.d 0) ↔ L.d 0 x = 0
    exact LinearMap.mem_ker
  let toCycles (f : {f : g →ₗ⁅R⁆ A 0 // ∀ x, L.d 0 (f x) = 0}) :
      g →ₗ⁅R⁆ Z :=
    { LinearMap.codRestrict Z.toSubmodule f.val.toLinearMap
        (fun x => (hZ (f.val x)).mpr (f.property x)) with
      map_lie' := by
        intro x y
        apply Subtype.ext
        exact f.val.map_lie x y }
  let fromCycles (f : g →ₗ⁅R⁆ Z) :
      {f : g →ₗ⁅R⁆ A 0 // ∀ x, L.d 0 (f x) = 0} :=
    ⟨Z.incl.comp f, fun x => (hZ (f x : A 0)).mp (f x).property⟩
  let e : {f : g →ₗ⁅R⁆ A 0 // ∀ x, L.d 0 (f x) = 0} ≃ (g →ₗ⁅R⁆ Z) :=
    { toFun := toCycles
      invFun := fromCycles
      left_inv := by
        intro f
        apply Subtype.ext
        apply LieHom.ext
        intro x
        rfl
      right_inv := by
        intro f
        apply LieHom.ext
        intro x
        apply Subtype.ext
        rfl }
  exact ⟨Z, hZ, e, fun f x => rfl⟩
