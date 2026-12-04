import OMAStatements.S_mo_134578

open OMA.S_mo_134578

theorem OMA.solution : type_of% @OMA.S_mo_134578.main := by
  classical
  intro k _ G _ _ M _ _ ρ
  dsimp only
  let R : Submodule k M :=
    Submodule.span k {x : M | ∃ g : G, ∃ m : M, x = ρ g m - m}
  let N : M →ₗ[k] M := ∑ g : G, ρ g
  have hN (m : M) : N m = ∑ g : G, ρ g m := by
    simp [N]
  have hmul (a b : G) (m : M) : ρ (a * b) m = ρ a (ρ b m) :=
    DFunLike.congr_fun (map_mul ρ a b) m
  have hright (g : G) (m : M) : N (ρ g m) = N m := by
    simp only [hN, ← hmul]
    exact Equiv.sum_comp (Equiv.mulRight g) (fun a : G => ρ a m)
  have hfix (m : M) : N m ∈ ρ.invariants := by
    change ∀ g : G, ρ g (N m) = N m
    intro g
    simp only [hN, map_sum, ← hmul]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun a : G => ρ a m)
  have hR : R ≤ N.ker := by
    apply Submodule.span_le.mpr
    rintro x ⟨g, m, rfl⟩
    change N (ρ g m - m) = 0
    rw [map_sub, hright, sub_self]
  let Ni : M →ₗ[k] ρ.invariants := N.codRestrict ρ.invariants hfix
  have hNi : R ≤ Ni.ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    exact hR hx
  let D : (M ⧸ R) →ₗ[k] ρ.invariants := R.liftQ Ni hNi
  have hD (m : M) : (D (R.mkQ m) : M) = N m := by
    rfl
  refine ⟨N, D, hN, hR, hD, ?_⟩
  let S := R.comap N.ker.subtype
  let f : N.ker →ₗ[k] D.ker :=
    (R.mkQ.comp N.ker.subtype).codRestrict D.ker (by
      intro x
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      exact (hD (x : M)).trans x.property)
  have hf (x : N.ker) : (f x : M ⧸ R) = R.mkQ (x : M) := rfl
  have hfker (x : N.ker) : f x = 0 ↔ x ∈ S := by
    constructor
    · intro hx
      change (x : M) ∈ R
      exact (Submodule.Quotient.mk_eq_zero R).mp (congrArg Subtype.val hx)
    · intro hx
      apply Subtype.ext
      rw [hf]
      exact (Submodule.Quotient.mk_eq_zero R).mpr hx
  let F : (N.ker ⧸ S) →ₗ[k] D.ker :=
    S.liftQ f (fun x hx => LinearMap.mem_ker.mpr ((hfker x).mpr hx))
  have hF (x : N.ker) : F (S.mkQ x) = f x := rfl
  refine ⟨LinearEquiv.ofBijective F ⟨?_, ?_⟩⟩
  · apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro q hq
    rw [Submodule.mem_bot]
    obtain ⟨x, rfl⟩ := S.mkQ_surjective q
    apply (Submodule.Quotient.mk_eq_zero S).mpr
    apply (hfker x).mp
    exact (hF x).symm.trans hq
  · intro y
    obtain ⟨m, hm⟩ := R.mkQ_surjective (y : M ⧸ R)
    have hNm : N m = 0 := by
      rw [← hD, hm]
      exact congrArg Subtype.val y.property
    refine ⟨S.mkQ ⟨m, hNm⟩, ?_⟩
    apply Subtype.ext
    rw [hF, hf]
    exact hm
