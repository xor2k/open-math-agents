import OMAStatements.S_mo_161226

open OMA.S_mo_161226

theorem OMA.solution : type_of% @OMA.S_mo_161226.main := by
  intro B _ _ _ τ _ _ _ F hF _
  let T := comm F
  let u : B := 1 - F - F
  have hFF : F * F = F := hF.isIdempotentElem
  have hstarF : star F = F := hF.isSelfAdjoint
  have huu : u * u = 1 := by
    simp only [u, sub_mul, mul_sub, one_mul, mul_one, hFF]
    abel
  have hstaru : star u = u := by
    simp only [u, star_sub, star_one, hstarF]
  have hoff : ∀ x ∈ T.range, F * x + x * F = x := by
    intro x hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    change F * (y * F - F * y) + (y * F - F * y) * F = y * F - F * y
    rw [mul_sub, sub_mul, ← mul_assoc F F y, mul_assoc y F F, hFF, mul_assoc F y F]
    abel
  have hleft : ∀ x ∈ T.range, T x = u * x := by
    intro x hx
    calc
      T x = (F * x + x * F) - F * x - F * x := by
        change x * F - F * x = _
        abel
      _ = u * x := by
        rw [hoff x hx]
        simp only [u, sub_mul, one_mul]
  have hsq : ∀ x ∈ T.range, T (T x) = x := by
    intro x hx
    rw [hleft (T x) (LinearMap.mem_range_self T x), hleft x hx, ← mul_assoc, huu, one_mul]
  constructor
  · constructor
    · rw [Submodule.disjoint_def]
      intro x hxker hxrange
      calc
        x = T (T x) := (hsq x hxrange).symm
        _ = 0 := by rw [LinearMap.mem_ker.mp hxker, map_zero]
    · rw [codisjoint_iff]
      apply top_unique
      intro x _
      refine Submodule.mem_sup.mpr ⟨x - T (T x), ?_, T (T x), ?_, sub_add_cancel _ _⟩
      · rw [LinearMap.mem_ker, map_sub, hsq (T x) (LinearMap.mem_range_self T x), sub_self]
      · exact LinearMap.mem_range_self T (T x)
  · intro p _ x hx
    have hstar : star (T x) * T x = star x * x := by
      rw [hleft x hx, star_mul, hstaru, mul_assoc, ← mul_assoc u u x, huu, one_mul]
    change lpNorm τ p x ≤ lpNorm τ p (T x)
    unfold lpNorm
    rw [hstar]
