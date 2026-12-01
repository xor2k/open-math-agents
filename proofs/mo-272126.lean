import OMAStatements.S_mo_272126

theorem OMA.solution : type_of% @OMA.S_mo_272126.main := by
  intro E _ _ F V a b hb r hr hm h1 hF ha
  have map_pow (x : E) (n : ℕ) : r (x ^ n) = r x ^ n := by
    induction n with
    | zero => simpa only [pow_zero] using h1
    | succ n ih =>
        rw [pow_succ' x n, hm, ih, pow_succ]
  let s : E →ₗ[ℚ] E := LinearMap.id + r
  have basis_image (k : Fin 4 × Fin 4) :
      s (b k) = F ^ k.1.val * a ^ k.2.val + (a ^ 4) ^ k.2.val * V ^ k.1.val := by
    change b k + r (b k) = _
    rw [hb k, hm, map_pow, map_pow, hF, ha]
  have fixed_eq_range : LinearMap.ker (r - LinearMap.id) = LinearMap.range s := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
      LinearMap.mem_range]
    constructor
    · intro hx
      refine ⟨(1 / 2 : ℚ) • x, ?_⟩
      change (1 / 2 : ℚ) • x + r ((1 / 2 : ℚ) • x) = x
      rw [map_smul, hx, ← add_smul, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num, one_smul]
    · rintro ⟨y, rfl⟩
      change r (y + r y) = y + r y
      rw [map_add, hr y, add_comm]
  calc
    LinearMap.ker (r - LinearMap.id) = LinearMap.range s := fixed_eq_range
    _ = (Submodule.span ℚ (Set.range b)).map s := by rw [b.span_eq, Submodule.map_top]
    _ = Submodule.span ℚ (Set.range (fun k => s (b k))) := by
      rw [Submodule.map_span, ← Set.range_comp']
    _ = _ := by simp only [basis_image]
