import OMAStatements.S_mo_498547

/-!
Proof of the `ℓ^p` coordinate summability criterion on a separable infinite-dimensional
real Hilbert space. We decompose `V (n + 1)` into `V n` and its orthogonal complement block
`W (n + 1) = V (n + 1) ⊓ (V n)ᗮ`, form an orthonormal family from orthonormal bases of each
`W n`, extend it to a maximal orthonormal set `w` (which is countably infinite and thus in
bijection with `ℕ`), verify that coordinates outside the union vanish since `δ n → 0`, and
bound each block's `ℓ^p` sum using Bessel's inequality and Hölder's inequality.
-/

namespace OMA.P_mo_498547

private noncomputable def orthBlock {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : ℕ → Submodule ℝ H) : ℕ → Submodule ℝ H
  | 0 => V 0
  | k + 1 => V (k + 1) ⊓ (V k)ᗮ

private lemma orthBlock_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : ℕ → Submodule ℝ H) : ∀ n, orthBlock V n ≤ V n
  | 0 => le_rfl
  | _ + 1 => inf_le_left

private lemma orthBlock_orth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {V : ℕ → Submodule ℝ H} (hV : Monotone V) :
    ∀ {m n}, m ≠ n → ∀ x ∈ orthBlock V m, ∀ y ∈ orthBlock V n, inner ℝ x y = 0 := by
  have hlt : ∀ {a b}, a < b → ∀ u ∈ orthBlock V a, ∀ v ∈ orthBlock V b, inner ℝ u v = 0 := by
    intro a b hab u hu v hv
    cases b with
    | zero => exact (Nat.not_lt_zero _ hab).elim
    | succ k =>
      have hak : a ≤ k := Nat.lt_succ_iff.mp hab
      have huVk : u ∈ V k := hV hak (orthBlock_le V a hu)
      have hvVk : v ∈ (V k)ᗮ := hv.2
      exact (Submodule.mem_orthogonal _ _).mp hvVk u huVk
  intro m n hmn x hx y hy
  rcases lt_or_gt_of_ne hmn with h | h
  · exact hlt h x hx y hy
  · rw [real_inner_comm]
    exact hlt h y hy x hx

private lemma submodule_decomp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {V : ℕ → Submodule ℝ H} (hV : Monotone V) (hVfin : ∀ n, Module.Finite ℝ (V n)) (n : ℕ) :
    V (n + 1) ≤ V n ⊔ orthBlock V (n + 1) := by
  intro v hv
  have := hVfin n
  have : CompleteSpace (V n) := FiniteDimensional.complete ℝ (V n)
  have : (V n).HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace (V n)
  let proj : H := ((V n).orthogonalProjectionOnto v : H)
  have hproj : proj ∈ V n := ((V n).orthogonalProjectionOnto v).2
  have hrem_orth : v - proj ∈ (V n)ᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have hrem_V : v - proj ∈ V (n + 1) :=
    (V (n + 1)).sub_mem hv (hV (Nat.le_succ n) hproj)
  have hrem_W : v - proj ∈ orthBlock V (n + 1) := ⟨hrem_V, hrem_orth⟩
  have hsum_eq : proj + (v - proj) = v := add_sub_cancel _ _
  rw [← hsum_eq]
  exact Submodule.add_mem_sup hproj hrem_W

private lemma block_holder_bound {m d : ℕ} {p δ : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (hδ : 0 ≤ δ) (hd : d ≤ 2 ^ (m + 1)) {a : Fin d → ℝ}
    (ha_nonneg : ∀ j, 0 ≤ a j) (ha_l2 : ∑ j : Fin d, a j ^ 2 ≤ δ ^ 2) :
    ∑ j : Fin d, a j ^ p ≤
      (2 : ℝ) ^ (1 - p / 2) * ((2 : ℝ) ^ ((m : ℝ) * (1 - p / 2)) * δ ^ p) := by
  let q₁ : ℝ := 2 / p
  let q₂ : ℝ := 2 / (2 - p)
  have hq₁ : 1 < q₁ := by
    dsimp [q₁]
    rw [one_lt_div hp0]
    exact hp2
  have hq_sum : q₁⁻¹ + q₂⁻¹ = 1 := by
    dsimp [q₁, q₂]
    field_simp
    ring
  have hq : q₁.HolderConjugate q₂ := Real.holderConjugate_iff.mpr ⟨hq₁, hq_sum⟩
  have hHolder := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset (Fin d))
    (f := fun j => a j ^ p) (g := fun _ => (1 : ℝ)) hq
    (fun j _ => Real.rpow_nonneg (ha_nonneg j) p)
    (fun _ _ => zero_le_one)
  have h_lhs : ∑ j : Fin d, a j ^ p * (1 : ℝ) = ∑ j : Fin d, a j ^ p := by simp
  have h_f_pow : ∑ j : Fin d, (a j ^ p) ^ q₁ = ∑ j : Fin d, a j ^ 2 := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Real.rpow_mul (ha_nonneg j)]
    have hpq₁ : p * q₁ = 2 := by
      dsimp [q₁]
      field_simp
    rw [hpq₁, Real.rpow_two]
  have h_g_pow : ∑ _j : Fin d, (1 : ℝ) ^ q₂ = (d : ℝ) := by simp
  have h1q₁ : 1 / q₁ = p / 2 := by
    dsimp [q₁]
    rw [one_div_div]
  have h1q₂ : 1 / q₂ = 1 - p / 2 := by
    dsimp [q₂]
    rw [one_div_div]
    ring
  rw [h_lhs, h_f_pow, h_g_pow, h1q₁, h1q₂] at hHolder
  have h_part1 : (∑ j : Fin d, a j ^ 2) ^ (p / 2) ≤ δ ^ p := by
    calc
      (∑ j : Fin d, a j ^ 2) ^ (p / 2)
          ≤ (δ ^ 2) ^ (p / 2) :=
        Real.rpow_le_rpow (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) ha_l2 (by linarith)
      _ = (δ ^ (2 : ℝ)) ^ (p / 2) := by rw [Real.rpow_two]
      _ = δ ^ (2 * (p / 2)) := by rw [← Real.rpow_mul hδ]
      _ = δ ^ p := by ring_nf
  have h_dim_le : (d : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hd
  have h_part2 : (d : ℝ) ^ (1 - p / 2) ≤
      (2 : ℝ) ^ (1 - p / 2) * (2 : ℝ) ^ ((m : ℝ) * (1 - p / 2)) := by
    calc
      (d : ℝ) ^ (1 - p / 2)
          ≤ ((2 : ℝ) ^ (m + 1)) ^ (1 - p / 2) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) h_dim_le (by linarith)
      _ = ((2 : ℝ) ^ ((m + 1 : ℕ) : ℝ)) ^ (1 - p / 2) := by rw [Real.rpow_natCast]
      _ = (2 : ℝ) ^ (((m : ℝ) + 1) * (1 - p / 2)) := by
        rw [← Real.rpow_mul (by norm_num), Nat.cast_succ]
      _ = (2 : ℝ) ^ ((m : ℝ) * (1 - p / 2) + (1 - p / 2)) := by ring_nf
      _ = (2 : ℝ) ^ ((m : ℝ) * (1 - p / 2)) * (2 : ℝ) ^ (1 - p / 2) :=
        Real.rpow_add (by norm_num) _ _
      _ = (2 : ℝ) ^ (1 - p / 2) * (2 : ℝ) ^ ((m : ℝ) * (1 - p / 2)) := mul_comm _ _
  calc
    ∑ j : Fin d, a j ^ p
        ≤ (∑ j : Fin d, a j ^ 2) ^ (p / 2) * (d : ℝ) ^ (1 - p / 2) := hHolder
    _ ≤ δ ^ p * ((2 : ℝ) ^ (1 - p / 2) * (2 : ℝ) ^ ((m : ℝ) * (1 - p / 2))) :=
      mul_le_mul h_part1 h_part2 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hδ p)
    _ = (2 : ℝ) ^ (1 - p / 2) * ((2 : ℝ) ^ ((m : ℝ) * (1 - p / 2)) * δ ^ p) := by ring

end OMA.P_mo_498547

theorem OMA.solution : type_of% @OMA.S_mo_498547.main := by
  classical
  intro H _ _ _ _ hHinf X p hp0 hp2 V δ hV hVfin hVdim hδ hdist hsum
  let W := OMA.P_mo_498547.orthBlock V
  have hW_le : ∀ n, W n ≤ V n := OMA.P_mo_498547.orthBlock_le V
  have hW_fin : ∀ n, Module.Finite ℝ (W n) := fun n => by
    have := hVfin n
    exact Module.Finite.of_injective (Submodule.inclusion (hW_le n))
      (Submodule.inclusion_injective (hW_le n))
  have hW_dim : ∀ n, Module.finrank ℝ (W n) ≤ 2 ^ n :=
    fun n => (Submodule.finrank_mono (hW_le n)).trans (hVdim n)
  have hW_orth : ∀ {m n}, m ≠ n → ∀ x ∈ W m, ∀ y ∈ W n, inner ℝ x y = 0 :=
    OMA.P_mo_498547.orthBlock_orth hV
  have hV_decomp : ∀ n, V (n + 1) ≤ V n ⊔ W (n + 1) :=
    OMA.P_mo_498547.submodule_decomp hV hVfin
  obtain ⟨e⟩ : Nonempty (∀ n : ℕ, OrthonormalBasis (Fin (Module.finrank ℝ (W n))) ℝ (W n)) :=
    ⟨fun n =>
      letI := hW_fin n
      stdOrthonormalBasis ℝ (W n)⟩
  let Idx := Σ n : ℕ, Fin (Module.finrank ℝ (W n))
  let φ : Idx → H := fun idx => ((e idx.1 idx.2 : W idx.1) : H)
  have hφ_ortho : Orthonormal ℝ φ := by
    constructor
    · intro ⟨n, j⟩
      change ‖((e n j : W n) : H)‖ = 1
      rw [← Submodule.coe_norm]
      exact (e n).orthonormal.1 j
    · intro ⟨m, i⟩ ⟨n, j⟩ hne
      by_cases hmn : m = n
      · subst hmn
        have hij : i ≠ j := fun h => hne (by subst h; rfl)
        change inner ℝ ((e m i : W m) : H) ((e m j : W m) : H) = 0
        rw [← Submodule.coe_inner]
        exact (e m).orthonormal.2 hij
      · exact hW_orth hmn _ (e m i).2 _ (e n j).2
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    by_contra hne
    have h0 : inner ℝ (φ a) (φ b) = 0 := hφ_ortho.2 hne
    rw [hab, real_inner_self_eq_norm_sq, hφ_ortho.1 b] at h0
    norm_num at h0
  let s : Set H := Set.range φ
  have hs_ortho : Orthonormal ℝ ((↑) : s → H) := by
    constructor
    · rintro ⟨x, idx, rfl⟩
      exact hφ_ortho.1 idx
    · rintro ⟨x, i, rfl⟩ ⟨y, j, rfl⟩ hxy
      have hij : i ≠ j := fun h => hxy (by subst h; rfl)
      exact hφ_ortho.2 hij
  obtain ⟨w, hsw, hw_ortho, hw_max⟩ := exists_maximal_orthonormal hs_ortho
  have hw_orth_bot : (Submodule.span ℝ w)ᗮ = ⊥ :=
    (maximal_orthonormal_iff_orthogonalComplement_eq_bot hw_ortho).mp hw_max
  have hw_countable : Countable w := by
    refine Pairwise.countable_of_isOpen_disjoint
      (s := fun u : w => Metric.ball (u : H) (1 / 2))
      ?_ (fun _ => Metric.isOpen_ball) (fun _ => Metric.nonempty_ball.mpr (by norm_num))
    intro u v huv
    rw [Function.onFun, Set.disjoint_left]
    intro z hzu hzv
    rw [Metric.mem_ball] at hzu hzv
    rw [dist_comm] at hzu
    have hdist_uv : ‖(u : H) - (v : H)‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, hw_ortho.1 u, hw_ortho.1 v, hw_ortho.2 huv]
      norm_num
    have h1le : (1 : ℝ) ≤ dist (u : H) (v : H) := by
      rw [dist_eq_norm]
      nlinarith [norm_nonneg ((u : H) - (v : H))]
    linarith [dist_triangle (u : H) z (v : H)]
  have hw_infinite : Infinite w := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : Finite w := hfin
    have hw_finset : w.Finite := Set.toFinite w
    have : Module.Finite ℝ (Submodule.span ℝ w) := FiniteDimensional.span_of_finite ℝ hw_finset
    have hclosed : IsClosed (Submodule.span ℝ w : Set H) := Submodule.closed_of_finiteDimensional _
    have hcl_eq : (Submodule.span ℝ w).topologicalClosure = Submodule.span ℝ w :=
      SetLike.coe_injective hclosed.closure_eq
    have htop : Submodule.span ℝ w = ⊤ := by
      rw [← hcl_eq, ← Submodule.orthogonal_orthogonal_eq_closure, hw_orth_bot,
        Submodule.bot_orthogonal_eq_top]
    have : Module.Finite ℝ (⊤ : Submodule ℝ H) := htop ▸ inferInstance
    exact hHinf (Module.Finite.equiv Submodule.topEquiv)
  let : Encodable w := Encodable.ofCountable w
  let : Denumerable w := Denumerable.ofEncodableOfInfinite w
  obtain ⟨eNat⟩ : Nonempty (ℕ ≃ w) := ⟨(Denumerable.eqv w).symm⟩
  let v : ℕ → H := fun i => (eNat i : H)
  have hv_ortho : Orthonormal ℝ v := by
    constructor
    · intro i
      exact hw_ortho.1 (eNat i)
    · intro i j hij
      exact hw_ortho.2 (eNat.injective.ne hij)
  have hv_range : Set.range v = w := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (eNat i).2
    · intro hx
      exact ⟨eNat.symm ⟨x, hx⟩, by simp [v]⟩
  have hv_bot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [hv_range]
    exact hw_orth_bot
  obtain ⟨b, hb_apply⟩ : ∃ b : HilbertBasis ℕ ℝ H, ∀ i, b i = (eNat i : H) :=
    ⟨HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_bot,
      fun i => congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv_ortho hv_bot) i⟩
  have hδp_tendsto : Filter.Tendsto (fun n => δ n ^ p) Filter.atTop (nhds 0) := by
    have hle : ∀ n : ℕ, δ n ^ p ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - p / 2)) * δ n ^ p := by
      intro n
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - p / 2)) :=
        Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) (by linarith))
      exact le_mul_of_one_le_left (Real.rpow_nonneg (hδ n) p) hpow
    have hsumm : Summable (fun n => δ n ^ p) :=
      Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (hδ n) p) hle hsum
    exact hsumm.tendsto_atTop_zero
  have h_orth_W : ∀ u : w, (u : H) ∉ s → ∀ n, ∀ y ∈ W n, inner ℝ y (u : H) = 0 := by
    intro u hu n y hy
    have hy_repr : y = ∑ j, (e n).repr ⟨y, hy⟩ j • ((e n j : W n) : H) := by
      have hsub := congr_arg Subtype.val ((e n).sum_repr ⟨y, hy⟩)
      simpa using hsub.symm
    rw [hy_repr, sum_inner]
    apply Finset.sum_eq_zero
    intro j _
    rw [real_inner_smul_left]
    have hj_mem : φ ⟨n, j⟩ ∈ w := hsw ⟨⟨n, j⟩, rfl⟩
    have hj_ne : (⟨φ ⟨n, j⟩, hj_mem⟩ : w) ≠ u := by
      intro heq
      apply hu
      rw [← congr_arg Subtype.val heq]
      exact ⟨⟨n, j⟩, rfl⟩
    have hin : inner ℝ (φ ⟨n, j⟩) (u : H) = 0 := hw_ortho.2 hj_ne
    change (e n).repr ⟨y, hy⟩ j * inner ℝ (φ ⟨n, j⟩) (u : H) = 0
    rw [hin, mul_zero]
  have h_orth_all : ∀ u : w, (u : H) ∉ s → ∀ n, ∀ y ∈ V n, inner ℝ y (u : H) = 0 := by
    intro u hu n
    induction n with
    | zero => exact h_orth_W u hu 0
    | succ k ih =>
      intro y hy
      have hy_sup : y ∈ V k ⊔ W (k + 1) := hV_decomp k hy
      rcases Submodule.mem_sup.mp hy_sup with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      rw [inner_add_left, ih y₁ hy₁, h_orth_W u hu (k + 1) y₂ hy₂, add_zero]
  have h_zero_outside : ∀ x ∈ X, ∀ u : w, (u : H) ∉ s → ‖inner ℝ (u : H) x‖ ^ p = 0 := by
    intro x hx u hu
    have hle_dist : ∀ n : ℕ, ‖inner ℝ (u : H) x‖ ≤ δ n := by
      intro n
      have hle_mem : ∀ y ∈ (V n : Set H), ‖inner ℝ (u : H) x‖ ≤ dist x y := by
        intro y hy
        have hy0 : inner ℝ (u : H) y = 0 := by
          rw [real_inner_comm]
          exact h_orth_all u hu n y hy
        calc
          ‖inner ℝ (u : H) x‖ = ‖inner ℝ (u : H) (x - y)‖ := by
            rw [inner_sub_right, hy0, sub_zero]
          _ ≤ ‖(u : H)‖ * ‖x - y‖ := abs_real_inner_le_norm (u : H) (x - y)
          _ = 1 * dist x y := by rw [hw_ortho.1 u, dist_eq_norm]
          _ = dist x y := one_mul _
      have hne : (V n : Set H).Nonempty := ⟨0, (V n).zero_mem⟩
      exact (Metric.le_infDist hne |>.mpr hle_mem).trans (hdist n x hx)
    have hle_pow : ∀ n : ℕ, ‖inner ℝ (u : H) x‖ ^ p ≤ δ n ^ p :=
      fun n => Real.rpow_le_rpow (norm_nonneg _) (hle_dist n) hp0.le
    have hle0 : ‖inner ℝ (u : H) x‖ ^ p ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hδp_tendsto hle_pow
    exact le_antisymm hle0 (Real.rpow_nonneg (norm_nonneg _) p)
  refine ⟨b, fun x hx => ?_⟩
  have hBessel : ∀ m : ℕ,
      ∑ j : Fin (Module.finrank ℝ (W (m + 1))), ‖inner ℝ (φ ⟨m + 1, j⟩) x‖ ^ 2 ≤ δ m ^ 2 := by
    intro m
    let S := ∑ j : Fin (Module.finrank ℝ (W (m + 1))), ‖inner ℝ (φ ⟨m + 1, j⟩) x‖ ^ 2
    have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h_ortho_m : Orthonormal ℝ (fun j : Fin (Module.finrank ℝ (W (m + 1))) => φ ⟨m + 1, j⟩) := by
      constructor
      · intro j
        exact hφ_ortho.1 ⟨m + 1, j⟩
      · intro i j hij
        exact hφ_ortho.2 (fun h => hij (by injection h))
    have hsqrt_le : Real.sqrt S ≤ δ m := by
      have hne : (V m : Set H).Nonempty := ⟨0, (V m).zero_mem⟩
      refine (Metric.le_infDist hne |>.mpr ?_).trans (hdist m x hx)
      intro y hy
      have hS_dist : S ≤ dist x y ^ 2 := by
        have h_eq : ∀ j : Fin (Module.finrank ℝ (W (m + 1))),
            inner ℝ (φ ⟨m + 1, j⟩) x = inner ℝ (φ ⟨m + 1, j⟩) (x - y) := by
          intro j
          have hj_mem : ((e (m + 1) j : W (m + 1)) : H) ∈ W (m + 1) := (e (m + 1) j).2
          have hj_orth : φ ⟨m + 1, j⟩ ∈ (V m)ᗮ := hj_mem.2
          have hy0 : inner ℝ (φ ⟨m + 1, j⟩) y = 0 := by
            rw [real_inner_comm]
            exact (Submodule.mem_orthogonal _ _).mp hj_orth y hy
          rw [inner_sub_right, hy0, sub_zero]
        have hsum_eq : S = ∑ j : Fin (Module.finrank ℝ (W (m + 1))),
            ‖inner ℝ (φ ⟨m + 1, j⟩) (x - y)‖ ^ 2 := by
          dsimp [S]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [h_eq j]
        rw [hsum_eq, dist_eq_norm]
        exact h_ortho_m.sum_inner_products_le (x - y)
      calc
        Real.sqrt S ≤ Real.sqrt (dist x y ^ 2) := Real.sqrt_le_sqrt hS_dist
        _ = dist x y := Real.sqrt_sq dist_nonneg
    calc
      S = (Real.sqrt S) ^ 2 := (Real.sq_sqrt hS0).symm
      _ ≤ δ m ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  have hBlock : ∀ m : ℕ,
      ∑ j : Fin (Module.finrank ℝ (W (m + 1))), ‖inner ℝ (φ ⟨m + 1, j⟩) x‖ ^ p ≤
        (2 : ℝ) ^ (1 - p / 2) * ((2 : ℝ) ^ ((m : ℝ) * (1 - p / 2)) * δ m ^ p) :=
    fun m => OMA.P_mo_498547.block_holder_bound hp0 hp2 (hδ m) (hW_dim (m + 1))
      (fun _ => norm_nonneg _) (hBessel m)
  have hsum_blocks :
      Summable (fun n : ℕ => ∑ j : Fin (Module.finrank ℝ (W n)), ‖inner ℝ (φ ⟨n, j⟩) x‖ ^ p) := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le
      (fun m => Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) p))
      hBlock
      (hsum.mul_left ((2 : ℝ) ^ (1 - p / 2)))
  have hsum_idx : Summable (fun idx : Idx => ‖inner ℝ (φ idx) x‖ ^ p) := by
    rw [summable_sigma_of_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) p)]
    exact ⟨fun n => (hasSum_fintype _).summable, by simpa [tsum_fintype] using hsum_blocks⟩
  let ψ : Idx → w := fun idx => ⟨φ idx, hsw ⟨idx, rfl⟩⟩
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    exact hφ_inj (congr_arg Subtype.val hab)
  have h_outside_ψ : ∀ u : w, u ∉ Set.range ψ → ‖inner ℝ (u : H) x‖ ^ p = 0 := by
    intro u hu
    apply h_zero_outside x hx u
    rintro ⟨idx, hidx⟩
    apply hu
    exact ⟨idx, Subtype.ext hidx⟩
  have hsum_w : Summable (fun u : w => ‖inner ℝ (u : H) x‖ ^ p) :=
    (hψ_inj.summable_iff h_outside_ψ).mp hsum_idx
  have hsum_nat : Summable (fun i : ℕ => ‖inner ℝ (eNat i : H) x‖ ^ p) :=
    eNat.summable_iff.mpr hsum_w
  refine hsum_nat.congr (fun i => ?_)
  rw [b.repr_apply_apply x i, hb_apply i]
