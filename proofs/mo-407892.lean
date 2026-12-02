import OMAStatements.S_mo_407892

open OMA.S_mo_407892

/-- Square summability of the axes and of the weighted coordinates implies absolute
summability of the coordinates by the inequality `2 * u * v ≤ u ^ 2 + v ^ 2`. -/
private theorem summable_abs_inner {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b : HilbertBasis ℕ ℝ H} {β : ℕ → ℝ} {R : ℝ} {x : H}
    (hβ : ∀ n, 0 < β n) (hβ₂ : Summable (fun n => β n ^ 2))
    (hx : x ∈ ellipsoid b β R) :
    Summable (fun n => |inner ℝ x (b n)|) := by
  refine ((hx.1.add hβ₂).div_const 2).of_nonneg_of_le (fun n => abs_nonneg _) ?_
  intro n
  let c := inner ℝ x (b n)
  change |c| ≤ (c ^ 2 / β n ^ 2 + β n ^ 2) / 2
  rw [← sq_abs c, ← div_pow]
  calc
    |c| = (|c| / β n) * β n := (div_mul_cancel₀ _ (hβ n).ne').symm
    _ ≤ _ := by nlinarith only [sq_nonneg (|c| / β n - β n)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407892.main) := by
  intro h
  let α : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hα (n : ℕ) : 0 < α n := by dsimp [α]; positivity
  have hα₂ : Summable (fun n => α n ^ 2) := by
    have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    simpa [α, Nat.cast_add, div_pow] using (summable_nat_add_iff 1).2 hs
  have hα₁ : ¬ Summable α := by
    simpa [α, Nat.cast_add] using
      (mt (summable_nat_add_iff 1).mp Real.not_summable_one_div_natCast)
  let H := lp (fun _ : ℕ => ℝ) 2
  let b : HilbertBasis ℕ ℝ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H)
  let v : H := ⟨α, (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).2
    (by simpa [Real.norm_eq_abs, Real.rpow_two, sq_abs] using hα₂)⟩
  have hv : v ≠ 0 := by
    intro hz
    have hzero := congrArg (fun y : H => y 0) hz
    exact (hα 0).ne' hzero
  let u : H := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    simp [u, norm_smul, hvnorm.ne']
  -- Reflect across the perpendicular bisector hyperplane of the two unit vectors.
  let T : H ≃ₗᵢ[ℝ] H := (ℝ ∙ (b 0 - u))ᗮ.reflection
  let e : HilbertBasis ℕ ℝ H := HilbertBasis.ofRepr (T.symm.trans b.repr)
  have h_e0 : e 0 = u := by
    rw [← e.repr_symm_single]
    change T (b.repr.symm (lp.single 2 0 1)) = u
    rw [b.repr_symm_single]
    exact Submodule.reflection_sub ((b.orthonormal.norm_eq_one 0).trans hu.symm)
  obtain ⟨β, hβ, hβ₂, R, _, hsub⟩ := h H e b α hα hα₂ 1 zero_lt_one
  have hmem : e 0 ∈ ellipsoid e α 1 := by
    have hs : HasSum (fun n => (inner ℝ (e 0) (e n)) ^ 2 / (α n) ^ 2) 1 := by
      convert (hasSum_ite_eq (0 : ℕ) (1 : ℝ)) using 1
      funext n
      by_cases hn : n = 0
      · subst n
        simp [e.orthonormal.norm_eq_one, α]
      · rw [e.orthonormal.inner_eq_zero (Ne.symm hn)]
        simp [hn]
    exact ⟨hs.summable, hs.tsum_eq.le⟩
  have hcoords := summable_abs_inner hβ hβ₂ (hsub hmem)
  apply hα₁
  refine (hcoords.mul_left ‖v‖).congr (fun n => ?_)
  rw [h_e0, real_inner_comm, ← b.repr_apply_apply]
  change ‖v‖ * |‖v‖⁻¹ * α n| = α n
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg v)) (hα n).le),
    ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul]
