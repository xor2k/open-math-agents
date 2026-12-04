import OMAStatements.S_mo_33417

open OMA.S_mo_33417
open PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_33417.main := by
  have hX : (X : P) ∈ conv := by
    unfold OMA.S_mo_33417.conv
    apply Subring.subset_closure
    change ∃ r : ℝ, 0 < r ∧ Summable (fun n : ℕ => ‖coeff n (X : P)‖ * r ^ n)
    refine ⟨1, zero_lt_one, ?_⟩
    apply summable_of_ne_finset_zero (s := ({1} : Finset ℕ))
    intro n hn
    have hn' : n ≠ 1 := by simpa only [Finset.mem_singleton] using hn
    simp [PowerSeries.coeff_X, hn']
  let x : A := ⟨(X, 0), hX, conv.zero_mem, by simp⟩
  let y : A := ⟨(0, X), conv.zero_mem, hX, by simp⟩
  have hxy : x * y = 0 := by
    apply Subtype.ext
    apply Prod.ext
    · change (X : P) * 0 = 0
      exact mul_zero _
    · change (0 : P) * X = 0
      exact zero_mul _
  refine ⟨x, y, rfl, rfl, x + y, ?_, ?_⟩
  · intro b hb
    have h₁ := congrArg (fun z : A => z.val.1) hb
    have h₂ := congrArg (fun z : A => z.val.2) hb
    change ((X : P) + 0) * b.val.1 = 0 at h₁
    change (0 + (X : P)) * b.val.2 = 0 at h₂
    have hb₁ : b.val.1 = 0 := by
      apply PowerSeries.X_mul_cancel
      simpa only [add_zero, mul_zero] using h₁
    have hb₂ : b.val.2 = 0 := by
      apply PowerSeries.X_mul_cancel
      simpa only [zero_add, mul_zero] using h₂
    apply Subtype.ext
    exact Prod.ext hb₁ hb₂
  · let S : Submodule A (A × A) := Submodule.span A {(y, x)}
    refine ⟨(Submodule.Quotient.mk (p := S) (y, (0 : A)) : forms x y), ?_, ?_⟩
    · intro h
      have hm : (y, (0 : A)) ∈ Submodule.span A {(y, x)} :=
        (Submodule.Quotient.mk_eq_zero S).mp h
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
      have h₁ := congrArg (fun p : A × A => p.2.val.1) hc
      have h₂ := congrArg (fun p : A × A => p.1.val.2) hc
      change c.val.1 * X = (0 : P) at h₁
      change c.val.2 * X = (X : P) at h₂
      have hc₁ : c.val.1 = 0 := by
        apply PowerSeries.mul_X_cancel
        simpa only [zero_mul] using h₁
      have hc₂ : c.val.2 = 1 := by
        apply PowerSeries.mul_X_cancel
        simpa only [one_mul] using h₂
      have hcnode : c.val.1 ∈ conv ∧ c.val.2 ∈ conv ∧
          constantCoeff c.val.1 = constantCoeff c.val.2 := c.property
      exact (zero_ne_one : (0 : ℂ) ≠ 1)
        (by simpa only [hc₁, hc₂, map_zero, map_one] using hcnode.2.2)
    · change (x + y) • Submodule.Quotient.mk (p := S) (y, (0 : A)) = 0
      rw [← Submodule.Quotient.mk_smul S (x + y) (y, (0 : A))]
      apply (Submodule.Quotient.mk_eq_zero S).mpr
      change (x + y) • (y, (0 : A)) ∈ Submodule.span A {(y, x)}
      refine Submodule.mem_span_singleton.mpr ⟨y, ?_⟩
      apply Prod.ext
      · change y * y = (x + y) * y
        rw [add_mul, hxy, zero_add]
      · change y * x = (x + y) * 0
        rw [mul_comm y x, hxy, mul_zero]
