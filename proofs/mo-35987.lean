import OMAStatements.S_mo_35987

open scoped BigOperators

/--
The boundary indistinguishability argument from jpalecek's answer to the cross-post
(https://stackoverflow.com/a/3514118) extends to finitely many samples.
Divide the squared distance to the chosen root by its sum with a nonnegative
polynomial that vanishes on the prescribed trace and is positive at the root.
-/
theorem OMA.solution : type_of% @OMA.S_mo_35987.main := by
  classical
  intro S lo hi hlo hlt hhi
  let X : Finset ℝ := insert (-1) (insert 1 (S.image Prod.fst))
  obtain ⟨t, ⟨hlt₁, hlt₂⟩, ht⟩ := (Set.Ioo_infinite hlt).exists_notMem_finset X
  have ht₁ : -1 < t := hlo.trans_lt hlt₁
  have ht₂ : t < 1 := hlt₂.trans_le hhi
  let D (p : ℝ × ℝ) : ℝ := (p.1 - t)^2 + (p.2 - t)^2
  let B (p : ℝ × ℝ) : ℝ :=
    (∏ a ∈ X, (p.1 - a)^2) * (p.2 - (-1))^2 * (p.2 - 1)^2
  have hD₀ (p : ℝ × ℝ) : D p = 0 ↔ p = (t, t) := by
    dsimp only [D]
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), Prod.ext_iff]
    simp [sub_eq_zero]
  have hB (p : ℝ × ℝ) : 0 ≤ B p :=
    mul_nonneg (mul_nonneg (Finset.prod_nonneg fun a _ => sq_nonneg (p.1 - a))
      (sq_nonneg _)) (sq_nonneg _)
  have hBt : 0 < B (t, t) := by
    refine mul_pos (mul_pos (Finset.prod_pos ?_) (sq_pos_of_ne_zero (sub_ne_zero.mpr ht₁.ne')))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr ht₂.ne))
    intro a ha
    change 0 < (t - a)^2
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h => ht (h.symm ▸ ha)))
  have hden (p : ℝ × ℝ) : D p + B p ≠ 0 := by
    intro h
    have hD : 0 ≤ D p := add_nonneg (sq_nonneg _) (sq_nonneg _)
    obtain ⟨hd, hb⟩ := (add_eq_zero_iff_of_nonneg hD (hB p)).mp h
    rw [(hD₀ p).mp hd] at hb
    exact hBt.ne' hb
  have hDcont : Continuous D := by
    dsimp [D]
    fun_prop
  have hBcont : Continuous B := by
    refine ((continuous_finsetProd X ?_).mul ?_).mul ?_
    · intro a _
      fun_prop
    · fun_prop
    · fun_prop
  refine ⟨fun p => (D p / (D p + B p), p.1 - p.2), t, ?_, hlt₁, hlt₂, ?_, ?_⟩
  · exact (hDcont.div (hDcont.add hBcont) hden).prodMk (continuous_fst.sub continuous_snd)
  · intro p hp
    have hfirst (hx : p.1 ∈ X) : B p = 0 := by
      have hz : (∏ a ∈ X, (p.1 - a)^2) = 0 := Finset.prod_eq_zero hx (by simp)
      simp [B, hz]
    have hz : B p = 0 := by
      rcases hp with hs | hx | hx | hy | hy
      · exact hfirst (by simp [X, Finset.mem_image_of_mem Prod.fst hs])
      · exact hfirst (by simp [X, hx])
      · exact hfirst (by simp [X, hx])
      · simp [B, hy]
      · simp [B, hy]
    have hd : D p ≠ 0 := by simpa only [hz, add_zero] using hden p
    simp [hz, div_self hd]
  · intro p
    constructor
    · intro hp
      have hfirst : D p / (D p + B p) = 0 := congrArg Prod.fst hp
      exact (hD₀ p).mp ((div_eq_zero_iff.mp hfirst).resolve_right (hden p))
    · rintro rfl
      simp [D]
