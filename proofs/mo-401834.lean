import OMAStatements.S_mo_401834

open scoped BigOperators

namespace OMA.Mo401834

/-- A Hadamard matrix of the form `I + S`, with `S` skew-symmetric. -/
private def hadamard : Fin 4 → Fin 4 → ℤ :=
  ![![1, 1, 1, 1], ![-1, 1, 1, -1], ![-1, -1, 1, 1], ![-1, 1, -1, 1]]

/-- The matrix `B` with zero diagonal blocks and off-diagonal blocks `H` and `-H`. -/
private def block (i j : Fin 8) : ℤ :=
  if (i.val < 4 ↔ j.val < 4) then 0
  else (if i.val < 4 then 1 else -1) * hadamard (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)

/-- The rows of `4I + B` followed by the rows of `4I - B`. -/
private def row (i : Fin 16) (k : Fin 8) : ℤ :=
  let center := Fin.ofNat 8 i.val
  (if center = k then 4 else 0) + (if i.val < 8 then 1 else -1) * block center k

private def dot (i j : Fin 16) : ℤ :=
  ∑ k : Fin 8, row i k * row j k

private noncomputable def v (i : Fin 16) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 (fun k => (row i k : ℝ) / Real.sqrt 20)

private lemma inner_v (i j : Fin 16) : inner ℝ (v i) (v j) = (dot i j : ℝ) / 20 := by
  have hs : Real.sqrt (20 : ℝ) ^ 2 = 20 := Real.sq_sqrt (by norm_num)
  rw [PiLp.inner_apply]
  simp only [v, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
  simp only [dot, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [div_mul_div_comm, ← pow_two, hs, mul_comm]

private lemma dot_self : ∀ i : Fin 16, dot i i = 20 := by decide

private lemma dot_ne_of_ne : ∀ i j : Fin 16, i ≠ j → dot i j ≠ 20 := by decide

/- Within each of the two blocks, a row is nonorthogonal only to its opposite-sign partner.
Across blocks, nonorthogonality occurs for equal labels with opposite signs, or unequal labels
with equal signs. In particular no row is adjacent to both members of an opposite-sign pair. -/
private lemma dot_triangle : ∀ i j k : Fin 16, i ≠ j → j ≠ k → i ≠ k →
    dot i j = 0 ∨ dot j k = 0 ∨ dot i k = 0 := by
  decide

private lemma edge_forces_opposite {S : Finset (Fin 16)}
    (hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → inner ℝ (v i) (v j) = 0)
    (hC : ∀ i ∉ S, ∀ j ∉ S, i ≠ j → inner ℝ (v i) (v j) = 0)
    {i j : Fin 16} (hne : i ≠ j) (hedge : dot i j ≠ 0) : i ∈ S ↔ j ∉ S := by
  have hn : inner ℝ (v i) (v j) ≠ 0 := by
    rw [inner_v]
    exact div_ne_zero (by exact_mod_cast hedge) (by norm_num)
  constructor
  · exact fun hi hj => hn (hS i hi j hj hne)
  · intro hj
    by_contra hi
    exact hn (hC i hi j hj hne)

end OMA.Mo401834

open OMA.Mo401834

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401834.main) := by
  intro h
  have hinj : Function.Injective v := by
    intro i j hij
    by_contra hne
    apply dot_ne_of_ne i j hne
    have hinner := inner_v i j
    rw [← hij, inner_v, dot_self] at hinner
    have hd : (dot i j : ℝ) = 20 := by
      push_cast at hinner
      linarith
    exact_mod_cast hd
  have hunit (i : Fin 16) : ‖v i‖ = 1 := by
    have hv := inner_v i i
    rw [dot_self, real_inner_self_eq_norm_sq] at hv
    norm_num at hv
    rcases hv with hv | hv
    · exact hv
    · linarith [norm_nonneg (v i)]
  have htri : OMA.S_mo_401834.OrthogonalPairInTriples v := by
    intro i j k hij hjk hik
    simp only [inner_v, div_eq_zero_iff, Int.cast_eq_zero, OfNat.ofNat_ne_zero, or_false]
    exact dot_triangle i j k hij hjk hik
  obtain ⟨S, -, hS, hC⟩ := h 8 v hinj hunit htri
  -- The nonorthogonality graph contains the cycle 0, 8, 4, 1, 6, 0.
  have h08 := edge_forces_opposite hS hC (i := 0) (j := 8) (by decide) (by decide)
  have h84 := edge_forces_opposite hS hC (i := 8) (j := 4) (by decide) (by decide)
  have h41 := edge_forces_opposite hS hC (i := 4) (j := 1) (by decide) (by decide)
  have h16 := edge_forces_opposite hS hC (i := 1) (j := 6) (by decide) (by decide)
  have h60 := edge_forces_opposite hS hC (i := 6) (j := 0) (by decide) (by decide)
  tauto
