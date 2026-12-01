import OMAStatements.S_mo_331815

namespace OMA.P_mo_331815

open OMA.S_mo_331815
open scoped BigOperators

private theorem mem_radiusCoords {m : ℕ} {a : ℤ} :
    a ∈ radiusCoords m ↔ a.natAbs ^ 2 ≤ m := by
  rw [← Nat.le_sqrt', ← Nat.cast_le (α := ℤ), Int.natCast_natAbs, abs_le]
  simp only [radiusCoords, Finset.mem_map, Finset.mem_range]
  change (∃ i : ℕ, i < 2 * m.sqrt + 1 ∧ (i : ℤ) - m.sqrt = a) ↔ _
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨hl, hu⟩
    have h : 0 ≤ a + (m.sqrt : ℤ) := by omega
    have hi := Int.toNat_of_nonneg h
    exact ⟨(a + m.sqrt).toNat, by omega, by omega⟩

/-- Split the ball into slices indexed by the first coordinate. -/
private def splitBall (n m : ℕ) :
    latticeBall (n + 1) m ≃ Σ a : radiusCoords m, latticeBall n (m - a.val.natAbs ^ 2) where
  toFun := by
    rintro ⟨x, hx⟩
    rw [Fin.sum_univ_succ] at hx
    refine ⟨⟨x 0, mem_radiusCoords.mpr (by omega)⟩, Fin.tail x, ?_⟩
    change (∑ i : Fin n, (x i.succ).natAbs ^ 2) ≤ m - (x 0).natAbs ^ 2
    omega
  invFun := by
    rintro ⟨a, x⟩
    refine ⟨Fin.cons a.val x.val, ?_⟩
    have ha := mem_radiusCoords.mp a.property
    have hx := x.property
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega
  left_inv := by
    intro x
    exact Subtype.ext (Fin.cons_self_tail x.val)
  right_inv := by
    rintro ⟨⟨a, ha⟩, ⟨x, hx⟩⟩
    simp only [Fin.tail_cons]
    rfl

end OMA.P_mo_331815

open OMA.S_mo_331815 OMA.P_mo_331815 in
open scoped BigOperators in
theorem OMA.solution : type_of% @OMA.S_mo_331815.main := by
  intro n
  induction n with
  | zero =>
      intro m
      let _ : Unique (latticeBall 0 m) :=
        ⟨⟨Fin.elim0, by simp⟩, fun _ => Subtype.ext (funext fun i => Fin.elim0 i)⟩
      exact ⟨⟨inferInstance⟩, Nat.card_unique⟩
  | succ n ih =>
      intro m
      let _ (a : radiusCoords m) : Fintype (latticeBall n (m - a.val.natAbs ^ 2)) :=
        (ih _).1.some
      refine ⟨⟨Fintype.ofEquiv _ (splitBall n m).symm⟩, ?_⟩
      rw [Nat.card_congr (splitBall n m), Nat.card_sigma, ballCount]
      simp_rw [(ih _).2]
      exact Finset.sum_coe_sort (radiusCoords m) (fun a => ballCount n (m - a.natAbs ^ 2))
