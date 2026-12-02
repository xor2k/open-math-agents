import OMAStatements.S_mo_430415

namespace OMA.Proof_mo_430415

open S_mo_430415
open scoped ContDiff

private theorem exists_separating_test {x y : Space} (h : x ≠ y) :
    ∃ f : Space → ℝ, Test f ∧ f x = 1 ∧ f y = 0 := by
  have hd : 0 < dist y x := dist_pos.mpr h.symm
  let b : ContDiffBump x := ⟨dist y x / 2, dist y x, by linarith, by linarith⟩
  exact ⟨b, ⟨b.contDiff, b.hasCompactSupport⟩,
    b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le),
    b.zero_of_le_dist le_rfl⟩

end OMA.Proof_mo_430415

open OMA.S_mo_430415 OMA.Proof_mo_430415
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430415.main) := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Space
  obtain ⟨g, hg, hgx, hgy⟩ := exists_separating_test hxy
  obtain ⟨k, hk, hky, hkx⟩ := exists_separating_test hxy.symm
  let a (n : ℕ) (i : Fin n) : Space := if i.val = 0 then x else y
  let f : Fin 2 → Space → ℝ := ![g, k]
  obtain ⟨Z, _, hZ⟩ := h a
  obtain ⟨hsmooth, hjet⟩ := hZ 2 f (by
    intro j
    fin_cases j
    · exact hg
    · exact hk)
  let u : Fin 2 → ℝ := ![1, 0]
  let v : Fin 2 → ℝ := ![0, 1]
  have hsymm := (hsmooth.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)).iteratedFDeriv_cons (v := u) (w := v)
  rw [hjet 2 ![u, v], hjet 2 ![v, u]] at hsymm
  simp [a, f, u, v, Fin.sum_univ_two, Fin.prod_univ_two, hgx, hgy, hky, hkx] at hsymm
