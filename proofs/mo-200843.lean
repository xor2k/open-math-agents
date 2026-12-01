import OMAStatements.S_mo_200843

namespace OMA.P_mo_200843

open Filter MvPowerSeries
open OMA.S_mo_200843

variable {k : Type*} [Field k]

private lemma coeff_linear_mul (i : ℕ) (f g : MvPowerSeries ℕ k) :
    coeff (Finsupp.single i 1) (f * g) =
      constantCoeff f * coeff (Finsupp.single i 1) g +
        coeff (Finsupp.single i 1) f * constantCoeff g := by
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  rw [show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]
  simp

/-- In the first `n` rows of variables, the linear coefficients eventually vanish. -/
private def rowIdeal (k : Type*) [Field k] (n : ℕ) : Ideal (MvPowerSeries ℕ k) where
  carrier := {f | constantCoeff f = 0 ∧
    ∀ r < n, ∀ᶠ j in atTop, coeff (Finsupp.single (Nat.pair r j) 1) f = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨hf, hfr⟩ ⟨hg, hgr⟩
    refine ⟨by simp [hf, hg], fun r hr => ?_⟩
    filter_upwards [hfr r hr, hgr r hr] with j hjf hjg using by simp [hjf, hjg]
  smul_mem' := by
    rintro f g ⟨hg, hgr⟩
    change constantCoeff (f * g) = 0 ∧ _
    refine ⟨by simp [hg], fun r hr => ?_⟩
    filter_upwards [hgr r hr] with j hj
    change coeff (Finsupp.single (Nat.pair r j) 1) (f * g) = 0
    simp [coeff_linear_mul, hj, hg]

private lemma variableIdeal_le_rowIdeal (n : ℕ) : variableIdeal k ≤ rowIdeal k n := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  refine ⟨constantCoeff_X i, fun r _ => ?_⟩
  filter_upwards [eventually_gt_atTop i] with j hj
  have hne : Nat.pair r j ≠ i := (hj.trans_le (Nat.right_le_pair r j)).ne'
  simp [coeff_index_single_X, hne]

/-- The sum of the variables in one row has linear coefficient one along that row. -/
private noncomputable def rowSeries (k : Type*) [Field k] (r : ℕ) : MvPowerSeries ℕ k := by
  classical
  exact fun d => if ∃ j, d = Finsupp.single (Nat.pair r j) 1 then 1 else 0

private lemma constantCoeff_rowSeries (r : ℕ) : constantCoeff (rowSeries k r) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_apply]
  simp [rowSeries, eq_comm (a := (0 : ℕ →₀ ℕ)), Finsupp.single_eq_zero]

private lemma coeff_rowSeries (r s j : ℕ) :
    coeff (Finsupp.single (Nat.pair s j) 1) (rowSeries k r) = if s = r then 1 else 0 := by
  rw [coeff_apply]
  simp [rowSeries, Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]

private lemma rowSeries_mem_rowIdeal (n : ℕ) : rowSeries k n ∈ rowIdeal k n :=
  ⟨constantCoeff_rowSeries n, fun r hr =>
    Eventually.of_forall fun j => by simp [coeff_rowSeries, hr.ne]⟩

private lemma rowSeries_notMem_rowIdeal_succ (n : ℕ) :
    rowSeries k n ∉ rowIdeal k (n + 1) := by
  rintro ⟨-, h⟩
  obtain ⟨j, hj⟩ := (h n (Nat.lt_succ_self n)).exists
  simp [coeff_rowSeries] at hj

end OMA.P_mo_200843

open OMA.P_mo_200843 OMA.S_mo_200843 MvPowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_200843.main := by
  intro k _
  dsimp only
  intro hArt
  let q := Ideal.Quotient.mk (variableIdeal k)
  let m := (RingHom.ker (constantCoeff : MvPowerSeries ℕ k →+* k)).map q
  let : IsArtinian (completionQuotient k) m := hArt
  let S (n : ℕ) : Submodule (completionQuotient k) m :=
    Submodule.comap m.subtype ((rowIdeal k n).map q)
  have hS : Antitone S := by
    intro a b hab
    dsimp only [S]
    apply Submodule.comap_mono
    apply Ideal.map_mono
    rintro f ⟨hf, hfr⟩
    exact ⟨hf, fun r hr => hfr r (hr.trans_le hab)⟩
  -- adapted from `chain_stabilizes` in mo-374013.lean
  let chain : ℕ →o (Submodule (completionQuotient k) m)ᵒᵈ := ⟨S, fun _ _ h => hS h⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes chain
  have hEq : S n = S (n + 1) := hn (n + 1) (Nat.le_succ n)
  have hker : rowSeries k n ∈ RingHom.ker (constantCoeff : MvPowerSeries ℕ k →+* k) :=
    constantCoeff_rowSeries n
  let v : m := ⟨q (rowSeries k n), Ideal.mem_map_of_mem q hker⟩
  have hv : v ∈ S n := Ideal.mem_map_of_mem q (rowSeries_mem_rowIdeal n)
  rw [hEq] at hv
  exact rowSeries_notMem_rowIdeal_succ n
    ((Ideal.mem_quotient_iff_mem (variableIdeal_le_rowIdeal (k := k) (n + 1))).mp hv)
