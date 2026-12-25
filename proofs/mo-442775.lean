import OMAStatements.S_mo_442775
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_442775.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro z₀ n hn V _ _ A v hAv z hz
    have hsub : HasDerivAt (fun w : ℂ ↦ w - z₀) 1 z := (hasDerivAt_id z).sub_const z₀
    have hpow : HasDerivAt (fun w : ℂ ↦ (w - z₀) ^ n) ((n : ℂ) * (z - z₀) ^ (n - 1) * 1) z :=
      hsub.pow n
    have hsmul := hpow.smul_const v
    refine hsmul.congr_deriv ?_
    rw [mul_one, map_smul, hAv, smul_smul, smul_smul]
    congr 1
    have hne : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ']
      field_simp [hne]
  · intro ι _ S p a j hj hdist
    classical
    have hsplit : ∀ z : ℂ, z ≠ p j →
        (z - p j) * (∑ i ∈ S, a i / (z - p i)) =
          a j + ∑ i ∈ S.erase j, ((z - p j) / (z - p i)) * a i := by
      intro z hz
      have hne : z - p j ≠ 0 := sub_ne_zero.mpr hz
      rw [Finset.mul_sum, ← Finset.add_sum_erase S _ hj]
      congr 1
      · field_simp [hne]
      · refine Finset.sum_congr rfl fun i _ ↦ by ring
    refine ⟨hsplit, ?_⟩
    have hev : (fun z : ℂ ↦ (z - p j) * (∑ i ∈ S, a i / (z - p i))) =ᶠ[nhdsWithin (p j) {p j}ᶜ]
        (fun z : ℂ ↦ a j + ∑ i ∈ S.erase j, ((z - p j) / (z - p i)) * a i) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact hsplit z (Set.mem_compl_singleton_iff.mp hz)
    have hsum : Filter.Tendsto (fun z : ℂ ↦ ∑ i ∈ S.erase j, ((z - p j) / (z - p i)) * a i)
        (nhdsWithin (p j) {p j}ᶜ) (nhds 0) := by
      have h0 : (∑ _i ∈ S.erase j, (0 : ℂ)) = 0 := Finset.sum_const_zero
      rw [← h0]
      refine tendsto_finsetSum (S.erase j) fun i hi ↦ ?_
      have hne_ij : p j - p i ≠ 0 :=
        sub_ne_zero.mpr (hdist i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)).symm
      have hc : ContinuousAt (fun z : ℂ ↦ ((z - p j) / (z - p i)) * a i) (p j) :=
        (((continuousAt_id.sub continuousAt_const).div
          (continuousAt_id.sub continuousAt_const) hne_ij).mul continuousAt_const)
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {p j}ᶜ))
      simpa [sub_self, zero_div, zero_mul] using ht
    exact (by simpa using hsum.const_add (a j) :
      Filter.Tendsto (fun z : ℂ ↦ a j + ∑ i ∈ S.erase j, ((z - p j) / (z - p i)) * a i)
        (nhdsWithin (p j) {p j}ᶜ) (nhds (a j))).congr' hev.symm
  · intro P J P' J' M z hP hJ hPz hode
    have hmul := hP.mul hJ
    refine ⟨hmul.congr_deriv hode, ?_⟩
    field_simp [hPz]
    linear_combination hode
