import OMAStatements.S_arxiv_2402_15311
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15311.main := by
  intro V _ N a u v du dv ha hu hv hineq h0 T hT i0
  classical
  have _ := Fintype.ofFinite V
  have : Nonempty V := ⟨i0⟩
  set w : ℝ → V → ℝ := fun t i => u t i - v t i with hw
  set S : Set ℝ := {t | ∀ i, 0 ≤ w t i} with hS
  have hwd : ∀ t, 0 ≤ t → ∀ i, HasDerivWithinAt (fun s => w s i) (du t i - dv t i) (Set.Ici 0) t :=
    fun t ht i => (hu t ht i).sub (hv t ht i)
  have hcont : ∀ i, ContinuousOn (fun s => w s i) (Set.Ici 0) :=
    fun i t ht => (hwd t ht i).continuousWithinAt
  have hclosed : IsClosed (S ∩ Set.Icc 0 T) := by
    have : S ∩ Set.Icc 0 T = ⋂ i, (Set.Icc 0 T ∩ (fun s => w s i) ⁻¹' Set.Ici 0) := by
      ext t; simp [hS, and_comm, Set.mem_iInter]
      exact ⟨fun h i => ⟨h.1, h.2 i⟩, fun h => ⟨(h i0).1, fun i => (h i).2⟩⟩
    rw [this]
    refine isClosed_iInter fun i => ?_
    exact ((hcont i).mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have h0S : (0:ℝ) ∈ S := fun i => by simp [hw]; exact h0 i
  have key : ∀ x ∈ S ∩ Set.Ico 0 T, S ∈ nhdsWithin x (Set.Ioi x) := by
    rintro x ⟨hxS, hx0, -⟩
    have hineq' : ∀ i, 0 ≤ w x i → w x i = 0 → 0 < du x i - dv x i := by
      intro i _ h
      have := hineq x hx0 i
      have e : ∑ j ∈ N i, a x i j * (u x j - u x i) - ∑ j ∈ N i, a x i j * (v x j - v x i)
          = ∑ j ∈ N i, a x i j * (w x j - w x i) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hw]; ring
      have hnn : 0 ≤ ∑ j ∈ N i, a x i j * (w x j - w x i) :=
        Finset.sum_nonneg fun j hj => mul_nonneg (ha x hx0 i j hj) (by rw [h]; simpa using hxS j)
      linarith
    have : ∀ i, ∀ᶠ t in nhdsWithin x (Set.Ioi x), 0 ≤ w t i := by
      intro i
      rcases (hxS i).lt_or_eq with hp | hz
      · have hc : ContinuousWithinAt (fun s => w s i) (Set.Ioi x) x :=
          ((hwd x hx0 i).continuousWithinAt).mono (fun t ht => le_trans hx0 (le_of_lt ht))
        exact (hc.eventually (lt_mem_nhds hp)).mono fun t ht => ht.le
      · have hd := (hwd x hx0 i).mono (s := Set.Ioi x) (fun t ht => le_trans hx0 (le_of_lt ht))
        have hpos := hineq' i (hxS i) hz.symm
        rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hd
        have := hd.eventually (lt_mem_nhds hpos)
        filter_upwards [this, self_mem_nhdsWithin] with t ht htx
        rw [slope_def_field] at ht
        have htx' : 0 < t - x := sub_pos.mpr htx
        rw [← hz] at ht
        have := (lt_div_iff₀ htx').mp ht
        linarith
    exact Filter.eventually_all.mpr this
  have := hclosed.Icc_subset_of_forall_mem_nhdsWithin h0S key
  exact sub_nonneg.mp (this ⟨hT, le_rfl⟩ i0)
