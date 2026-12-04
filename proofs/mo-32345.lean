import OMAStatements.S_mo_32345

open OMA.S_mo_32345

theorem OMA.solution : type_of% @OMA.S_mo_32345.main := by
  classical
  intro V F T _ _ C profile
  constructor
  · intro k a ha hlower x est data ε hx hest hres hmin t
    have hz : Sparse (2 * k) (est t - x t) := by
      obtain ⟨s, hs, hsupp⟩ := hest t
      obtain ⟨u, hu, hupp⟩ := hx t
      refine ⟨s ∪ u, ?_, ?_⟩
      · calc
          (s ∪ u).card ≤ s.card + u.card := Finset.card_union_le _ _
          _ ≤ 2 * k := by omega
      · intro i hi
        have his : i ∉ s := fun h => hi (Finset.mem_union.mpr (Or.inl h))
        have hiu : i ∉ u := fun h => hi (Finset.mem_union.mpr (Or.inr h))
        change (est t).ofLp i - (x t).ofLp i = 0
        rw [hsupp i his, hupp i hiu, sub_zero]
    have hcoord (i : C) :
        (est t - x t).ofLp i = (est t).ofLp i - (x t).ofLp i := rfl
    have hsense :
        sense (profile t) (est t - x t) =
          sense (profile t) (est t) - sense (profile t) (x t) := by
      simp only [sense, hcoord, sub_smul, Finset.sum_sub_distrib]
    have hlow :
        a * dist (est t) (x t) ≤
          dist (sense (profile t) (est t)) (sense (profile t) (x t)) := by
      simpa only [dist_eq_norm, hsense] using hlower t (est t - x t) hz
    have hbest := hmin t (x t) (hx t)
    have htriangle :=
      dist_triangle (sense (profile t) (est t)) (data t) (sense (profile t) (x t))
    rw [dist_comm (data t) (sense (profile t) (x t))] at htriangle
    apply (le_div_iff₀ ha).2
    calc
      dist (est t) (x t) * a = a * dist (est t) (x t) := mul_comm _ _
      _ ≤ dist (sense (profile t) (est t)) (sense (profile t) (x t)) := hlow
      _ ≤ dist (sense (profile t) (est t)) (data t) +
          dist (sense (profile t) (x t)) (data t) := htriangle
      _ ≤ 2 * ε t := by linarith [hres t]
  · intro t c d hcd hprofile
    rintro ⟨decode, hdecode⟩
    let u : C → E C := fun b => WithLp.toLp 2 (fun i : C => if i = b then (1 : ℝ) else 0)
    have hcoord (b i : C) : (u b).ofLp i = (if i = b then (1 : ℝ) else 0) := rfl
    have hsparse (b : C) : Sparse 1 (u b) := by
      refine ⟨{b}, by simp, ?_⟩
      intro i hi
      have hib : i ≠ b := fun h => hi (Finset.mem_singleton.mpr h)
      simp [hcoord, hib]
    have hu (b : C) : sense (profile t) (u b) = profile t b.val := by
      unfold sense
      rw [Finset.sum_eq_single b]
      · simp [hcoord]
      · intro i _ hib
        simp [hcoord, hib]
      · simp
    have hsame : sense (profile t) (u c) = sense (profile t) (u d) := by
      rw [hu, hu, hprofile]
    have heq : u c = u d := by
      calc
        u c = decode (sense (profile t) (u c)) := (hdecode (u c) (hsparse c)).symm
        _ = decode (sense (profile t) (u d)) := congrArg decode hsame
        _ = u d := hdecode (u d) (hsparse d)
    have h := congrArg (fun v : E C => v.ofLp c) heq
    change (u c).ofLp c = (u d).ofLp c at h
    simp [hcoord, hcd] at h
