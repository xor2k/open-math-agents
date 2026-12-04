import OMAStatements.S_mo_207078

open OMA.S_mo_207078

theorem OMA.solution : type_of% @OMA.S_mo_207078.main := by
  intro V _ _ _ w F c Q T hc hF hspan hpos hpres hcomm hQ hnil
  let N : Module.End ℂ V := T.toLinearMap - 1
  have hN (x : V) : N x = T x - x := by
    rfl
  have hT (x : V) : T x = x + N x := by
    rw [hN, add_comm x, sub_add_cancel]
  have hstable (p : ℤ) (x : V) (hx : x ∈ HodgePiece w F c p) :
      N x ∈ HodgePiece w F c p := by
    change x ∈ F p ∧ c x ∈ F (w-p) at hx
    change N x ∈ F p ∧ c (N x) ∈ F (w-p)
    rw [hN, map_sub, hcomm]
    exact ⟨(F p).sub_mem (hpres p x hx.1) hx.1,
      (F (w-p)).sub_mem (hpres (w-p) (c x) hx.2) hx.2⟩
  have hstep (p : ℤ) (x : V) (hx : x ∈ HodgePiece w F c p)
      (hz : N (N x) = 0) : N x = 0 := by
    have hfix : T (N x) = N x := by rw [hT (N x), hz, add_zero]
    have hfixc : T (c (N x)) = c (N x) := by
      rw [← hcomm, hfix]
    have h := hQ x (c (N x))
    rw [hfixc, hT x, map_add, LinearMap.add_apply] at h
    have hzero : Q (N x) (c (N x)) = 0 := by
      exact add_left_cancel (h.trans (add_zero _).symm)
    by_contra hn
    have hp := hpos p (N x) (hstable p x hx) hn
    simp [hzero] at hp
  have hvanish (n : ℕ) (p : ℤ) (x : V) (hx : x ∈ HodgePiece w F c p)
      (hz : (N ^ n) x = 0) : N x = 0 := by
    induction n generalizing x with
    | zero =>
      have hx0 : x = 0 := by simpa using hz
      simp [hx0]
    | succ n ih =>
      rw [pow_succ] at hz
      change (N ^ n) (N x) = 0 at hz
      exact hstep p x hx (ih (N x) (hstable p x hx) hz)
  obtain ⟨n, hn⟩ := hnil
  change N ^ n = 0 at hn
  have hle (p : ℤ) : HodgePiece w F c p ≤ LinearMap.ker N := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    exact hvanish n p x hx (by rw [hn]; rfl)
  have hall : (⊤ : Submodule ℂ V) ≤ LinearMap.ker N := by
    rw [← hspan]
    exact iSup_le hle
  ext x
  have hx : N x = 0 := LinearMap.mem_ker.mp (hall (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ V)))
  simpa [hx] using hT x
