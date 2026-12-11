import OMAStatements.S_arxiv_2604_15288

-- Proof against a statement another account has sent (pull request 131850); not merged yet.

open OMA.S_arxiv_2604_15288 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_15288.main := by
  intro U X Z Y _ _ _ _ pU pX pZ pY hU0 hU1 hX0 hX1 hZ0 hZ1 hY0 hY1 hpos xs y
  classical
  set q : X → ℝ := fun x => ∑ u, pU u * pX u x with hq
  set g : Z → X → Y → ℝ := fun z x y => ∑ u, pU u * pX u x * pY z u y with hg
  have h1 : ∀ x z y, obs pU pX pZ pY x z y = pZ x z * g z x y := by
    intro x z y
    simp only [obs, hg, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    ring
  have h2 : ∀ x z, obsXZ pU pX pZ pY x z = pZ x z * q x := by
    intro x z
    simp only [obsXZ, h1, ← Finset.mul_sum, hg, hq]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← Finset.mul_sum, hY1, mul_one]
  have h3 : ∀ x, obsX pU pX pZ pY x = q x := by
    intro x
    simp only [obsX, h2, ← Finset.sum_mul, hZ1, one_mul]
  have hXZpos : ∀ x z, 0 < obsXZ pU pX pZ pY x z := by
    intro x z
    have hle : obs pU pX pZ pY x z y ≤ obsXZ pU pX pZ pY x z := by
      unfold obsXZ
      refine Finset.single_le_sum (f := fun y' => obs pU pX pZ pY x z y') (fun y' _ => (hpos x z y').le)
        (Finset.mem_univ y)
    exact lt_of_lt_of_le (hpos x z y) hle
  have hq0 : ∀ x z, pZ x z ≠ 0 ∧ q x ≠ 0 := by
    intro x z
    have := hXZpos x z
    rw [h2] at this
    constructor
    · intro h; rw [h, zero_mul] at this; exact lt_irrefl _ this
    · intro h; rw [h, mul_zero] at this; exact lt_irrefl _ this
  have hsx : ∀ z, ∑ x, g z x y = ∑ u, pU u * pY z u y := by
    intro z
    simp only [hg]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have : ∀ x, pU u * pX u x * pY z u y = (pU u * pY z u y) * pX u x := by intro x; ring
    simp only [this, ← Finset.mul_sum, hX1, mul_one]
  unfold frontDoor doEffect
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  obtain ⟨hz, hqs⟩ := hq0 xs z
  rw [h2, h3]
  have hin : ∑ x, obs pU pX pZ pY x z y / obsXZ pU pX pZ pY x z * obsX pU pX pZ pY x
      = ∑ x, g z x y := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    obtain ⟨hzx, hqx⟩ := hq0 x z
    rw [h1, h2, h3]
    field_simp
  rw [hin, hsx, mul_div_assoc, div_self hqs, mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  ring
