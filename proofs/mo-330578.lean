import OMAStatements.S_mo_330578

open OMA.S_mo_330578

lemma orbit_hasDerivAt (p : Plane) (t : ℝ) :
    HasDerivAt (fun s => orbit s p) (field (orbit t p)) t := by
  have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using ((hasDerivAt_id t).neg.exp)
  have hx := he.mul_const p.1
  have hy := (he.mul_const (p.2 - p.1 ^ 2)).add (hx.pow 2)
  convert hx.prodMk hy using 1
  · rfl
  · apply Prod.ext <;> norm_num [field, orbit] <;> ring

lemma orbit_tendsto_zero (p : Plane) :
    Filter.Tendsto (fun t => orbit t p) Filter.atTop (nhds (0, 0)) := by
  have hn : Filter.Tendsto (fun t : ℝ => -t) Filter.atTop Filter.atBot := by
    refine Filter.tendsto_atBot.2 fun b => ?_
    filter_upwards [Filter.eventually_ge_atTop (-b)] with t ht
    linarith
  have he : Filter.Tendsto (fun t : ℝ => Real.exp (-t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hn
  have hx := he.mul_const p.1
  have hy := (he.mul_const (p.2 - p.1 ^ 2)).add (hx.pow 2)
  simpa [orbit] using hx.prodMk_nhds hy

def orbitEnergy (p : Plane) : ℝ :=
  p.1 ^ 2 + (p.2 - p.1 ^ 2) ^ 2

lemma orbitEnergy_orbit (t : ℝ) (p : Plane) :
    orbitEnergy (orbit t p) = (Real.exp (-t)) ^ 2 * orbitEnergy p := by
  simp only [orbitEnergy, orbit]
  ring

lemma compact_subset_line (K : Set Plane) (hK : IsCompact K)
    (hinv : ∀ t : ℝ, 0 ≤ t → orbit t '' K = K) : K ⊆ M := by
  intro p hp
  have hc : ContinuousOn orbitEnergy K := by
    unfold orbitEnergy
    fun_prop
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn ⟨p, hp⟩ hc
  have hqimage : q ∈ orbit 1 '' K := by
    rw [hinv 1 zero_le_one]
    exact hq
  obtain ⟨r, hr, hrq⟩ := hqimage
  have hdecay : orbitEnergy q = (Real.exp (-(1 : ℝ))) ^ 2 * orbitEnergy r := by
    rw [← hrq, orbitEnergy_orbit]
  have hfactor : (Real.exp (-(1 : ℝ))) ^ 2 < 1 := by
    have he : Real.exp (-(1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hpos := Real.exp_pos (-(1 : ℝ))
    nlinarith [mul_pos (sub_pos.mpr he) hpos]
  have hqle : orbitEnergy q ≤ 0 := by
    by_contra! hpos
    have hlt : orbitEnergy q < orbitEnergy q := calc
      orbitEnergy q = (Real.exp (-(1 : ℝ))) ^ 2 * orbitEnergy r := hdecay
      _ ≤ (Real.exp (-(1 : ℝ))) ^ 2 * orbitEnergy q :=
        mul_le_mul_of_nonneg_left (hmax hr) (sq_nonneg _)
      _ < 1 * orbitEnergy q := mul_lt_mul_of_pos_right hfactor hpos
      _ = orbitEnergy q := one_mul _
    exact (lt_irrefl _ hlt)
  have hple := (hmax hp).trans hqle
  unfold orbitEnergy at hple
  have hx : p.1 ^ 2 = 0 := by
    nlinarith [sq_nonneg p.1, sq_nonneg (p.2 - p.1 ^ 2)]
  have hy : (p.2 - p.1 ^ 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg p.1, sq_nonneg (p.2 - p.1 ^ 2)]
  have hx0 : p.1 = 0 := by simpa using hx
  have hy0 : p.2 = 0 := by simpa [hx0] using hy
  exact hy0

theorem OMA.solution : type_of% @OMA.S_mo_330578.main := by
  refine ⟨?_, orbit_hasDerivAt, orbit_tendsto_zero, ?_, ?_, compact_subset_line, ?_⟩
  · intro p
    ext <;> simp [orbit]
  · rfl
  · intro p hp
    have hx : -p.1 = 0 := congrArg Prod.fst hp
    have hy : -p.2 - p.1 ^ 2 = 0 := congrArg Prod.snd hp
    have hx0 : p.1 = 0 := neg_eq_zero.mp hx
    change p.2 = 0
    simpa [hx0] using hy
  · rintro ⟨decode, init, evolve, hdecode, hevolve⟩
    have heq := hevolve (1, 0) (by rfl) 1 zero_le_one
    have hm : orbit 1 (1, 0) ∈ M := by
      rw [← heq]
      exact hdecode _
    change (orbit 1 (1, 0)).2 = 0 at hm
    have he : Real.exp (-(1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hpos := Real.exp_pos (-(1 : ℝ))
    norm_num [orbit] at hm
    nlinarith [mul_pos hpos (sub_pos.mpr he)]
