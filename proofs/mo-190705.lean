import OMAStatements.S_mo_190705

open OMA.S_mo_190705

-- Every torus automorphism preserves the subgroup of points killed by a fixed power.
private def torsionSubgroup {d : ℕ} {F : Type} [Group F]
    (φ : F →* MulAut (Torus d)) (m : ℕ) :
    Subgroup (SemidirectProduct (Torus d) F φ) where
  carrier := {g | g.left ^ m = 1}
  one_mem' := one_pow _
  mul_mem' {a b} ha hb := by
    change (a.left * φ a.right b.left) ^ m = 1
    change a.left ^ m = 1 at ha
    change b.left ^ m = 1 at hb
    rw [mul_pow, ha, ← map_pow, hb, map_one, mul_one]
  inv_mem' {a} ha := by
    change (φ a.right⁻¹ a.left⁻¹) ^ m = 1
    change a.left ^ m = 1 at ha
    rw [← map_pow, inv_pow, ha, inv_one, map_one]

private theorem mem_torsionSubgroup {d : ℕ} {F : Type} [Group F]
    {φ : F →* MulAut (Torus d)} {m : ℕ} {g : SemidirectProduct (Torus d) F φ} :
    g ∈ torsionSubgroup φ m ↔ ∀ i, m • Multiplicative.toAdd g.left i = 0 := by
  change g.left ^ m = 1 ↔ _
  exact ⟨fun h i => congrFun (congrArg Multiplicative.toAdd h) i,
    fun h => congrArg Multiplicative.ofAdd (funext h)⟩

private theorem finite_torsionSubgroup {d : ℕ} {F : Type} [Group F] [Finite F]
    (φ : F →* MulAut (Torus d)) {m : ℕ} (hm : 0 < m) :
    Finite (torsionSubgroup φ m) := by
  let T := {x : AddCircle (1 : ℝ) // m • x = 0}
  let _ : Finite T := (AddCircle.finite_torsion (1 : ℝ) hm).to_subtype
  let f (g : torsionSubgroup φ m) : (Fin d → T) × F :=
    (fun i => ⟨Multiplicative.toAdd g.val.left i, mem_torsionSubgroup.mp g.property i⟩,
      g.val.right)
  refine Finite.of_injective f (fun a b hab => Subtype.ext (SemidirectProduct.ext ?_ ?_))
  · exact congrArg Multiplicative.ofAdd (funext fun i => congrArg (fun x => (x.1 i).val) hab)
  · exact congrArg Prod.snd hab

private theorem exists_circle_grid_point {m : ℕ} (hm : 0 < m) (u : AddCircle (1 : ℝ)) :
    ∃ v : AddCircle (1 : ℝ), m • v = 0 ∧ dist v u < 1 / (m : ℝ) := by
  obtain ⟨x⟩ := u
  let k := ⌊x * (m : ℝ)⌋
  let q : ℝ := (k : ℝ) / m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmul : q * (m : ℝ) = k := div_mul_cancel₀ _ hm'.ne'
  refine ⟨(q : AddCircle (1 : ℝ)), ?_, ?_⟩
  · rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    exact ⟨k, by rw [zsmul_eq_mul, mul_one, nsmul_eq_mul, mul_comm, hmul]⟩
  · have hle : q ≤ x := (div_le_iff₀ hm').mpr (Int.floor_le _)
    have hgap : x - q < 1 / (m : ℝ) := by
      rw [lt_div_iff₀ hm', sub_mul, hmul]
      rw [sub_lt_iff_lt_add, add_comm 1]
      exact Int.lt_floor_add_one _
    change dist (q : AddCircle (1 : ℝ)) (x : AddCircle (1 : ℝ)) < _
    rw [dist_eq_norm, ← AddCircle.coe_sub]
    refine QuotientAddGroup.norm_mk_le_norm.trans_lt ?_
    rwa [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]

theorem OMA.solution : type_of% @OMA.S_mo_190705.main := by
  intro d F _ _ φ
  refine ⟨fun n => torsionSubgroup φ n.factorial, ?_, ?_, ?_⟩
  · intro j n hj g hg
    obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hj
    change g.left ^ j.factorial = 1 at hg
    change g.left ^ n.factorial = 1
    rw [hk, pow_mul, hg, one_pow]
  · exact fun n => finite_torsionSubgroup φ (Nat.factorial_pos n)
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn g => ?_⟩
    have hm : 0 < n.factorial := Nat.factorial_pos n
    have hbound : 1 / (n.factorial : ℝ) < ε := by
      have hcast : (N : ℝ) ≤ n.factorial := by
        exact_mod_cast hn.trans (Nat.self_le_factorial n)
      exact (one_div_lt (by exact_mod_cast hm) hε).2 (hN.trans_le hcast)
    choose v hv hd using fun i : Fin d =>
      exists_circle_grid_point hm (Multiplicative.toAdd g.left i)
    refine ⟨⟨⟨Multiplicative.ofAdd v, g.right⟩, mem_torsionSubgroup.mpr hv⟩, rfl, ?_⟩
    exact (dist_pi_lt_iff hε).2 fun i => (hd i).trans hbound
