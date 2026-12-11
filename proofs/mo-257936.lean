import OMAStatements.S_mo_257936

open Filter
open scoped Topology BigOperators

namespace OMA.Mo257936

open OMA.S_mo_257936 (V sat velocity)

private abbrev G := Equiv.Perm (Fin 3)

private def coords : V →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x := ![x.1, x.2, -x.1 - x.2]
  map_add' x y := by
    funext i
    fin_cases i <;> simp
    ring
  map_smul' a x := by
    funext i
    fin_cases i <;> simp
    ring

private theorem coords_injective : Function.Injective coords := by
  intro x y h
  exact Prod.ext (congrFun h 0) (congrFun h 1)

private def act (g : G) : V →ₗ[ℂ] V where
  toFun x := (coords x (g.symm 0), coords x (g.symm 1))
  map_add' x y := by simp
  map_smul' a x := by simp

private theorem coords_act (g : G) (x : V) (i : Fin 3) :
    coords (act g x) i = coords x (g.symm i) := by
  fin_cases i
  · rfl
  · rfl
  · have hs : ∑ j : Fin 3, coords x j = 0 := by
      rw [Fin.sum_univ_three]
      change x.1 + x.2 + (-x.1 - x.2) = 0
      ring
    have h := g.symm.sum_comp (coords x)
    rw [hs, Fin.sum_univ_three] at h
    change -coords x (g.symm 0) - coords x (g.symm 1) = coords x (g.symm 2)
    linear_combination -h

private def action (g : G) : V ≃ₗ[ℂ] V where
  toLinearMap := act g
  invFun := act g.symm
  left_inv x := by
    apply coords_injective
    funext i
    change coords (act g.symm (act g x)) i = coords x i
    simp only [coords_act, Equiv.symm_symm, Equiv.symm_apply_apply]
  right_inv x := by
    apply coords_injective
    funext i
    change coords (act g (act g.symm x)) i = coords x i
    simp only [coords_act, Equiv.symm_symm, Equiv.apply_symm_apply]

private def ρ : G →* V ≃ₗ[ℂ] V where
  toFun := action
  map_one' := by
    apply LinearEquiv.ext
    intro x
    apply coords_injective
    funext i
    change coords (act 1 x) i = coords x i
    rw [coords_act]
    rfl
  map_mul' g h := by
    apply LinearEquiv.ext
    intro x
    apply coords_injective
    funext i
    change coords (act (g * h) x) i = coords (act g (act h x)) i
    simp only [coords_act]
    rfl

private theorem coords_ρ (g : G) (x : V) (i : Fin 3) :
    coords (ρ g x) i = coords x (g.symm i) := coords_act g x i

private noncomputable def poly : MvPolynomial (Fin 2) ℂ :=
  let a := MvPolynomial.X 0
  let b := MvPolynomial.X 1
  let d := -a - b
  (a - b) * (a - d) * (b - d)

private theorem eval_poly (x : V) :
    MvPolynomial.eval ![x.1,x.2] poly =
      (coords x 0 - coords x 1) * (coords x 0 - coords x 2) * (coords x 1 - coords x 2) := by
  change _ = (x.1 - x.2) * (x.1 - (-x.1 - x.2)) * (x.2 - (-x.1 - x.2))
  simp [poly]

private theorem injective_of_eval (x : V) (h : MvPolynomial.eval ![x.1,x.2] poly ≠ 0) :
    Function.Injective (coords x) := by
  rw [eval_poly] at h
  have h01 : coords x 0 ≠ coords x 1 := by
    intro e
    exact h (by rw [e, sub_self, zero_mul, zero_mul])
  have h02 : coords x 0 ≠ coords x 2 := by
    intro e
    exact h (by rw [e, sub_self, mul_zero, zero_mul])
  have h12 : coords x 1 ≠ coords x 2 := by
    intro e
    exact h (by rw [e, sub_self, mul_zero])
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact (h01 hij).elim
    | exact (h01 hij.symm).elim
    | exact (h02 hij).elim
    | exact (h02 hij.symm).elim
    | exact (h12 hij).elim
    | exact (h12 hij.symm).elim

private theorem free_of_eval (x : V) (h : MvPolynomial.eval ![x.1,x.2] poly ≠ 0)
    (g : G) (hg : ρ g x = x) : g = 1 := by
  apply Equiv.ext
  intro i
  apply g.symm.injective
  change g.symm (g i) = g.symm i
  rw [Equiv.symm_apply_apply]
  apply injective_of_eval x h
  rw [← coords_ρ, hg]

private def u : V := (1, 1)
private def v : V := (2, -4)

private def R : Subgroup G :=
  (MulAction.stabilizer (V ≃ₗ[ℂ] V) u).comap ρ

private def swap01 : G := Equiv.swap 0 1
private def swap12 : G := Equiv.swap 1 2

private theorem swap01_mem : swap01 ∈ R := by
  change ρ swap01 u = u
  apply Prod.ext
  · exact (coords_ρ swap01 u 0).trans (by
      rw [swap01, Equiv.symm_swap, Equiv.swap_apply_left]
      rfl)
  · exact (coords_ρ swap01 u 1).trans (by
      rw [swap01, Equiv.symm_swap, Equiv.swap_apply_right]
      rfl)

private theorem u_fixed (r : G) (hr : r ∈ R) : ρ r u = u := hr

private theorem v_image : ρ swap12 ((2 : ℝ) • u) = v := by
  apply Prod.ext
  · exact (coords_ρ swap12 ((2 : ℝ) • u) 0).trans (by
      rw [swap12, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      change (2 : ℂ) * 1 = 2
      ring)
  · exact (coords_ρ swap12 ((2 : ℝ) • u) 1).trans (by
      rw [swap12, Equiv.symm_swap, Equiv.swap_apply_left]
      change -((2 : ℂ) * 1) - (2 : ℂ) * 1 = -4
      ring)

private theorem smul_fixed {x : V} (hx : ∀ r ∈ R, ρ r x = x) (t : ℝ) :
    ∀ r ∈ R, ρ r (t • x) = t • x := by
  intro r hr
  exact ((ρ r).toLinearMap.map_smul_of_tower t x).trans (congrArg (t • ·) (hx r hr))

private theorem line_velocity {x : V} (hx : ∀ r ∈ R, ρ r x = x) (g : G) :
    velocity (sat ρ R) 0 (ρ g x) := by
  refine ⟨fun t : ℝ => t • ρ g x, zero_smul _ _, ?_, ?_⟩
  · simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ρ g x)
  · exact Eventually.of_forall fun t =>
      ⟨g, t • x, smul_fixed hx t, (ρ g).toLinearMap.map_smul_of_tower t x⟩

private abbrev Index := {ij : Fin 3 × Fin 3 // ij.1 ≠ ij.2}

private def walls : Set V :=
  ⋃ k : Index, {x | coords x k.1.1 = coords x k.1.2}

private theorem sat_subset : sat ρ R ⊆ walls := by
  rintro p ⟨g, x, hx, rfl⟩
  have h : coords x 1 = coords x 0 := by
    have he := coords_ρ swap01 x 0
    rw [hx swap01 swap01_mem, swap01, Equiv.symm_swap, Equiv.swap_apply_left] at he
    exact he.symm
  refine Set.mem_iUnion.mpr ⟨⟨(g 1, g 0), fun e => (by decide : (1 : Fin 3) ≠ 0) (g.injective e)⟩, ?_⟩
  change coords (ρ g x) (g 1) = coords (ρ g x) (g 0)
  simpa only [coords_ρ, Equiv.symm_apply_apply] using h

private theorem closed_walls : IsClosed walls := by
  apply isClosed_iUnion_of_finite
  intro k
  have hc (i : Fin 3) : Continuous (fun x : V => coords x i) := by
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_fst.neg.sub continuous_snd
  exact isClosed_eq (hc _) (hc _)

private theorem smul_walls {x : V} (hx : x ∈ walls) (t : ℝ) : t • x ∈ walls := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
  refine Set.mem_iUnion.mpr ⟨k, ?_⟩
  change coords x k.1.1 = coords x k.1.2 at hk
  change coords (t • x) k.1.1 = coords (t • x) k.1.2
  rw [coords.map_smul_of_tower]
  exact congrArg (t • ·) hk

private theorem velocity_mem {w : V} (hw : velocity (sat ρ R) 0 w) : w ∈ walls := by
  obtain ⟨c, hc, hd, he⟩ := hw
  apply closed_walls.mem_of_tendsto hd.tendsto_slope
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
  rw [slope_def_module, sub_zero, hc, sub_zero]
  exact smul_walls (sat_subset ht) _

private theorem eval_sum : MvPolynomial.eval ![(u+v).1,(u+v).2] poly ≠ 0 := by
  rw [eval_poly]
  change ((1 + 2 : ℂ) - (1 + -4)) *
    ((1 + 2) - (-(1 + 2) - (1 + -4))) *
    ((1 + -4) - (-(1 + 2) - (1 + -4))) ≠ 0
  norm_num

end OMA.Mo257936

open OMA.Mo257936 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257936.main) := by
  intro h
  have hf : poly ≠ 0 := by
    intro he
    exact eval_sum (by rw [he, map_zero])
  have hz : (0 : OMA.S_mo_257936.V) ∈ OMA.S_mo_257936.sat ρ R :=
    ⟨1, 0, fun r _ => map_zero (ρ r), map_zero (ρ 1)⟩
  have hu : OMA.S_mo_257936.velocity (OMA.S_mo_257936.sat ρ R) 0 u := by
    simpa using line_velocity u_fixed 1
  have hv : OMA.S_mo_257936.velocity (OMA.S_mo_257936.sat ρ R) 0 v := by
    simpa only [v_image] using line_velocity (smul_fixed u_fixed 2) swap12
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp
    (velocity_mem (h G ρ ⟨poly, hf, free_of_eval⟩ R 0 hz u v hu hv))
  exact k.2 (injective_of_eval (u + v) eval_sum hk)
