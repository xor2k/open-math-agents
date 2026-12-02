import OMAStatements.S_mo_197819

open OMA.S_mo_197819

namespace Mo197819

private abbrev Point := Fin 2 → ℝ

private def diagonal : Point := fun _ => 1

private theorem smooth (f : Cinf 2) (k : ℕ) : ContDiff ℝ k (f : Point → ℝ) :=
  (show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f : Point → ℝ) from f.property).of_le
    (WithTop.coe_le_coe.mpr le_top)

private theorem diffAt (f : Cinf 2) (p : Point) :
    DifferentiableAt ℝ (f : Point → ℝ) p :=
  (smooth f 1).differentiable_one p

/-- Functions whose value and diagonal derivative vanish at the origin. -/
private noncomputable def diagonalIdeal : Ideal (Cinf 2) where
  carrier := {f | (f : Point → ℝ) 0 = 0 ∧ fderiv ℝ (f : Point → ℝ) 0 diagonal = 0}
  zero_mem' := by
    change (0 : Point → ℝ) 0 = 0 ∧ fderiv ℝ (0 : Point → ℝ) 0 diagonal = 0
    simp
  add_mem' {f g} hf hg := by
    change (f : Point → ℝ) 0 = 0 ∧ fderiv ℝ (f : Point → ℝ) 0 diagonal = 0 at hf
    change (g : Point → ℝ) 0 = 0 ∧ fderiv ℝ (g : Point → ℝ) 0 diagonal = 0 at hg
    change ((f : Point → ℝ) + (g : Point → ℝ)) 0 = 0 ∧
      fderiv ℝ ((f : Point → ℝ) + (g : Point → ℝ)) 0 diagonal = 0
    rw [fderiv_add (diffAt f 0) (diffAt g 0)]
    simp [hf.1, hf.2, hg.1, hg.2]
  smul_mem' f g hg := by
    change (g : Point → ℝ) 0 = 0 ∧ fderiv ℝ (g : Point → ℝ) 0 diagonal = 0 at hg
    change ((f : Point → ℝ) * (g : Point → ℝ)) 0 = 0 ∧
      fderiv ℝ ((f : Point → ℝ) * (g : Point → ℝ)) 0 diagonal = 0
    rw [fderiv_mul (diffAt f 0) (diffAt g 0)]
    simp [hg.1, hg.2]

private theorem continuous_jet (k : ℕ) :
    @Continuous (Cinf 2) ℝ (whitney 2) _
      (fun f => iteratedFDeriv ℝ k (f : Point → ℝ) 0 (fun _ => diagonal)) := by
  let _ : TopologicalSpace (Cinf 2) := whitney 2
  refine continuous_iff_continuousAt.mpr fun f => ?_
  refine Metric.nhds_basis_ball.tendsto_right_iff.mpr fun ε hε => ?_
  let U : Set (Cinf 2) := {g | ∀ x, ∀ j ≤ k, ‖iteratedFDeriv ℝ j
    (fun y => (g : Point → ℝ) y - (f : Point → ℝ) y) x‖ < ε}
  have hU : IsOpen U := TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨f, k, fun _ => ε, continuous_const, fun _ => hε, rfl⟩
  have hfU : f ∈ U := by
    intro x j hj
    simpa [sub_self] using hε
  filter_upwards [hU.mem_nhds hfU] with g hg
  rw [Metric.mem_ball, dist_eq_norm]
  let A := iteratedFDeriv ℝ k (fun y => (g : Point → ℝ) y - (f : Point → ℝ) y) 0
  have hA : A = iteratedFDeriv ℝ k (g : Point → ℝ) 0 -
      iteratedFDeriv ℝ k (f : Point → ℝ) 0 :=
    iteratedFDeriv_sub_apply (smooth g k).contDiffAt (smooth f k).contDiffAt
  have hdiag : ‖diagonal‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun _ => by simp [diagonal])
  have hbound : ‖A (fun _ => diagonal)‖ ≤ ‖A‖ := by
    simpa using A.le_opNorm_mul_prod_of_le (b := fun _ => 1) (fun _ => hdiag)
  have hval : A (fun _ => diagonal) =
      iteratedFDeriv ℝ k (g : Point → ℝ) 0 (fun _ => diagonal) -
        iteratedFDeriv ℝ k (f : Point → ℝ) 0 (fun _ => diagonal) := by
    rw [hA, sub_apply]
  rw [← hval]
  exact hbound.trans_lt (hg 0 k le_rfl)

private theorem diagonalIdeal_closed : @IsClosed _ (whitney 2) (diagonalIdeal : Set (Cinf 2)) := by
  let _ : TopologicalSpace (Cinf 2) := whitney 2
  have h₀ : Continuous (fun f : Cinf 2 => (f : Point → ℝ) 0) := by
    simpa using continuous_jet 0
  have h₁ : Continuous (fun f : Cinf 2 => fderiv ℝ (f : Point → ℝ) 0 diagonal) := by
    simpa using continuous_jet 1
  exact (isClosed_singleton.preimage h₀).inter (isClosed_singleton.preimage h₁)

private noncomputable def coord (i : Fin 2) : Point →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private noncomputable def smoothLinear (L : Point →L[ℝ] ℝ) : Cinf 2 :=
  ⟨L, show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) L from L.contDiff⟩

private theorem coordSquare_mem (i : Fin 2) :
    smoothLinear (coord i) * smoothLinear (coord i) ∈ diagonalIdeal := by
  change coord i 0 * coord i 0 = 0 ∧
    fderiv ℝ (fun y => coord i y * coord i y) 0 diagonal = 0
  rw [fderiv_fun_mul (coord i).differentiableAt (coord i).differentiableAt]
  simp

private theorem pd_linear (j : Fin 2) (L : Point →L[ℝ] ℝ) :
    pd j L = fun _ => L (Pi.single j 1) := by
  funext x
  rw [pd, L.fderiv]

private theorem iterate_pd_const (j : Fin 2) (k : ℕ) (c : ℝ) :
    (pd j)^[k] (fun _ => c) = fun _ => if k = 0 then c else 0 := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
      have h : pd j (fun _ => c) = fun _ => 0 := by
        funext x
        simp [pd]
      rw [Function.iterate_succ_apply, h, ih]
      simp

/-- Every coordinate partial of the first projection which is nonzero at the origin
is also nonzero there for the difference of the projections. -/
private theorem coord_pdMulti_zero (β : Fin 2 → ℕ)
    (h : pdMulti β (⇑(coord 0 - coord 1)) 0 = 0) : pdMulti β (coord 0) 0 = 0 := by
  have hlist : List.finRange 2 = [0, 1] := by decide
  simp only [pdMulti, hlist, List.foldr_cons, List.foldr_nil] at h ⊢
  cases h₁ : β 1 with
  | zero =>
      simp only [h₁, Function.iterate_zero_apply] at h ⊢
      cases h₀ : β 0 with
      | zero => simp
      | succ k =>
          cases k with
          | zero =>
              rw [h₀, Nat.zero_add, Function.iterate_one, pd_linear] at h
              simp [coord] at h
          | succ k =>
              rw [Function.iterate_succ_apply, pd_linear, iterate_pd_const]
              simp
  | succ k =>
      rw [Function.iterate_succ_apply, pd_linear]
      have hz : coord 0 (Pi.single (1 : Fin 2) (1 : ℝ)) = 0 := by simp [coord]
      rw [hz, iterate_pd_const, iterate_pd_const]
      simp

end Mo197819

open Mo197819

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_197819.main) := by
  intro h
  obtain ⟨F, hF⟩ := h 2 diagonalIdeal diagonalIdeal_closed
  let x := smoothLinear (coord 0)
  let d := smoothLinear (coord 0 - coord 1)
  have hd : d ∈ diagonalIdeal := by
    change (coord 0 - coord 1) 0 = 0 ∧
      fderiv ℝ (⇑(coord 0 - coord 1)) 0 diagonal = 0
    rw [ContinuousLinearMap.fderiv]
    simp [coord, diagonal]
  have hx : x ∉ diagonalIdeal := by
    change ¬ (coord 0 0 = 0 ∧ fderiv ℝ (⇑(coord 0)) 0 diagonal = 0)
    rw [ContinuousLinearMap.fderiv]
    simp [coord, diagonal]
  apply hx
  change x ∈ (diagonalIdeal : Set (Cinf 2))
  rw [hF, Set.mem_iInter]
  intro q
  rw [Set.mem_iInter]
  intro hq
  have hsubset : (diagonalIdeal : Set (Cinf 2)) ⊆ VanSet q.1 q.2 :=
    hF.symm ▸ fun _ hf => Set.mem_iInter₂.mp hf q hq
  have hp : q.1 = 0 := by
    funext i
    have hs := (hsubset (coordSquare_mem i)).1
    change q.1 i * q.1 i = 0 at hs
    exact (mul_self_eq_zero.mp hs)
  refine ⟨by change coord 0 q.1 = 0; simp [hp], fun β hβ => ?_⟩
  have hc := (hsubset hd).2 β hβ
  change pdMulti β (⇑(coord 0 - coord 1)) q.1 = 0 at hc
  change pdMulti β (coord 0) q.1 = 0
  rw [hp] at hc ⊢
  exact coord_pdMulti_zero β hc
